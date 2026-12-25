// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package check

import (
	"crypto/sha256"
	"encoding/hex"
	"fmt"
	"go/token"
	"go/types"
	"path/filepath"
	"sort"

	"ruraq.dev/internal/diag"
	"ruraq.dev/internal/mir"
)

const (
	// LargeLocalStackThreshold is the single-allocation size threshold above which locals are promoted.
	LargeLocalStackThreshold = 512
	largeLocalStackThreshold = LargeLocalStackThreshold
	// ScratchFrameBudget is the total local stack budget above which aggregates are promoted when maps are disabled.
	ScratchFrameBudget        = 480
	scratchFrameBudget        = ScratchFrameBudget
	scratchLocalStackBudget   = 256
	scratchPromoteThreshold   = 128
	scratchSmallAllocMinBytes = 64
	scratchTinyAllocMinBytes  = 16
	// MaxScratchpadValueSize is the maximum per-CPU scratchpad value size in bytes.
	MaxScratchpadValueSize = mir.MaxScratchpadValueSize
	maxScratchpadValueSize = MaxScratchpadValueSize
)

// EscapeHooks supplies package-specific type and intrinsic classifiers used by
// escape analysis and scratchpad planning until those classifiers migrate to check.
type EscapeHooks struct {
	StaticSequenceLength         func(fn *mir.Func, val *mir.Value, builtin string) (int64, bool)
	IsMemoryType                 func(typ types.Type) bool
	IsScratchpadSliceElementType func(typ types.Type) bool
	IsScalar                     func(typ types.Type) bool
	IsChannelType                func(typ types.Type) bool
	IsNonRetainingCall           func(module *mir.Module, fn *mir.Func, inst *mir.Inst) bool
	IsNonRetainingExternal       func(ext *mir.ExternalFunc, packagePath string) bool
}

// ScratchpadLocal describes one local allocation placed inside a per-CPU
// scratchpad map value.
type ScratchpadLocal = mir.ScratchpadLocal

// ScratchpadFunction describes the per-CPU scratchpad map backing promoted
// locals for one function.
type ScratchpadFunction = mir.ScratchpadFunction

// ScratchpadCompilation maps compiled functions to their planned per-CPU
// scratchpad layouts.
type ScratchpadCompilation = mir.ScratchpadCompilation

// AffineUpperBoundIR computes a conservative static upper bound for a
// non-negative integer capacity expression used in mir.OpMakeSlice so dynamic
// scratchpad allocations (such as make([]byte, len(s)) or make([]byte, len(s)*2))
// can be promoted to per-CPU scratchpads before range analysis runs.
func AffineUpperBoundIR(fn *mir.Func, id mir.ValueID, seen map[mir.ValueID]bool, _ EscapeHooks) (int64, bool) {
	return affineUpperBoundIR(fn, id, seen)
}

type affineBoundResult struct {
	bound int64
	ok    bool
}

func affineUpperBoundIR(fn *mir.Func, id mir.ValueID, seen map[mir.ValueID]bool) (int64, bool) {
	if fn == nil || id == mir.NoValue {
		return 0, false
	}
	if seen == nil {
		seen = make(map[mir.ValueID]bool)
	}
	return affineUpperBoundMemoIR(fn, id, seen, make(map[mir.ValueID]affineBoundResult))
}

func affineUpperBoundMemoIR(fn *mir.Func, id mir.ValueID, visiting map[mir.ValueID]bool, memo map[mir.ValueID]affineBoundResult) (int64, bool) {
	if fn == nil || id == mir.NoValue {
		return 0, false
	}
	if cached, ok := memo[id]; ok {
		return cached.bound, cached.ok
	}
	if visiting[id] {
		return 0, false
	}
	visiting[id] = true
	bound, ok := computeAffineUpperBoundIR(fn, id, visiting, memo)
	delete(visiting, id)
	memo[id] = affineBoundResult{bound: bound, ok: ok}
	return bound, ok
}

func computeAffineUpperBoundIR(fn *mir.Func, id mir.ValueID, visiting map[mir.ValueID]bool, memo map[mir.ValueID]affineBoundResult) (int64, bool) {
	if c, ok := mir.ConstantInt64(fn, id); ok {
		return c, c >= 0
	}
	v := fn.Value(id)
	if v == nil || v.Def == nil {
		return 0, false
	}
	inst := v.Def
	switch inst.Operation {
	case mir.OpConvert, mir.OpChangeType:
		if len(inst.Args) == 1 {
			return affineUpperBoundMemoIR(fn, inst.Args[0], visiting, memo)
		}
	case mir.OpCall:
		if inst.Call != nil && (inst.Call.Builtin == "len" || inst.Call.Builtin == "cap") && len(inst.Call.Args) == 1 {
			if n, ok := staticSequenceLengthIR(fn, fn.Value(inst.Call.Args[0]), inst.Call.Builtin); ok && n >= 0 {
				return n, true
			}
			// Bounded string conversion from a fixed-backing slice/array.
			if arg := fn.Value(inst.Call.Args[0]); arg != nil && arg.Def != nil && arg.Def.Operation == mir.OpConvert && len(arg.Def.Args) == 1 {
				if n, ok := staticSequenceLengthIR(fn, fn.Value(arg.Def.Args[0]), "len"); ok && n >= 0 {
					return n, true
				}
			}
		}
	case mir.OpBinOp:
		if len(inst.Args) != 2 {
			return 0, false
		}
		l, lok := affineUpperBoundMemoIR(fn, inst.Args[0], visiting, memo)
		r, rok := affineUpperBoundMemoIR(fn, inst.Args[1], visiting, memo)
		if !lok || !rok {
			return 0, false
		}
		switch inst.Token {
		case token.ADD:
			if l > maxScratchpadValueSize-r {
				return 0, false
			}
			return l + r, true
		case token.SUB:
			if l < 0 {
				return 0, false
			}
			return l, true
		case token.MUL:
			if r == 0 || l == 0 {
				return 0, true
			}
			if l > maxScratchpadValueSize/r {
				return 0, false
			}
			return l * r, true
		case token.QUO:
			if c, ok := mir.ConstantInt64(fn, inst.Args[1]); ok && c > 0 {
				return l / c, true
			}
		case token.SHL:
			if c, ok := mir.ConstantInt64(fn, inst.Args[1]); ok && c >= 0 && c < 20 {
				if l > maxScratchpadValueSize>>uint(c) {
					return 0, false
				}
				return l << uint(c), true
			}
		case token.SHR:
			if c, ok := mir.ConstantInt64(fn, inst.Args[1]); ok && c >= 0 && c < 63 {
				return l >> uint(c), true
			}
		}
	}
	return 0, false
}

// allocHasDynamicLowSubsliceIR reports whether a non-escaping local mir.OpAlloc
// feeds any mir.OpSlice instruction with a non-constant low index. Linux 5.15's
// verifier rejects variable-offset stack pointers (`R_fp + R_off`), whereas
// promoted per-CPU scratchpad slots (`PTR_TO_MAP_VALUE + R_off`) are accepted.
func allocHasDynamicLowSubsliceIR(module *mir.Module, fn *mir.Func, alloc *mir.Inst) bool {
	if fn == nil || alloc == nil || alloc.ID == mir.NoValue {
		return false
	}
	isRoot := module != nil && module.Entry != nil && fn.PkgPath == module.Entry.PkgPath
	fnDir := ""
	if isRoot && fn.Source != nil && fn.Source.Fset != nil && fn.Pos.IsValid() {
		if f := fn.Source.Fset.File(fn.Pos); f != nil {
			fnDir = filepath.Dir(filepath.Clean(f.Name()))
		}
	}
	seen := make(map[mir.ValueID]bool)
	queue := []mir.ValueID{alloc.ID}
	seen[alloc.ID] = true
	for len(queue) > 0 {
		id := queue[0]
		queue = queue[1:]
		v := fn.Value(id)
		if v == nil {
			continue
		}
		for _, u := range v.Users {
			if u == nil {
				continue
			}
			switch u.Operation {
			case mir.OpSlice:
				if len(u.Args) >= 2 && u.Args[0] == id && u.Args[1] != mir.NoValue {
					if _, isConst := mir.ConstantInt64(fn, u.Args[1]); !isConst {
						if !isRoot {
							return true
						}
						if fnDir != "" && u.Position.IsValid() && fn.Source != nil && fn.Source.Fset != nil {
							if uf := fn.Source.Fset.File(u.Position); uf != nil && filepath.Dir(filepath.Clean(uf.Name())) != fnDir {
								return true
							}
						}
					}
				}
				if u.ID != mir.NoValue && !seen[u.ID] {
					seen[u.ID] = true
					queue = append(queue, u.ID)
				}
			case mir.OpFieldAddr, mir.OpIndexAddr, mir.OpConvert, mir.OpChangeType, mir.OpPhi:
				if u.ID != mir.NoValue && !seen[u.ID] {
					seen[u.ID] = true
					queue = append(queue, u.ID)
				}
			}
		}
	}
	return false
}

// PlanLargeLocalScratchpads plans compiler-managed backing for non-escaping
// large locals directly from the canonical module representation.
func PlanLargeLocalScratchpads(module *mir.Module, allowMaps bool, hooks EscapeHooks) (*ScratchpadCompilation, error) {
	compilation := &ScratchpadCompilation{Functions: make(map[*mir.Func]*ScratchpadFunction)}
	if module == nil {
		return nil, diag.Errorf("ruraq: scratchpad planning requires a verified module IR")
	}
	if len(module.Functions) == 0 {
		return compilation, nil
	}
	if module.Entry == nil {
		return nil, diag.Errorf("ruraq: scratchpad planning requires a verified module IR")
	}
	hasEscapeSummaries := len(module.EscapeSummaries) == len(module.Functions)
	if hasEscapeSummaries {
		for _, function := range module.Functions {
			if _, ok := module.EscapeSummaries[function]; !ok {
				hasEscapeSummaries = false
				break
			}
		}
	}
	if !hasEscapeSummaries {
		if _, err := ComputeEscapeSummaries(module, hooks); err != nil {
			return nil, diag.Wrap("ruraq: compute escape summaries for scratchpad planning", err)
		}
	}
	mapNames := make(map[string]*mir.Func)
	type localCandidate struct {
		allocation  *mir.Inst
		size        int
		alignment   int
		isAggregate bool
		hasDynLow   bool
	}
	for _, function := range module.Functions {
		if function == nil {
			return nil, diag.Errorf("ruraq: scratchpad analysis found a nil function")
		}
		source := function.Source
		if source == nil || source.TypesSizes == nil {
			return nil, diag.Errorf("ruraq: scratchpad type sizes are unavailable for %s", function.QualifiedName())
		}
		var candidates []localCandidate
		var localStackBytes int64
		for _, block := range function.Blocks {
			for _, allocation := range block.Instructions {
				if allocation.Operation != mir.OpAlloc && allocation.Operation != mir.OpMakeSlice {
					continue
				}
				value := function.Value(allocation.ID)
				if value == nil {
					continue
				}
				var size, alignment int64
				var isAggregate, hasDynLow bool
				if allocation.Operation == mir.OpAlloc {
					pointer, ok := types.Unalias(value.Type).Underlying().(*types.Pointer)
					if !ok || hooks.IsMemoryType == nil || !hooks.IsMemoryType(pointer.Elem()) || !PointerDoesNotEscapeIR(module, function, allocation) {
						continue
					}
					size = source.TypesSizes.Sizeof(pointer.Elem())
					alignment = source.TypesSizes.Alignof(pointer.Elem())
					switch types.Unalias(pointer.Elem()).Underlying().(type) {
					case *types.Array, *types.Struct:
						isAggregate = true
					}
					hasDynLow = allocHasDynamicLowSubsliceIR(module, function, allocation)
				} else {
					if len(allocation.Args) < 2 || !PointerDoesNotEscapeIR(module, function, allocation) {
						continue
					}
					slice, ok := types.Unalias(value.Type).Underlying().(*types.Slice)
					if !ok || hooks.IsScratchpadSliceElementType == nil || !hooks.IsScratchpadSliceElementType(slice.Elem()) {
						continue
					}
					capID := allocation.Args[1]
					if capID == mir.NoValue {
						capID = allocation.Args[0]
					}
					capVal, isConst := mir.ConstantInt64(function, capID)
					if !isConst {
						capVal, isConst = affineUpperBoundIR(function, capID, make(map[mir.ValueID]bool))
					}
					if !isConst || capVal <= 0 {
						continue
					}
					elemSize := source.TypesSizes.Sizeof(slice.Elem())
					if elemSize <= 0 || capVal > maxScratchpadValueSize/elemSize {
						continue
					}
					size = capVal * elemSize
					alignment = source.TypesSizes.Alignof(slice.Elem())
					isAggregate = true
				}
				if size <= 0 || size > maxScratchpadValueSize || alignment <= 0 || alignment > 8 {
					if size <= largeLocalStackThreshold {
						continue
					}
					return nil, sourceError(source.Fset, allocation.Position, diag.Errorf("large local %v has unsupported scratchpad size %d or alignment %d", value.Type, size, alignment).Error())
				}
				localStackBytes = (localStackBytes+alignment-1)/alignment*alignment + size
				candidates = append(candidates, localCandidate{
					allocation: allocation, size: int(size), alignment: int(alignment), isAggregate: isAggregate, hasDynLow: hasDynLow,
				})
			}
		}
		if len(candidates) == 0 {
			continue
		}
		ordered := append([]localCandidate(nil), candidates...)
		sort.SliceStable(ordered, func(l, r int) bool {
			return ordered[l].size > ordered[r].size
		})
		promote := make(map[*mir.Inst]bool)
		remaining := localStackBytes
		if allowMaps {
			for _, c := range ordered {
				if c.hasDynLow || c.size >= scratchPromoteThreshold {
					promote[c.allocation] = true
					remaining -= int64(c.size)
				}
			}
			for _, minBytes := range []int{scratchSmallAllocMinBytes, scratchTinyAllocMinBytes} {
				for _, c := range ordered {
					if remaining <= scratchLocalStackBudget {
						break
					}
					if promote[c.allocation] || c.size < minBytes || !c.isAggregate {
						continue
					}
					promote[c.allocation] = true
					remaining -= int64(c.size)
				}
			}
		} else {
			for _, c := range ordered {
				if c.size > largeLocalStackThreshold {
					promote[c.allocation] = true
					remaining -= int64(c.size)
				}
			}
			if localStackBytes > scratchFrameBudget {
				for _, minBytes := range []int{scratchSmallAllocMinBytes, scratchTinyAllocMinBytes} {
					for _, c := range ordered {
						if remaining <= scratchLocalStackBudget {
							break
						}
						if promote[c.allocation] || c.size < minBytes || !c.isAggregate {
							continue
						}
						promote[c.allocation] = true
						remaining -= int64(c.size)
					}
				}
			}
		}
		if len(promote) == 0 {
			continue
		}
		if summary, ok := module.EscapeSummaries[function]; ok {
			for fact := range summary.Facts {
				if fact.Sink != mir.EscapeReturn || fact.Region.FunctionIR != function {
					continue
				}
				for alloc := range promote {
					if fact.Region.OwnerID == alloc.ID {
						return nil, sourceError(source.Fset, alloc.Position, diag.Errorf("scratchpad-backed pointer or slice cannot escape function return").Error())
					}
				}
			}
		}
		digest := sha256.Sum256([]byte(function.QualifiedName()))
		name := "ruraq_s_" + hex.EncodeToString(digest[:4])
		if previous := mapNames[name]; previous != nil && previous != function {
			return nil, diag.Errorf("ruraq: scratchpad map name collision between %s and %s", previous.QualifiedName(), function.QualifiedName())
		}
		mapNames[name] = function
		plan := &ScratchpadFunction{MapName: name, Allocations: make(map[*mir.Inst]ScratchpadLocal)}
		compilation.Functions[function] = plan
		for _, candidate := range candidates {
			if !promote[candidate.allocation] {
				continue
			}
			offset := alignTo(plan.ValueSize, candidate.alignment)
			if offset > maxScratchpadValueSize || candidate.size > maxScratchpadValueSize-offset {
				return nil, sourceError(source.Fset, candidate.allocation.Position, diag.Errorf("scratchpad values in %s exceed the %d-byte per-CPU map value limit", function.QualifiedName(), maxScratchpadValueSize).Error())
			}
			if function.Value(candidate.allocation.ID) == nil {
				return nil, diag.Errorf("ruraq: scratchpad allocation in %s has no IR identity", function.QualifiedName())
			}
			plan.Allocations[candidate.allocation] = ScratchpadLocal{Offset: offset, Size: candidate.size}
			plan.ValueSize = offset + candidate.size
		}
	}
	return compilation, nil
}

// PointerDoesNotEscapeIR reports whether allocation is proven not to escape
// function according to module's escape summaries.
func PointerDoesNotEscapeIR(module *mir.Module, function *mir.Func, allocation *mir.Inst) bool {
	if module == nil || function == nil || allocation == nil ||
		(allocation.Operation != mir.OpAlloc && allocation.Operation != mir.OpMakeSlice) {
		return false
	}
	summary, ok := module.EscapeSummaries[function]
	if !ok || escapeSummaryHasUnsafeUnknown(summary) {
		return false
	}
	for region := range summary.Regions {
		if region.FunctionIR == function && region.OwnerID == allocation.ID &&
			(region.Kind == mir.RegionStack || region.Kind == mir.RegionScratchpad) {
			return false
		}
	}
	return true
}

func escapeSummaryHasUnsafeUnknown(summary mir.EscapeSummary) bool {
	if !summary.Unknown {
		return false
	}
	if summary.UnknownUnattributed {
		return true
	}
	hasUnknownFact := false
	for fact := range summary.Facts {
		if fact.Region.Kind != mir.RegionUnknown {
			continue
		}
		hasUnknownFact = true
		if fact.Origin == nil || !isErrorType(fact.Origin.Type) {
			return true
		}
	}
	return !hasUnknownFact
}

// markSynchronousRangeYieldAllocationsIR clears the frontend heap bit only
// for storage whose complete use graph is local and whose closure capture is
// passed to a callback plan for a synchronous range-over-func yield target.
// The plan also proves that the iterator invokes that callback directly.
func markSynchronousRangeYieldAllocationsIR(module *mir.Module, hooks EscapeHooks) {
	if module == nil || len(module.FunctionParameterIR) == 0 {
		return
	}
	for _, function := range module.Functions {
		if function == nil {
			continue
		}
		for _, block := range function.Blocks {
			for _, allocation := range block.Instructions {
				if allocation == nil || allocation.Operation != mir.OpAlloc || !allocation.Heap || allocation.Type == nil {
					continue
				}
				pointer, ok := types.Unalias(allocation.Type).Underlying().(*types.Pointer)
				if !ok || hooks.IsMemoryType == nil || !hooks.IsMemoryType(pointer.Elem()) {
					continue
				}
				value := function.Value(allocation.ID)
				foundRangeCapture := false
				if rangeYieldAllocationUsesAreLocalIR(value, module, make(map[*mir.Value]bool), make(map[*mir.Value]bool), &foundRangeCapture, hooks) && foundRangeCapture {
					allocation.Heap = false
					mir.AppendUniqueMemoryProof(module, mir.ProofWitness{
						Rule: mir.ProofEscapeAnalysis, Function: function.QualifiedName(), Position: allocation.Position,
						Subject: value.String(), Reason: "allocation is captured only by a range yield closure whose callback plan proves synchronous invocation",
						Origin: value,
					})
				}
			}
		}
	}
}

func rangeYieldAllocationUsesAreLocalIR(value *mir.Value, module *mir.Module, visiting, memo map[*mir.Value]bool, foundRangeCapture *bool, hooks EscapeHooks) bool {
	if value == nil || value.Function == nil || value.ID == mir.NoValue {
		return false
	}
	if cached, ok := memo[value]; ok {
		return cached
	}
	if visiting[value] {
		return true
	}
	if len(value.Users) == 0 {
		memo[value] = false
		return false
	}
	visiting[value] = true
	res := computeRangeYieldAllocationUsesAreLocalIR(value, module, visiting, memo, foundRangeCapture, hooks)
	delete(visiting, value)
	memo[value] = res
	return res
}

func computeRangeYieldAllocationUsesAreLocalIR(value *mir.Value, module *mir.Module, visiting, memo map[*mir.Value]bool, foundRangeCapture *bool, hooks EscapeHooks) bool {
	function := value.Function
	for _, user := range value.Users {
		if user == nil || user.Block == nil || user.Block.Function != function {
			return false
		}
		switch user.Operation {
		case mir.OpFieldAddr, mir.OpIndexAddr, mir.OpSlice:
			if len(user.Args) == 0 || user.Args[0] != value.ID ||
				!rangeYieldAllocationUsesAreLocalIR(function.Value(user.ID), module, visiting, memo, foundRangeCapture, hooks) {
				return false
			}
		case mir.OpUnOp:
			if user.Token != token.MUL || len(user.Args) != 1 || user.Args[0] != value.ID || hooks.IsScalar == nil || !hooks.IsScalar(user.Type) {
				return false
			}
		case mir.OpStore:
			if len(user.Args) != 2 || user.Args[0] != value.ID {
				return false
			}
			stored := function.Value(user.Args[1])
			if stored == nil || hooks.IsScalar == nil || !hooks.IsScalar(stored.Type) {
				return false
			}
		case mir.OpPhi:
			containsValue := false
			for _, edge := range user.PhiEdges {
				containsValue = containsValue || edge.Value == value.ID
			}
			if !containsValue || !rangeYieldAllocationUsesAreLocalIR(function.Value(user.ID), module, visiting, memo, foundRangeCapture, hooks) {
				return false
			}
		case mir.OpChangeType:
			if len(user.Args) != 1 || user.Args[0] != value.ID ||
				!types.Identical(types.Unalias(user.Type), types.Unalias(value.Type)) ||
				!rangeYieldAllocationUsesAreLocalIR(function.Value(user.ID), module, visiting, memo, foundRangeCapture, hooks) {
				return false
			}
		case mir.OpBinOp:
			if user.Token != token.EQL && user.Token != token.NEQ {
				return false
			}
		case mir.OpMakeClosure:
			captured := false
			for _, binding := range user.Args[1:] {
				if binding == value.ID {
					captured = true
					break
				}
			}
			if !captured || !rangeYieldClosureCallIsSynchronousIR(module, user) {
				return false
			}
			*foundRangeCapture = true
		default:
			return false
		}
	}
	return true
}

func rangeYieldClosureCallIsSynchronousIR(module *mir.Module, closure *mir.Inst) bool {
	if module == nil || closure == nil || closure.Operation != mir.OpMakeClosure || closure.Block == nil ||
		closure.Block.Function == nil || len(closure.Args) == 0 {
		return false
	}
	caller := closure.Block.Function
	closureValue := caller.Value(closure.ID)
	functionValue := caller.Value(closure.Args[0])
	if closureValue == nil || functionValue == nil || functionValue.Kind != mir.ValFunc || functionValue.Callee == nil ||
		functionValue.Callee.Synthetic != "range-over-func yield" {
		return false
	}
	if len(closureValue.Users) == 0 {
		return false
	}
	for _, user := range closureValue.Users {
		if user == nil || user.Operation != mir.OpCall || user.Call == nil || user.Call.IsInvoke || user.Block == nil || user.Block.Function != caller {
			return false
		}
		matched := false
		for parameter, plan := range module.FunctionParameterIR {
			if parameter == nil || plan.Parameter != parameter || plan.Target != functionValue.Callee || plan.Index < 0 ||
				plan.Index >= len(user.Call.Args) || user.Call.Args[plan.Index] != closure.ID ||
				!rangeYieldCallbackPlanValidIR(module, plan) {
				continue
			}
			for _, edge := range module.CallEdges {
				if edge != nil && edge.Kind == mir.CallDirect && edge.Caller == caller && edge.Callee == parameter.Function &&
					edge.CallSite == user && plan.Index < len(edge.Arguments) && edge.Arguments[plan.Index] == closure.ID {
					matched = true
					break
				}
			}
			if matched {
				break
			}
		}
		if !matched {
			return false
		}
	}
	return true
}

func rangeYieldCallbackPlanValidIR(module *mir.Module, plan mir.FunctionParameterPlan) bool {
	if module == nil || plan.Parameter == nil || plan.Parameter.Function == nil || plan.Target == nil ||
		plan.Target.Synthetic != "range-over-func yield" || len(plan.Calls) == 0 {
		return false
	}
	parameterSignature, ok := types.Unalias(plan.Parameter.Type).Underlying().(*types.Signature)
	if !ok || plan.Target.Signature == nil || !types.Identical(parameterSignature, plan.Target.Signature) ||
		len(plan.Parameter.Users) != len(plan.Calls) {
		return false
	}
	for _, call := range plan.Calls {
		if call == nil || call.Operation != mir.OpCall || call.Call == nil || call.Call.IsInvoke ||
			call.Call.Value != plan.Parameter.ID || call.Block == nil || call.Block.Function != plan.Parameter.Function {
			return false
		}
		found := false
		for _, edge := range module.CallEdges {
			if edge != nil && edge.Kind == mir.CallDirect && edge.Caller == plan.Parameter.Function && edge.Callee == plan.Target && edge.CallSite == call {
				found = true
				break
			}
		}
		if !found {
			return false
		}
	}
	for _, user := range plan.Parameter.Users {
		if user == nil || user.Operation != mir.OpCall || user.Call == nil || user.Call.IsInvoke || user.Call.Value != plan.Parameter.ID {
			return false
		}
		planned := false
		for _, call := range plan.Calls {
			planned = planned || call == user
		}
		if !planned {
			return false
		}
	}
	return true
}

// NewEscapeSummary returns an initialized mir.EscapeSummary.
func NewEscapeSummary() mir.EscapeSummary {
	return newEscapeSummary()
}

func newEscapeSummary() mir.EscapeSummary {
	return mir.EscapeSummary{
		Parameters: make(map[int]struct{}),
		Captures:   make(map[int]struct{}),
		Regions:    make(map[mir.MemoryRegion]struct{}),
		Facts:      make(map[mir.EscapeFact]struct{}),
	}
}

// CloneEscapeSummary returns a deep copy of source.
func CloneEscapeSummary(source mir.EscapeSummary) mir.EscapeSummary {
	cloned := newEscapeSummary()
	for index := range source.Parameters {
		cloned.Parameters[index] = struct{}{}
	}
	for index := range source.Captures {
		cloned.Captures[index] = struct{}{}
	}
	for region := range source.Regions {
		cloned.Regions[region] = struct{}{}
	}
	for fact := range source.Facts {
		cloned.Facts[fact] = struct{}{}
	}
	cloned.Values = source.Values
	cloned.Unknown = source.Unknown
	cloned.UnknownUnattributed = source.UnknownUnattributed
	return cloned
}

// ComputeEscapeSummaries follows reference-bearing values to returns,
// persistent stores, asynchronous launches, channel sends, and calls outside
// the closed module. It then propagates callee parameter and capture escapes
// back through statically known call edges until the summaries stabilize.
func ComputeEscapeSummaries(module *mir.Module, hooks EscapeHooks) (map[*mir.Func]mir.EscapeSummary, error) {
	if module == nil || module.Entry == nil {
		return nil, diag.Errorf("ruraq: escape analysis requires a verified module IR")
	}
	direct := make(map[*mir.Func]mir.EscapeSummary, len(module.Functions))
	for _, function := range module.Functions {
		if function == nil {
			return nil, diag.Errorf("ruraq: escape analysis found a nil function")
		}
		resolver := mir.RegionResolver{Module: module}
		if function.Source != nil {
			resolver.Sizes = function.Source.TypesSizes
		}
		summary := newEscapeSummary()
		for _, block := range function.Blocks {
			for _, instruction := range block.Instructions {
				if err := collectDirectEscapes(module, function, resolver, &summary, instruction, hooks); err != nil {
					return nil, err
				}
			}
		}
		direct[function] = summary
	}

	summaries := make(map[*mir.Func]mir.EscapeSummary, len(module.Functions))
	for function, summary := range direct {
		summaries[function] = CloneEscapeSummary(summary)
	}
	for pass := 0; pass <= len(module.Functions); pass++ {
		changed := false
		for _, function := range module.Functions {
			next := CloneEscapeSummary(direct[function])
			resolver := mir.RegionResolver{Module: module}
			if function.Source != nil {
				resolver.Sizes = function.Source.TypesSizes
			}
			for _, edge := range function.Calls {
				if edge.Callee == nil {
					continue
				}
				if err := substituteEscapeSummary(&next, resolver, edge, summaries[edge.Callee]); err != nil {
					return nil, err
				}
			}
			if !equalEscapeSummary(summaries[function], next) {
				summaries[function] = next
				changed = true
			}
		}
		if !changed {
			result := make(map[*mir.Func]mir.EscapeSummary, len(summaries))
			if module.EscapeSummaries == nil {
				module.EscapeSummaries = make(map[*mir.Func]mir.EscapeSummary, len(summaries))
			}
			for _, function := range module.Functions {
				summary := CloneEscapeSummary(summaries[function])
				module.EscapeSummaries[function] = CloneEscapeSummary(summary)
				appendEscapeProofs(module, function, summary)
				result[function] = CloneEscapeSummary(summary)
			}
			markSynchronousRangeYieldAllocationsIR(module, hooks)
			markNonEscapingLocalAllocationsIR(module, hooks)
			return result, nil
		}
	}
	return nil, diag.Errorf("ruraq: interprocedural escape analysis did not converge")
}

// markNonEscapingLocalAllocationsIR clears a stale frontend heap bit when the
// module escape summary proves that a supported local allocation's address
// stays within the current invocation. This includes addressable slots used
// by deferred closures and local channel variables; channel values themselves
// remain represented and validated by the channel planner.
func markNonEscapingLocalAllocationsIR(module *mir.Module, hooks EscapeHooks) {
	if module == nil {
		return
	}
	for _, function := range module.Functions {
		if function == nil {
			continue
		}
		for _, block := range function.Blocks {
			for _, allocation := range block.Instructions {
				if allocation == nil || allocation.Operation != mir.OpAlloc || !allocation.Heap || allocation.Type == nil {
					continue
				}
				pointer, ok := types.Unalias(allocation.Type).Underlying().(*types.Pointer)
				isMem := hooks.IsMemoryType != nil && hooks.IsMemoryType(pointer.Elem())
				isChan := hooks.IsChannelType != nil && hooks.IsChannelType(pointer.Elem())
				if !ok || (!isMem && !isChan) || !PointerDoesNotEscapeIR(module, function, allocation) {
					continue
				}
				value := function.Value(allocation.ID)
				if value == nil {
					continue
				}
				allocation.Heap = false
				mir.AppendUniqueMemoryProof(module, mir.ProofWitness{
					Rule: mir.ProofEscapeAnalysis, Function: function.QualifiedName(), Position: allocation.Position,
					Subject: value.String(), Reason: "local allocation is stack-safe because its address does not escape",
					Origin: value,
				})
			}
		}
	}
}

func collectDirectEscapes(module *mir.Module, function *mir.Func, resolver mir.RegionResolver, summary *mir.EscapeSummary, instruction *mir.Inst, hooks EscapeHooks) error {
	if instruction == nil {
		return nil
	}
	switch instruction.Operation {
	case mir.OpReturn:
		for _, result := range instruction.Args {
			recordEscapingValue(module, function, resolver, summary, result, instruction.Position, mir.EscapeReturn, "returned from the source function")
		}
	case mir.OpStore:
		if len(instruction.Args) < 2 {
			return nil
		}
		stored := function.Value(instruction.Args[1])
		if stored == nil || !valueMayCarryReference(stored.Type) {
			return nil
		}
		address := resolver.Reference(function, instruction.Args[0])
		if persistentStoreTarget(address) {
			recordEscapingValue(module, function, resolver, summary, instruction.Args[1], instruction.Position, mir.EscapePersistentStore, "stored through memory that may outlive the current invocation")
		}
	case mir.OpGo:
		recordCallEscapes(module, function, resolver, summary, instruction, mir.EscapeAsyncLaunch, "work is retained after the entry callback returns")
	case mir.OpSend:
		if len(instruction.Args) > 1 {
			recordEscapingValue(module, function, resolver, summary, instruction.Args[1], instruction.Position, mir.EscapeChannelSend, "value is transferred into channel state")
		}
	case mir.OpCall:
		if module.BoundedRecursionIR[instruction].Results != nil {
			return nil
		}
		if callMayRetainArguments(module, function, instruction, hooks) {
			recordCallEscapes(module, function, resolver, summary, instruction, mir.EscapeUnknownCall, "call target is outside the closed module and has no non-retention contract")
		}
	case mir.OpDefer:
		if callMayRetainArguments(module, function, instruction, hooks) {
			recordCallEscapes(module, function, resolver, summary, instruction, mir.EscapeUnknownCall, "deferred call target is outside the closed module and has no non-retention contract")
		}
	}
	return nil
}

func recordCallEscapes(module *mir.Module, function *mir.Func, resolver mir.RegionResolver, summary *mir.EscapeSummary, instruction *mir.Inst, sink mir.EscapeSink, reason string) {
	if instruction == nil || instruction.Call == nil {
		return
	}
	for _, argument := range instruction.Call.Args {
		recordEscapingValue(module, function, resolver, summary, argument, instruction.Position, sink, reason)
	}
	for _, binding := range closureBindingsIR(function, instruction.Call.Value) {
		recordEscapingValue(module, function, resolver, summary, binding, instruction.Position, sink, reason+" (closure capture)")
	}
}

func callMayRetainArguments(module *mir.Module, function *mir.Func, instruction *mir.Inst, hooks EscapeHooks) bool {
	if instruction == nil || instruction.Call == nil {
		return false
	}
	call := instruction.Call
	if call.Builtin != "" {
		return false
	}
	if call.StaticCallee != nil {
		return false
	}
	if hooks.IsNonRetainingCall != nil && hooks.IsNonRetainingCall(module, function, instruction) {
		return false
	}
	if call.StaticExt != nil {
		return !call.StaticResolution.IsNonRetainingContract() &&
			!mir.IsUnsafeSliceDataCall(call) &&
			!mir.IsUnsafeSliceCall(call) &&
			(hooks.IsNonRetainingExternal == nil || !hooks.IsNonRetainingExternal(call.StaticExt, module.SourcePackagePath))
	}
	// For multi-target indirect/interface calls, every external target must be
	// proven non-retaining; any retaining or unknown target conservatively
	// marks the call as retaining.
	for i, ext := range call.ExternalTargets {
		var res mir.CallResolution
		if i < len(call.TargetResolutions) {
			res = call.TargetResolutions[i]
		}
		if !res.IsNonRetainingContract() && (hooks.IsNonRetainingExternal == nil || !hooks.IsNonRetainingExternal(ext, module.SourcePackagePath)) {
			return true
		}
	}
	var found bool
	for _, edge := range function.Calls {
		if edge == nil || edge.CallSite != instruction {
			continue
		}
		found = true
		if edge.External || edge.Callee == nil {
			return true
		}
	}
	return !found
}

func persistentStoreTarget(address mir.MemoryRef) bool {
	if address.Unknown || len(address.Regions) == 0 {
		return true
	}
	for _, region := range address.Regions {
		switch region.Kind {
		case mir.RegionBorrowed, mir.RegionCaptured, mir.RegionGlobal, mir.RegionGlobalData, mir.RegionGlobalBSS, mir.RegionMapValue,
			mir.RegionOwnedObject, mir.RegionArena, mir.RegionChannel, mir.RegionKernel:
			return true
		}
	}
	return false
}

type escapeVisitKey struct {
	id     mir.ValueID
	reason string
}

func recordEscapingValue(module *mir.Module, function *mir.Func, resolver mir.RegionResolver, summary *mir.EscapeSummary, value mir.ValueID, position token.Pos, sink mir.EscapeSink, reason string) {
	recordEscapingValueMemo(module, function, resolver, summary, value, position, sink, reason, make(map[mir.ValueID]bool), make(map[escapeVisitKey]bool))
}

func recordEscapingValueMemo(module *mir.Module, function *mir.Func, resolver mir.RegionResolver, summary *mir.EscapeSummary, id mir.ValueID, position token.Pos, sink mir.EscapeSink, reason string, visiting map[mir.ValueID]bool, done map[escapeVisitKey]bool) {
	value := function.Value(id)
	if value == nil || !valueMayCarryReference(value.Type) {
		return
	}
	key := escapeVisitKey{id: id, reason: reason}
	if done[key] || visiting[id] {
		return
	}
	visiting[id] = true
	recordEscapingValueBody(module, function, resolver, summary, value, position, sink, reason, visiting, done)
	delete(visiting, id)
	done[key] = true
}

func recordEscapingValueBody(module *mir.Module, function *mir.Func, resolver mir.RegionResolver, summary *mir.EscapeSummary, value *mir.Value, position token.Pos, sink mir.EscapeSink, reason string, visiting map[mir.ValueID]bool, done map[escapeVisitKey]bool) {
	id := value.ID
	if value.Def != nil && value.Def.Operation == mir.OpMakeClosure {
		for _, binding := range value.Def.Args[1:] {
			recordEscapingValueMemo(module, function, resolver, summary, binding, position, sink, reason+" (closure capture)", visiting, done)
		}
		return
	}
	if value.Def != nil {
		instruction := value.Def
		switch instruction.Operation {
		case mir.OpMakeInterface, mir.OpChangeInterface, mir.OpChangeType:
			if len(instruction.Args) != 0 {
				recordEscapingValueMemo(module, function, resolver, summary, instruction.Args[0], position, sink, reason, visiting, done)
				return
			}
		case mir.OpPhi:
			for _, edge := range instruction.PhiEdges {
				recordEscapingValueMemo(module, function, resolver, summary, edge.Value, position, sink, reason, visiting, done)
			}
			return
		case mir.OpConvert, mir.OpMultiConvert:
			if len(instruction.Args) != 0 {
				source := function.Value(instruction.Args[0])
				if source != nil && (mir.PreservesMemoryRepresentation(source.Type, value.Type) || mir.IsUnsafePointerConversion(source.Type, value.Type)) {
					recordEscapingValueMemo(module, function, resolver, summary, source.ID, position, sink, reason, visiting, done)
					return
				}
			}
		case mir.OpCall:
			if recordCallResultOrigins(module, function, resolver, summary, instruction, position, sink, reason, visiting, done) {
				return
			}
		}
	}
	ref := resolver.Reference(function, id)
	if ref.Unknown || len(ref.Regions) == 0 {
		summary.Unknown = true
		summary.Values = true
		region := mir.MemoryRegion{Kind: mir.RegionUnknown, Owner: mir.IRMemoryOwner{Function: function, ID: id}, Function: function, OwnerID: id, FunctionIR: function}
		fact := mir.EscapeFact{Origin: value, Function: function, Value: id, Region: region, Position: position, Sink: sink, Reason: reason + "; storage origin is unknown"}
		summary.Facts[fact] = struct{}{}
		return
	}
	for _, region := range ref.Regions {
		summary.Values = true
		summary.Regions[region] = struct{}{}
		fact := mir.EscapeFact{Origin: value, Function: function, Value: id, Region: region, Position: position, Sink: sink, Reason: reason}
		summary.Facts[fact] = struct{}{}
		switch region.Kind {
		case mir.RegionBorrowed:
			summary.Parameters[region.ParameterIndex] = struct{}{}
		case mir.RegionCaptured:
			summary.Captures[region.CaptureIndex] = struct{}{}
		case mir.RegionUnknown:
			summary.Unknown = true
		}
	}
}

func recordCallResultOrigins(module *mir.Module, caller *mir.Func, resolver mir.RegionResolver, summary *mir.EscapeSummary, instruction *mir.Inst, position token.Pos, sink mir.EscapeSink, reason string, visiting map[mir.ValueID]bool, done map[escapeVisitKey]bool) bool {
	if instruction == nil || instruction.Call == nil {
		return false
	}
	call := instruction.Call
	if mir.IsUnsafeSliceCall(call) && len(call.Args) == 2 {
		recordEscapingValueMemo(module, caller, resolver, summary, call.Args[0], position, sink, reason+" (backing returned by unsafe.Slice)", visiting, done)
		return true
	}
	if mir.IsUnsafeBuiltinCall(call, "Add") && len(call.Args) == 2 {
		recordEscapingValueMemo(module, caller, resolver, summary, call.Args[0], position, sink, reason+" (pointer returned by unsafe.Add)", visiting, done)
		return true
	}
	callee := call.StaticCallee
	if callee == nil {
		return false
	}
	if mir.IsUnsafeSliceDataCall(call) && len(call.Args) == 1 {
		recordEscapingValueMemo(module, caller, resolver, summary, call.Args[0], position, sink, reason+" (backing returned by unsafe.SliceData)", visiting, done)
		return true
	}
	foundReturn := false
	originMemo := make(map[escapeValueRef]returnedOriginsResult)
	for _, block := range callee.Blocks {
		for _, returned := range block.Instructions {
			if returned.Operation != mir.OpReturn || len(returned.Args) == 0 {
				continue
			}
			foundReturn = true
			origins, known := returnedReferenceOriginsMemo(callee, returned.Args[0], make(map[escapeValueRef]bool), originMemo)
			if !known {
				summary.Unknown = true
				summary.Values = true
				summary.UnknownUnattributed = true
				continue
			}
			for _, origin := range origins {
				bound, ok := bindReturnedOrigin(callee, caller, call, origin)
				if !ok {
					summary.Unknown = true
					summary.Values = true
					summary.UnknownUnattributed = true
					continue
				}
				if bound.function != caller {
					recordUnknownEscapeOrigin(summary, bound, position, sink, reason+" (returned by a statically known callee)")
					continue
				}
				recordEscapingValueMemo(module, caller, resolver, summary, bound.value, position, sink, reason+" (returned by a statically known callee)", visiting, done)
			}
		}
	}
	return foundReturn
}

type escapeValueRef struct {
	function *mir.Func
	value    mir.ValueID
}

type returnedOriginsResult struct {
	origins []escapeValueRef
	known   bool
}

func returnedReferenceOriginsMemo(function *mir.Func, id mir.ValueID, visiting map[escapeValueRef]bool, memo map[escapeValueRef]returnedOriginsResult) ([]escapeValueRef, bool) {
	ref := escapeValueRef{function: function, value: id}
	if cached, ok := memo[ref]; ok {
		return cached.origins, cached.known
	}
	value := function.Value(id)
	if value == nil {
		return nil, false
	}
	if visiting[ref] {
		return nil, true
	}
	visiting[ref] = true
	origins, known := computeReturnedReferenceOrigins(function, value, ref, visiting, memo)
	delete(visiting, ref)
	memo[ref] = returnedOriginsResult{origins: origins, known: known}
	return origins, known
}

func computeReturnedReferenceOrigins(function *mir.Func, value *mir.Value, ref escapeValueRef, visiting map[escapeValueRef]bool, memo map[escapeValueRef]returnedOriginsResult) ([]escapeValueRef, bool) {
	if value.Def != nil {
		instruction := value.Def
		switch instruction.Operation {
		case mir.OpPhi:
			var origins []escapeValueRef
			for _, edge := range instruction.PhiEdges {
				edgeOrigins, known := returnedReferenceOriginsMemo(function, edge.Value, visiting, memo)
				if !known {
					return nil, false
				}
				origins = append(origins, edgeOrigins...)
			}
			return uniqueEscapeValues(origins), true
		case mir.OpChangeType, mir.OpMakeInterface, mir.OpChangeInterface:
			if len(instruction.Args) != 0 {
				return returnedReferenceOriginsMemo(function, instruction.Args[0], visiting, memo)
			}
		case mir.OpConvert, mir.OpMultiConvert:
			if len(instruction.Args) != 0 {
				source := function.Value(instruction.Args[0])
				if source != nil && (mir.PreservesMemoryRepresentation(source.Type, value.Type) || mir.IsUnsafePointerConversion(source.Type, value.Type)) {
					return returnedReferenceOriginsMemo(function, source.ID, visiting, memo)
				}
			}
		case mir.OpCall:
			call := instruction.Call
			if call != nil {
				if mir.IsUnsafeSliceCall(call) && len(call.Args) == 2 || mir.IsUnsafeSliceDataCall(call) && len(call.Args) == 1 {
					return returnedReferenceOriginsMemo(function, call.Args[0], visiting, memo)
				}
				callee := call.StaticCallee
				if callee == nil {
					return nil, false
				}
				var origins []escapeValueRef
				found := false
				for _, block := range callee.Blocks {
					for _, returned := range block.Instructions {
						if returned.Operation != mir.OpReturn || len(returned.Args) == 0 {
							continue
						}
						found = true
						returnedOrigins, known := returnedReferenceOriginsMemo(callee, returned.Args[0], visiting, memo)
						if !known {
							return nil, false
						}
						for _, origin := range returnedOrigins {
							bound, ok := bindReturnedOrigin(callee, function, call, origin)
							if !ok {
								return nil, false
							}
							origins = append(origins, bound)
						}
					}
				}
				return uniqueEscapeValues(origins), found
			}
		}
	}
	if !valueMayCarryReference(value.Type) {
		return nil, true
	}
	return []escapeValueRef{ref}, true
}

func bindReturnedOrigin(callee, caller *mir.Func, call *mir.CallCommon, origin escapeValueRef) (escapeValueRef, bool) {
	if origin.function != callee || call == nil {
		return origin, true
	}
	value := callee.Value(origin.value)
	if value == nil {
		return escapeValueRef{}, false
	}
	switch value.Kind {
	case mir.ValParam:
		if value.Index < 0 || value.Index >= len(call.Args) {
			return escapeValueRef{}, false
		}
		return escapeValueRef{function: caller, value: call.Args[value.Index]}, true
	case mir.ValFreeVar:
		bindings := closureBindingsIR(caller, call.Value)
		if value.Index < 0 || value.Index >= len(bindings) {
			return escapeValueRef{}, false
		}
		return escapeValueRef{function: caller, value: bindings[value.Index]}, true
	}
	return origin, true
}

func uniqueEscapeValues(values []escapeValueRef) []escapeValueRef {
	seen := make(map[escapeValueRef]struct{}, len(values))
	result := make([]escapeValueRef, 0, len(values))
	for _, value := range values {
		if _, ok := seen[value]; ok {
			continue
		}
		seen[value] = struct{}{}
		result = append(result, value)
	}
	return result
}

func closureBindingsIR(function *mir.Func, valueID mir.ValueID) []mir.ValueID {
	value := function.Value(valueID)
	if value == nil || value.Def == nil || value.Def.Operation != mir.OpMakeClosure || len(value.Def.Args) < 2 {
		return nil
	}
	return value.Def.Args[1:]
}

func recordUnknownEscapeOrigin(summary *mir.EscapeSummary, origin escapeValueRef, position token.Pos, sink mir.EscapeSink, reason string) {
	value := origin.function.Value(origin.value)
	summary.Unknown = true
	summary.Values = true
	region := mir.MemoryRegion{Kind: mir.RegionUnknown, Owner: mir.IRMemoryOwner{Function: origin.function, ID: origin.value}, Function: origin.function, OwnerID: origin.value, FunctionIR: origin.function}
	summary.Facts[mir.EscapeFact{
		Origin: value, Function: origin.function, Value: origin.value, Region: region,
		Position: position, Sink: sink, Reason: reason + "; storage origin is unknown",
	}] = struct{}{}
}

func substituteEscapeSummary(destination *mir.EscapeSummary, resolver mir.RegionResolver, edge *mir.CallEdge, source mir.EscapeSummary) error {
	if source.Unknown {
		destination.Unknown = true
		destination.UnknownUnattributed = destination.UnknownUnattributed || source.UnknownUnattributed
	}
	for index := range source.Parameters {
		if index < 0 || index >= len(edge.Arguments) {
			destination.Unknown = true
			destination.UnknownUnattributed = true
			continue
		}
		recordEscapingValue(resolver.Module, edge.Caller, resolver, destination, edge.Arguments[index], edge.Position,
			mir.EscapeCallee, fmt.Sprintf("callee %s retains parameter %d", edge.TargetName, index))
	}
	for index := range source.Captures {
		if index < 0 || index >= len(edge.Captures) {
			destination.Unknown = true
			destination.UnknownUnattributed = true
			continue
		}
		recordEscapingValue(resolver.Module, edge.Caller, resolver, destination, edge.Captures[index], edge.Position,
			mir.EscapeCallee, fmt.Sprintf("callee %s retains capture %d", edge.TargetName, index))
	}
	for region := range source.Regions {
		switch region.Kind {
		case mir.RegionBorrowed, mir.RegionCaptured:
			continue // Substituted through the indexed formal above.
		case mir.RegionStack, mir.RegionScratchpad, mir.RegionSliceBacking, mir.RegionLocalMap, mir.RegionChannel:
			// Callee-owned storage cannot be substituted with caller storage, but
			// its escape is still relevant to the call chain's lifetime proof.
			destination.Values = true
			destination.Regions[region] = struct{}{}
		default:
			destination.Values = true
			destination.Regions[region] = struct{}{}
		}
	}
	for fact := range source.Facts {
		if fact.Region.Kind == mir.RegionBorrowed || fact.Region.Kind == mir.RegionCaptured {
			continue
		}
		forwarded := fact
		forwarded.Position = edge.Position
		forwarded.Sink = mir.EscapeCallee
		forwarded.Reason = fmt.Sprintf("callee %s propagates an escaping region of kind %d", edge.TargetName, fact.Region.Kind)
		destination.Facts[forwarded] = struct{}{}
	}
	return nil
}

func equalEscapeSummary(left, right mir.EscapeSummary) bool {
	if left.Values != right.Values || left.Unknown != right.Unknown || left.UnknownUnattributed != right.UnknownUnattributed || len(left.Parameters) != len(right.Parameters) ||
		len(left.Captures) != len(right.Captures) || len(left.Regions) != len(right.Regions) || len(left.Facts) != len(right.Facts) {
		return false
	}
	for index := range left.Parameters {
		if _, ok := right.Parameters[index]; !ok {
			return false
		}
	}
	for index := range left.Captures {
		if _, ok := right.Captures[index]; !ok {
			return false
		}
	}
	for region := range left.Regions {
		if _, ok := right.Regions[region]; !ok {
			return false
		}
	}
	for fact := range left.Facts {
		if _, ok := right.Facts[fact]; !ok {
			return false
		}
	}
	return true
}

func appendEscapeProofs(module *mir.Module, function *mir.Func, summary mir.EscapeSummary) {
	facts := make([]mir.EscapeFact, 0, len(summary.Facts))
	for fact := range summary.Facts {
		facts = append(facts, fact)
	}
	sort.Slice(facts, func(i, j int) bool {
		if facts[i].Position != facts[j].Position {
			return facts[i].Position < facts[j].Position
		}
		if facts[i].Sink != facts[j].Sink {
			return facts[i].Sink < facts[j].Sink
		}
		if facts[i].Region.Kind != facts[j].Region.Kind {
			return facts[i].Region.Kind < facts[j].Region.Kind
		}
		return mir.MemoryRegionOwnerName(facts[i].Region) < mir.MemoryRegionOwnerName(facts[j].Region)
	})
	for _, fact := range facts {
		origin := "<unknown>"
		if fact.Origin != nil {
			origin = fact.Origin.String()
		}
		mir.AppendUniqueMemoryProof(module, mir.ProofWitness{
			Rule: mir.ProofEscapeAnalysis, Function: function.QualifiedName(), Position: fact.Position,
			Subject: fmt.Sprintf("%s rooted at %s crosses a lifetime boundary", origin, mir.MemoryRegionOwnerName(fact.Region)),
			Reason:  fact.Reason, Origin: fact.Origin, Target: "Go object lifetime",
		})
	}
}

// EscapeFactsSorted returns the escape facts in summary in deterministic order.
func EscapeFactsSorted(summary mir.EscapeSummary) []mir.EscapeFact {
	facts := make([]mir.EscapeFact, 0, len(summary.Facts))
	for fact := range summary.Facts {
		facts = append(facts, fact)
	}
	sort.Slice(facts, func(i, j int) bool {
		if facts[i].Position != facts[j].Position {
			return facts[i].Position < facts[j].Position
		}
		if facts[i].Sink != facts[j].Sink {
			return facts[i].Sink < facts[j].Sink
		}
		return mir.MemoryRegionOwnerName(facts[i].Region) < mir.MemoryRegionOwnerName(facts[j].Region)
	})
	return facts
}

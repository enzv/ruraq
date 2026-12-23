// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package internal

import (
	"crypto/sha256"
	"encoding/hex"
	"fmt"
	"go/token"
	"go/types"
	"path/filepath"
	"sort"

	"github.com/cilium/ebpf"
)

const (
	largeLocalStackThreshold  = 512
	scratchFrameBudget        = 480
	scratchLocalStackBudget   = 256
	scratchPromoteThreshold   = 128
	scratchSmallAllocMinBytes = 64
	scratchTinyAllocMinBytes  = 16
	maxScratchpadValueSize    = 32 << 10
)

type scratchpadLocal struct {
	offset int
	size   int
}

type scratchpadFunction struct {
	mapName     string
	valueSize   int
	allocations map[*InstructionIR]scratchpadLocal
}

type scratchpadCompilation struct {
	functions map[*FunctionIR]*scratchpadFunction
}

func (compilation *scratchpadCompilation) function(function *FunctionIR) *scratchpadFunction {
	if compilation == nil || function == nil {
		return nil
	}
	return compilation.functions[function]
}

// affineUpperBoundIR computes a conservative static upper bound for a
// non-negative integer capacity expression used in IROpMakeSlice so dynamic
// scratchpad allocations (such as make([]byte, len(s)) or make([]byte, len(s)*2))
// can be promoted to per-CPU scratchpads before range analysis runs.
func affineUpperBoundIR(fn *FunctionIR, id ValueID, seen map[ValueID]bool) (int64, bool) {
	if fn == nil || id == NoValue || seen[id] {
		return 0, false
	}
	seen[id] = true
	defer delete(seen, id)
	if c, ok := constantInt64IR(fn, id); ok {
		return c, c >= 0
	}
	v := fn.Value(id)
	if v == nil || v.Def == nil {
		return 0, false
	}
	inst := v.Def
	switch inst.Operation {
	case IROpConvert, IROpChangeType:
		if len(inst.Args) == 1 {
			return affineUpperBoundIR(fn, inst.Args[0], seen)
		}
	case IROpCall:
		if inst.Call != nil && (inst.Call.Builtin == "len" || inst.Call.Builtin == "cap") && len(inst.Call.Args) == 1 {
			if n, ok := staticSequenceLengthIR(fn, fn.Value(inst.Call.Args[0]), inst.Call.Builtin); ok && n >= 0 {
				return n, true
			}
			// Bounded string conversion from a fixed-backing slice/array.
			if arg := fn.Value(inst.Call.Args[0]); arg != nil && arg.Def != nil && arg.Def.Operation == IROpConvert && len(arg.Def.Args) == 1 {
				if n, ok := staticSequenceLengthIR(fn, fn.Value(arg.Def.Args[0]), "len"); ok && n >= 0 {
					return n, true
				}
			}
		}
	case IROpBinOp:
		if len(inst.Args) != 2 {
			return 0, false
		}
		l, lok := affineUpperBoundIR(fn, inst.Args[0], seen)
		r, rok := affineUpperBoundIR(fn, inst.Args[1], seen)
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
			if c, ok := constantInt64IR(fn, inst.Args[1]); ok && c > 0 {
				return l / c, true
			}
		case token.SHL:
			if c, ok := constantInt64IR(fn, inst.Args[1]); ok && c >= 0 && c < 20 {
				if l > maxScratchpadValueSize>>uint(c) {
					return 0, false
				}
				return l << uint(c), true
			}
		case token.SHR:
			if c, ok := constantInt64IR(fn, inst.Args[1]); ok && c >= 0 && c < 63 {
				return l >> uint(c), true
			}
		}
	}
	return 0, false
}

// allocHasDynamicLowSubsliceIR reports whether a non-escaping local IROpAlloc
// feeds any IROpSlice instruction with a non-constant low index. Linux 5.15's
// verifier rejects variable-offset stack pointers (`R_fp + R_off`), whereas
// promoted per-CPU scratchpad slots (`PTR_TO_MAP_VALUE + R_off`) are accepted.
func allocHasDynamicLowSubsliceIR(module *ModuleIR, fn *FunctionIR, alloc *InstructionIR) bool {
	if fn == nil || alloc == nil || alloc.ID == NoValue {
		return false
	}
	isRoot := module != nil && module.Entry != nil && fn.PkgPath == module.Entry.PkgPath
	fnDir := ""
	if isRoot && fn.Source != nil && fn.Source.Fset != nil && fn.Pos.IsValid() {
		if f := fn.Source.Fset.File(fn.Pos); f != nil {
			fnDir = filepath.Dir(filepath.Clean(f.Name()))
		}
	}
	seen := make(map[ValueID]bool)
	queue := []ValueID{alloc.ID}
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
			case IROpSlice:
				if len(u.Args) >= 2 && u.Args[0] == id && u.Args[1] != NoValue {
					if _, isConst := constantInt64IR(fn, u.Args[1]); !isConst {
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
				if u.ID != NoValue && !seen[u.ID] {
					seen[u.ID] = true
					queue = append(queue, u.ID)
				}
			case IROpFieldAddr, IROpIndexAddr, IROpConvert, IROpChangeType, IROpPhi:
				if u.ID != NoValue && !seen[u.ID] {
					seen[u.ID] = true
					queue = append(queue, u.ID)
				}
			}
		}
	}
	return false
}

// planLargeLocalScratchpadsWithMapsIR plans compiler-managed backing for
// non-escaping large locals directly from the canonical module representation.
func planLargeLocalScratchpadsWithMapsIR(module *ModuleIR, allowMaps bool) (*scratchpadCompilation, error) {
	compilation := &scratchpadCompilation{functions: make(map[*FunctionIR]*scratchpadFunction)}
	if module == nil {
		return nil, FormatError("ruraq: scratchpad planning requires a verified module IR")
	}
	if len(module.Functions) == 0 {
		return compilation, nil
	}
	if module.Entry == nil {
		return nil, FormatError("ruraq: scratchpad planning requires a verified module IR")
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
		if _, err := ComputeEscapeSummariesIR(module); err != nil {
			return nil, WrapError("ruraq: compute escape summaries for scratchpad planning", err)
		}
	}
	mapNames := make(map[string]*FunctionIR)
	type localCandidate struct {
		allocation  *InstructionIR
		size        int
		alignment   int
		isAggregate bool
		hasDynLow   bool
	}
	for _, function := range module.Functions {
		if function == nil {
			return nil, FormatError("ruraq: scratchpad analysis found a nil function")
		}
		source := function.Source
		if source == nil || source.TypesSizes == nil {
			return nil, FormatError("ruraq: scratchpad type sizes are unavailable for %s", qualifiedFunctionIR(function))
		}
		var candidates []localCandidate
		var localStackBytes int64
		for _, block := range function.Blocks {
			for _, allocation := range block.Instructions {
				if allocation.Operation != IROpAlloc && allocation.Operation != IROpMakeSlice {
					continue
				}
				value := function.Value(allocation.ID)
				if value == nil {
					continue
				}
				var size, alignment int64
				var isAggregate, hasDynLow bool
				if allocation.Operation == IROpAlloc {
					pointer, ok := types.Unalias(value.Type).Underlying().(*types.Pointer)
					if !ok || !isMemoryType(pointer.Elem()) || !pointerDoesNotEscapeIR(module, function, allocation) {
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
					if len(allocation.Args) < 2 || !pointerDoesNotEscapeIR(module, function, allocation) {
						continue
					}
					slice, ok := types.Unalias(value.Type).Underlying().(*types.Slice)
					if !ok || !isScratchpadSliceElementType(slice.Elem()) {
						continue
					}
					capID := allocation.Args[1]
					if capID == NoValue {
						capID = allocation.Args[0]
					}
					capVal, isConst := constantInt64IR(function, capID)
					if !isConst {
						capVal, isConst = affineUpperBoundIR(function, capID, make(map[ValueID]bool))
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
					return nil, sourceError(source.Fset, allocation.Position, FormatError("large local %v has unsupported scratchpad size %d or alignment %d", value.Type, size, alignment).Error())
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
		promote := make(map[*InstructionIR]bool)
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
				if fact.Sink != EscapeReturn || fact.Region.FunctionIR != function {
					continue
				}
				for alloc := range promote {
					if fact.Region.OwnerID == alloc.ID {
						return nil, sourceError(source.Fset, alloc.Position, FormatError("scratchpad-backed pointer or slice cannot escape function return").Error())
					}
				}
			}
		}
		digest := sha256.Sum256([]byte(qualifiedFunctionIR(function)))
		name := "ruraq_s_" + hex.EncodeToString(digest[:4])
		if previous := mapNames[name]; previous != nil && previous != function {
			return nil, FormatError("ruraq: scratchpad map name collision between %s and %s", qualifiedFunctionIR(previous), qualifiedFunctionIR(function))
		}
		mapNames[name] = function
		plan := &scratchpadFunction{mapName: name, allocations: make(map[*InstructionIR]scratchpadLocal)}
		compilation.functions[function] = plan
		for _, candidate := range candidates {
			if !promote[candidate.allocation] {
				continue
			}
			offset := alignTo(plan.valueSize, candidate.alignment)
			if offset > maxScratchpadValueSize || candidate.size > maxScratchpadValueSize-offset {
				return nil, sourceError(source.Fset, candidate.allocation.Position, FormatError("scratchpad values in %s exceed the %d-byte per-CPU map value limit", qualifiedFunctionIR(function), maxScratchpadValueSize).Error())
			}
			if function.Value(candidate.allocation.ID) == nil {
				return nil, FormatError("ruraq: scratchpad allocation in %s has no IR identity", qualifiedFunctionIR(function))
			}
			plan.allocations[candidate.allocation] = scratchpadLocal{offset: offset, size: candidate.size}
			plan.valueSize = offset + candidate.size
		}
	}
	return compilation, nil
}

func pointerDoesNotEscapeIR(module *ModuleIR, function *FunctionIR, allocation *InstructionIR) bool {
	if module == nil || function == nil || allocation == nil ||
		(allocation.Operation != IROpAlloc && allocation.Operation != IROpMakeSlice) {
		return false
	}
	summary, ok := module.EscapeSummaries[function]
	if !ok || escapeSummaryHasUnsafeUnknown(summary) {
		return false
	}
	for region := range summary.Regions {
		if region.FunctionIR == function && region.OwnerID == allocation.ID &&
			(region.Kind == RegionStack || region.Kind == RegionScratchpad) {
			return false
		}
	}
	return true
}

func escapeSummaryHasUnsafeUnknown(summary EscapeSummary) bool {
	if !summary.Unknown {
		return false
	}
	if summary.UnknownUnattributed {
		return true
	}
	hasUnknownFact := false
	for fact := range summary.Facts {
		if fact.Region.Kind != RegionUnknown {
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
func markSynchronousRangeYieldAllocationsIR(module *ModuleIR) {
	if module == nil || len(module.FunctionParameterIR) == 0 {
		return
	}
	for _, function := range module.Functions {
		if function == nil {
			continue
		}
		for _, block := range function.Blocks {
			for _, allocation := range block.Instructions {
				if allocation == nil || allocation.Operation != IROpAlloc || !allocation.Heap || allocation.Type == nil {
					continue
				}
				pointer, ok := types.Unalias(allocation.Type).Underlying().(*types.Pointer)
				if !ok || !isMemoryType(pointer.Elem()) {
					continue
				}
				value := function.Value(allocation.ID)
				foundRangeCapture := false
				if rangeYieldAllocationUsesAreLocalIR(value, module, make(map[*ValueIR]bool), make(map[*ValueIR]bool), &foundRangeCapture) && foundRangeCapture {
					allocation.Heap = false
					appendUniqueMemoryProof(module, ProofWitness{
						Rule: ProofEscapeAnalysis, Function: qualifiedFunctionIR(function), Position: allocation.Position,
						Subject: value.String(), Reason: "allocation is captured only by a range yield closure whose callback plan proves synchronous invocation",
						Origin: value,
					})
				}
			}
		}
	}
}

func rangeYieldAllocationUsesAreLocalIR(value *ValueIR, module *ModuleIR, visiting, complete map[*ValueIR]bool, foundRangeCapture *bool) bool {
	if value == nil || value.Function == nil || value.ID == NoValue {
		return false
	}
	if complete[value] || visiting[value] {
		return true
	}
	if len(value.Users) == 0 {
		return false
	}
	visiting[value] = true
	defer delete(visiting, value)
	function := value.Function
	for _, user := range value.Users {
		if user == nil || user.Block == nil || user.Block.Function != function {
			return false
		}
		switch user.Operation {
		case IROpFieldAddr, IROpIndexAddr, IROpSlice:
			if len(user.Args) == 0 || user.Args[0] != value.ID ||
				!rangeYieldAllocationUsesAreLocalIR(function.Value(user.ID), module, visiting, complete, foundRangeCapture) {
				return false
			}
		case IROpUnOp:
			if user.Token != token.MUL || len(user.Args) != 1 || user.Args[0] != value.ID || !isScalar(user.Type) {
				return false
			}
		case IROpStore:
			if len(user.Args) != 2 || user.Args[0] != value.ID {
				return false
			}
			stored := function.Value(user.Args[1])
			if stored == nil || !isScalar(stored.Type) {
				return false
			}
		case IROpPhi:
			containsValue := false
			for _, edge := range user.PhiEdges {
				containsValue = containsValue || edge.Value == value.ID
			}
			if !containsValue || !rangeYieldAllocationUsesAreLocalIR(function.Value(user.ID), module, visiting, complete, foundRangeCapture) {
				return false
			}
		case IROpChangeType:
			if len(user.Args) != 1 || user.Args[0] != value.ID ||
				!types.Identical(types.Unalias(user.Type), types.Unalias(value.Type)) ||
				!rangeYieldAllocationUsesAreLocalIR(function.Value(user.ID), module, visiting, complete, foundRangeCapture) {
				return false
			}
		case IROpBinOp:
			if user.Token != token.EQL && user.Token != token.NEQ {
				return false
			}
		case IROpMakeClosure:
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
	complete[value] = true
	return true
}

func rangeYieldClosureCallIsSynchronousIR(module *ModuleIR, closure *InstructionIR) bool {
	if module == nil || closure == nil || closure.Operation != IROpMakeClosure || closure.Block == nil ||
		closure.Block.Function == nil || len(closure.Args) == 0 {
		return false
	}
	caller := closure.Block.Function
	closureValue := caller.Value(closure.ID)
	functionValue := caller.Value(closure.Args[0])
	if closureValue == nil || functionValue == nil || functionValue.Kind != ValFunc || functionValue.Callee == nil ||
		functionValue.Callee.Synthetic != "range-over-func yield" {
		return false
	}
	if len(closureValue.Users) == 0 {
		return false
	}
	for _, user := range closureValue.Users {
		if user == nil || user.Operation != IROpCall || user.Call == nil || user.Call.IsInvoke || user.Block == nil || user.Block.Function != caller {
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
				if edge != nil && edge.Kind == CallDirect && edge.Caller == caller && edge.Callee == parameter.Function &&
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

func rangeYieldCallbackPlanValidIR(module *ModuleIR, plan FunctionParameterPlanIR) bool {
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
		if call == nil || call.Operation != IROpCall || call.Call == nil || call.Call.IsInvoke ||
			call.Call.Value != plan.Parameter.ID || call.Block == nil || call.Block.Function != plan.Parameter.Function {
			return false
		}
		found := false
		for _, edge := range module.CallEdges {
			if edge != nil && edge.Kind == CallDirect && edge.Caller == plan.Parameter.Function && edge.Callee == plan.Target && edge.CallSite == call {
				found = true
				break
			}
		}
		if !found {
			return false
		}
	}
	for _, user := range plan.Parameter.Users {
		if user == nil || user.Operation != IROpCall || user.Call == nil || user.Call.IsInvoke || user.Call.Value != plan.Parameter.ID {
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

func (compilation *scratchpadCompilation) addMaps(resources map[string]mapResource, specs map[string]*ebpf.MapSpec, packageSources sourcePackageMap) error {
	if compilation == nil {
		return nil
	}
	for function, plan := range compilation.functions {
		if plan == nil || plan.valueSize <= 0 || plan.valueSize > maxScratchpadValueSize {
			return FormatError("ruraq: invalid scratchpad layout for %s", qualifiedFunctionIR(function))
		}
		if _, exists := resources[plan.mapName]; exists {
			return FormatError("ruraq: scratchpad map %q conflicts with a package map", plan.mapName)
		}
		source := function.Source
		if source == nil || source.TypesSizes == nil {
			return FormatError("ruraq: scratchpad type sizes are unavailable for %s", qualifiedFunctionIR(function))
		}
		valueType := types.NewArray(types.Typ[types.Byte], int64(plan.valueSize))
		resources[plan.mapName] = mapResource{
			name: plan.mapName, kind: ebpf.PerCPUArray,
			sizes: source.TypesSizes, keyType: types.Typ[types.Uint32], valueType: valueType,
			keySize: 4, valueSize: plan.valueSize, maxEntries: 1, compilerManaged: true,
		}
		specs[plan.mapName] = &ebpf.MapSpec{
			Name: plan.mapName, Type: ebpf.PerCPUArray,
			KeySize: 4, ValueSize: uint32(plan.valueSize), MaxEntries: 1,
		}
	}
	return nil
}

// EscapeSink identifies the lifetime boundary crossed by a reference-bearing
// value. It describes source semantics; it is not a runtime allocation tag.
type EscapeSink uint8

const (
	EscapeReturn EscapeSink = iota + 1
	EscapePersistentStore
	EscapeAsyncLaunch
	EscapeChannelSend
	EscapeUnknownCall
	EscapeCallee
)

// EscapeFact connects an escaping IR value to its storage origin and the
// instruction that extends its lifetime. The source value is retained for
// compatibility with existing proof consumers. Unknown regions are
// conservative and must never be consumed as proof of stack safety.
type EscapeFact struct {
	Origin   *ValueIR
	Function *FunctionIR
	Value    ValueID
	Region   MemoryRegion
	Position token.Pos
	Sink     EscapeSink
	Reason   string
}

// EscapeSummary describes values whose lifetime crosses a function boundary.
// Parameter and capture indices use the function's IR parameter ordering.
type EscapeSummary struct {
	Parameters          map[int]struct{}
	Captures            map[int]struct{}
	Regions             map[MemoryRegion]struct{}
	Facts               map[EscapeFact]struct{}
	Values              bool
	Unknown             bool
	UnknownUnattributed bool
}

func newEscapeSummary() EscapeSummary {
	return EscapeSummary{
		Parameters: make(map[int]struct{}),
		Captures:   make(map[int]struct{}),
		Regions:    make(map[MemoryRegion]struct{}),
		Facts:      make(map[EscapeFact]struct{}),
	}
}

func cloneEscapeSummary(source EscapeSummary) EscapeSummary {
	copy := newEscapeSummary()
	for index := range source.Parameters {
		copy.Parameters[index] = struct{}{}
	}
	for index := range source.Captures {
		copy.Captures[index] = struct{}{}
	}
	for region := range source.Regions {
		copy.Regions[region] = struct{}{}
	}
	for fact := range source.Facts {
		copy.Facts[fact] = struct{}{}
	}
	copy.Values = source.Values
	copy.Unknown = source.Unknown
	copy.UnknownUnattributed = source.UnknownUnattributed
	return copy
}

// ComputeEscapeSummaries follows reference-bearing values to returns,
// persistent stores, asynchronous launches, channel sends, and calls outside
// the closed module. It then propagates callee parameter and capture escapes
// back through statically known call edges until the summaries stabilize.
func ComputeEscapeSummaries(module *ModuleIR) (map[*FunctionIR]EscapeSummary, error) {
	return ComputeEscapeSummariesIR(module)
}

func ComputeEscapeSummariesIR(module *ModuleIR) (map[*FunctionIR]EscapeSummary, error) {
	if module == nil || module.Entry == nil {
		return nil, FormatError("ruraq: escape analysis requires a verified module IR")
	}
	direct := make(map[*FunctionIR]EscapeSummary, len(module.Functions))
	for _, function := range module.Functions {
		if function == nil {
			return nil, FormatError("ruraq: escape analysis found a nil function")
		}
		resolver := memoryRegionResolver{module: module}
		if function.Source != nil {
			resolver.sizes = function.Source.TypesSizes
		}
		summary := newEscapeSummary()
		for _, block := range function.Blocks {
			for _, instruction := range block.Instructions {
				if err := collectDirectEscapes(module, function, resolver, &summary, instruction); err != nil {
					return nil, err
				}
			}
		}
		direct[function] = summary
	}

	summaries := make(map[*FunctionIR]EscapeSummary, len(module.Functions))
	for function, summary := range direct {
		summaries[function] = cloneEscapeSummary(summary)
	}
	for pass := 0; pass <= len(module.Functions); pass++ {
		changed := false
		for _, function := range module.Functions {
			next := cloneEscapeSummary(direct[function])
			resolver := memoryRegionResolver{module: module}
			if function.Source != nil {
				resolver.sizes = function.Source.TypesSizes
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
			result := make(map[*FunctionIR]EscapeSummary, len(summaries))
			if module.EscapeSummaries == nil {
				module.EscapeSummaries = make(map[*FunctionIR]EscapeSummary, len(summaries))
			}
			for _, function := range module.Functions {
				summary := cloneEscapeSummary(summaries[function])
				module.EscapeSummaries[function] = cloneEscapeSummary(summary)
				appendEscapeProofs(module, function, summary)
				result[function] = cloneEscapeSummary(summary)
			}
			markSynchronousRangeYieldAllocationsIR(module)
			markNonEscapingLocalAllocationsIR(module)
			return result, nil
		}
	}
	return nil, FormatError("ruraq: interprocedural escape analysis did not converge")
}

// markNonEscapingLocalAllocationsIR clears a stale frontend heap bit when the
// module escape summary proves that a supported local allocation's address
// stays within the current invocation. This includes addressable slots used
// by deferred closures and local channel variables; channel values themselves
// remain represented and validated by the channel planner.
func markNonEscapingLocalAllocationsIR(module *ModuleIR) {
	if module == nil {
		return
	}
	for _, function := range module.Functions {
		if function == nil {
			continue
		}
		for _, block := range function.Blocks {
			for _, allocation := range block.Instructions {
				if allocation == nil || allocation.Operation != IROpAlloc || !allocation.Heap || allocation.Type == nil {
					continue
				}
				pointer, ok := types.Unalias(allocation.Type).Underlying().(*types.Pointer)
				if !ok || !isMemoryType(pointer.Elem()) && !isChannelType(pointer.Elem()) ||
					!pointerDoesNotEscapeIR(module, function, allocation) {
					continue
				}
				value := function.Value(allocation.ID)
				if value == nil {
					continue
				}
				allocation.Heap = false
				appendUniqueMemoryProof(module, ProofWitness{
					Rule: ProofEscapeAnalysis, Function: qualifiedFunctionIR(function), Position: allocation.Position,
					Subject: value.String(), Reason: "local allocation is stack-safe because its address does not escape",
					Origin: value,
				})
			}
		}
	}
}

func collectDirectEscapes(module *ModuleIR, function *FunctionIR, resolver memoryRegionResolver, summary *EscapeSummary, instruction *InstructionIR) error {
	if instruction == nil {
		return nil
	}
	switch instruction.Operation {
	case IROpReturn:
		for _, result := range instruction.Args {
			recordEscapingValue(module, function, resolver, summary, result, instruction.Position, EscapeReturn, "returned from the source function")
		}
	case IROpStore:
		if len(instruction.Args) < 2 {
			return nil
		}
		stored := function.Value(instruction.Args[1])
		if stored == nil || !valueMayCarryReference(stored.Type) {
			return nil
		}
		address := resolver.referenceIR(function, instruction.Args[0])
		if persistentStoreTarget(address) {
			recordEscapingValue(module, function, resolver, summary, instruction.Args[1], instruction.Position, EscapePersistentStore, "stored through memory that may outlive the current invocation")
		}
	case IROpGo:
		recordCallEscapes(module, function, resolver, summary, instruction, EscapeAsyncLaunch, "work is retained after the entry callback returns")
	case IROpSend:
		if len(instruction.Args) > 1 {
			recordEscapingValue(module, function, resolver, summary, instruction.Args[1], instruction.Position, EscapeChannelSend, "value is transferred into channel state")
		}
	case IROpCall:
		if module.BoundedRecursionIR[instruction].results != nil {
			return nil
		}
		if callMayRetainArguments(module, function, instruction) {
			recordCallEscapes(module, function, resolver, summary, instruction, EscapeUnknownCall, "call target is outside the closed module and has no non-retention contract")
		}
	case IROpDefer:
		if callMayRetainArguments(module, function, instruction) {
			recordCallEscapes(module, function, resolver, summary, instruction, EscapeUnknownCall, "deferred call target is outside the closed module and has no non-retention contract")
		}
	}
	return nil
}

func recordCallEscapes(module *ModuleIR, function *FunctionIR, resolver memoryRegionResolver, summary *EscapeSummary, instruction *InstructionIR, sink EscapeSink, reason string) {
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

func callMayRetainArguments(module *ModuleIR, function *FunctionIR, instruction *InstructionIR) bool {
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
	if isNonRetainingKernelSocketWriteCallIR(module, function, instruction, module.SourcePackagePath) {
		return false
	}
	if calleeInfo := objectCalleeForCall(module, function, instruction); isObjectFileReaderIntrinsic(calleeInfo, module.SourcePackagePath) {
		return false
	}
	if _, _, isKptr := resolveKptrMethodIR(objectCalleeForCall(module, function, instruction), module.SourcePackagePath); isKptr {
		return false
	}
	if _, ok := resolveKernelSocketOpIR(objectCalleeForCall(module, function, instruction), module.SourcePackagePath); ok {
		return false
	}
	if isNonRetainingFNVReceiverCallIR(instruction) {
		return false
	}
	if call.StaticExt != nil {
		callee := call.StaticExt
		calleeInfo := objectCalleeForCall(module, function, instruction)
		if isKnownNonRetainingIntrinsic(module.SourcePackagePath, call, calleeInfo) {
			return false
		}
		return !call.StaticResolution.isNonRetainingContract() &&
			!isUnsafeSliceDataCallIR(call) &&
			!isUnsafeSliceCallIR(call) &&
			!isNonRetainingAtomicIR(callee)
	}
	// For multi-target indirect/interface calls, every external target must be
	// proven non-retaining; any retaining or unknown target conservatively
	// marks the call as retaining.
	for i, ext := range call.ExternalTargets {
		var res callResolution
		if i < len(call.TargetResolutions) {
			res = call.TargetResolutions[i]
		}
		if !res.isNonRetainingContract() && !isKernelSocketWriteExternalIR(ext, module.SourcePackagePath) {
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

// KernelSocket.Write consumes its payload synchronously through bpf_ksock_send.
// Treat only that compiler-owned method (or io.WriteString with a proven
// KernelSocket writer) as non-retaining; ordinary user implementations of
// io.Writer.Write still participate in normal escape analysis.
func isNonRetainingKernelSocketWriteCallIR(module *ModuleIR, function *FunctionIR, instruction *InstructionIR, packagePath string) bool {
	if module == nil || function == nil || instruction == nil || instruction.Call == nil {
		return false
	}
	call := instruction.Call
	if isKernelSocketWriteExternalIR(call.StaticExt, packagePath) {
		return true
	}
	if op, ok := resolveKernelSocketOpIR(objectCalleeForCall(module, function, instruction), packagePath); ok && op == ksockOpWrite {
		return true
	}
	if isObjectWriteString(objectCalleeForCall(module, function, instruction)) && len(call.Args) == 2 {
		writer := objectConcreteValueType(module, function, call.Args[0])
		return isKernelSocketPointerType(writer, packagePath)
	}
	if call.IsInvoke && call.Method != nil && call.Method.Name() == "Write" &&
		isKernelSocketPointerType(objectConcreteValueType(module, function, call.Value), packagePath) {
		return true
	}
	if !call.IsInvoke || call.Method == nil || call.Method.Name() != "Write" || len(call.StaticTargets) != 0 || len(call.ExternalTargets) == 0 {
		return false
	}
	for _, target := range call.ExternalTargets {
		if !isKernelSocketWriteExternalIR(target, packagePath) {
			return false
		}
	}
	return true
}

func isKernelSocketWriteExternalIR(callee *ExternalFunc, packagePath string) bool {
	if callee == nil || callee.PkgPath != packagePath || callee.Name != "Write" || callee.Signature == nil || callee.Signature.Recv() == nil {
		return false
	}
	signature := callee.Signature
	if !isKernelSocketPointerType(signature.Recv().Type(), packagePath) || signature.Params().Len() != 1 || signature.Results().Len() != 2 {
		return false
	}
	buffer, ok := types.Unalias(signature.Params().At(0).Type()).Underlying().(*types.Slice)
	return ok && types.Identical(types.Unalias(buffer.Elem()), types.Typ[types.Byte]) &&
		types.Identical(types.Unalias(signature.Results().At(0).Type()), types.Typ[types.Int]) &&
		isErrorType(signature.Results().At(1).Type())
}

func isNonRetainingFNVReceiverCallIR(call *InstructionIR) bool {
	constructor := fnvReceiver(call)
	if constructor == nil || constructor.Call == nil || call.Call == nil || call.Call.Method == nil {
		return false
	}
	method := call.Call.Method
	switch method.Name() {
	case "Write":
		return true
	case "Sum32":
		return fnvWidthIR(constructor.Call.ExternalFunction()) == 32
	case "Sum64":
		return fnvWidthIR(constructor.Call.ExternalFunction()) == 64
	default:
		return false
	}
}

func isNonRetainingAtomicIR(callee *ExternalFunc) bool {
	if callee == nil {
		return false
	}
	_, ok := syncAtomicOperationObject(callee.Object)
	return ok
}

func isKnownNonRetainingIntrinsic(packagePath string, call *CallCommonIR, callee objectCallee) bool {
	if call == nil || callee.PkgPath != packagePath {
		return false
	}
	if _, ok := resolveMapOperationIR(call.StaticExt, packagePath); ok ||
		isArenaResourceMethod(call, packagePath) || isDynamicObjectIntrinsicIR(callee, packagePath) ||
		isObjectFileReaderIntrinsic(callee, packagePath) {
		return true
	}
	if _, ok := kernelOperationForExternal(call.StaticExt, packagePath); ok {
		return true
	}
	// The remaining compiler intrinsics expose scalar or borrowed views and do
	// not retain argument storage beyond the call.
	switch callee.Name {
	case "Bytes", "String", "Packet", "PacketLen", "AdjustHead", "AdjustTail", "Redirect", "SetAddrPort", "SetOptVal", "SetRetVal",
		"ReportCongestion", "BypassCap",
		"CurrentCPU", "CurrentComm", "Task", "Registers", "Family", "Protocol", "SocketType",
		"LocalPort", "RemotePort", "Operation", "SyscallNumber", "SyscallResult", "FieldExists", "SetIPv4Flow",
		"Acquire", "Close", "Alloc", "AllocPages", "Free", "Lock", "Unlock", "Peek", "Load", "Store", "Add", "Swap", "CompareAndSwap":
		return true
	}
	return false
}

func persistentStoreTarget(address MemoryRef) bool {
	if address.Unknown || len(address.Regions) == 0 {
		return true
	}
	for _, region := range address.Regions {
		switch region.Kind {
		case RegionBorrowed, RegionCaptured, RegionGlobal, RegionGlobalData, RegionGlobalBSS, RegionMapValue,
			RegionOwnedObject, RegionArena, RegionChannel, RegionKernel:
			return true
		}
	}
	return false
}

func recordEscapingValue(module *ModuleIR, function *FunctionIR, resolver memoryRegionResolver, summary *EscapeSummary, value ValueID, position token.Pos, sink EscapeSink, reason string) {
	recordEscapingValueSeen(module, function, resolver, summary, value, position, sink, reason, make(map[ValueID]bool))
}

func recordEscapingValueSeen(module *ModuleIR, function *FunctionIR, resolver memoryRegionResolver, summary *EscapeSummary, id ValueID, position token.Pos, sink EscapeSink, reason string, seen map[ValueID]bool) {
	value := function.Value(id)
	if value == nil || !valueMayCarryReference(value.Type) {
		return
	}
	if seen[id] {
		return
	}
	seen[id] = true
	defer delete(seen, id)
	if value.Def != nil && value.Def.Operation == IROpMakeClosure {
		for _, binding := range value.Def.Args[1:] {
			recordEscapingValueSeen(module, function, resolver, summary, binding, position, sink, reason+" (closure capture)", seen)
		}
		return
	}
	if value.Def != nil {
		instruction := value.Def
		switch instruction.Operation {
		case IROpMakeInterface, IROpChangeInterface, IROpChangeType:
			if len(instruction.Args) != 0 {
				recordEscapingValueSeen(module, function, resolver, summary, instruction.Args[0], position, sink, reason, seen)
				return
			}
		case IROpPhi:
			for _, edge := range instruction.PhiEdges {
				recordEscapingValueSeen(module, function, resolver, summary, edge.Value, position, sink, reason, seen)
			}
			return
		case IROpConvert, IROpMultiConvert:
			if len(instruction.Args) != 0 {
				source := function.Value(instruction.Args[0])
				if source != nil && (preservesMemoryRepresentation(source.Type, value.Type) || isUnsafePointerConversionIR(source.Type, value.Type)) {
					recordEscapingValueSeen(module, function, resolver, summary, source.ID, position, sink, reason, seen)
					return
				}
			}
		case IROpCall:
			if recordCallResultOrigins(module, function, resolver, summary, instruction, position, sink, reason, seen) {
				return
			}
		}
	}
	ref := resolver.referenceIR(function, id)
	if ref.Unknown || len(ref.Regions) == 0 {
		summary.Unknown = true
		summary.Values = true
		region := MemoryRegion{Kind: RegionUnknown, Owner: irMemoryOwner{function: function, id: id}, Function: function, OwnerID: id, FunctionIR: function}
		fact := EscapeFact{Origin: value, Function: function, Value: id, Region: region, Position: position, Sink: sink, Reason: reason + "; storage origin is unknown"}
		summary.Facts[fact] = struct{}{}
		return
	}
	for _, region := range ref.Regions {
		summary.Values = true
		summary.Regions[region] = struct{}{}
		fact := EscapeFact{Origin: value, Function: function, Value: id, Region: region, Position: position, Sink: sink, Reason: reason}
		summary.Facts[fact] = struct{}{}
		switch region.Kind {
		case RegionBorrowed:
			summary.Parameters[region.ParameterIndex] = struct{}{}
		case RegionCaptured:
			summary.Captures[region.CaptureIndex] = struct{}{}
		case RegionUnknown:
			summary.Unknown = true
		}
	}
}

func recordCallResultOrigins(module *ModuleIR, caller *FunctionIR, resolver memoryRegionResolver, summary *EscapeSummary, instruction *InstructionIR, position token.Pos, sink EscapeSink, reason string, seen map[ValueID]bool) bool {
	if instruction == nil || instruction.Call == nil {
		return false
	}
	call := instruction.Call
	if isUnsafeSliceCallIR(call) && len(call.Args) == 2 {
		recordEscapingValueSeen(module, caller, resolver, summary, call.Args[0], position, sink, reason+" (backing returned by unsafe.Slice)", seen)
		return true
	}
	if isUnsafeBuiltinCallIR(call, "Add") && len(call.Args) == 2 {
		recordEscapingValueSeen(module, caller, resolver, summary, call.Args[0], position, sink, reason+" (pointer returned by unsafe.Add)", seen)
		return true
	}
	callee := call.StaticCallee
	if callee == nil {
		return false
	}
	if isUnsafeSliceDataCallIR(call) && len(call.Args) == 1 {
		recordEscapingValueSeen(module, caller, resolver, summary, call.Args[0], position, sink, reason+" (backing returned by unsafe.SliceData)", seen)
		return true
	}
	foundReturn := false
	for _, block := range callee.Blocks {
		for _, returned := range block.Instructions {
			if returned.Operation != IROpReturn || len(returned.Args) == 0 {
				continue
			}
			foundReturn = true
			origins, known := returnedReferenceOrigins(callee, returned.Args[0], make(map[escapeValueRef]bool))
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
				recordEscapingValueSeen(module, caller, resolver, summary, bound.value, position, sink, reason+" (returned by a statically known callee)", seen)
			}
		}
	}
	return foundReturn
}

type escapeValueRef struct {
	function *FunctionIR
	value    ValueID
}

func returnedReferenceOrigins(function *FunctionIR, id ValueID, seen map[escapeValueRef]bool) ([]escapeValueRef, bool) {
	ref := escapeValueRef{function: function, value: id}
	value := function.Value(id)
	if value == nil {
		return nil, false
	}
	if seen[ref] {
		return nil, true
	}
	seen[ref] = true
	defer delete(seen, ref)
	if value.Def != nil {
		instruction := value.Def
		switch instruction.Operation {
		case IROpPhi:
			var origins []escapeValueRef
			for _, edge := range instruction.PhiEdges {
				edgeOrigins, known := returnedReferenceOrigins(function, edge.Value, seen)
				if !known {
					return nil, false
				}
				origins = append(origins, edgeOrigins...)
			}
			return uniqueEscapeValues(origins), true
		case IROpChangeType, IROpMakeInterface, IROpChangeInterface:
			if len(instruction.Args) != 0 {
				return returnedReferenceOrigins(function, instruction.Args[0], seen)
			}
		case IROpConvert, IROpMultiConvert:
			if len(instruction.Args) != 0 {
				source := function.Value(instruction.Args[0])
				if source != nil && (preservesMemoryRepresentation(source.Type, value.Type) || isUnsafePointerConversionIR(source.Type, value.Type)) {
					return returnedReferenceOrigins(function, source.ID, seen)
				}
			}
		case IROpCall:
			call := instruction.Call
			if call != nil {
				if isUnsafeSliceCallIR(call) && len(call.Args) == 2 || isUnsafeSliceDataCallIR(call) && len(call.Args) == 1 {
					return returnedReferenceOrigins(function, call.Args[0], seen)
				}
				callee := call.StaticCallee
				if callee == nil {
					return nil, false
				}
				var origins []escapeValueRef
				found := false
				for _, block := range callee.Blocks {
					for _, returned := range block.Instructions {
						if returned.Operation != IROpReturn || len(returned.Args) == 0 {
							continue
						}
						found = true
						returnedOrigins, known := returnedReferenceOrigins(callee, returned.Args[0], seen)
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

func bindReturnedOrigin(callee, caller *FunctionIR, call *CallCommonIR, origin escapeValueRef) (escapeValueRef, bool) {
	if origin.function != callee || call == nil {
		return origin, true
	}
	value := callee.Value(origin.value)
	if value == nil {
		return escapeValueRef{}, false
	}
	switch value.Kind {
	case ValParam:
		if value.Index < 0 || value.Index >= len(call.Args) {
			return escapeValueRef{}, false
		}
		return escapeValueRef{function: caller, value: call.Args[value.Index]}, true
	case ValFreeVar:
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

func closureBindingsIR(function *FunctionIR, valueID ValueID) []ValueID {
	value := function.Value(valueID)
	if value == nil || value.Def == nil || value.Def.Operation != IROpMakeClosure || len(value.Def.Args) < 2 {
		return nil
	}
	return value.Def.Args[1:]
}

func recordUnknownEscapeOrigin(summary *EscapeSummary, origin escapeValueRef, position token.Pos, sink EscapeSink, reason string) {
	value := origin.function.Value(origin.value)
	summary.Unknown = true
	summary.Values = true
	region := MemoryRegion{Kind: RegionUnknown, Owner: irMemoryOwner{function: origin.function, id: origin.value}, Function: origin.function, OwnerID: origin.value, FunctionIR: origin.function}
	summary.Facts[EscapeFact{
		Origin: value, Function: origin.function, Value: origin.value, Region: region,
		Position: position, Sink: sink, Reason: reason + "; storage origin is unknown",
	}] = struct{}{}
}

func substituteEscapeSummary(destination *EscapeSummary, resolver memoryRegionResolver, edge *CallEdgeIR, source EscapeSummary) error {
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
		recordEscapingValue(resolver.module, edge.Caller, resolver, destination, edge.Arguments[index], edge.Position,
			EscapeCallee, fmt.Sprintf("callee %s retains parameter %d", edge.TargetName, index))
	}
	for index := range source.Captures {
		if index < 0 || index >= len(edge.Captures) {
			destination.Unknown = true
			destination.UnknownUnattributed = true
			continue
		}
		recordEscapingValue(resolver.module, edge.Caller, resolver, destination, edge.Captures[index], edge.Position,
			EscapeCallee, fmt.Sprintf("callee %s retains capture %d", edge.TargetName, index))
	}
	for region := range source.Regions {
		switch region.Kind {
		case RegionBorrowed, RegionCaptured:
			continue // Substituted through the indexed formal above.
		case RegionStack, RegionScratchpad, RegionSliceBacking, RegionLocalMap, RegionChannel:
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
		if fact.Region.Kind == RegionBorrowed || fact.Region.Kind == RegionCaptured {
			continue
		}
		forwarded := fact
		forwarded.Position = edge.Position
		forwarded.Sink = EscapeCallee
		forwarded.Reason = fmt.Sprintf("callee %s propagates an escaping region of kind %d", edge.TargetName, fact.Region.Kind)
		destination.Facts[forwarded] = struct{}{}
	}
	return nil
}

func equalEscapeSummary(left, right EscapeSummary) bool {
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

func appendEscapeProofs(module *ModuleIR, function *FunctionIR, summary EscapeSummary) {
	facts := make([]EscapeFact, 0, len(summary.Facts))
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
		return memoryRegionOwnerName(facts[i].Region) < memoryRegionOwnerName(facts[j].Region)
	})
	for _, fact := range facts {
		origin := "<unknown>"
		if fact.Origin != nil {
			origin = fact.Origin.String()
		}
		appendUniqueMemoryProof(module, ProofWitness{
			Rule: ProofEscapeAnalysis, Function: qualifiedFunctionIR(function), Position: fact.Position,
			Subject: fmt.Sprintf("%s rooted at %s crosses a lifetime boundary", origin, memoryRegionOwnerName(fact.Region)),
			Reason:  fact.Reason, Origin: fact.Origin, Target: "Go object lifetime",
		})
	}
}

func escapeFactsSorted(summary EscapeSummary) []EscapeFact {
	facts := make([]EscapeFact, 0, len(summary.Facts))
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
		return memoryRegionOwnerName(facts[i].Region) < memoryRegionOwnerName(facts[j].Region)
	})
	return facts
}

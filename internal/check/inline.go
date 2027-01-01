// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package check

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"math"
	"runtime"
	"slices"
	"sort"
	"strings"

	"github.com/cilium/ebpf"

	"ruraq.dev/internal/diag"
	"ruraq.dev/internal/isa"
	"ruraq.dev/internal/mir"
)

// RecursionHooks supplies flow-sensitive range queries for bounded recursion
// specialization until flow analysis migrates to check.
type RecursionHooks struct {
	RangeBefore func(module *mir.Module, caller *mir.Func, call *mir.Inst, arg mir.ValueID) (minVal, maxVal int64, ok bool)
}

const (
	// MaxRecursionDepth is the maximum depth used for constant recursion evaluation.
	MaxRecursionDepth         = 64
	maxConstantRecursionDepth = MaxRecursionDepth
	maxConstantEvalSteps      = 100_000
	maxSpecializedInputs      = 16
)

// PlanBoundedRecursiveCallsIR proves that every synchronous edge entering a
// recursive component has a small integer input range and that every input
// evaluates to one integer result. The returned plans are keyed by MIR call
// instructions so recursion specialization is owned by the compiler IR.
func PlanBoundedRecursiveCallsIR(module *mir.Module, cycle []*mir.CallEdge, hooks RecursionHooks) map[*mir.Inst]mir.BoundedRecursiveCall {
	if module == nil || len(cycle) == 0 {
		return nil
	}
	component := make(map[*mir.Func]bool, len(cycle)*2)
	for _, edge := range cycle {
		if edge == nil || edge.Caller == nil || edge.Callee == nil {
			return nil
		}
		component[edge.Caller] = true
		component[edge.Callee] = true
	}
	for function := range component {
		if function.Signature == nil || function.Signature.Recv() != nil ||
			len(function.FreeVars) != 0 || function.Signature.Params().Len() != 1 ||
			function.Signature.Results().Len() != 1 ||
			!isInteger(function.Signature.Params().At(0).Type()) ||
			!isInteger(function.Signature.Results().At(0).Type()) {
			return nil
		}
	}

	evaluatorSizes := types.SizesFor("gc", runtime.GOARCH)
	for _, function := range module.Functions {
		if function != nil && function.Source != nil && function.Source.TypesSizes != nil {
			evaluatorSizes = function.Source.TypesSizes
			break
		}
	}
	evaluator := constantRecursionEvaluator{sizes: evaluatorSizes}

	plans := make(map[*mir.Inst]mir.BoundedRecursiveCall)
	for _, edge := range module.CallEdges {
		if edge == nil || edge.Callee == nil || edge.Caller == nil ||
			!component[edge.Callee] || component[edge.Caller] {
			continue
		}
		call := edge.CallSite
		if edge.Kind == mir.CallAsynchronous || call == nil || call.Operation != mir.OpCall ||
			call.Call == nil || call.Call.IsInvoke || call.Call.StaticCallee != edge.Callee ||
			len(call.Call.Args) != 1 {
			return nil
		}
		if _, duplicate := plans[call]; duplicate {
			return nil
		}
		caller := edge.Caller
		if caller.Source == nil || hooks.RangeBefore == nil {
			return nil
		}
		sizes := caller.Source.TypesSizes
		if sizes == nil {
			sizes = types.SizesFor("gc", runtime.GOARCH)
		}
		minimum, maximum, ok := hooks.RangeBefore(module, caller, call, call.Call.Args[0])
		if !ok {
			return nil
		}
		if maximum < minimum || uint64(maximum-minimum) >= maxSpecializedInputs || !isInteger(call.Type) {
			return nil
		}
		values := make([]constant.Value, int(maximum-minimum)+1)
		for index := range values {
			input := minimum + int64(index)
			result, err := evaluator.call(edge.Callee, []constant.Value{constant.MakeInt64(input)}, 0)
			if err != nil || len(result) != 1 || result[0] == nil || result[0].Kind() != constant.Int {
				return nil
			}
			if _, err := normalizeRecursionConstant(result[0], call.Type, sizes); err != nil {
				return nil
			}
			values[index] = result[0]
		}
		plans[call] = mir.BoundedRecursiveCall{MinInput: minimum, Results: values, MaxDepth: evaluator.maxDepth}
	}
	if len(plans) == 0 {
		return nil
	}
	for _, edge := range module.CallEdges {
		if edge == nil || edge.Callee == nil || edge.Caller == nil ||
			!component[edge.Callee] || component[edge.Caller] {
			continue
		}
		if edge.Kind == mir.CallAsynchronous || edge.CallSite == nil {
			return nil
		}
		if _, planned := plans[edge.CallSite]; !planned {
			return nil
		}
	}
	return plans
}

// EvalConstantRecursion evaluates a pure scalar recursive MIR function on
// constant arguments using the bounded constant recursion evaluator.
func EvalConstantRecursion(fn *mir.Func, sizes types.Sizes, arguments []constant.Value) ([]constant.Value, error) {
	evaluator := constantRecursionEvaluator{sizes: sizes}
	return evaluator.call(fn, arguments, 0)
}

type constantRecursionEvaluator struct {
	sizes    types.Sizes
	steps    int
	maxDepth int
}

func (evaluator *constantRecursionEvaluator) call(function *mir.Func, arguments []constant.Value, depth int) ([]constant.Value, error) {
	if depth > evaluator.maxDepth {
		evaluator.maxDepth = depth
	}
	if depth > maxConstantRecursionDepth {
		return nil, diag.Errorf("constant recursion exceeds evaluation depth %d", maxConstantRecursionDepth)
	}
	if function == nil || len(function.Blocks) == 0 || len(function.FreeVars) != 0 || len(function.Params) != len(arguments) {
		return nil, diag.Errorf("recursive function has an unsupported body or signature")
	}
	if evaluator.sizes == nil {
		return nil, diag.Errorf("Go type sizes are unavailable")
	}
	if len(arguments) != len(function.Params) {
		return nil, diag.Errorf("constant recursion argument count mismatch")
	}
	values := make(map[mir.ValueID]constant.Value, len(function.Params)+16)
	tuples := make(map[mir.ValueID][]constant.Value)
	for index, parameter := range function.Params {
		pv := function.Value(parameter)
		if pv == nil {
			return nil, diag.Errorf("constant recursion parameter is missing from IR")
		}
		v, err := normalizeRecursionConstant(arguments[index], pv.Type, evaluator.sizes) //nolint:gosec // length verified above
		if err != nil {
			return nil, err
		}
		values[parameter] = v
	}
	arg := func(id mir.ValueID) (constant.Value, error) { return recursionValue(function, id, values) }

	var predecessor *mir.Block
	for block := function.Blocks[0]; block != nil; {
		var next *mir.Block
		for _, inst := range block.Instructions {
			evaluator.steps++
			if evaluator.steps > maxConstantEvalSteps {
				return nil, diag.Errorf("constant recursion exceeds evaluation budget")
			}
			switch inst.Operation {
			case mir.OpPhi:
				idx := slices.IndexFunc(inst.PhiEdges, func(e mir.PhiEdge) bool { return e.Pred == predecessor })
				if idx < 0 {
					return nil, diag.Errorf("constant recursion has an unresolved control-flow merge")
				}
				v, err := arg(inst.PhiEdges[idx].Value)
				if err != nil {
					return nil, err
				}
				values[inst.ID] = v
			case mir.OpBinOp:
				if len(inst.Args) != 2 {
					return nil, diag.Errorf("constant recursion has a malformed binary operation")
				}
				l, err := arg(inst.Args[0])
				if err != nil {
					return nil, err
				}
				r, err := arg(inst.Args[1])
				if err != nil {
					return nil, err
				}
				v, err := recursionBinaryOp(l, r, inst.Token)
				if err != nil {
					return nil, err
				}
				if v, err = normalizeRecursionConstant(v, inst.Type, evaluator.sizes); err != nil {
					return nil, err
				}
				values[inst.ID] = v
			case mir.OpUnOp:
				if len(inst.Args) != 1 {
					return nil, diag.Errorf("constant recursion has a malformed unary operation")
				}
				opnd, err := arg(inst.Args[0])
				if err != nil {
					return nil, err
				}
				var v constant.Value
				switch inst.Token {
				case token.ADD:
					v = opnd
				case token.SUB, token.XOR:
					v = constant.UnaryOp(inst.Token, opnd, 0)
				case token.NOT:
					if opnd.Kind() != constant.Bool {
						return nil, diag.Errorf("constant recursion uses non-boolean negation")
					}
					v = constant.MakeBool(!constant.BoolVal(opnd))
				default:
					return nil, diag.Errorf("constant recursion uses unsupported unary operation %s", inst.Token)
				}
				if v, err = normalizeRecursionConstant(v, inst.Type, evaluator.sizes); err != nil {
					return nil, err
				}
				values[inst.ID] = v
			case mir.OpChangeType, mir.OpConvert, mir.OpMultiConvert:
				if len(inst.Args) != 1 {
					return nil, diag.Errorf("constant recursion has a malformed conversion")
				}
				v, err := arg(inst.Args[0])
				if err != nil {
					return nil, err
				}
				if inst.Operation != mir.OpChangeType {
					if v, err = normalizeRecursionConstant(v, inst.Type, evaluator.sizes); err != nil {
						return nil, err
					}
				}
				values[inst.ID] = v
			case mir.OpCall:
				if inst.Call == nil || inst.Call.StaticCallee == nil {
					return nil, diag.Errorf("constant recursion calls an unresolved function")
				}
				callArgs := make([]constant.Value, len(inst.Call.Args))
				for i, a := range inst.Call.Args {
					v, err := arg(a)
					if err != nil {
						return nil, err
					}
					callArgs[i] = v
				}
				res, err := evaluator.call(inst.Call.StaticCallee, callArgs, depth+1)
				if err != nil {
					return nil, err
				}
				if len(res) == 1 {
					values[inst.ID] = res[0]
				} else {
					tuples[inst.ID] = res
				}
			case mir.OpExtract:
				if len(inst.Args) != 1 {
					return nil, diag.Errorf("constant recursion has a malformed tuple extraction")
				}
				res, ok := tuples[inst.Args[0]]
				if !ok || inst.FieldIdx < 0 || inst.FieldIdx >= len(res) {
					return nil, diag.Errorf("constant recursion has an unresolved tuple result")
				}
				values[inst.ID] = res[inst.FieldIdx]
			case mir.OpIf:
				if len(inst.Args) != 1 || len(inst.Targets) != 2 {
					return nil, diag.Errorf("constant recursion has a malformed branch")
				}
				cond, err := arg(inst.Args[0])
				if err != nil || cond.Kind() != constant.Bool {
					return nil, diag.Errorf("constant recursion has an unresolved branch condition")
				}
				if constant.BoolVal(cond) {
					next = inst.Targets[0]
				} else {
					next = inst.Targets[1]
				}
			case mir.OpJump:
				if len(inst.Targets) != 1 {
					return nil, diag.Errorf("constant recursion has an invalid jump")
				}
				next = inst.Targets[0]
			case mir.OpReturn:
				results := make([]constant.Value, len(inst.Args))
				for i, r := range inst.Args {
					v, err := arg(r)
					if err != nil {
						return nil, err
					}
					results[i] = v
				}
				return results, nil
			default:
				return nil, diag.Errorf("constant recursion uses unsupported IR operation %d", inst.Operation)
			}
			if next != nil {
				break
			}
		}
		if next == nil {
			return nil, diag.Errorf("constant recursion block has no supported terminator")
		}
		predecessor, block = block, next
	}
	return nil, diag.Errorf("constant recursion did not return")
}

func recursionValue(function *mir.Func, id mir.ValueID, values map[mir.ValueID]constant.Value) (constant.Value, error) {
	if value := function.Value(id); value != nil && value.Kind == mir.ValConst {
		if value.Const == nil {
			return nil, diag.Errorf("constant recursion uses nil")
		}
		return value.Const, nil
	}
	if result, ok := values[id]; ok {
		return result, nil
	}
	value := function.Value(id)
	if value == nil {
		return nil, diag.Errorf("constant recursion references missing IR value %d", id)
	}
	return nil, diag.Errorf("constant recursion uses a non-constant value %s", value.Name)
}

func recursionBinaryOp(left, right constant.Value, operation token.Token) (constant.Value, error) {
	if operation == token.EQL || operation == token.NEQ || operation == token.LSS || operation == token.LEQ || operation == token.GTR || operation == token.GEQ {
		if left.Kind() != constant.Int && left.Kind() != constant.Bool || right.Kind() != left.Kind() {
			return nil, diag.Errorf("constant recursion compares unsupported values")
		}
		return constant.MakeBool(constant.Compare(left, operation, right)), nil
	}
	switch operation {
	case token.ADD, token.SUB, token.MUL, token.QUO, token.REM,
		token.AND, token.OR, token.XOR, token.AND_NOT, token.SHL, token.SHR:
		if left.Kind() != constant.Int || right.Kind() != constant.Int {
			return nil, diag.Errorf("constant recursion applies %s to non-integers", operation)
		}
		if (operation == token.QUO || operation == token.REM) && constant.Sign(right) == 0 {
			return nil, diag.Errorf("constant recursion divides by zero")
		}
		if operation == token.SHL || operation == token.SHR {
			shift, ok := constant.Uint64Val(right)
			if !ok || shift > 64 {
				return nil, diag.Errorf("constant recursion shift exceeds the evaluation bound")
			}
		}
		return constant.BinaryOp(left, operation, right), nil
	default:
		return nil, diag.Errorf("constant recursion uses unsupported binary operation %s", operation)
	}
}

func normalizeRecursionConstant(value constant.Value, typ types.Type, sizes types.Sizes) (constant.Value, error) {
	basic, ok := types.Unalias(typ).Underlying().(*types.Basic)
	if !ok {
		return nil, diag.Errorf("constant recursion uses unsupported type %s", typ)
	}
	if basic.Kind() == types.Bool {
		if value.Kind() != constant.Bool {
			return nil, diag.Errorf("constant recursion value is not representable as bool")
		}
		return value, nil
	}
	if basic.Info()&types.IsInteger == 0 || value.Kind() != constant.Int {
		return nil, diag.Errorf("constant recursion uses unsupported value type %s", typ)
	}
	bits := sizes.Sizeof(typ) * 8
	if bits < 1 || bits > 64 {
		return nil, diag.Errorf("constant recursion integer width %d is unsupported", bits)
	}
	one := constant.MakeInt64(1)
	modulus := constant.Shift(one, token.SHL, uint(bits))
	wrapped := constant.BinaryOp(value, token.REM, modulus)
	if constant.Sign(wrapped) < 0 {
		wrapped = constant.BinaryOp(wrapped, token.ADD, modulus)
	}
	if basic.Info()&types.IsUnsigned == 0 {
		half := constant.Shift(one, token.SHL, uint(bits-1))
		if constant.Compare(wrapped, token.GEQ, half) {
			wrapped = constant.BinaryOp(wrapped, token.SUB, modulus)
		}
	}
	return wrapped, nil
}

// ResolveCallHooks supplies package-specific external call classifiers used by
// ResolveCallTarget until those classifiers migrate to check.
type ResolveCallHooks struct {
	ClassifyExternal func(external *mir.ExternalFunc, ruraqPackagePath string) (mir.CallResolution, bool)
}

// ResolveCallTarget is the single per-target call classification shared across
// SSA discovery, MIR edge construction, escape analysis, semantic validation,
// and backend lowering. It binds only physically irreducible kernel, runtime,
// and bodyless-leaf boundaries and never rejects or skips ordinary Go bodies
// based on package path alone.
func ResolveCallTarget(external *mir.ExternalFunc, ruraqPackagePath string, hasBody bool, hooks ResolveCallHooks) mir.CallResolution {
	if external == nil {
		return mir.CallResolution{Kind: mir.CallResolveOrdinaryBody}
	}
	if hooks.ClassifyExternal != nil {
		if res, ok := hooks.ClassifyExternal(external, ruraqPackagePath); ok {
			return res
		}
	}
	if mir.IsEnvTelemetrySignature(external.PkgPath, external.Signature) {
		return mir.CallResolution{
			Kind:     mir.CallResolveMandatoryBoundary,
			Contract: mir.ExactContractEnvTelemetry,
		}
	}
	if external.PkgPath == "context" && external.Name == "Background" {
		return mir.CallResolution{Kind: mir.CallResolveNecessarySpecialization, Contract: mir.ExactContractContextBackground}
	}
	if external.PkgPath == "iter" && (external.Name == "Pull" || external.Name == "Pull2" ||
		strings.HasPrefix(external.Name, "Pull[") || strings.HasPrefix(external.Name, "Pull2[") ||
		external.Name == "newcoro" || external.Name == "coroswitch") {
		return mir.CallResolution{
			Kind:   mir.CallResolveUnavailableExternal,
			Reason: "pull iterators require Go runtime stack-switching coroutines (use for-range over iter.Seq)",
		}
	}
	if external.PkgPath == "runtime" && (external.Name == "newcoro" || external.Name == "coroswitch") {
		return mir.CallResolution{
			Kind:   mir.CallResolveUnavailableExternal,
			Reason: "pull iterators require Go runtime stack-switching coroutines (use for-range over iter.Seq)",
		}
	}
	if hasBody {
		return mir.CallResolution{Kind: mir.CallResolveOrdinaryBody}
	}
	return mir.CallResolution{
		Kind:   mir.CallResolveUnavailableExternal,
		Reason: "declaration has no Go SSA body or exact compiler contract",
	}
}

// RefineAnalysis provides the minimal analysis facts needed by RefineFunctionIR
// to avoid disturbing omitted range checks or dynamic phi slices.
type RefineAnalysis struct {
	OmittedRangeInstrs map[*mir.Inst]bool
	IsDynamicPhiSlice  func(*mir.Inst) bool
}

// InlineHooks supplies package-specific type predicates used by subprogram
// inlining and single-frame allocation promotion until those predicates migrate
// to check.
type InlineHooks struct {
	IsMemoryType                      func(typ types.Type) bool
	IsReadOnlyStructPointerGlobalType func(typ types.Type) bool
	Target                            *isa.Target
}

// DecomposeMIR promotes non-escaping local struct and small array allocations
// into SSA scalar values (decomposeUser) and simplifies redundant builtin
// len/cap/slice/interface projections into direct SSA scalars (decomposeBuiltin).
func DecomposeMIR(fn *mir.Func) int {
	if fn == nil || len(fn.Blocks) == 0 {
		return 0
	}
	mir.RebuildValueUsers(fn)
	changed := decomposeAggregateFields(fn)
	changed += decomposeAggregateCopies(fn)
	changed += decomposeAggregatePhiStoresIR(fn)
	changed += eraseWriteOnlyAllocsIR(fn)
	changed += splitLocalAggregateAllocsIR(fn)
	changed += decomposeUser(fn, nil, nil)
	changed += decomposeBuiltin(fn)
	changed += eraseWriteOnlyAllocsIR(fn)
	return changed
}

func isZeroSizedIRType(t types.Type) bool {
	if t == nil {
		return true
	}
	switch u := types.Unalias(t).Underlying().(type) {
	case *types.Array:
		return u.Len() == 0 || isZeroSizedIRType(u.Elem())
	case *types.Struct:
		for i := range u.NumFields() {
			if !isZeroSizedIRType(u.Field(i).Type()) {
				return false
			}
		}
		return true
	}
	return false
}

// splitLocalAggregateAllocsIR splits non-escaping local struct and small array
// (<= 8 elements) OpAlloc instructions into one OpAlloc per accessed
// field/element whenever every user is a direct OpFieldAddr (struct) or
// constant-index OpIndexAddr (array). This lets decomposeUser promote
// individual scalar/interface/function/slice fields into SSA registers.
func splitLocalAggregateAllocsIR(fn *mir.Func) int {
	if fn == nil || len(fn.Blocks) == 0 {
		return 0
	}
	total := 0
	for range 6 {
		changed := 0
		deadUsers := make(map[*mir.Inst]bool)
		for _, blk := range fn.Blocks {
			var newInsts []*mir.Inst
			blkChanged := false
			for _, inst := range blk.Instructions {
				if deadUsers[inst] {
					blkChanged = true
					continue
				}
				if inst.Operation != mir.OpAlloc || inst.ID == mir.NoValue {
					newInsts = append(newInsts, inst)
					continue
				}
				val := fn.Value(inst.ID)
				if val == nil || val.Type == nil || len(val.Users) == 0 {
					newInsts = append(newInsts, inst)
					continue
				}
				ptr, ok := types.Unalias(val.Type).Underlying().(*types.Pointer)
				if !ok {
					newInsts = append(newInsts, inst)
					continue
				}
				elem := types.Unalias(ptr.Elem()).Underlying()
				var fieldTypes map[int]types.Type
				var userIdx map[*mir.Inst]int
				canSplit := true
				switch agg := elem.(type) {
				case *types.Struct:
					if agg.NumFields() == 0 || agg.NumFields() > 16 {
						canSplit = false
						break
					}
					fieldTypes = make(map[int]types.Type)
					userIdx = make(map[*mir.Inst]int, len(val.Users))
					for _, u := range val.Users {
						if u.Operation != mir.OpFieldAddr || u.ID == mir.NoValue || len(u.Args) < 1 || u.Args[0] != inst.ID || u.FieldIdx < 0 || u.FieldIdx >= agg.NumFields() {
							canSplit = false
							break
						}
						ft := agg.Field(u.FieldIdx).Type()
						if isZeroSizedIRType(ft) {
							canSplit = false
							break
						}
						fieldTypes[u.FieldIdx] = ft
						userIdx[u] = u.FieldIdx
					}
				case *types.Array:
					if agg.Len() <= 0 || agg.Len() > 8 || isZeroSizedIRType(agg.Elem()) {
						canSplit = false
						break
					}
					fieldTypes = make(map[int]types.Type)
					userIdx = make(map[*mir.Inst]int, len(val.Users))
					for _, u := range val.Users {
						if u.Operation != mir.OpIndexAddr || u.ID == mir.NoValue || len(u.Args) < 2 || u.Args[0] != inst.ID {
							canSplit = false
							break
						}
						c, isConst := mir.ConstantInt64(fn, u.Args[1])
						if !isConst || c < 0 || c >= agg.Len() {
							canSplit = false
							break
						}
						if uv := fn.Value(u.ID); uv != nil {
							for _, uu := range uv.Users {
								if uu == nil {
									continue
								}
								if uu.Operation == mir.OpConvert || uu.Operation == mir.OpChangeType || uu.Operation == mir.OpSlice {
									canSplit = false
									break
								}
								if uu.Operation == mir.OpCall && uu.Call != nil && (uu.Call.Builtin == "Slice" || uu.Call.Builtin == "Add" || (uu.Call.StaticExt != nil && uu.Call.StaticExt.PkgPath == "unsafe")) {
									canSplit = false
									break
								}
							}
							if !canSplit {
								break
							}
						}
						idx := int(c)
						fieldTypes[idx] = agg.Elem()
						userIdx[u] = idx
					}
				default:
					canSplit = false
				}
				if !canSplit || len(fieldTypes) == 0 {
					newInsts = append(newInsts, inst)
					continue
				}
				// Sort accessed indices deterministically.
				indices := make([]int, 0, len(fieldTypes))
				for idx := range fieldTypes {
					indices = append(indices, idx)
				}
				sort.Ints(indices)
				subAllocs := make(map[int]mir.ValueID, len(indices))
				for _, idx := range indices {
					pt := types.NewPointer(fieldTypes[idx])
					subID := mir.ValueID(len(fn.Values))
					subInst := &mir.Inst{
						ID:        subID,
						Operation: mir.OpAlloc,
						Type:      pt,
						Position:  inst.Position,
						Block:     blk,
					}
					fn.Values = append(fn.Values, &mir.Value{
						ID:       subID,
						Kind:     mir.ValInstr,
						Name:     val.Name,
						Type:     pt,
						Pos:      val.Pos,
						Function: fn,
						Def:      subInst,
					})
					newInsts = append(newInsts, subInst)
					subAllocs[idx] = subID
				}
				// Rewrite every OpFieldAddr / OpIndexAddr user to the new sub-alloc
				// and mark the old projection instruction for removal.
				for u, idx := range userIdx {
					replaceValueUsesIR(fn, u.ID, subAllocs[idx])
					if uv := fn.Value(u.ID); uv != nil {
						uv.Kind, uv.Const, uv.Def, uv.Users = mir.ValConst, nil, nil, nil
					}
					deadUsers[u] = true
				}
				val.Kind, val.Const, val.Def, val.Users = mir.ValConst, nil, nil, nil
				blkChanged = true
				changed++
			}
			if blkChanged {
				blk.Instructions = newInsts
			}
		}
		if len(deadUsers) > 0 {
			for _, b2 := range fn.Blocks {
				kept := b2.Instructions[:0]
				for _, i2 := range b2.Instructions {
					if !deadUsers[i2] {
						kept = append(kept, i2)
					}
				}
				b2.Instructions = kept
			}
		}
		if changed == 0 {
			break
		}
		mir.RebuildValueUsers(fn)
		total += changed
	}
	return total
}

type sroaLeaf struct {
	typ types.Type
}

const maxSROALeaves = 32

// decomposeAggregateFields turns value-level field/index projections off a
// typed zero constant or a local aggregate load into zero constants or
// per-field loads at the original load site, exposing the underlying local
// allocation to SROA.
func decomposeAggregateFields(fn *mir.Func) int {
	total := 0
	for range 4 {
		changed := 0
		removed := make(map[*mir.Inst]bool)
		insertAfter := make(map[*mir.Inst][]*mir.Inst)
		candidateLoads := make(map[*mir.Inst]bool)
		emit := func(at *mir.Inst, op mir.Op, typ types.Type, args ...mir.ValueID) *mir.Inst {
			in := &mir.Inst{ID: mir.ValueID(len(fn.Values)), Operation: op, Type: typ, Args: args, Block: at.Block, Position: at.Position}
			fn.Values = append(fn.Values, &mir.Value{ID: in.ID, Kind: mir.ValInstr, Type: typ, Function: fn, Def: in, Pos: at.Position})
			insertAfter[at] = append(insertAfter[at], in)
			return in
		}
		for _, block := range fn.Blocks {
			for _, inst := range block.Instructions {
				if inst == nil || inst.ID == mir.NoValue || inst.Type == nil {
					continue
				}
				switch inst.Operation {
				case mir.OpField:
					if len(inst.Args) != 1 {
						continue
					}
					base := fn.Value(inst.Args[0])
					if base == nil || base.Type == nil {
						continue
					}
					if base.IsConst() && base.Const == nil {
						cID := fn.NewConst(sroaZeroConst(inst.Type), inst.Type)
						replaceValueUsesIR(fn, inst.ID, cID)
						removed[inst] = true
						changed++
					} else if base.Def != nil && base.Def.Operation == mir.OpUnOp && base.Def.Token == token.MUL &&
						len(base.Def.Args) == 1 && valueTracesToLocalPointerIR(fn, base.Def.Args[0], make(map[mir.ValueID]bool)) {
						fa := emit(base.Def, mir.OpFieldAddr, types.NewPointer(inst.Type), base.Def.Args[0])
						fa.FieldIdx = inst.FieldIdx
						ld := emit(base.Def, mir.OpUnOp, inst.Type, fa.ID)
						ld.Token = token.MUL
						replaceValueUsesIR(fn, inst.ID, ld.ID)
						removed[inst] = true
						candidateLoads[base.Def] = true
						changed++
					}
				case mir.OpIndex:
					if len(inst.Args) != 2 {
						continue
					}
					base := fn.Value(inst.Args[0])
					if base == nil || base.Type == nil {
						continue
					}
					if _, isArr := types.Unalias(base.Type).Underlying().(*types.Array); !isArr {
						continue
					}
					if base.IsConst() && base.Const == nil {
						cID := fn.NewConst(sroaZeroConst(inst.Type), inst.Type)
						replaceValueUsesIR(fn, inst.ID, cID)
						removed[inst] = true
						changed++
					} else if idxVal := fn.Value(inst.Args[1]); idxVal != nil && idxVal.IsConst() &&
						base.Def != nil && base.Def.Operation == mir.OpUnOp && base.Def.Token == token.MUL &&
						len(base.Def.Args) == 1 && valueTracesToLocalPointerIR(fn, base.Def.Args[0], make(map[mir.ValueID]bool)) {
						ia := emit(base.Def, mir.OpIndexAddr, types.NewPointer(inst.Type), base.Def.Args[0], inst.Args[1])
						ld := emit(base.Def, mir.OpUnOp, inst.Type, ia.ID)
						ld.Token = token.MUL
						replaceValueUsesIR(fn, inst.ID, ld.ID)
						removed[inst] = true
						candidateLoads[base.Def] = true
						changed++
					}
				}
			}
		}
		if changed == 0 {
			break
		}
		for _, block := range fn.Blocks {
			var out []*mir.Inst
			for _, in := range block.Instructions {
				if removed[in] {
					if in.ID != mir.NoValue {
						if v := fn.Value(in.ID); v != nil {
							v.Kind, v.Const, v.Def, v.Users = mir.ValConst, nil, nil, nil
						}
					}
					continue
				}
				out = append(out, in)
				if extra := insertAfter[in]; len(extra) > 0 {
					out = append(out, extra...)
				}
			}
			block.Instructions = out
		}
		mir.RebuildValueUsers(fn)
		var deadLoads map[*mir.Inst]bool
		for ld := range candidateLoads {
			if v := fn.Value(ld.ID); v != nil && len(v.Users) == 0 {
				if deadLoads == nil {
					deadLoads = make(map[*mir.Inst]bool)
				}
				deadLoads[ld] = true
			}
		}
		if len(deadLoads) > 0 {
			eraseRemovedInsts(fn, deadLoads)
			mir.RebuildValueUsers(fn)
		}
		total += changed
	}
	return total
}

// decomposeAggregateCopies snapshots each leaf at the original local load,
// before scalarizing its destination store(s). Zero-sized fields vanish.
func decomposeAggregateCopies(fn *mir.Func) int {
	sizes := types.SizesFor("gc", "amd64")
	replacements := make(map[*mir.Inst][]*mir.Inst)
	insertAfter := make(map[*mir.Inst][]*mir.Inst)
	candidateLoads := make(map[*mir.Inst]bool)
	changed := 0
	for _, block := range fn.Blocks {
		for _, store := range block.Instructions {
			if store.Operation != mir.OpStore || len(store.Args) != 2 {
				continue
			}
			value := fn.Value(store.Args[1])
			if value == nil || value.Type == nil || !valueTracesToLocalPointerIR(fn, store.Args[0], make(map[mir.ValueID]bool)) {
				continue
			}
			switch types.Unalias(value.Type).Underlying().(type) {
			case *types.Struct, *types.Array:
			default:
				continue
			}
			var leaves []sroaLeaf
			if sizes.Sizeof(value.Type) > isa.MaxStackBytes || !flattenAggregateLeaves(value.Type, sizes, &leaves) || len(leaves) == 0 {
				continue
			}
			var load *mir.Inst
			var source mir.ValueID
			if value.IsConst() && value.Const == nil {
				// A typed aggregate zero is represented without a Go constant.Value.
				// Keep single-element stack-append literals (append(stack, T{}))
				// intact for mapplan.extractSingleAppendElementIR.
				if dstVal := fn.Value(store.Args[0]); dstVal != nil && dstVal.Def != nil && dstVal.Def.Operation == mir.OpIndexAddr && len(dstVal.Def.Args) >= 1 {
					if arrVal := fn.Value(dstVal.Def.Args[0]); arrVal != nil && arrVal.Def != nil && arrVal.Def.Operation == mir.OpAlloc {
						if ptr, ok := types.Unalias(arrVal.Type).Underlying().(*types.Pointer); ok {
							if arr, ok := types.Unalias(ptr.Elem()).Underlying().(*types.Array); ok && arr.Len() == 1 {
								continue
							}
						}
					}
				}
			} else if value.Def != nil && value.Def.Operation == mir.OpUnOp && value.Def.Token == token.MUL && len(value.Def.Args) == 1 && valueTracesToLocalPointerIR(fn, value.Def.Args[0], make(map[mir.ValueID]bool)) {
				load, source = value.Def, value.Def.Args[0]
			} else {
				continue
			}
			// Preserve whole-element stores into a local aggregate that feeds
			// a nonblocking ring-buffer send so backend planRingSend can forward
			// its initializer directly into the reserved ring slot.
			feedsRingSend := false
			if dstVal := fn.Value(store.Args[0]); dstVal != nil && dstVal.Def != nil &&
				(dstVal.Def.Operation == mir.OpIndexAddr || dstVal.Def.Operation == mir.OpFieldAddr) && len(dstVal.Def.Args) >= 1 {
				if baseVal := fn.Value(dstVal.Def.Args[0]); baseVal != nil && baseVal.Def != nil && baseVal.Def.Operation == mir.OpAlloc {
					for _, bu := range baseVal.Users {
						if bu != nil && bu.Operation == mir.OpUnOp && bu.Token == token.MUL && bu.ID != mir.NoValue {
							if lv := fn.Value(bu.ID); lv != nil {
								for _, lu := range lv.Users {
									if lu != nil && lu.Operation == mir.OpSelect {
										feedsRingSend = true
										break
									}
								}
							}
						}
						if feedsRingSend {
							break
						}
					}
				}
			}
			if feedsRingSend {
				continue
			}
			var reads, writes []*mir.Inst
			emit := func(dst *[]*mir.Inst, at *mir.Inst, op mir.Op, typ types.Type, args ...mir.ValueID) *mir.Inst {
				in := &mir.Inst{ID: mir.ValueID(len(fn.Values)), Operation: op, Type: typ, Args: args, Block: at.Block, Position: at.Position}
				fn.Values = append(fn.Values, &mir.Value{ID: in.ID, Kind: mir.ValInstr, Type: typ, Function: fn, Def: in, Pos: at.Position})
				*dst = append(*dst, in)
				return in
			}
			var split func(types.Type, mir.ValueID, mir.ValueID)
			split = func(typ types.Type, src, dst mir.ValueID) {
				if sizes.Sizeof(typ) == 0 {
					return
				}
				child := func(op mir.Op, field int, elem types.Type) {
					if sizes.Sizeof(elem) == 0 {
						return
					}
					address := func(list *[]*mir.Inst, at *mir.Inst, base mir.ValueID) mir.ValueID {
						args := []mir.ValueID{base}
						if op == mir.OpIndexAddr {
							args = append(args, fn.NewConst(constant.MakeInt64(int64(field)), types.Typ[types.Int]))
						}
						in := emit(list, at, op, types.NewPointer(elem), args...)
						in.FieldIdx = field
						return in.ID
					}
					var next mir.ValueID
					if src != mir.NoValue {
						next = address(&reads, load, src)
					}
					split(elem, next, address(&writes, store, dst))
				}
				switch typ := types.Unalias(typ).Underlying().(type) {
				case *types.Struct:
					for i := range typ.NumFields() {
						child(mir.OpFieldAddr, i, typ.Field(i).Type())
					}
					return
				case *types.Array:
					for i := range int(typ.Len()) {
						child(mir.OpIndexAddr, i, typ.Elem())
					}
					return
				}
				var id mir.ValueID
				if src != mir.NoValue {
					in := emit(&reads, load, mir.OpUnOp, typ, src)
					in.Token, id = token.MUL, in.ID
				} else {
					id = fn.NewConst(sroaZeroConst(typ), typ)
				}
				writes = append(writes, &mir.Inst{Operation: mir.OpStore, Args: []mir.ValueID{dst, id}, Block: store.Block, Position: store.Position})
			}
			split(value.Type, source, store.Args[0])
			replacements[store] = writes
			if load != nil {
				insertAfter[load] = append(insertAfter[load], reads...)
				candidateLoads[load] = true
			}
			changed++
		}
	}
	for _, block := range fn.Blocks {
		var instructions []*mir.Inst
		for _, in := range block.Instructions {
			if replacement, ok := replacements[in]; ok {
				instructions = append(instructions, replacement...)
			} else {
				instructions = append(instructions, in)
			}
			if extra := insertAfter[in]; len(extra) > 0 {
				instructions = append(instructions, extra...)
			}
		}
		block.Instructions = instructions
	}
	if changed > 0 {
		mir.RebuildValueUsers(fn)
		var deadLoads map[*mir.Inst]bool
		for ld := range candidateLoads {
			if v := fn.Value(ld.ID); v != nil && len(v.Users) == 0 {
				if deadLoads == nil {
					deadLoads = make(map[*mir.Inst]bool)
				}
				deadLoads[ld] = true
			}
		}
		if len(deadLoads) > 0 {
			eraseRemovedInsts(fn, deadLoads)
		}
	}
	return changed
}

// decomposeAggregatePhiStoresIR splits `store localDst, structPhi` where every
// incoming edge of structPhi is a local struct load or aggregate zero into
// per-leaf scalar/interface phis and per-leaf stores. This exposes concrete
// per-branch interface values (e.g. slog.TimeValue's timeLocation/timeTime
// return phi) to closed-world interface folding and SROA.
func decomposeAggregatePhiStoresIR(fn *mir.Func) int {
	if fn == nil || len(fn.Blocks) == 0 {
		return 0
	}
	sizes := types.SizesFor("gc", "amd64")
	type edgeSrc struct {
		pred *mir.Block
		ptr  mir.ValueID // mir.NoValue for zero const
		pos  token.Pos
	}
	type leafPath struct {
		path []int
		typ  types.Type
	}
	var collectLeafPaths func(t types.Type, prefix []int, out *[]leafPath) bool
	collectLeafPaths = func(t types.Type, prefix []int, out *[]leafPath) bool {
		if t == nil || len(*out) > maxSROALeaves {
			return false
		}
		if sizes.Sizeof(t) == 0 {
			return true
		}
		if isScalar(t) || isStringType(t) || isNilableIRType(t) {
			p := append([]int(nil), prefix...)
			*out = append(*out, leafPath{path: p, typ: t})
			return len(*out) <= maxSROALeaves
		}
		switch u := types.Unalias(t).Underlying().(type) {
		case *types.Struct:
			for i := range u.NumFields() {
				ft := u.Field(i).Type()
				if sizes.Sizeof(ft) < 0 || !collectLeafPaths(ft, append(prefix, i), out) {
					return false
				}
			}
			return len(*out) > 0 && len(*out) <= maxSROALeaves
		case *types.Array:
			if u.Len() <= 0 || u.Len() > 8 || sizes.Sizeof(u.Elem()) <= 0 {
				return false
			}
			for i := range int(u.Len()) {
				if !collectLeafPaths(u.Elem(), append(prefix, i), out) {
					return false
				}
			}
			return len(*out) <= maxSROALeaves
		default:
			return false
		}
	}
	changed := 0
	for _, block := range fn.Blocks {
		if block == nil {
			continue
		}
		for idx := 0; idx < len(block.Instructions); idx++ {
			store := block.Instructions[idx]
			if store == nil || store.Operation != mir.OpStore || len(store.Args) != 2 {
				continue
			}
			phiVal := fn.Value(store.Args[1])
			if phiVal == nil || phiVal.Type == nil || phiVal.Def == nil || phiVal.Def.Operation != mir.OpPhi {
				continue
			}
			phiInst := phiVal.Def
			if len(phiInst.PhiEdges) == 0 || phiInst.Block == nil || !valueTracesToLocalPointerIR(fn, store.Args[0], make(map[mir.ValueID]bool)) {
				continue
			}
			if _, isStruct := types.Unalias(phiVal.Type).Underlying().(*types.Struct); !isStruct {
				continue
			}
			var leaves []leafPath
			if sizes.Sizeof(phiVal.Type) > isa.MaxStackBytes || !collectLeafPaths(phiVal.Type, nil, &leaves) || len(leaves) == 0 {
				continue
			}
			edges := make([]edgeSrc, 0, len(phiInst.PhiEdges))
			allOK := true
			for _, edge := range phiInst.PhiEdges {
				if edge.Pred == nil || len(edge.Pred.Instructions) == 0 {
					allOK = false
					break
				}
				ev := fn.Value(edge.Value)
				if ev == nil {
					allOK = false
					break
				}
				if ev.IsConst() && ev.Const == nil {
					edges = append(edges, edgeSrc{pred: edge.Pred, ptr: mir.NoValue, pos: phiInst.Position})
					continue
				}
				if ev.Def != nil && ev.Def.Operation == mir.OpUnOp && ev.Def.Token == token.MUL &&
					len(ev.Def.Args) == 1 && ev.Def.Block == edge.Pred &&
					valueTracesToLocalPointerIR(fn, ev.Def.Args[0], make(map[mir.ValueID]bool)) {
					edges = append(edges, edgeSrc{pred: edge.Pred, ptr: ev.Def.Args[0], pos: ev.Def.Position})
					continue
				}
				allOK = false
				break
			}
			if !allOK {
				continue
			}
			emitIn := func(blk *mir.Block, pos token.Pos, op mir.Op, typ types.Type, args ...mir.ValueID) *mir.Inst {
				in := &mir.Inst{ID: mir.ValueID(len(fn.Values)), Operation: op, Type: typ, Args: args, Block: blk, Position: pos}
				fn.Values = append(fn.Values, &mir.Value{ID: in.ID, Kind: mir.ValInstr, Type: typ, Function: fn, Def: in, Pos: pos})
				return in
			}
			buildPathAddr := func(list *[]*mir.Inst, blk *mir.Block, pos token.Pos, base mir.ValueID, baseType types.Type, path []int) (mir.ValueID, types.Type) {
				curID := base
				curType := baseType
				for _, fIdx := range path {
					switch u := types.Unalias(curType).Underlying().(type) {
					case *types.Struct:
						elem := u.Field(fIdx).Type()
						in := emitIn(blk, pos, mir.OpFieldAddr, types.NewPointer(elem), curID)
						in.FieldIdx = fIdx
						*list = append(*list, in)
						curID = in.ID
						curType = elem
					case *types.Array:
						elem := u.Elem()
						idxC := fn.NewConst(constant.MakeInt64(int64(fIdx)), types.Typ[types.Int])
						in := emitIn(blk, pos, mir.OpIndexAddr, types.NewPointer(elem), curID, idxC)
						*list = append(*list, in)
						curID = in.ID
						curType = elem
					}
				}
				return curID, curType
			}
			var newPhis []*mir.Inst
			var newStores []*mir.Inst
			predInserts := make(map[*mir.Block][]*mir.Inst, len(edges))
			for _, leaf := range leaves {
				if sizes.Sizeof(leaf.typ) == 0 {
					continue
				}
				phiEdges := make([]mir.PhiEdge, 0, len(edges))
				phiArgs := make([]mir.ValueID, 0, len(edges))
				for _, es := range edges {
					var valID mir.ValueID
					if es.ptr == mir.NoValue {
						valID = fn.NewConst(sroaZeroConst(leaf.typ), leaf.typ)
					} else {
						ins := predInserts[es.pred]
						addrID, leafT := buildPathAddr(&ins, es.pred, es.pos, es.ptr, phiVal.Type, leaf.path)
						ld := emitIn(es.pred, es.pos, mir.OpUnOp, leafT, addrID)
						ld.Token = token.MUL
						ins = append(ins, ld)
						predInserts[es.pred] = ins
						valID = ld.ID
					}
					phiEdges = append(phiEdges, mir.PhiEdge{Pred: es.pred, Value: valID})
					phiArgs = append(phiArgs, valID)
				}
				leafPhi := emitIn(phiInst.Block, phiInst.Position, mir.OpPhi, leaf.typ, phiArgs...)
				leafPhi.PhiEdges = phiEdges
				newPhis = append(newPhis, leafPhi)
				dstAddr, _ := buildPathAddr(&newStores, store.Block, store.Position, store.Args[0], phiVal.Type, leaf.path)
				newStores = append(newStores, &mir.Inst{
					Operation: mir.OpStore,
					Args:      []mir.ValueID{dstAddr, leafPhi.ID},
					Block:     store.Block,
					Position:  store.Position,
				})
			}
			for pred, ins := range predInserts {
				if len(ins) == 0 || len(pred.Instructions) == 0 {
					continue
				}
				term := pred.Instructions[len(pred.Instructions)-1]
				pred.Instructions = append(pred.Instructions[:len(pred.Instructions)-1], append(ins, term)...)
			}
			if len(newPhis) > 0 {
				pIdx := slices.Index(phiInst.Block.Instructions, phiInst)
				if pIdx >= 0 {
					after := append([]*mir.Inst(nil), phiInst.Block.Instructions[pIdx+1:]...)
					phiInst.Block.Instructions = append(append(phiInst.Block.Instructions[:pIdx+1], newPhis...), after...)
					if phiInst.Block == block && pIdx < idx {
						idx += len(newPhis)
					}
				}
			}
			tail := append([]*mir.Inst(nil), block.Instructions[idx+1:]...)
			block.Instructions = append(append(block.Instructions[:idx], newStores...), tail...)
			idx += len(newStores) - 1
			changed++
		}
	}
	if changed > 0 {
		mir.RebuildValueUsers(fn)
		dead := make(map[*mir.Inst]bool)
		for _, blk := range fn.Blocks {
			for _, inst := range blk.Instructions {
				if inst != nil && inst.Operation == mir.OpPhi && inst.ID != mir.NoValue {
					if v := fn.Value(inst.ID); v != nil && len(v.Users) == 0 {
						dead[inst] = true
					}
				}
			}
		}
		if len(dead) > 0 {
			eraseRemovedInsts(fn, dead)
		}
	}
	return changed
}

func flattenAggregateLeaves(typ types.Type, sizes types.Sizes, out *[]sroaLeaf) bool {
	if typ == nil || len(*out) > maxSROALeaves {
		return false
	}
	if sizes.Sizeof(typ) == 0 {
		return true
	}
	if isScalar(typ) || isStringType(typ) || isNilableIRType(typ) {
		*out = append(*out, sroaLeaf{typ: typ})
		return len(*out) <= maxSROALeaves
	}
	switch u := types.Unalias(typ).Underlying().(type) {
	case *types.Struct:
		for i := range u.NumFields() {
			ft := u.Field(i).Type()
			if sizes.Sizeof(ft) < 0 || !flattenAggregateLeaves(ft, sizes, out) {
				return false
			}
		}
		return len(*out) > 0 && len(*out) <= maxSROALeaves
	case *types.Array:
		if u.Len() <= 0 || u.Len() > 8 || sizes.Sizeof(u.Elem()) <= 0 {
			return false
		}
		for range u.Len() {
			if !flattenAggregateLeaves(u.Elem(), sizes, out) {
				return false
			}
		}
		return len(*out) <= maxSROALeaves
	default:
		return false
	}
}

func sroaZeroConst(typ types.Type) constant.Value {
	if isStringType(typ) {
		return constant.MakeString("")
	}
	if isNilableIRType(typ) {
		return nil
	}
	if typ != nil {
		switch types.Unalias(typ).Underlying().(type) {
		case *types.Struct, *types.Array:
			return nil
		}
	}
	if isBool(typ) {
		return constant.MakeBool(false)
	}
	if isFloat(typ) {
		return constant.MakeFloat64(0)
	}
	return constant.MakeInt64(0)
}

// eraseWriteOnlyAllocsIR removes dead unused address/boxing instructions and
// local OpAlloc objects that are only ever written to (never loaded or escaped).
func eraseWriteOnlyAllocsIR(fn *mir.Func) int {
	total := 0
	for range 6 {
		removed := make(map[*mir.Inst]bool)
		for _, blk := range fn.Blocks {
			for _, inst := range blk.Instructions {
				if inst == nil || inst.ID == mir.NoValue {
					continue
				}
				v := fn.Value(inst.ID)
				if v == nil || len(v.Users) != 0 {
					continue
				}
				switch inst.Operation {
				case mir.OpMakeInterface:
					isChanBox := false
					if len(inst.Args) == 1 {
						if src := fn.Value(inst.Args[0]); src != nil && src.Type != nil {
							_, isChanBox = types.Unalias(src.Type).Underlying().(*types.Chan)
						}
					}
					if !isChanBox {
						removed[inst] = true
					}
				case mir.OpFieldAddr, mir.OpIndexAddr, mir.OpChangeType, mir.OpPhi:
					removed[inst] = true
				case mir.OpSlice:
					if len(inst.Args) >= 3 && (len(inst.Args) < 4 || inst.Args[3] == mir.NoValue) {
						loOK := inst.Args[1] == mir.NoValue
						hiOK := inst.Args[2] == mir.NoValue
						if !loOK || !hiOK {
							if baseLen, ok := staticConstSeqLenIR(fn, inst.Args[0]); ok {
								lo := int64(0)
								if !loOK {
									if c, cok := mir.ConstantInt64(fn, inst.Args[1]); cok && c >= 0 && c <= baseLen {
										lo = c
										loOK = true
									}
								}
								if !hiOK {
									if c, cok := mir.ConstantInt64(fn, inst.Args[2]); cok && c >= lo && c <= baseLen {
										hiOK = true
									}
								}
							}
						}
						if loOK && hiOK {
							removed[inst] = true
						}
					}
				case mir.OpUnOp:
					if inst.Token == token.MUL && len(inst.Args) == 1 {
						if base := fn.Value(inst.Args[0]); base != nil && base.Def != nil && base.Def.Operation == mir.OpAlloc {
							removed[inst] = true
						}
					}
				}
			}
		}
		for _, blk := range fn.Blocks {
			for _, alloc := range blk.Instructions {
				if alloc == nil || alloc.Operation != mir.OpAlloc || alloc.ID == mir.NoValue || removed[alloc] {
					continue
				}
				chain := []*mir.Inst{alloc}
				queue := []mir.ValueID{alloc.ID}
				seen := map[mir.ValueID]bool{alloc.ID: true}
				writeOnly := true
				for len(queue) > 0 && writeOnly {
					cur := queue[0]
					queue = queue[1:]
					cv := fn.Value(cur)
					if cv == nil {
						writeOnly = false
						break
					}
					for _, u := range cv.Users {
						if u == nil || removed[u] {
							continue
						}
						switch u.Operation {
						case mir.OpFieldAddr, mir.OpIndexAddr, mir.OpChangeType:
							if u.ID != mir.NoValue && !seen[u.ID] {
								seen[u.ID] = true
								chain = append(chain, u)
								queue = append(queue, u.ID)
							}
						case mir.OpStore:
							if len(u.Args) == 2 && u.Args[0] == cur && u.Args[1] != cur {
								chain = append(chain, u)
							} else {
								writeOnly = false
							}
						default:
							writeOnly = false
						}
						if !writeOnly {
							break
						}
					}
				}
				if writeOnly {
					for _, in := range chain {
						removed[in] = true
					}
					continue
				}
				// Even if some fields/elements of alloc are loaded, any nested
				// direct field/constant-index path that is only ever stored to
				// (and whose address never escapes) can have its dead stores erased.
				allocVal := fn.Value(alloc.ID)
				if allocVal == nil {
					continue
				}
				allDirect := true
				readPaths := make(map[string]bool)
				pathStores := make(map[string][]*mir.Inst)
				var walkDirect func(id mir.ValueID, path string)
				walkDirect = func(id mir.ValueID, path string) {
					v := fn.Value(id)
					if v == nil {
						allDirect = false
						return
					}
					for _, u := range v.Users {
						if u == nil || removed[u] {
							continue
						}
						switch u.Operation {
						case mir.OpFieldAddr:
							if len(u.Args) == 1 && u.Args[0] == id && u.ID != mir.NoValue {
								walkDirect(u.ID, fmt.Sprintf("%s.f%d", path, u.FieldIdx))
								if !allDirect {
									return
								}
								continue
							}
						case mir.OpIndexAddr:
							if len(u.Args) == 2 && u.Args[0] == id && u.ID != mir.NoValue {
								if c, ok := mir.ConstantInt64(fn, u.Args[1]); ok {
									walkDirect(u.ID, fmt.Sprintf("%s.i%d", path, c))
									if !allDirect {
										return
									}
									continue
								}
							}
						case mir.OpStore:
							if len(u.Args) == 2 && u.Args[0] == id && u.Args[1] != id {
								pathStores[path] = append(pathStores[path], u)
								continue
							}
						case mir.OpUnOp:
							if u.Token == token.MUL && len(u.Args) == 1 && u.Args[0] == id {
								readPaths[path] = true
								continue
							}
						}
						if path != "" {
							readPaths[path] = true
							continue
						}
						allDirect = false
						return
					}
				}
				walkDirect(alloc.ID, "")
				if allDirect && len(pathStores) > 0 {
					for p, stores := range pathStores {
						overlapsRead := false
						for rp := range readPaths {
							if rp == p || rp == "" || p == "" ||
								strings.HasPrefix(rp, p+".") || strings.HasPrefix(p, rp+".") {
								overlapsRead = true
								break
							}
						}
						if !overlapsRead {
							for _, st := range stores {
								removed[st] = true
							}
						}
					}
				}
			}
		}
		if len(removed) == 0 {
			break
		}
		eraseRemovedInsts(fn, removed)
		total += len(removed)
	}
	return total
}

func eraseRemovedInsts(fn *mir.Func, removed map[*mir.Inst]bool) {
	for _, blk := range fn.Blocks {
		kept := blk.Instructions[:0]
		for _, inst := range blk.Instructions {
			if removed[inst] {
				if inst.ID != mir.NoValue {
					if v := fn.Value(inst.ID); v != nil {
						v.Kind = mir.ValConst
						v.Const = nil
						v.Def = nil
						v.Users = nil
					}
				}
				continue
			}
			kept = append(kept, inst)
		}
		blk.Instructions = kept
	}
	mir.RebuildValueUsers(fn)
}

func decomposeUser(fn *mir.Func, dt *domTree, analysis *RefineAnalysis) int {
	sizes := types.SizesFor("gc", "amd64")
	if dt == nil && len(fn.Blocks) > 1 {
		dt = buildDomTree(fn)
		if dt == nil || len(dt.rpo) == 0 {
			return 0
		}
	}
	type addrRange struct {
		lo, cnt int
		typ     types.Type
	}
	type candidate struct {
		alloc       *mir.Inst
		leaves      []sroaLeaf
		addrInsts   map[*mir.Inst]bool
		leafStores  []map[*mir.Inst]bool
		leafLoads   []map[*mir.Inst]bool
		storeBlocks []map[int]bool
	}
	var cands []candidate
	for _, blk := range fn.Blocks {
		for _, inst := range blk.Instructions {
			if inst.Operation != mir.OpAlloc || inst.ID == mir.NoValue {
				continue
			}
			if analysis != nil && analysis.OmittedRangeInstrs[inst] {
				continue
			}
			val := fn.Value(inst.ID)
			if val == nil || val.Type == nil || len(val.Users) == 0 {
				continue
			}
			ptr, ok := types.Unalias(val.Type).Underlying().(*types.Pointer)
			if !ok {
				continue
			}
			if !isScalar(ptr.Elem()) && !isStringType(ptr.Elem()) && !isNilableIRType(ptr.Elem()) {
				switch types.Unalias(ptr.Elem()).Underlying().(type) {
				case *types.Struct, *types.Array:
				default:
					continue
				}
				if sz := sizes.Sizeof(ptr.Elem()); sz <= 0 || sz > isa.MaxStackBytes {
					continue
				}
			}
			var leaves []sroaLeaf
			if !flattenAggregateLeaves(ptr.Elem(), sizes, &leaves) || len(leaves) == 0 || len(leaves) > maxSROALeaves {
				continue
			}
			cand := candidate{
				alloc:       inst,
				leaves:      leaves,
				addrInsts:   make(map[*mir.Inst]bool),
				leafStores:  make([]map[*mir.Inst]bool, len(leaves)),
				leafLoads:   make([]map[*mir.Inst]bool, len(leaves)),
				storeBlocks: make([]map[int]bool, len(leaves)),
			}
			for i := range leaves {
				cand.leafStores[i] = make(map[*mir.Inst]bool)
				cand.leafLoads[i] = make(map[*mir.Inst]bool)
				cand.storeBlocks[i] = make(map[int]bool)
			}
			queue := []struct {
				id mir.ValueID
				ar addrRange
			}{{id: inst.ID, ar: addrRange{lo: 0, cnt: len(leaves), typ: ptr.Elem()}}}
			eligible := true
			for len(queue) > 0 && eligible {
				cur := queue[0]
				queue = queue[1:]
				cv := fn.Value(cur.id)
				if cv == nil {
					eligible = false
					break
				}
				for _, u := range cv.Users {
					if u.Block == nil {
						eligible = false
						break
					}
					bIdx := 0
					if dt != nil {
						var ok bool
						bIdx, ok = dt.blockIdx[u.Block]
						if !ok || dt.rpoPos[bIdx] < 0 {
							eligible = false
							break
						}
					}
					switch u.Operation {
					case mir.OpChangeType:
						if len(u.Args) != 1 || u.Args[0] != cur.id || u.ID == mir.NoValue {
							eligible = false
							break
						}
						uv := fn.Value(u.ID)
						if uv == nil || uv.Type == nil {
							eligible = false
							break
						}
						p, ok := types.Unalias(uv.Type).Underlying().(*types.Pointer)
						if !ok || !types.Identical(types.Unalias(p.Elem()).Underlying(), types.Unalias(cur.ar.typ).Underlying()) {
							eligible = false
							break
						}
						cand.addrInsts[u] = true
						queue = append(queue, struct {
							id mir.ValueID
							ar addrRange
						}{id: u.ID, ar: addrRange{lo: cur.ar.lo, cnt: cur.ar.cnt, typ: p.Elem()}})
					case mir.OpFieldAddr:
						if len(u.Args) != 1 || u.Args[0] != cur.id || u.ID == mir.NoValue {
							eligible = false
							break
						}
						st, ok := types.Unalias(cur.ar.typ).Underlying().(*types.Struct)
						if !ok || u.FieldIdx < 0 || u.FieldIdx >= st.NumFields() {
							eligible = false
							break
						}
						subLo := cur.ar.lo
						for f := range u.FieldIdx {
							var tmp []sroaLeaf
							flattenAggregateLeaves(st.Field(f).Type(), sizes, &tmp)
							subLo += len(tmp)
						}
						var fLeaves []sroaLeaf
						flattenAggregateLeaves(st.Field(u.FieldIdx).Type(), sizes, &fLeaves)
						cand.addrInsts[u] = true
						queue = append(queue, struct {
							id mir.ValueID
							ar addrRange
						}{id: u.ID, ar: addrRange{lo: subLo, cnt: len(fLeaves), typ: st.Field(u.FieldIdx).Type()}})
					case mir.OpIndexAddr:
						if len(u.Args) != 2 || u.Args[0] != cur.id || u.ID == mir.NoValue {
							eligible = false
							break
						}
						arr, ok := types.Unalias(cur.ar.typ).Underlying().(*types.Array)
						if !ok {
							eligible = false
							break
						}
						idx, ok := constantInt64IR(fn, u.Args[1])
						if !ok || idx < 0 || idx >= arr.Len() {
							eligible = false
							break
						}
						elemCnt := cur.ar.cnt / int(arr.Len())
						subLo := cur.ar.lo + int(idx)*elemCnt
						cand.addrInsts[u] = true
						queue = append(queue, struct {
							id mir.ValueID
							ar addrRange
						}{id: u.ID, ar: addrRange{lo: subLo, cnt: elemCnt, typ: arr.Elem()}})
					case mir.OpStore:
						if len(u.Args) != 2 || u.Args[0] != cur.id || u.Args[1] == cur.id || cur.ar.cnt != 1 {
							eligible = false
							break
						}
						sv := fn.Value(u.Args[1])
						if sv == nil || sv.Type == nil || !mir.SameType(types.Unalias(sv.Type).Underlying(), types.Unalias(leaves[cur.ar.lo].typ).Underlying()) {
							eligible = false
							break
						}
						cand.leafStores[cur.ar.lo][u] = true
						cand.storeBlocks[cur.ar.lo][bIdx] = true
					case mir.OpUnOp:
						if u.Token != token.MUL || len(u.Args) != 1 || u.Args[0] != cur.id || u.ID == mir.NoValue || cur.ar.cnt != 1 {
							eligible = false
							break
						}
						uv := fn.Value(u.ID)
						if uv == nil || uv.Type == nil || !mir.SameType(types.Unalias(uv.Type).Underlying(), types.Unalias(leaves[cur.ar.lo].typ).Underlying()) {
							eligible = false
							break
						}
						cand.leafLoads[cur.ar.lo][u] = true
					default:
						eligible = false
					}
					if !eligible {
						break
					}
				}
			}
			if eligible {
				cands = append(cands, cand)
			}
		}
	}
	if len(cands) == 0 {
		return 0
	}
	removed := make(map[*mir.Inst]bool)
	changed := 0
	for _, cand := range cands {
		for k, leaf := range cand.leaves {
			if len(cand.leafStores[k]) == 0 && len(cand.leafLoads[k]) == 0 {
				continue
			}
			zeroID := fn.NewConst(sroaZeroConst(leaf.typ), leaf.typ)
			coerceStore := func(inst *mir.Inst, valID mir.ValueID, targetType types.Type) mir.ValueID {
				v := fn.Value(valID)
				if v == nil || v.Type == nil || types.Identical(types.Unalias(v.Type), types.Unalias(targetType)) {
					removed[inst] = true
					return valID
				}
				if v.Def != nil && v.Def.Operation == mir.OpChangeType && len(v.Def.Args) == 1 {
					if src := fn.Value(v.Def.Args[0]); src != nil && src.Type != nil && types.Identical(types.Unalias(src.Type), types.Unalias(targetType)) {
						removed[inst] = true
						return src.ID
					}
				}
				id := mir.ValueID(len(fn.Values))
				inst.ID = id
				inst.Operation = mir.OpChangeType
				inst.Token = 0
				inst.Type = targetType
				inst.Args = []mir.ValueID{valID}
				fn.Values = append(fn.Values, &mir.Value{ID: id, Kind: mir.ValInstr, Type: targetType, Function: fn, Def: inst, Pos: inst.Position})
				return id
			}
			coerceLoad := func(inst *mir.Inst, valID mir.ValueID) {
				v := fn.Value(valID)
				if v == nil || v.Type == nil || inst.Type == nil || types.Identical(types.Unalias(v.Type), types.Unalias(inst.Type)) {
					mir.ReplaceValueUses(fn, inst.ID, valID)
					removed[inst] = true
					return
				}
				inst.Operation = mir.OpChangeType
				inst.Token = 0
				inst.Args = []mir.ValueID{valID}
			}
			if dt == nil {
				cur := zeroID
				for _, inst := range fn.Blocks[0].Instructions {
					if cand.leafStores[k][inst] {
						cur = coerceStore(inst, inst.Args[1], leaf.typ)
						changed++
					} else if cand.leafLoads[k][inst] {
						coerceLoad(inst, cur)
						changed++
					}
				}
				continue
			}
			hasPhi := make(map[int]*mir.Inst)
			inWork := make(map[int]bool)
			var work []int
			for b := range cand.storeBlocks[k] {
				inWork[b] = true
				work = append(work, b)
			}
			for len(work) > 0 {
				b := work[len(work)-1]
				work = work[:len(work)-1]
				for _, f := range dt.df[b] {
					if hasPhi[f] != nil {
						continue
					}
					fBlk := fn.Blocks[f]
					phiID := mir.ValueID(len(fn.Values))
					edges := make([]mir.PhiEdge, len(fBlk.Predecessors))
					for i, p := range fBlk.Predecessors {
						edges[i] = mir.PhiEdge{Pred: p, Value: zeroID}
					}
					phi := &mir.Inst{
						ID:        phiID,
						Operation: mir.OpPhi,
						Type:      leaf.typ,
						Block:     fBlk,
						PhiEdges:  edges,
					}
					fn.Values = append(fn.Values, &mir.Value{
						ID:       phiID,
						Kind:     mir.ValInstr,
						Type:     leaf.typ,
						Function: fn,
						Def:      phi,
					})
					fBlk.Instructions = append([]*mir.Inst{phi}, fBlk.Instructions...)
					hasPhi[f] = phi
					if !inWork[f] {
						inWork[f] = true
						work = append(work, f)
					}
				}
			}
			valStack := []mir.ValueID{zeroID}
			var rename func(bIdx int)
			rename = func(bIdx int) {
				depth := len(valStack)
				blk := fn.Blocks[bIdx]
				if phi := hasPhi[bIdx]; phi != nil {
					valStack = append(valStack, phi.ID)
				}
				for _, inst := range blk.Instructions {
					if cand.leafStores[k][inst] {
						valStack = append(valStack, coerceStore(inst, inst.Args[1], leaf.typ))
						changed++
					} else if cand.leafLoads[k][inst] {
						coerceLoad(inst, valStack[len(valStack)-1])
						changed++
					}
				}
				curVal := valStack[len(valStack)-1]
				for _, succ := range blk.Successors {
					sIdx, ok := dt.blockIdx[succ]
					if !ok {
						continue
					}
					if phi := hasPhi[sIdx]; phi != nil {
						for i := range phi.PhiEdges {
							if phi.PhiEdges[i].Pred == blk {
								phi.PhiEdges[i].Value = curVal
							}
						}
					}
				}
				for _, child := range dt.children[bIdx] {
					rename(child)
				}
				valStack = valStack[:depth]
			}
			rename(dt.rpo[0])
		}
		removed[cand.alloc] = true
		changed++
		for ai := range cand.addrInsts {
			removed[ai] = true
			changed++
		}
	}
	if len(removed) > 0 {
		eraseRemovedInsts(fn, removed)
	}
	return changed
}

func decomposeBuiltin(fn *mir.Func) int {
	removed := make(map[*mir.Inst]bool)
	changed := 0
	for _, blk := range fn.Blocks {
		for _, inst := range blk.Instructions {
			if inst == nil || inst.ID == mir.NoValue {
				continue
			}
			var repl mir.ValueID
			switch inst.Operation {
			case mir.OpChangeType:
				if len(inst.Args) == 1 && inst.Type != nil {
					if src := fn.Value(inst.Args[0]); src != nil && src.IsConst() && src.Const != nil && isScalar(inst.Type) {
						repl = fn.NewConst(src.Const, inst.Type)
						replaceValueUsesIR(fn, inst.ID, repl)
						removed[inst] = true
						changed++
					}
				}
				continue
			case mir.OpCall:
				if inst.Call == nil {
					continue
				}
				bi := inst.Call.Builtin
				if bi == "append" && len(inst.Call.Args) == 2 {
					arg1 := fn.Value(inst.Call.Args[1])
					if arg1 != nil && arg1.IsConst() && arg1.Const != nil && arg1.Const.Kind() == constant.String && constant.StringVal(arg1.Const) == "" {
						if base := fn.Value(inst.Call.Args[0]); base != nil && base.Type != nil && inst.Type != nil &&
							types.Identical(types.Unalias(base.Type), types.Unalias(inst.Type)) {
							repl = base.ID
						}
					}
					if repl != mir.NoValue {
						replaceValueUsesIR(fn, inst.ID, repl)
						removed[inst] = true
						changed++
					}
					continue
				}
				if len(inst.Call.Args) != 1 {
					continue
				}
				if bi != "len" && bi != "cap" {
					continue
				}
				arg := fn.Value(inst.Call.Args[0])
				for arg != nil && arg.Def != nil && arg.Def.Operation == mir.OpChangeType && len(arg.Def.Args) == 1 {
					arg = fn.Value(arg.Def.Args[0])
				}
				if arg == nil {
					continue
				}
				switch {
				case bi == "len" && arg.IsConst() && arg.Const != nil && arg.Const.Kind() == constant.String:
					repl = fn.NewConst(constant.MakeInt64(int64(len(constant.StringVal(arg.Const)))), inst.Type)
				case arg.IsNil() && isSliceType(arg.Type):
					repl = fn.NewConst(constant.MakeInt64(0), inst.Type)
				default:
					if arr, ok := types.Unalias(arg.Type).Underlying().(*types.Array); ok {
						repl = fn.NewConst(constant.MakeInt64(arr.Len()), inst.Type)
					} else if ptr, ok := types.Unalias(arg.Type).Underlying().(*types.Pointer); ok {
						if arr, ok := types.Unalias(ptr.Elem()).Underlying().(*types.Array); ok {
							repl = fn.NewConst(constant.MakeInt64(arr.Len()), inst.Type)
						}
					}
					if repl == mir.NoValue && arg.Def != nil {
						switch arg.Def.Operation {
						case mir.OpMakeSlice:
							idx := 0
							if bi == "cap" && len(arg.Def.Args) >= 2 {
								idx = 1
							}
							if idx < len(arg.Def.Args) {
								if dv := fn.Value(arg.Def.Args[idx]); dv != nil && dv.Type != nil &&
									types.Identical(types.Unalias(dv.Type), types.Unalias(inst.Type)) {
									repl = dv.ID
								}
							}
						case mir.OpSlice:
							if len(arg.Def.Args) >= 3 {
								hiIdx := 2
								if bi == "cap" {
									hiIdx = 3
								}
								if hiIdx < len(arg.Def.Args) && arg.Def.Args[hiIdx] != mir.NoValue {
									if hi, hok := constantInt64IR(fn, arg.Def.Args[hiIdx]); hok && hi >= 0 {
										lo, lok := int64(0), true
										if arg.Def.Args[1] != mir.NoValue {
											lo, lok = constantInt64IR(fn, arg.Def.Args[1])
										}
										if lok && lo >= 0 && lo <= hi {
											repl = fn.NewConst(constant.MakeInt64(hi-lo), inst.Type)
										}
									}
								}
							}
						}
					}
				}
			case mir.OpTypeAssert:
				if !inst.CommaOk && len(inst.Args) == 1 && inst.Asserted != nil {
					if src := fn.Value(inst.Args[0]); src != nil && src.Def != nil &&
						src.Def.Operation == mir.OpMakeInterface && len(src.Def.Args) == 1 {
						if inner := fn.Value(src.Def.Args[0]); inner != nil && inner.Type != nil &&
							types.Identical(types.Unalias(inner.Type), types.Unalias(inst.Asserted)) {
							repl = inner.ID
						}
					}
				}
			case mir.OpSlice:
				if len(inst.Args) >= 1 {
					lowEmpty := len(inst.Args) < 2 || inst.Args[1] == mir.NoValue
					highEmpty := len(inst.Args) < 3 || inst.Args[2] == mir.NoValue
					maxEmpty := len(inst.Args) < 4 || inst.Args[3] == mir.NoValue
					if lowEmpty && highEmpty && maxEmpty {
						if base := fn.Value(inst.Args[0]); base != nil && base.Type != nil && inst.Type != nil &&
							types.Identical(types.Unalias(base.Type), types.Unalias(inst.Type)) {
							repl = base.ID
						}
					} else if len(inst.Args) >= 3 && inst.Type != nil {
						if base := fn.Value(inst.Args[0]); base != nil && base.IsNil() && isSliceType(base.Type) {
							isZeroOrNone := func(id mir.ValueID) bool {
								if id == mir.NoValue {
									return true
								}
								c, ok := constantInt64IR(fn, id)
								return ok && c == 0
							}
							maxOK := len(inst.Args) < 4 || isZeroOrNone(inst.Args[3])
							if isZeroOrNone(inst.Args[1]) && isZeroOrNone(inst.Args[2]) && maxOK {
								repl = base.ID
							}
						}
					}
				}
			case mir.OpConvert:
				if len(inst.Args) == 1 {
					if src := fn.Value(inst.Args[0]); src != nil && src.Type != nil && inst.Type != nil &&
						types.Identical(types.Unalias(src.Type), types.Unalias(inst.Type)) {
						repl = src.ID
					}
				}
			}
			if repl != mir.NoValue && repl != inst.ID {
				mir.ReplaceValueUses(fn, inst.ID, repl)
				removed[inst] = true
				changed++
			}
		}
	}
	if len(removed) > 0 {
		eraseRemovedInsts(fn, removed)
	}
	return changed
}

// RefineFunctionIR simplifies a single function's MIR in place and returns the
// number of simplified or eliminated instructions.
func RefineFunctionIR(fn *mir.Func, analysis *RefineAnalysis) int {
	if fn == nil || len(fn.Blocks) == 0 {
		return 0
	}
	total := 0
	for iter := 0; iter < 4; iter++ {
		changed := 0
		var dt *domTree
		if len(fn.Blocks) > 0 {
			dt = buildDomTree(fn)
		}
		changed += decomposeUser(fn, dt, analysis)
		if dt != nil {
			changed += refineGVNIR(fn, dt, analysis)
			if len(fn.Blocks) > 1 {
				changed += refineLICMIR(fn, dt, analysis)
			}
		}
		changed += refineAlgebraicAndPhiIR(fn, analysis)
		changed += refineDeadPureIR(fn, analysis)
		if changed == 0 {
			break
		}
		rebuildValueUsersIR(fn)
		total += changed
	}
	return total
}

// domTree stores immediate dominators, dominator-tree children, and dominance
// frontiers for a mir.Func using dense 0..n-1 block indices (Cooper-Harvey-Kennedy).
type domTree struct {
	blockIdx map[*mir.Block]int
	rpo      []int
	rpoPos   []int
	idom     []int
	children [][]int
	df       [][]int
}

func buildDomTree(fn *mir.Func) *domTree {
	n := len(fn.Blocks)
	dt := &domTree{
		blockIdx: make(map[*mir.Block]int, n),
		rpoPos:   make([]int, n),
		idom:     make([]int, n),
		children: make([][]int, n),
		df:       make([][]int, n),
	}
	for i, blk := range fn.Blocks {
		dt.blockIdx[blk] = i
		dt.rpoPos[i] = -1
		dt.idom[i] = -1
	}
	if n == 0 {
		return dt
	}
	// Compute RPO via iterative DFS from block 0.
	visited := make([]bool, n)
	postorder := make([]int, 0, n)
	type frame struct {
		idx  int
		next int
	}
	stack := []frame{{idx: 0, next: 0}}
	visited[0] = true
	for len(stack) > 0 {
		top := &stack[len(stack)-1]
		succs := fn.Blocks[top.idx].Successors
		if top.next < len(succs) {
			s := succs[top.next]
			top.next++
			if sIdx, ok := dt.blockIdx[s]; ok && !visited[sIdx] {
				visited[sIdx] = true
				stack = append(stack, frame{idx: sIdx, next: 0})
			}
			continue
		}
		postorder = append(postorder, top.idx)
		stack = stack[:len(stack)-1]
	}
	dt.rpo = make([]int, len(postorder))
	for i := range postorder {
		b := postorder[len(postorder)-1-i]
		dt.rpo[i] = b
		dt.rpoPos[b] = i
	}

	entry := dt.rpo[0]
	dt.idom[entry] = entry
	for changed := true; changed; {
		changed = false
		for _, b := range dt.rpo[1:] {
			newIDom := -1
			for _, p := range fn.Blocks[b].Predecessors {
				pIdx, ok := dt.blockIdx[p]
				if !ok || dt.idom[pIdx] == -1 {
					continue
				}
				if newIDom == -1 {
					newIDom = pIdx
				} else {
					newIDom = dt.intersect(pIdx, newIDom)
				}
			}
			if newIDom != -1 && dt.idom[b] != newIDom {
				dt.idom[b] = newIDom
				changed = true
			}
		}
	}
	for _, b := range dt.rpo[1:] {
		if parent := dt.idom[b]; parent >= 0 && parent != b {
			dt.children[parent] = append(dt.children[parent], b)
		}
	}
	for _, b := range dt.rpo {
		preds := fn.Blocks[b].Predecessors
		if len(preds) < 2 {
			continue
		}
		for _, p := range preds {
			runner, ok := dt.blockIdx[p]
			if !ok || dt.idom[runner] == -1 {
				continue
			}
			for runner != dt.idom[b] && runner >= 0 {
				found := false
				for _, existing := range dt.df[runner] {
					if existing == b {
						found = true
						break
					}
				}
				if !found {
					dt.df[runner] = append(dt.df[runner], b)
				}
				if dt.idom[runner] == runner {
					break
				}
				runner = dt.idom[runner]
			}
		}
	}
	return dt
}

func (dt *domTree) intersect(b1, b2 int) int {
	for b1 != b2 {
		for dt.rpoPos[b1] > dt.rpoPos[b2] {
			b1 = dt.idom[b1]
		}
		for dt.rpoPos[b2] > dt.rpoPos[b1] {
			b2 = dt.idom[b2]
		}
	}
	return b1
}

func (dt *domTree) dominates(a, b int) bool {
	if a < 0 || b < 0 || a >= len(dt.rpoPos) || b >= len(dt.rpoPos) || dt.rpoPos[a] < 0 || dt.rpoPos[b] < 0 {
		return false
	}
	for b != a {
		parent := dt.idom[b]
		if parent == b || parent < 0 {
			return false
		}
		b = parent
	}
	return true
}

// refineMultiBlockSROAIR promotes non-escaping integer mir.OpAlloc slots used
// across multiple basic blocks to SSA values with mir.OpPhi nodes at dominance
// frontiers (mem2reg).
// refineGVNIR performs dominator-scoped Global Value Numbering / CSE for pure
// scalar IR operations.
func refineGVNIR(fn *mir.Func, dt *domTree, analysis *RefineAnalysis) int {
	if fn == nil || dt == nil || len(dt.rpo) == 0 {
		return 0
	}
	type gvnKey struct {
		op   mir.Op
		tok  token.Token
		arg0 mir.ValueID
		arg1 mir.ValueID
	}
	table := make(map[gvnKey]mir.ValueID)
	removed := make(map[*mir.Inst]bool)
	changed := 0

	var visit func(bIdx int)
	visit = func(bIdx int) {
		var inserted []gvnKey
		blk := fn.Blocks[bIdx]
		for _, inst := range blk.Instructions {
			if inst.ID == mir.NoValue || (analysis != nil && analysis.OmittedRangeInstrs[inst]) {
				continue
			}
			if inst.Operation != mir.OpBinOp || len(inst.Args) != 2 {
				continue
			}
			if inst.Token == token.QUO || inst.Token == token.REM {
				continue
			}
			val := fn.Value(inst.ID)
			if val == nil || !isInteger(val.Type) {
				continue
			}
			a0, a1 := inst.Args[0], inst.Args[1]
			switch inst.Token {
			case token.ADD, token.MUL, token.AND, token.OR, token.XOR, token.EQL, token.NEQ:
				if a0 > a1 {
					a0, a1 = a1, a0
				}
			}
			key := gvnKey{op: inst.Operation, tok: inst.Token, arg0: a0, arg1: a1}
			if existing, ok := table[key]; ok {
				if ev := fn.Value(existing); ev != nil && types.Identical(types.Unalias(ev.Type), types.Unalias(val.Type)) {
					replaceValueUsesIR(fn, inst.ID, existing)
					removed[inst] = true
					changed++
					continue
				}
			} else {
				table[key] = inst.ID
				inserted = append(inserted, key)
			}
		}
		for _, child := range dt.children[bIdx] {
			visit(child)
		}
		for _, key := range inserted {
			delete(table, key)
		}
	}
	visit(dt.rpo[0])
	if changed > 0 {
		for _, blk := range fn.Blocks {
			kept := blk.Instructions[:0]
			for _, inst := range blk.Instructions {
				if !removed[inst] {
					kept = append(kept, inst)
				} else if v := fn.Value(inst.ID); v != nil {
					v.Kind, v.Const, v.Def, v.Users = mir.ValConst, nil, nil, nil
				}
			}
			blk.Instructions = kept
		}
	}
	return changed
}

// refineLICMIR hoists loop-invariant pure scalar binary expressions into a
// unique dominating preheader block.
func refineLICMIR(fn *mir.Func, dt *domTree, analysis *RefineAnalysis) int {
	if fn == nil || dt == nil || len(dt.rpo) == 0 {
		return 0
	}
	changed := 0
	for _, bIdx := range dt.rpo {
		blk := fn.Blocks[bIdx]
		for _, succ := range blk.Successors {
			hIdx, ok := dt.blockIdx[succ]
			if !ok || !dt.dominates(hIdx, bIdx) {
				continue
			}
			// Natural loop body L via reverse BFS from bIdx to hIdx.
			inLoop := make(map[int]bool)
			inLoop[hIdx] = true
			if !inLoop[bIdx] {
				inLoop[bIdx] = true
				work := []int{bIdx}
				for len(work) > 0 {
					cur := work[len(work)-1]
					work = work[:len(work)-1]
					for _, p := range fn.Blocks[cur].Predecessors {
						pIdx, ok := dt.blockIdx[p]
						if ok && !inLoop[pIdx] {
							inLoop[pIdx] = true
							work = append(work, pIdx)
						}
					}
				}
			}
			// Find a unique external preheader whose sole successor is header.
			header := fn.Blocks[hIdx]
			var preheader *mir.Block
			validPreheader := true
			for _, p := range header.Predecessors {
				pIdx, ok := dt.blockIdx[p]
				if !ok || inLoop[pIdx] {
					continue
				}
				if preheader != nil {
					validPreheader = false
					break
				}
				preheader = p
			}
			if !validPreheader || preheader == nil || len(preheader.Successors) != 1 || len(preheader.Instructions) == 0 {
				continue
			}
			// Collect values defined inside the loop.
			defInLoop := make(map[mir.ValueID]bool)
			for lIdx := range inLoop {
				for _, inst := range fn.Blocks[lIdx].Instructions {
					if inst.ID != mir.NoValue {
						defInLoop[inst.ID] = true
					}
				}
			}
			// Hoist invariant pure scalar BinOps defined in blocks dominating the latch.
			for lIdx := range inLoop {
				if !dt.dominates(lIdx, bIdx) {
					continue
				}
				lBlk := fn.Blocks[lIdx]
				kept := lBlk.Instructions[:0]
				for _, inst := range lBlk.Instructions {
					if inst.ID != mir.NoValue && inst.Operation == mir.OpBinOp && len(inst.Args) == 2 &&
						inst.Token != token.QUO && inst.Token != token.REM &&
						(analysis == nil || !analysis.OmittedRangeInstrs[inst]) {
						if val := fn.Value(inst.ID); val != nil && isInteger(val.Type) &&
							!defInLoop[inst.Args[0]] && !defInLoop[inst.Args[1]] {
							// Insert right before preheader terminator.
							termIdx := len(preheader.Instructions) - 1
							preheader.Instructions = append(preheader.Instructions, nil)
							copy(preheader.Instructions[termIdx+1:], preheader.Instructions[termIdx:])
							preheader.Instructions[termIdx] = inst
							inst.Block = preheader
							delete(defInLoop, inst.ID)
							changed++
							continue
						}
					}
					kept = append(kept, inst)
				}
				lBlk.Instructions = kept
			}
		}
	}
	return changed
}

func replaceValueUsesIR(fn *mir.Func, oldID, newID mir.ValueID) {
	mir.ReplaceValueUses(fn, oldID, newID)
}

func rebuildValueUsersIR(fn *mir.Func) { mir.RebuildValueUsers(fn) }

// refineAlgebraicAndPhiIR simplifies trivial mir.OpPhi nodes and scalar binary
// identities (x+0, x-0, x|0, x^0, x*1, x<<0, x>>0).
func refineAlgebraicAndPhiIR(fn *mir.Func, analysis *RefineAnalysis) int {
	changed := 0
	for _, block := range fn.Blocks {
		removed := make(map[*mir.Inst]bool)
		for _, inst := range block.Instructions {
			if inst.ID == mir.NoValue {
				continue
			}
			if analysis != nil {
				if inst.Operation == mir.OpPhi && analysis.IsDynamicPhiSlice != nil && analysis.IsDynamicPhiSlice(inst) {
					continue
				}
				if analysis.OmittedRangeInstrs[inst] {
					continue
				}
			}
			val := fn.Value(inst.ID)
			if val == nil {
				continue
			}
			if inst.Operation == mir.OpIndexAddr && len(inst.Args) >= 2 {
				if base := fn.Value(inst.Args[0]); base != nil && base.Def != nil && base.Def.Operation == mir.OpSlice && len(base.Def.Args) >= 1 {
					loZero := len(base.Def.Args) < 2 || base.Def.Args[1] == mir.NoValue
					if !loZero {
						if c, ok := mir.ConstantInt64(fn, base.Def.Args[1]); ok && c == 0 {
							loZero = true
						}
					}
					if loZero {
						if arrBase := fn.Value(base.Def.Args[0]); arrBase != nil && arrBase.Type != nil {
							if ptr, ok := types.Unalias(arrBase.Type).Underlying().(*types.Pointer); ok {
								if _, isArr := types.Unalias(ptr.Elem()).Underlying().(*types.Array); isArr {
									inst.Args[0] = arrBase.ID
									changed++
								}
							}
						}
					}
				}
				continue
			}
			if inst.Operation == mir.OpChangeType && len(inst.Args) == 1 {
				if src := fn.Value(inst.Args[0]); src != nil {
					if src.IsConst() && src.Const == nil && isNilableIRType(val.Type) {
						cid := fn.NewConst(nil, val.Type)
						replaceValueUsesIR(fn, inst.ID, cid)
						removed[inst] = true
						changed++
						continue
					}
					if src.Def != nil && src.Def.Operation == mir.OpChangeType && len(src.Def.Args) == 1 {
						if orig := fn.Value(src.Def.Args[0]); orig != nil && orig.Type != nil && val.Type != nil && mir.SameType(types.Unalias(orig.Type), types.Unalias(val.Type)) {
							replaceValueUsesIR(fn, inst.ID, orig.ID)
							removed[inst] = true
							changed++
							continue
						}
					}
				}
			}
			if !isScalar(val.Type) && inst.Operation != mir.OpPhi {
				continue
			}
			switch inst.Operation {
			case mir.OpPhi:
				if len(inst.PhiEdges) == 0 {
					continue
				}
				var unique mir.ValueID
				trivial := true
				for _, edge := range inst.PhiEdges {
					if edge.Value == inst.ID {
						continue
					}
					if edge.Value == mir.NoValue {
						trivial = false
						break
					}
					if unique == mir.NoValue {
						unique = edge.Value
					} else if unique != edge.Value {
						trivial = false
						break
					}
				}
				if trivial && unique != mir.NoValue {
					if uv := fn.Value(unique); uv != nil && mir.SameType(types.Unalias(uv.Type), types.Unalias(val.Type)) {
						replaceValueUsesIR(fn, inst.ID, unique)
						removed[inst] = true
						changed++
					}
				}
			case mir.OpCall:
				if inst.Call != nil && inst.Call.Builtin == "len" && len(inst.Call.Args) == 1 && isInteger(val.Type) {
					if n, ok := staticConstSeqLenIR(fn, inst.Call.Args[0]); ok {
						cid := fn.NewConst(constant.MakeInt64(n), val.Type)
						replaceValueUsesIR(fn, inst.ID, cid)
						removed[inst] = true
						changed++
					}
				}
			case mir.OpBinOp:
				if len(inst.Args) != 2 {
					continue
				}
				lhs, rhs := fn.Value(inst.Args[0]), fn.Value(inst.Args[1])
				if lhs == nil || rhs == nil {
					continue
				}
				if lhs.IsConst() && rhs.IsConst() && lhs.Const == nil && rhs.Const == nil && isBool(val.Type) {
					var res bool
					var ok bool
					switch inst.Token {
					case token.EQL:
						res, ok = true, true
					case token.NEQ:
						res, ok = false, true
					}
					if ok {
						cid := fn.NewConst(constant.MakeBool(res), val.Type)
						replaceValueUsesIR(fn, inst.ID, cid)
						removed[inst] = true
						changed++
						continue
					}
				}
				if lhs.IsConst() && rhs.IsConst() && lhs.Const != nil && rhs.Const != nil &&
					lhs.Const.Kind() == constant.String && rhs.Const.Kind() == constant.String && isBool(val.Type) {
					ls, rs := constant.StringVal(lhs.Const), constant.StringVal(rhs.Const)
					var res bool
					var ok bool
					switch inst.Token {
					case token.EQL:
						res, ok = ls == rs, true
					case token.NEQ:
						res, ok = ls != rs, true
					case token.LSS:
						res, ok = ls < rs, true
					case token.LEQ:
						res, ok = ls <= rs, true
					case token.GTR:
						res, ok = ls > rs, true
					case token.GEQ:
						res, ok = ls >= rs, true
					}
					if ok {
						cid := fn.NewConst(constant.MakeBool(res), val.Type)
						replaceValueUsesIR(fn, inst.ID, cid)
						removed[inst] = true
						changed++
						continue
					}
				}
				if lhs.IsConst() && rhs.IsConst() && lhs.Const != nil && rhs.Const != nil &&
					lhs.Const.Kind() == constant.Bool && rhs.Const.Kind() == constant.Bool && isBool(val.Type) {
					lb, rb := constant.BoolVal(lhs.Const), constant.BoolVal(rhs.Const)
					var res bool
					var ok bool
					switch inst.Token {
					case token.EQL:
						res, ok = lb == rb, true
					case token.NEQ:
						res, ok = lb != rb, true
					}
					if ok {
						cid := fn.NewConst(constant.MakeBool(res), val.Type)
						replaceValueUsesIR(fn, inst.ID, cid)
						removed[inst] = true
						changed++
						continue
					}
				}
				if lhs.IsConst() && rhs.IsConst() && lhs.Const != nil && rhs.Const != nil &&
					lhs.Const.Kind() == constant.Int && rhs.Const.Kind() == constant.Int {
					if lv, okL := constant.Int64Val(lhs.Const); okL {
						if rv, okR := constant.Int64Val(rhs.Const); okR {
							if isInteger(val.Type) {
								var res int64
								var ok bool
								switch inst.Token {
								case token.ADD:
									res, ok = lv+rv, true
								case token.SUB:
									res, ok = lv-rv, true
								case token.MUL:
									res, ok = lv*rv, true
								case token.AND:
									res, ok = lv&rv, true
								case token.OR:
									res, ok = lv|rv, true
								case token.XOR:
									res, ok = lv^rv, true
								case token.SHL:
									if rv >= 0 && rv < 64 {
										res, ok = lv<<uint(rv), true
									}
								case token.SHR:
									if rv >= 0 && rv < 64 {
										res, ok = lv>>uint(rv), true
									}
								}
								if ok {
									cid := fn.NewConst(constant.MakeInt64(res), val.Type)
									replaceValueUsesIR(fn, inst.ID, cid)
									removed[inst] = true
									changed++
									continue
								}
							} else if isBool(val.Type) {
								var res bool
								var ok bool
								switch inst.Token {
								case token.EQL:
									res, ok = lv == rv, true
								case token.NEQ:
									res, ok = lv != rv, true
								case token.LSS:
									res, ok = lv < rv, true
								case token.LEQ:
									res, ok = lv <= rv, true
								case token.GTR:
									res, ok = lv > rv, true
								case token.GEQ:
									res, ok = lv >= rv, true
								}
								if ok {
									cid := fn.NewConst(constant.MakeBool(res), val.Type)
									replaceValueUsesIR(fn, inst.ID, cid)
									removed[inst] = true
									changed++
									continue
								}
							}
						}
					}
				}
				if !isInteger(val.Type) {
					continue
				}
				if rep := simplifyScalarBinOpIR(inst.Token, lhs, rhs, val.Type); rep != mir.NoValue {
					replaceValueUsesIR(fn, inst.ID, rep)
					removed[inst] = true
					changed++
				}
			}
		}
		if len(removed) > 0 {
			kept := block.Instructions[:0]
			for _, inst := range block.Instructions {
				if !removed[inst] {
					kept = append(kept, inst)
				} else if v := fn.Value(inst.ID); v != nil {
					v.Kind, v.Const, v.Def, v.Users = mir.ValConst, nil, nil, nil
				}
			}
			block.Instructions = kept
		}
	}
	return changed
}

func simplifyScalarBinOpIR(op token.Token, lhs, rhs *mir.Value, resultType types.Type) mir.ValueID {
	sameType := func(v *mir.Value) bool {
		return v != nil && v.Type != nil && types.Identical(types.Unalias(v.Type), types.Unalias(resultType))
	}
	if rhs.IsConst() && rhs.Const != nil && rhs.Const.Kind() == constant.Int && sameType(lhs) {
		if rv, ok := constant.Int64Val(rhs.Const); ok {
			switch op {
			case token.ADD, token.SUB, token.OR, token.XOR, token.SHL, token.SHR:
				if rv == 0 {
					return lhs.ID
				}
			case token.MUL, token.QUO:
				if rv == 1 {
					return lhs.ID
				}
			}
		}
	}
	if lhs.IsConst() && lhs.Const != nil && lhs.Const.Kind() == constant.Int && sameType(rhs) {
		if lv, ok := constant.Int64Val(lhs.Const); ok {
			switch op {
			case token.ADD, token.OR, token.XOR:
				if lv == 0 {
					return rhs.ID
				}
			case token.MUL:
				if lv == 1 {
					return rhs.ID
				}
			}
		}
	}
	return mir.NoValue
}

// refineDeadPureIR removes pure scalar SSA instructions with zero users.
func refineDeadPureIR(fn *mir.Func, analysis *RefineAnalysis) int {
	changed := 0
	for _, block := range fn.Blocks {
		kept := block.Instructions[:0]
		for _, inst := range block.Instructions {
			if inst.ID != mir.NoValue && (analysis == nil || !analysis.OmittedRangeInstrs[inst]) {
				v := fn.Value(inst.ID)
				if v != nil && len(v.Users) == 0 && isScalar(v.Type) {
					switch inst.Operation {
					case mir.OpBinOp:
						if inst.Token != token.QUO && inst.Token != token.REM {
							v.Kind, v.Const, v.Def, v.Users = mir.ValConst, nil, nil, nil
							changed++
							continue
						}
					case mir.OpUnOp:
						if inst.Token != token.MUL && inst.Token != token.ARROW {
							v.Kind, v.Const, v.Def, v.Users = mir.ValConst, nil, nil, nil
							changed++
							continue
						}
					}
				}
			}
			kept = append(kept, inst)
		}
		block.Instructions = kept
	}
	return changed
}

// estimateFunctionStackIR conservatively estimates local stack bytes required
// by fn so subprogram inlining enforces the 384-byte combined ceiling (leaving
// 128 B headroom under Linux's 512-byte limit).
func estimateFunctionStackIR(fn *mir.Func, sizes types.Sizes) int {
	if fn == nil || sizes == nil {
		return 0
	}
	total := 32 // callee-saved / ABI frame headroom
	for _, blk := range fn.Blocks {
		total += len(blk.Instructions) * 2 // conservative spill headroom
		for _, inst := range blk.Instructions {
			switch inst.Operation {
			case mir.OpAlloc:
				if inst.Type != nil {
					if ptr, ok := types.Unalias(inst.Type).Underlying().(*types.Pointer); ok {
						if sz := int(sizes.Sizeof(ptr.Elem())); sz > 0 {
							total += alignTo(sz, 8)
						}
					}
				}
			case mir.OpLookup, mir.OpMapUpdate:
				if len(inst.Args) >= 1 {
					if mv := fn.Value(inst.Args[0]); mv != nil && mv.Type != nil {
						if mt, ok := types.Unalias(mv.Type).Underlying().(*types.Map); ok {
							total += alignTo(int(sizes.Sizeof(mt.Key())), 8) + alignTo(int(sizes.Sizeof(mt.Elem())), 8)
						}
					}
				}
			case mir.OpSelect:
				if inst.Select != nil {
					for _, st := range inst.Select.States {
						if ch := fn.Value(st.Chan); ch != nil && ch.Type != nil {
							if ct, ok := types.Unalias(ch.Type).Underlying().(*types.Chan); ok {
								total += alignTo(int(sizes.Sizeof(ct.Elem())), 8)
							}
						}
					}
				}
			case mir.OpCall:
				if inst.Type != nil {
					if sz := int(sizes.Sizeof(inst.Type)); sz > 8 {
						total += alignTo(sz, 8)
					}
				}
			}
		}
	}
	return total
}

func functionIRInsnCount(fn *mir.Func) int {
	if fn == nil {
		return 0
	}
	n := 0
	for _, blk := range fn.Blocks {
		n += len(blk.Instructions)
	}
	return n
}

func maxOtherCalleeStackIR(caller, skip *mir.Func, sizes types.Sizes) int {
	if caller == nil {
		return 0
	}
	maxStack := 0
	for _, blk := range caller.Blocks {
		for _, inst := range blk.Instructions {
			if inst.Operation != mir.OpCall || inst.Call == nil || inst.Call.StaticCallee == nil {
				continue
			}
			other := inst.Call.StaticCallee
			if other == caller || other == skip {
				continue
			}
			if s := estimateFunctionStackIR(other, sizes); s > maxStack {
				maxStack = s
			}
		}
	}
	return maxStack
}

// canInlineCalleeIR decides whether callee is eligible for inlining into
// caller under size, recursion, and combined-stack budgets.
func isKernelProjectionFieldAddrIR(fn *mir.Func, id mir.ValueID) bool {
	if fn == nil || id == mir.NoValue {
		return false
	}
	v := fn.Value(id)
	if v == nil || v.Def == nil || v.Def.Operation != mir.OpFieldAddr || len(v.Def.Args) != 1 {
		return false
	}
	base := fn.Value(v.Def.Args[0])
	if base == nil {
		return false
	}
	ptr, ok := types.Unalias(base.Type).Underlying().(*types.Pointer)
	if !ok {
		return false
	}
	st, ok := types.Unalias(ptr.Elem()).Underlying().(*types.Struct)
	if !ok {
		return false
	}
	for i := range st.NumFields() {
		if named, ok := types.Unalias(st.Field(i).Type()).(*types.Named); ok &&
			named.Obj() != nil && named.Obj().Name() == "KernelType" {
			return true
		}
	}
	return false
}

func isSlogAttrConstructorCallIR(call *mir.CallCommon) bool {
	if call == nil {
		return false
	}
	if IsSlogAttrConstructorIR(call.ExternalFunction()) {
		return true
	}
	if call.StaticCallee != nil && call.StaticCallee.PkgPath == "log/slog" {
		switch call.StaticCallee.Name {
		case "String", "Int", "Int64", "Uint64", "Float64", "Bool", "Time", "Duration", "Any", "Group", "GroupAttrs",
			"StringValue", "IntValue", "Int64Value", "Uint64Value", "Float64Value", "BoolValue", "TimeValue", "DurationValue", "AnyValue", "GroupValue":
			return true
		}
	}
	return false
}

func callFeedsExactSlogIR(fn *mir.Func, call *mir.Inst) bool {
	if fn == nil || call == nil || call.ID == mir.NoValue {
		return false
	}
	seen := make(map[mir.ValueID]bool)
	var walk func(id mir.ValueID, depth int) bool
	walk = func(id mir.ValueID, depth int) bool {
		if id == mir.NoValue || depth > 8 || seen[id] {
			return false
		}
		seen[id] = true
		v := fn.Value(id)
		if v == nil {
			return false
		}
		for _, u := range v.Users {
			switch u.Operation {
			case mir.OpCall:
				if u.Call != nil {
					if _, ok := ResolveSlogOperationIR(u.Call.ExternalFunction()); ok {
						return true
					}
					if IsSlogAttrConstructorIR(u.Call.ExternalFunction()) && u.ID != mir.NoValue {
						if walk(u.ID, depth+1) {
							return true
						}
					}
				}
			case mir.OpMakeInterface, mir.OpSlice, mir.OpChangeType:
				if u.ID != mir.NoValue && walk(u.ID, depth+1) {
					return true
				}
			case mir.OpStore:
				if len(u.Args) == 2 && u.Args[1] == id {
					dst := fn.Value(u.Args[0])
					if dst != nil && dst.Def != nil && dst.Def.Operation == mir.OpIndexAddr && len(dst.Def.Args) >= 1 {
						if walk(dst.Def.Args[0], depth+1) {
							return true
						}
					}
				}
			}
		}
		return false
	}
	return walk(call.ID, 0)
}

func isRecoverOnlyDeferClosureIR(fn *mir.Func) bool {
	if fn == nil || len(fn.Blocks) == 0 {
		return false
	}
	b0 := fn.Blocks[0]
	if b0 == nil || len(b0.Instructions) == 0 {
		return false
	}
	var recID mir.ValueID
	term := b0.Instructions[len(b0.Instructions)-1]
	if term.Operation != mir.OpIf || len(term.Args) != 1 || len(term.Targets) != 2 {
		return false
	}
	for _, inst := range b0.Instructions[:len(b0.Instructions)-1] {
		switch inst.Operation {
		case mir.OpCall:
			if inst.Call != nil && inst.Call.Builtin == "recover" && inst.ID != mir.NoValue {
				recID = inst.ID
				continue
			}
			return false
		case mir.OpBinOp, mir.OpChangeType, mir.OpPhi:
		default:
			return false
		}
	}
	if recID == mir.NoValue {
		return false
	}
	cond := fn.Value(term.Args[0])
	if cond == nil || cond.Def == nil || cond.Def.Operation != mir.OpBinOp || len(cond.Def.Args) != 2 {
		return false
	}
	if cond.Def.Token != token.NEQ && cond.Def.Token != token.EQL {
		return false
	}
	a0, a1 := fn.Value(cond.Def.Args[0]), fn.Value(cond.Def.Args[1])
	isRecVsNil := (cond.Def.Args[0] == recID && a1 != nil && a1.IsNil()) ||
		(cond.Def.Args[1] == recID && a0 != nil && a0.IsNil())
	if !isRecVsNil {
		return false
	}
	nilTarget := term.Targets[1] // for r != nil, false branch is r == nil
	if cond.Def.Token == token.EQL {
		nilTarget = term.Targets[0] // for r == nil, true branch is r == nil
	}
	// Verify nilTarget reaches an empty OpReturn with zero side effects.
	cur := nilTarget
	for steps := 0; cur != nil && steps < 8; steps++ {
		for _, inst := range cur.Instructions {
			switch inst.Operation {
			case mir.OpReturn:
				return len(inst.Args) == 0
			case mir.OpJump:
				if len(inst.Targets) != 1 {
					return false
				}
				cur = inst.Targets[0]
			case mir.OpPhi:
			default:
				return false
			}
		}
	}
	return false
}

func isRecoverOnlyDeferCalleeIR(callee *mir.Func) bool {
	if callee == nil || len(callee.Blocks) == 0 {
		return false
	}
	foundDefer := false
	for _, blk := range callee.Blocks {
		if blk == nil || blk == callee.Recover {
			continue
		}
		for _, inst := range blk.Instructions {
			if inst == nil || inst.Operation != mir.OpDefer || inst.Call == nil {
				continue
			}
			var closureFn *mir.Func
			if inst.Call.StaticCallee != nil {
				closureFn = inst.Call.StaticCallee
			} else if fv := callee.Value(inst.Call.Value); fv != nil {
				if fv.Kind == mir.ValFunc && fv.Callee != nil {
					closureFn = fv.Callee
				} else if fv.Def != nil && fv.Def.Operation == mir.OpMakeClosure && len(fv.Def.Args) >= 1 {
					if fnVal := callee.Value(fv.Def.Args[0]); fnVal != nil && fnVal.Kind == mir.ValFunc {
						closureFn = fnVal.Callee
					}
				}
			}
			if !isRecoverOnlyDeferClosureIR(closureFn) {
				return false
			}
			foundDefer = true
		}
	}
	return foundDefer
}

func canInlineCalleeIR(module *mir.Module, caller, callee *mir.Func, call *mir.Inst, callSiteCount int, recursive bool, sizes types.Sizes, hooks InlineHooks) bool {
	if caller == nil || callee == nil || caller == callee {
		return false
	}
	if recursive {
		// Allow 1-level peeling of non-root recursive stdlib helpers into
		// module.Entry so concrete interface/struct arguments can fold and
		// prune the recursive arm (e.g. handleState.appendAttr on non-group Attrs).
		isEntryNonRootPeel := module != nil && module.Entry != nil && caller.PkgPath == module.Entry.PkgPath && callee != module.Entry &&
			callee.PkgPath != module.Entry.PkgPath && calleeNeedsProvenanceInlineIR(module, caller, callee, call, sizes, hooks)
		if !isEntryNonRootPeel {
			return false
		}
	}
	if module != nil && module.Entry != nil && caller != module.Entry && caller.PkgPath != module.Entry.PkgPath {
		// Avoid bloating unspecialized non-root stdlib helpers with recover
		// frames or large callees before they inline top-down into module.Entry.
		hasNonScalarSliceParam := false
		for _, pID := range callee.Params {
			if pv := callee.Value(pID); pv != nil && pv.Type != nil {
				if sl, ok := types.Unalias(pv.Type).Underlying().(*types.Slice); ok && !isScalar(sl.Elem()) {
					hasNonScalarSliceParam = true
					break
				}
			}
		}
		if caller.Recover != nil || isRecoverOnlyDeferCalleeIR(caller) || (!hasNonScalarSliceParam && functionIRInsnCount(callee) > 64 && functionIRInsnCount(caller) > 64) {
			return false
		}
	}
	if call != nil && call.Call != nil {
		if isSlogAttrConstructorCallIR(call.Call) && callFeedsExactSlogIR(caller, call) {
			return false
		}
		if callee.Signature != nil && callee.Signature.Recv() != nil && len(call.Call.Args) >= 1 {
			if _, isPtrRecv := types.Unalias(callee.Signature.Recv().Type()).Underlying().(*types.Pointer); isPtrRecv {
				if recvVal := caller.Value(call.Call.Args[0]); recvVal != nil && recvVal.IsNil() {
					return false
				}
			}
		}
		for _, argID := range call.Call.Args {
			if isKernelProjectionFieldAddrIR(caller, argID) {
				return false
			}
		}
	}
	insns := functionIRInsnCount(callee)
	if insns == 0 {
		return false
	}
	// Unconditional micro-inlining (<= 32 IR ops, 0 allocs) bypasses caller
	// size caps strictly for non-ABI callees (e.g. empty !windows
	// filepathlite.postClean(out *lazybuf), (*strings.Builder).Cap).
	if (calleeNeedsMandatoryNonABIInlineIR(module, caller, callee, call, sizes) || calleeNeedsProvenanceInlineIR(module, caller, callee, call, sizes, hooks)) &&
		isMicroInlineCalleeIR(module, caller, callee, call) {
		return true
	}
	maxCallerOps := maxInlineCallerOps
	if module != nil && module.Entry != nil && caller.PkgPath == module.Entry.PkgPath {
		maxCallerOps = maxInlineCallerOps * 2
		if insns <= maxMicroInlineCalleeOps {
			maxCallerOps = maxInlineCallerOps * 4
		}
	}
	if functionIRInsnCount(caller) > maxCallerOps {
		return false
	}
	// Tiny zero-alloc, call-free, phi-free leaf helpers (for example
	// utf8.RuneStart and utf8.ValidRune) save a 32-byte BPF subprogram
	// frame and caller-saved spills when inlined.
	if isPureLeafMicroCalleeIR(module, caller, callee, call) {
		return true
	}
	if calleeNeedsMandatoryNonABIInlineIR(module, caller, callee, call, sizes) {
		if insns > maxMandatoryNonABIInlineOps {
			return false
		}
		if calleeReturnsFuncIR(callee) || module == nil || module.Entry == nil || callee.PkgPath != module.Entry.PkgPath ||
			(callee.Signature != nil && callee.Signature.Results().Len() == 1 && isStructContainingInterfaceIR(callee.Signature.Results().At(0).Type())) {
			return true
		}
	}
	if calleeNeedsProvenanceInlineIR(module, caller, callee, call, sizes, hooks) {
		if insns > maxProvenanceInlineCalleeOps {
			return false
		}
		// Non-root callees that cannot cross the BPF subprogram ABI must be
		// inlined; post-inline scratchpad promotion moves large allocs off stack.
		// Zero-stack root callees (such as local packet/buffer writers) also
		// add no stack pressure and must inline so local structs can SROA.
		if module == nil || module.Entry == nil || callee.PkgPath != module.Entry.PkgPath || calleeHasLocalStructReceiverIR(module, caller, callee, call) {
			return true
		}
	} else if insns > 24 && !(callSiteCount == 1 && insns <= 48) && !(isByteSliceLeafCalleeIR(callee) && insns <= 64) {
		return false
	}
	maxStack := isa.MaxStackBytes
	if hooks.Target != nil && hooks.Target.MaxStackBytes > 0 {
		maxStack = int(hooks.Target.MaxStackBytes)
	}
	budget := maxStack - 128
	if budget < 128 {
		budget = maxStack
	}
	if caller.PkgPath == callee.PkgPath {
		budget -= maxOtherCalleeStackIR(caller, callee, sizes)
	}
	return estimateFunctionStackIR(caller, sizes)+estimateFunctionStackIR(callee, sizes) <= budget
}

// isMicroInlineCalleeIR reports whether callee is an empty function or tiny
// pure helper (<= 32 IR ops, no local allocations or side-effecting runtime
// operations) that should always inline regardless of caller size.
func isMicroInlineCalleeIR(module *mir.Module, caller, callee *mir.Func, call *mir.Inst) bool {
	if callee == nil || len(callee.Blocks) == 0 || callee.Recover != nil || len(callee.FreeVars) != 0 {
		return false
	}
	if hasNoInlineDirectiveIR(callee) || len(callee.BoundedRecursionIR) != 0 {
		return false
	}
	if callee.Synthetic != "" && len(callee.TypeArgs) == 0 && (len(callee.Blocks) != 1 || functionIRInsnCount(callee) > 4) {
		return false
	}
	if functionIRInsnCount(callee) > maxMicroInlineCalleeOps {
		return false
	}
	// Preserve root-package non-error interface helpers (TestStdlibFNV) and
	// ruraq.dev / spinlock boundaries.
	isRoot := module != nil && module.Entry != nil && callee.PkgPath == module.Entry.PkgPath
	if callee.Signature != nil {
		res := callee.Signature.Results()
		if res.Len() > 1 {
			return false
		}
		if res.Len() == 1 {
			rt := types.Unalias(res.At(0).Type())
			if isRoot && mir.IsInterfaceType(rt) && !isErrorType(rt) {
				return false
			}
			if !isInlineSafeReturnTypeIR(rt) {
				return false
			}
		}
	}
	for _, pID := range callee.Params {
		pv := callee.Value(pID)
		if pv == nil || !isInlineSafeParamTypeIR(pv.Type) {
			return false
		}
	}
	hasReturn := false
	for _, blk := range callee.Blocks {
		if blk == nil {
			continue
		}
		for _, inst := range blk.Instructions {
			if inst == nil {
				continue
			}
			switch inst.Operation {
			case mir.OpAlloc, mir.OpMakeSlice, mir.OpMakeMap, mir.OpMakeChan, mir.OpMakeClosure, mir.OpDefer, mir.OpGo, mir.OpPanic, mir.OpRunDefers:
				return false
			case mir.OpReturn:
				hasReturn = true
			case mir.OpCall:
				if inst.Call == nil || inst.Call.IsInvoke || inst.Call.Builtin == "recover" {
					return false
				}
			}
		}
	}
	return hasReturn
}

// isPureLeafMicroCalleeIR reports whether callee is a tiny, zero-allocation,
// call-free, phi-free standard-library boolean leaf predicate (<= 24 IR ops).
// Inlining such stdlib leaves eliminates a BPF subprogram call frame (32+ bytes
// in the Linux verifier) without altering user-package call structure or
// interfering with integer peephole patterns.
func isPureLeafMicroCalleeIR(module *mir.Module, caller, callee *mir.Func, call *mir.Inst) bool {
	if caller == nil || callee == nil || caller.PkgPath == callee.PkgPath || !isStdlibPackagePath(callee.PkgPath) {
		return false
	}
	if callee.Signature == nil || callee.Signature.Results().Len() != 1 {
		return false
	}
	resType := callee.Signature.Results().At(0).Type()
	if !mir.IsBool(resType) && (!isScalar(resType) || functionIRInsnCount(callee) > 6) {
		return false
	}
	if !isMicroInlineCalleeIR(module, caller, callee, call) {
		return false
	}
	if functionIRInsnCount(callee) > 24 {
		return false
	}
	for _, blk := range callee.Blocks {
		if blk == nil {
			continue
		}
		for _, inst := range blk.Instructions {
			if inst == nil {
				continue
			}
			switch inst.Operation {
			case mir.OpCall, mir.OpLookup, mir.OpMapUpdate, mir.OpSelect, mir.OpSend, mir.OpStore:
				return false
			}
		}
	}
	return true
}

func isStdlibPackagePath(pkgPath string) bool {
	if pkgPath == "" || pkgPath == "main" {
		return false
	}
	first, _, _ := strings.Cut(pkgPath, "/")
	return !strings.Contains(first, ".")
}

// calleeReturnsFuncIR reports whether callee returns a function value
// (such as iter.Seq / iter.Seq2 producers) that cannot cross the BPF ABI.
func calleeReturnsFuncIR(callee *mir.Func) bool {
	if callee == nil || callee.Signature == nil {
		return false
	}
	res := callee.Signature.Results()
	for i := range res.Len() {
		if _, ok := types.Unalias(res.At(i).Type()).Underlying().(*types.Signature); ok {
			return true
		}
	}
	return false
}

// calleeHasSliceStructPointerParamIR reports whether callee takes a pointer to
// a struct containing slice, string, or self-pointer fields (e.g. *strings.Builder,
// *bytes.Buffer, *lazybuf).
func calleeHasSliceStructPointerParamIR(callee *mir.Func) bool {
	if callee == nil {
		return false
	}
	for _, pID := range callee.Params {
		pv := callee.Value(pID)
		if pv == nil || pv.Type == nil {
			continue
		}
		ptr, ok := types.Unalias(pv.Type).Underlying().(*types.Pointer)
		if !ok {
			continue
		}
		st, ok := types.Unalias(ptr.Elem()).Underlying().(*types.Struct)
		if !ok {
			continue
		}
		for i := range st.NumFields() {
			ft := types.Unalias(st.Field(i).Type()).Underlying()
			switch ft.(type) {
			case *types.Slice, *types.Pointer:
				return true
			case *types.Basic:
				if isStringType(ft) {
					return true
				}
			}
		}
	}
	return false
}

// calleeNeedsMandatoryNonABIInlineIR identifies callees whose signature cannot
// cross the BPF subprogram ABI (func returns, non-root pointer-to-slice-struct
// receivers, slice returns, multi-word struct returns, or MakeClosure adapters).
func isStructContainingInterfaceIR(typ types.Type) bool {
	if typ == nil {
		return false
	}
	seen := make(map[types.Type]bool)
	var walk func(t types.Type, inStruct bool) bool
	walk = func(t types.Type, inStruct bool) bool {
		if t == nil {
			return false
		}
		t = types.Unalias(t)
		if seen[t] {
			return false
		}
		seen[t] = true
		switch u := t.Underlying().(type) {
		case *types.Interface:
			return inStruct
		case *types.Struct:
			for i := range u.NumFields() {
				if walk(u.Field(i).Type(), true) {
					return true
				}
			}
		case *types.Array:
			return walk(u.Elem(), inStruct)
		}
		return false
	}
	return walk(typ, false)
}

func calleeNeedsMandatoryNonABIInlineIR(module *mir.Module, caller, callee *mir.Func, call *mir.Inst, sizes types.Sizes) bool {
	if caller == nil || callee == nil {
		return false
	}
	if calleeReturnsFuncIR(callee) {
		return true
	}
	nonRoot := module != nil && module.Entry != nil && callee.PkgPath != module.Entry.PkgPath
	if !nonRoot {
		if callee.Signature != nil {
			res := callee.Signature.Results()
			for i := range res.Len() {
				if isStructContainingInterfaceIR(res.At(i).Type()) {
					return true
				}
			}
		}
		return false
	}
	if calleeHasSliceStructPointerParamIR(callee) {
		return true
	}
	if calleeHasStaticFuncArgIR(caller, callee, call) {
		return true
	}
	if callee.Signature != nil {
		res := callee.Signature.Results()
		for i := range res.Len() {
			rt := res.At(i).Type()
			if _, ok := types.Unalias(rt).Underlying().(*types.Slice); ok || isStringType(rt) {
				return true
			}
			if isMultiWordStructTypeIR(rt, sizes) {
				return true
			}
		}
	}
	return false
}

func calleeHasStaticFuncArgIR(caller, callee *mir.Func, call *mir.Inst) bool {
	if caller == nil || callee == nil || call == nil || call.Call == nil || len(call.Call.Args) != len(callee.Params) {
		return false
	}
	for i, pID := range callee.Params {
		pv := callee.Value(pID)
		if pv == nil || pv.Type == nil {
			continue
		}
		if _, isSig := types.Unalias(pv.Type).Underlying().(*types.Signature); !isSig {
			continue
		}
		if _, _, ok := resolveStaticFuncArgIR(caller, call.Call.Args[i]); ok {
			return true
		}
	}
	return false
}

// isConstructorCalleeIR reports whether callee is a constructor returning
// a concrete pointer-to-struct or a non-error interface (such as hash.Hash)
// whose result does not escape caller via return. Inlining constructors keeps
// the allocated struct on the caller's stack and exposes its concrete type to
// interface devirtualization.
func isConstructorCalleeIR(module *mir.Module, caller, callee *mir.Func, call *mir.Inst) bool {
	if caller == nil || callee == nil || call == nil || callee.Signature == nil ||
		len(callee.Blocks) == 0 || callee.Recover != nil || len(callee.FreeVars) != 0 {
		return false
	}
	res := callee.Signature.Results()
	nonRoot := module != nil && module.Entry != nil && callee.PkgPath != module.Entry.PkgPath
	maxOps := 64
	if nonRoot {
		maxOps = maxProvenanceInlineCalleeOps
	}
	if res.Len() != 1 || functionIRInsnCount(callee) > maxOps {
		return false
	}
	rt := types.Unalias(res.At(0).Type())
	isNonErrorIface := mir.IsInterfaceType(rt) && !isErrorType(rt)
	if isNonErrorIface && module != nil && module.Entry != nil && callee.PkgPath == module.Entry.PkgPath {
		return false
	}
	isStructPtr := false
	if ptr, ok := rt.Underlying().(*types.Pointer); ok {
		if _, ok := types.Unalias(ptr.Elem()).Underlying().(*types.Struct); ok {
			isStructPtr = true
		}
	}
	_, isStructVal := rt.Underlying().(*types.Struct)
	isSmallNonRootStructVal := (nonRoot || isStructContainingInterfaceIR(rt)) && module != nil && module.Entry != nil && caller.PkgPath == module.Entry.PkgPath && isStructVal && functionIRInsnCount(callee) <= 32
	if !isNonErrorIface && !isStructPtr && !isSmallNonRootStructVal {
		return false
	}
	if isStructPtr && !calleeReturnsLocalBackingIR(callee) {
		return false
	}
	// Never inline a pointer constructor if the caller immediately returns the
	// pointer (preserves local-stack escape diagnostics).
	if isStructPtr && call.ID != mir.NoValue {
		if cv := caller.Value(call.ID); cv != nil {
			for _, u := range cv.Users {
				if u != nil && u.Operation == mir.OpReturn {
					return false
				}
			}
		}
	}
	return true
}

func isMultiWordStructTypeIR(typ types.Type, sizes types.Sizes) bool {
	if typ == nil {
		return false
	}
	st, ok := types.Unalias(typ).Underlying().(*types.Struct)
	if !ok {
		return false
	}
	if sizes != nil && sizes.Sizeof(st) > 8 {
		return true
	}
	return st.NumFields() > 1
}

func scalarizedTypeWordsIR(typ types.Type, sizes types.Sizes) int {
	if typ == nil {
		return 1
	}
	switch u := types.Unalias(typ).Underlying().(type) {
	case *types.Basic:
		if u.Info()&types.IsString != 0 {
			return 2
		}
		return 1
	case *types.Slice:
		return 3
	case *types.Pointer, *types.Signature, *types.Chan, *types.Map:
		return 1
	case *types.Interface:
		return 2
	case *types.Struct, *types.Array:
		if sizes != nil {
			if sz := sizes.Sizeof(u); sz > 0 {
				return int((sz + 7) / 8)
			}
			return 0
		}
		return 2
	default:
		return 1
	}
}

func scalarizedParamWordsIR(fn *mir.Func, sizes types.Sizes) int {
	if fn == nil {
		return 0
	}
	words := 0
	for _, pID := range fn.Params {
		if pv := fn.Value(pID); pv != nil && pv.Type != nil {
			words += scalarizedTypeWordsIR(pv.Type, sizes)
		}
	}
	return words
}

func valueTracesToLocalPointerIR(fn *mir.Func, id mir.ValueID, seen map[mir.ValueID]bool) bool {
	if fn == nil || id == mir.NoValue || seen[id] {
		return false
	}
	seen[id] = true
	v := fn.Value(id)
	if v == nil {
		return false
	}
	if v.Kind == mir.ValParam {
		if ptr, ok := types.Unalias(v.Type).Underlying().(*types.Pointer); ok {
			if named, ok := types.Unalias(ptr.Elem()).(*types.Named); ok && named.Obj() != nil && named.Obj().Name() == "Task" {
				return false
			}
		}
		return true
	}
	if v.Def == nil {
		return false
	}
	switch v.Def.Operation {
	case mir.OpAlloc:
		return true
	case mir.OpFieldAddr, mir.OpIndexAddr, mir.OpChangeType, mir.OpConvert:
		if len(v.Def.Args) > 0 {
			return valueTracesToLocalPointerIR(fn, v.Def.Args[0], seen)
		}
	case mir.OpPhi:
		for _, e := range v.Def.PhiEdges {
			if valueTracesToLocalPointerIR(fn, e.Value, seen) {
				return true
			}
		}
	}
	return false
}

func calleeHasLocalStructReceiverIR(module *mir.Module, caller, callee *mir.Func, call *mir.Inst) bool {
	if callee == nil || callee.Signature == nil || callee.Signature.Recv() == nil || len(callee.Params) == 0 {
		return false
	}
	rp := callee.Value(callee.Params[0])
	if rp == nil || rp.Type == nil {
		return false
	}
	ptr, ok := types.Unalias(rp.Type).Underlying().(*types.Pointer)
	if !ok {
		return false
	}
	structure, ok := types.Unalias(ptr.Elem()).Underlying().(*types.Struct)
	if !ok {
		return false
	}
	if module != nil && module.Entry != nil && callee.PkgPath == module.Entry.PkgPath {
		// Inline local fixed-buffer and byte-slice writers without changing other root ABI choices.
		buffer := false
		for i := range structure.NumFields() {
			ft := types.Unalias(structure.Field(i).Type()).Underlying()
			if ptr, ok := ft.(*types.Pointer); ok {
				ft = types.Unalias(ptr.Elem()).Underlying()
			}
			if array, ok := ft.(*types.Array); ok && isByteType(array.Elem()) {
				buffer = true
			} else if slice, ok := ft.(*types.Slice); ok && isByteType(slice.Elem()) {
				buffer = true
			}
		}
		if !buffer {
			return false
		}
	}
	if call == nil || call.Call == nil || len(call.Call.Args) == 0 {
		return false
	}
	return valueTracesToLocalPointerIR(caller, call.Call.Args[0], make(map[mir.ValueID]bool))
}

func calleeNeedsProvenanceInlineIR(module *mir.Module, caller, callee *mir.Func, call *mir.Inst, sizes types.Sizes, hooks InlineHooks) bool {
	if caller == nil || callee == nil {
		return false
	}
	if calleeHasStaticFuncArgIR(caller, callee, call) {
		return true
	}
	if isConstructorCalleeIR(module, caller, callee, call) {
		return true
	}
	nonRoot := module != nil && module.Entry != nil && callee.PkgPath != module.Entry.PkgPath
	crossOrGeneric := caller.PkgPath != callee.PkgPath || len(callee.TypeArgs) > 0
	if calleeHasLocalStructReceiverIR(module, caller, callee, call) {
		return true
	}
	if nonRoot && isPureStringHelperCalleeIR(caller, callee) {
		return true
	}
	if nonRoot && isConstructorCalleeIR(module, caller, callee, call) {
		return true
	}
	if nonRoot && module != nil && module.Entry != nil && caller.PkgPath == module.Entry.PkgPath && isRecoverOnlyDeferCalleeIR(callee) {
		return true
	}
	if nonRoot && (functionIRInsnCount(callee) <= 32 || (module != nil && module.Entry != nil && caller.PkgPath == module.Entry.PkgPath && functionIRInsnCount(callee) <= 80)) {
		for _, pID := range callee.Params {
			if pv := callee.Value(pID); pv != nil && pv.Type != nil {
				if _, isStruct := types.Unalias(pv.Type).Underlying().(*types.Struct); isStruct {
					return true
				}
			}
		}
	}
	hasSliceParam := false
	hasNonScalarSliceParam := false
	for _, pID := range callee.Params {
		if pv := callee.Value(pID); pv != nil && pv.Type != nil {
			ft := types.Unalias(pv.Type).Underlying()
			if sl, ok := ft.(*types.Slice); ok {
				hasSliceParam = true
				if !isScalar(sl.Elem()) {
					hasNonScalarSliceParam = true
					break
				}
			} else if ptr, ok := ft.(*types.Pointer); ok && nonRoot {
				if _, isSlice := types.Unalias(ptr.Elem()).Underlying().(*types.Slice); isSlice {
					hasNonScalarSliceParam = true
					break
				}
			}
		}
	}
	exceedsParamRegs := scalarizedParamWordsIR(callee, sizes) > 5
	if hasNonScalarSliceParam || (nonRoot && exceedsParamRegs) {
		return true
	}
	hasGlobalSliceArg := false
	if call != nil && call.Call != nil {
		for _, argID := range call.Call.Args {
			av := caller.Value(argID)
			if av != nil && av.Def != nil && av.Def.Operation == mir.OpUnOp && av.Def.Token == token.MUL && len(av.Def.Args) == 1 {
				if op := caller.Value(av.Def.Args[0]); op != nil && op.Kind == mir.ValGlobal {
					if _, isSlice := types.Unalias(av.Type).Underlying().(*types.Slice); isSlice || (hooks.IsReadOnlyStructPointerGlobalType != nil && hooks.IsReadOnlyStructPointerGlobalType(av.Type)) {
						hasGlobalSliceArg = true
						break
					}
				}
			}
		}
	}
	if !crossOrGeneric && !hasGlobalSliceArg {
		// Still allow same-package callees that cannot cross the BPF subprogram
		// ABI boundary: slice-returning callees in non-root packages,
		// multi-return slice-returning callees, multi-word struct returns in
		// non-root packages or slice-parameter helpers, and indexed/phi pointer parameters.
		needsABIInline := false
		if callee.Signature != nil {
			res := callee.Signature.Results()
			for i := range res.Len() {
				rt := res.At(i).Type()
				if _, isSlice := types.Unalias(rt).Underlying().(*types.Slice); isSlice && (nonRoot || res.Len() > 1) {
					needsABIInline = true
					break
				}
				if (nonRoot || (hasSliceParam && res.Len() > 1)) && isMultiWordStructTypeIR(rt, sizes) {
					needsABIInline = true
					break
				}
			}
		}
		if !needsABIInline {
			for i, pID := range callee.Params {
				if pv := callee.Value(pID); pv != nil && pv.Type != nil {
					if _, isPtr := types.Unalias(pv.Type).Underlying().(*types.Pointer); isPtr &&
						call != nil && call.Call != nil && i < len(call.Call.Args) {
						if av := caller.Value(call.Call.Args[i]); av != nil && av.Def != nil &&
							(av.Def.Operation == mir.OpIndexAddr || av.Def.Operation == mir.OpPhi) {
							needsABIInline = true
							break
						}
					}
				}
			}
		}
		if !needsABIInline {
			return false
		}
	}
	returnsString := false
	if callee.Signature != nil {
		res := callee.Signature.Results()
		for i := range res.Len() {
			rt := res.At(i).Type()
			if _, ok := types.Unalias(rt).Underlying().(*types.Slice); ok {
				return nonRoot || crossOrGeneric || res.Len() > 1
			}
			if _, ok := types.Unalias(rt).Underlying().(*types.Pointer); ok {
				return true
			}
			if (nonRoot || (hasSliceParam && res.Len() > 1)) && isMultiWordStructTypeIR(rt, sizes) {
				return true
			}
			if isStringType(rt) {
				returnsString = true
			}
		}
	}
	if callee.Signature != nil && callee.Signature.Variadic() {
		return false
	}
	if returnsString && len(callee.TypeArgs) == 0 {
		return false
	}
	if crossOrGeneric && callee.Signature != nil {
		res := callee.Signature.Results()
		if res.Len() > 1 && countCalleeOpsIR(callee) <= maxProvenanceInlineCalleeOps {
			allSafe := true
			for i := range res.Len() {
				if !isInlineSafeReturnTypeIR(res.At(i).Type()) {
					allSafe = false
					break
				}
			}
			if allSafe {
				return true
			}
		}
	}
	for _, pID := range callee.Params {
		pv := callee.Value(pID)
		if pv == nil || pv.Type == nil {
			continue
		}
		if _, ok := types.Unalias(pv.Type).Underlying().(*types.Slice); ok || (hooks.IsReadOnlyStructPointerGlobalType != nil && hooks.IsReadOnlyStructPointerGlobalType(pv.Type)) {
			return true
		}
	}
	return false
}

const (
	maxInlineCalleeOps           = 256
	maxProvenanceInlineCalleeOps = 768
	maxMandatoryNonABIInlineOps  = 2048
	maxMicroInlineCalleeOps      = 32
	maxInlineCallerOps           = 4096
	maxInlinePasses              = 10
	maxInlinesPerCaller          = 64
)

func countCalleeOpsIR(fn *mir.Func) int {
	if fn == nil {
		return 0
	}
	n := 0
	for _, b := range fn.Blocks {
		if b != nil {
			n += len(b.Instructions)
		}
	}
	return n
}

func checkPostInlineCallDepthIR(module *mir.Module, maxDepth int) error {
	if module == nil || module.Entry == nil || maxDepth <= 0 {
		return nil
	}
	type edge struct {
		callee *mir.Func
		pos    token.Pos
	}
	adj := make(map[*mir.Func][]edge, len(module.Functions))
	for _, fn := range module.Functions {
		if fn == nil {
			continue
		}
		for _, blk := range fn.Blocks {
			if blk == nil {
				continue
			}
			for _, inst := range blk.Instructions {
				if inst == nil || inst.Operation != mir.OpCall || inst.Call == nil {
					continue
				}
				if inst.Call.StaticCallee != nil {
					adj[fn] = append(adj[fn], edge{callee: inst.Call.StaticCallee, pos: inst.Position})
				}
				for _, tgt := range inst.Call.StaticTargets {
					if tgt != nil && tgt != inst.Call.StaticCallee {
						adj[fn] = append(adj[fn], edge{callee: tgt, pos: inst.Position})
					}
				}
			}
		}
	}
	memo := make(map[*mir.Func][]edge, len(module.Functions))
	for _, fn := range module.Functions {
		if !fn.NoPanicDefer {
			continue
		}
		type step struct {
			from *mir.Func
			pos  token.Pos
		}
		parent := map[*mir.Func]step{fn: {}}
		for queue := []*mir.Func{fn}; len(queue) > 0; queue = queue[1:] {
			current := queue[0]
			for _, block := range current.Blocks {
				for _, in := range block.Instructions {
					if in.Operation == mir.OpPanic {
						var chain []string
						for cur := current; cur != nil; cur = parent[cur].from {
							entry := cur.QualifiedName()
							if st := parent[cur]; st.from != nil && st.from.Source != nil && st.pos.IsValid() {
								p := st.from.Source.Fset.Position(st.pos)
								entry = fmt.Sprintf("%s (%s:%d)", entry, p.Filename, p.Line)
							}
							chain = append(chain, entry)
						}
						slices.Reverse(chain)
						var fset *token.FileSet
						if current.Source != nil {
							fset = current.Source.Fset
						}
						return implementationError(fset, in.Position, "specialized defer cleanup requires a panic-free call graph: "+strings.Join(chain, " -> "))
					}
				}
			}
			for _, e := range adj[current] {
				if _, seen := parent[e.callee]; !seen {
					parent[e.callee] = step{from: current, pos: e.pos}
					queue = append(queue, e.callee)
				}
			}
		}
	}
	visiting := make(map[*mir.Func]bool, len(module.Functions))
	var cycleErr error
	var longest func(fn *mir.Func) []edge
	longest = func(fn *mir.Func) []edge {
		if p, ok := memo[fn]; ok {
			return p
		}
		if visiting[fn] {
			return nil
		}
		visiting[fn] = true
		var best []edge
		for _, e := range adj[fn] {
			if visiting[e.callee] {
				var fset *token.FileSet
				if fn.Source != nil {
					fset = fn.Source.Fset
				}
				cycleErr = implementationError(fset, e.pos, "recursive calls are not supported: "+fn.QualifiedName()+" -> "+e.callee.QualifiedName())
				return nil
			}
			sub := longest(e.callee)
			if len(sub)+1 > len(best) {
				cand := make([]edge, 0, len(sub)+1)
				cand = append(cand, e)
				cand = append(cand, sub...)
				best = cand
			}
		}
		delete(visiting, fn)
		memo[fn] = best
		return best
	}
	path := longest(module.Entry)
	if cycleErr != nil {
		return cycleErr
	}
	if len(path)+1 <= maxDepth {
		return nil
	}
	caller := module.Entry
	if maxDepth >= 2 {
		caller = path[maxDepth-2].callee
	}
	tooDeep := path[maxDepth-1]
	var fset *token.FileSet
	if caller != nil && caller.Source != nil {
		fset = caller.Source.Fset
	}
	return implementationError(fset, tooDeep.pos, "static function call depth exceeds the eBPF limit")
}

// refineInlineSubprogramsIR performs deterministic module-level SSA inlining
// of small non-recursive subprograms (L4.7b), followed by refineFunctionIR so
// SROA/GVN/LICM can dissolve local allocations that previously crossed the
// call boundary.
// devirtualizeKnownInterfaceCallsIR rewrites interface method invocations whose
// receiver is a direct mir.OpMakeInterface of a concrete value (for example after
// inlining a constructor returning hash.Hash) into direct static calls so
// subsequent inlining passes can inline the concrete method.
func devirtualizeKnownInterfaceCallsIR(module *mir.Module) {
	if module == nil {
		return
	}
	// 1-hop concrete allocation propagation for non-root interface helpers
	// (e.g. *bytes.Buffer / *strings.Builder passed to io.Writer helpers).
	// Never propagates into root-package helpers (preserves TestStdlibFNV).
	paramConcrete := make(map[*mir.Value]types.Type)
	paramConflict := make(map[*mir.Value]bool)
	for _, caller := range module.Functions {
		if caller == nil {
			continue
		}
		for _, blk := range caller.Blocks {
			if blk == nil {
				continue
			}
			for _, inst := range blk.Instructions {
				if inst == nil || inst.Operation != mir.OpCall || inst.Call == nil ||
					inst.Call.IsInvoke || inst.Call.StaticCallee == nil {
					continue
				}
				callee := inst.Call.StaticCallee
				if module.Entry != nil && callee.PkgPath == module.Entry.PkgPath {
					continue
				}
				if len(inst.Call.Args) != len(callee.Params) {
					continue
				}
				for i, pID := range callee.Params {
					pv := callee.Value(pID)
					if pv == nil || !mir.IsInterfaceType(pv.Type) || isErrorType(pv.Type) {
						continue
					}
					argVal := caller.Value(inst.Call.Args[i])
					for argVal != nil && argVal.Def != nil && (argVal.Def.Operation == mir.OpChangeType || argVal.Def.Operation == mir.OpChangeInterface) && len(argVal.Def.Args) == 1 {
						argVal = caller.Value(argVal.Def.Args[0])
					}
					var concreteType types.Type
					if argVal != nil && argVal.Def != nil && argVal.Def.Operation == mir.OpMakeInterface && len(argVal.Def.Args) == 1 {
						if cv := caller.Value(argVal.Def.Args[0]); cv != nil && cv.Type != nil {
							concreteType = cv.Type
						}
					}
					if concreteType == nil {
						paramConflict[pv] = true
						continue
					}
					if prev, ok := paramConcrete[pv]; ok && !mir.SameType(types.Unalias(prev), types.Unalias(concreteType)) {
						paramConflict[pv] = true
					} else {
						paramConcrete[pv] = concreteType
					}
				}
			}
		}
	}
	if module.InterfaceParamIR == nil {
		module.InterfaceParamIR = make(map[*mir.Value]types.Type)
	}
	for pv, ct := range paramConcrete {
		if !paramConflict[pv] {
			module.InterfaceParamIR[pv] = ct
		}
	}

	for _, fn := range module.Functions {
		if fn == nil {
			continue
		}
		changed := false
		for _, blk := range fn.Blocks {
			if blk == nil {
				continue
			}
			for _, inst := range blk.Instructions {
				if inst == nil || inst.Operation != mir.OpCall || inst.Call == nil {
					continue
				}
				// Devirtualize indirect calls through a known static function value
				// (possibly wrapped in OpChangeType for hydrated stdlib signatures,
				// e.g. slog.HandlerOptions.ReplaceAttr).
				if !inst.Call.IsInvoke && inst.Call.StaticCallee == nil && inst.Call.Value != mir.NoValue {
					fv := fn.Value(inst.Call.Value)
					for fv != nil && fv.Def != nil && fv.Def.Operation == mir.OpChangeType && len(fv.Def.Args) == 1 {
						fv = fn.Value(fv.Def.Args[0])
					}
					if fv != nil && fv.Kind == mir.ValFunc && fv.Callee != nil && len(fv.Callee.Params) == len(inst.Call.Args) {
						target := fv.Callee
						inst.Call.Value = mir.NoValue
						inst.Call.StaticCallee = target
						inst.Call.StaticTargets = []*mir.Func{target}
						inst.Call.StaticResolution = mir.CallResolution{Kind: mir.CallResolveOrdinaryBody}
						inst.Call.TargetResolutions = []mir.CallResolution{{Kind: mir.CallResolveOrdinaryBody}}
						inst.Args = append([]mir.ValueID(nil), inst.Call.Args...)
						mir.RemoveCallEdgesForSites(module, fn, map[*mir.Inst]bool{inst: true})
						edge := &mir.CallEdge{
							Caller:     fn,
							Callee:     target,
							CallSite:   inst,
							Kind:       mir.CallDirect,
							Arguments:  append([]mir.ValueID(nil), inst.Call.Args...),
							TargetName: qualifiedFunctionIR(target),
							Position:   inst.Position,
						}
						fn.Calls = append(fn.Calls, edge)
						module.CallEdges = append(module.CallEdges, edge)
						changed = true
						continue
					}
				}
				if !inst.Call.IsInvoke {
					continue
				}
				recv := fn.Value(inst.Call.Value)
				for recv != nil && recv.Def != nil && (recv.Def.Operation == mir.OpChangeType || recv.Def.Operation == mir.OpChangeInterface) && len(recv.Def.Args) == 1 {
					recv = fn.Value(recv.Def.Args[0])
				}
				if recv == nil || recv.Def == nil || recv.Def.Operation != mir.OpMakeInterface || len(recv.Def.Args) != 1 {
					continue
				}
				concreteID := recv.Def.Args[0]
				concreteVal := fn.Value(concreteID)
				if concreteVal == nil || concreteVal.Type == nil {
					continue
				}
				if inst.Call.Method != nil && len(inst.Call.StaticTargets) != 1 {
					mset := types.NewMethodSet(concreteVal.Type)
					method := mset.Lookup(inst.Call.Method.Pkg(), inst.Call.Method.Name())
					if method == nil && inst.Call.Method.Pkg() != nil {
						// Hydrated stdlib packages have distinct *types.Package pointers
						// for the same package path; match by PkgPath + Name.
						wantPath := inst.Call.Method.Pkg().Path()
						wantName := inst.Call.Method.Name()
						for i := range mset.Len() {
							sel := mset.At(i)
							if sel.Obj().Name() == wantName && sel.Obj().Pkg() != nil && sel.Obj().Pkg().Path() == wantPath {
								method = sel
								break
							}
						}
					}
					if method != nil {
						for _, candidate := range module.Functions {
							if candidate.Object == method.Obj() {
								inst.Call.StaticTargets = []*mir.Func{candidate}
								break
							}
						}
						if len(inst.Call.StaticTargets) != 1 {
							// Fallback for hydrated method objects whose *types.Func
							// pointer differs from the user-loaded method object.
							mPkgPath := ""
							if method.Obj().Pkg() != nil {
								mPkgPath = method.Obj().Pkg().Path()
							}
							for _, candidate := range module.Functions {
								if candidate == nil || candidate.Name != method.Obj().Name() || candidate.PkgPath != mPkgPath || len(candidate.Params) != len(inst.Call.Args)+1 {
									continue
								}
								if rv := candidate.Value(candidate.Params[0]); rv != nil && rv.Type != nil && mir.SameType(rv.Type, concreteVal.Type) {
									inst.Call.StaticTargets = []*mir.Func{candidate}
									break
								}
							}
						}
					}
					if len(inst.Call.StaticTargets) == 1 {
						mir.RemoveCallEdgesForSites(module, fn, map[*mir.Inst]bool{inst: true})
						edge := &mir.CallEdge{Caller: fn, Callee: inst.Call.StaticTargets[0], CallSite: inst, Kind: mir.CallDirect, Arguments: append([]mir.ValueID{concreteID}, inst.Call.Args...), Position: inst.Position}
						fn.Calls = append(fn.Calls, edge)
						module.CallEdges = append(module.CallEdges, edge)
					}
				}
				if len(inst.Call.StaticTargets) != 1 || inst.Call.StaticTargets[0] == nil {
					continue
				}
				target := inst.Call.StaticTargets[0]
				if len(target.Params) != len(inst.Call.Args)+1 {
					continue
				}
				inst.Call.IsInvoke = false
				inst.Call.Method = nil
				inst.Call.Value = mir.NoValue
				inst.Call.StaticCallee = target
				inst.Call.StaticResolution = mir.CallResolution{Kind: mir.CallResolveOrdinaryBody}
				inst.Call.TargetResolutions = []mir.CallResolution{{Kind: mir.CallResolveOrdinaryBody}}
				inst.Call.Args = append([]mir.ValueID{concreteID}, inst.Call.Args...)
				inst.Args = append([]mir.ValueID(nil), inst.Call.Args...)
				changed = true
			}
		}
		if changed {
			rebuildValueUsersIR(fn)
		}
	}
}

// CheckPostInlineCallDepthIR verifies that the longest static call chain from
// module.Entry does not exceed maxDepth frames.
func CheckPostInlineCallDepthIR(module *mir.Module, maxDepth int) error {
	return checkPostInlineCallDepthIR(module, maxDepth)
}

// RefineInlineSubprogramsIR performs deterministic module-level SSA inlining
// of small non-recursive subprograms, followed by local allocation promotion
// and unreachable-function pruning.
func RefineInlineSubprogramsIR(module *mir.Module, entrySet map[*mir.Func]bool, sizes types.Sizes, hooks InlineHooks) int {
	if module == nil || len(module.Functions) < 2 {
		return 0
	}
	totalInlined := 0
	inlinesPerCaller := make(map[*mir.Func]int, len(module.Functions))
	peeledLoops := make(map[*mir.Block]bool)

	for pass := 0; pass < maxInlinePasses; pass++ {
		if pass > 0 && module.Entry != nil {
			DecomposeMIR(module.Entry)
			RefineFunctionIR(module.Entry, nil)
			ForwardLocalStructFieldsIR(module)
			FoldClosedWorldInterfaceOpsIR(module)
			PruneDeadBranchesIR(module, entrySet, nil)
			if UnrollSmallConstantLoopsIR(module, peeledLoops) > 0 {
				DecomposeMIR(module.Entry)
				RefineFunctionIR(module.Entry, nil)
				ForwardLocalStructFieldsIR(module)
				FoldClosedWorldInterfaceOpsIR(module)
				PruneDeadBranchesIR(module, entrySet, nil)
			}
		}
		devirtualizeKnownInterfaceCallsIR(module)
		if fused := fuseRangeYieldCallsIR(module, entrySet, false); fused > 0 {
			totalInlined += fused
		}
		funcIdx := make(map[*mir.Func]int, len(module.Functions))
		for i, fn := range module.Functions {
			if fn != nil {
				funcIdx[fn] = i
			}
		}

		// Count call sites and build deterministic adjacency list.
		callSiteCount := make(map[*mir.Func]int, len(module.Functions))
		adj := make([][]int, len(module.Functions))
		for i, fn := range module.Functions {
			if fn == nil {
				continue
			}
			for _, blk := range fn.Blocks {
				if blk == nil {
					continue
				}
				for _, inst := range blk.Instructions {
					if inst == nil || inst.Call == nil {
						continue
					}
					if c := inst.Call.StaticCallee; c != nil {
						if j, ok := funcIdx[c]; ok {
							callSiteCount[c]++
							adj[i] = append(adj[i], j)
						}
					}
					for _, tgt := range inst.Call.StaticTargets {
						if j, ok := funcIdx[tgt]; ok {
							callSiteCount[tgt]++
							adj[i] = append(adj[i], j)
						}
					}
				}
			}
		}

		// 3-color DFS (0=white, 1=gray, 2=black) to mark recursive cycles.
		color := make([]uint8, len(module.Functions))
		recursive := make(map[*mir.Func]bool, len(module.Functions))
		var stack []int
		var dfs func(u int)
		dfs = func(u int) {
			color[u] = 1
			stack = append(stack, u)
			for _, v := range adj[u] {
				if color[v] == 1 {
					for k := len(stack) - 1; k >= 0; k-- {
						recursive[module.Functions[stack[k]]] = true
						if stack[k] == v {
							break
						}
					}
				} else if color[v] == 0 {
					dfs(v)
				}
			}
			stack = stack[:len(stack)-1]
			color[u] = 2
		}
		for i := range module.Functions {
			if module.Functions[i] != nil && color[i] == 0 {
				dfs(i)
			}
		}

		passInlined := 0
		for _, caller := range module.Functions {
			if caller == nil {
				continue
			}
			leafInlines := 0
			maxInlines := maxInlinesPerCaller
			if entrySet[caller] || (module.Entry != nil && caller.PkgPath == module.Entry.PkgPath) {
				maxInlines = maxInlinesPerCaller * 2
			}
			for inlinesPerCaller[caller] < maxInlines && leafInlines < 128 {
				callBlk, callIdx, callee := findNextInlinableCallIR(module, caller, funcIdx, entrySet, callSiteCount, recursive, sizes, hooks)
				if callBlk == nil || callee == nil {
					break
				}
				isLeaf := isByteSliceLeafCalleeIR(callee) || isMicroInlineCalleeIR(module, caller, callee, callBlk.Instructions[callIdx])
				if !inlineCallSiteIR(module, caller, callBlk, callIdx, callee) {
					break
				}
				if isLeaf {
					leafInlines++
				} else {
					inlinesPerCaller[caller]++
				}
				passInlined++
				totalInlined++
				if !isLeaf && module.Entry != nil && caller.PkgPath == module.Entry.PkgPath && functionIRInsnCount(caller) > 400 {
					DecomposeMIR(caller)
					RefineFunctionIR(caller, nil)
					ForwardLocalStructFieldsIR(module)
					FoldClosedWorldInterfaceOpsIR(module)
					PruneDeadBranchesIR(module, entrySet, nil)
					if UnrollSmallConstantLoopsIR(module, peeledLoops) > 0 {
						DecomposeMIR(caller)
						RefineFunctionIR(caller, nil)
						ForwardLocalStructFieldsIR(module)
						FoldClosedWorldInterfaceOpsIR(module)
						PruneDeadBranchesIR(module, entrySet, nil)
					}
				}
			}
		}
		if passInlined == 0 {
			break
		}
	}
	if totalInlined > 0 {
		for _, fn := range module.Functions {
			if fn == nil {
				continue
			}
			promoteSingleFrameAllocsIR(fn)
			DecomposeMIR(fn)
			elideSingleAssignAggregateCopiesIR(fn)
			mir.PopulateMemoryRefs(module, fn)
		}
		pruneUnreachableFunctionsIR(module, entrySet)
	}
	return totalInlined
}

// pruneUnreachableFunctionsIR removes non-entry functions that became
// unreachable after inlining all of their call sites, keeping module.Functions
// and module.CallEdges consistent with VerifyModuleIR.
func pruneUnreachableFunctionsIR(module *mir.Module, entrySet map[*mir.Func]bool) int {
	if module == nil || len(module.Functions) == 0 {
		return 0
	}
	reachable := make(map[*mir.Func]bool, len(module.Functions))
	queue := make([]*mir.Func, 0, len(module.Functions))
	mark := func(fn *mir.Func) {
		if fn != nil && !reachable[fn] {
			reachable[fn] = true
			queue = append(queue, fn)
		}
	}
	mark(module.Entry)
	for _, fn := range module.Functions {
		if entrySet[fn] {
			mark(fn)
		}
	}
	neededMethods := make(map[string]bool)
	boxedTypes := make(map[types.Type]bool)
	for len(queue) > 0 {
		cur := queue[0]
		queue = queue[1:]
		for _, edge := range cur.Calls {
			if edge != nil && edge.Callee != nil {
				if edge.CallSite != nil && edge.CallSite.Call != nil &&
					isSlogAttrConstructorCallIR(edge.CallSite.Call) &&
					callFeedsExactSlogIR(cur, edge.CallSite) {
					continue
				}
				mark(edge.Callee)
			}
		}
		for _, v := range cur.Values {
			if v == nil || v.Kind != mir.ValFunc || v.Callee == nil || len(v.Users) == 0 {
				continue
			}
			hasLiveUser := false
			for _, u := range v.Users {
				if u != nil && u.Operation == mir.OpCall && u.Call != nil &&
					isSlogAttrConstructorCallIR(u.Call) &&
					callFeedsExactSlogIR(cur, u) {
					continue
				}
				hasLiveUser = true
				break
			}
			if hasLiveUser {
				mark(v.Callee)
			}
		}
		for _, blk := range cur.Blocks {
			if blk == nil {
				continue
			}
			for _, inst := range blk.Instructions {
				if inst == nil {
					continue
				}
				if inst.Operation == mir.OpMakeInterface && len(inst.Args) == 1 {
					if src := cur.Value(inst.Args[0]); src != nil && src.Type != nil {
						boxedTypes[src.Type] = true
					}
				}
				if inst.Call == nil {
					continue
				}
				if inst.Call.IsInvoke && inst.Call.Method != nil {
					neededMethods[inst.Call.Method.Name()] = true
				}
				if isSlogAttrConstructorCallIR(inst.Call) && callFeedsExactSlogIR(cur, inst) {
					continue
				}
				mark(inst.Call.StaticCallee)
				for _, tgt := range inst.Call.StaticTargets {
					mark(tgt)
				}
			}
		}
		if len(queue) == 0 && len(neededMethods) > 0 && len(boxedTypes) > 0 {
			for typ := range boxedTypes {
				ms := types.NewMethodSet(typ)
				for i := range ms.Len() {
					sel := ms.At(i)
					if !neededMethods[sel.Obj().Name()] {
						continue
					}
					mPkgPath := ""
					if sel.Obj().Pkg() != nil {
						mPkgPath = sel.Obj().Pkg().Path()
					}
					for _, candidate := range module.Functions {
						if candidate == nil {
							continue
						}
						if candidate.Object == sel.Obj() {
							mark(candidate)
							continue
						}
						if candidate.Name == sel.Obj().Name() && candidate.PkgPath == mPkgPath && len(candidate.Params) >= 1 {
							if rv := candidate.Value(candidate.Params[0]); rv != nil && rv.Type != nil && mir.SameType(rv.Type, typ) {
								mark(candidate)
							}
						}
					}
				}
			}
		}
	}
	inModule := make(map[*mir.Func]bool, len(module.Functions))
	for _, fn := range module.Functions {
		if fn != nil {
			inModule[fn] = true
		}
	}
	keptFuncs := make([]*mir.Func, 0, len(module.Functions))
	for _, fn := range module.Functions {
		if reachable[fn] {
			keptFuncs = append(keptFuncs, fn)
		}
	}
	removed := len(module.Functions) - len(keptFuncs)
	module.Functions = keptFuncs
	for _, fn := range keptFuncs {
		if fn == nil {
			continue
		}
		for _, blk := range fn.Blocks {
			if blk == nil {
				continue
			}
			for _, inst := range blk.Instructions {
				if inst == nil || inst.Call == nil || inst.Call.StaticCallee == nil || reachable[inst.Call.StaticCallee] {
					continue
				}
				ext := mir.ExternalFunctionForCall(inst.Call)
				inst.Call.StaticExt = ext
				inst.Call.StaticCallee = nil
				inst.Call.StaticTargets = nil
				if v := fn.Value(inst.Call.Value); v != nil && v.Kind == mir.ValFunc && v.Callee != nil && !reachable[v.Callee] {
					v.ExtFunc = ext
					v.Callee = nil
				}
			}
		}
		keptFnCalls := make([]*mir.CallEdge, 0, len(fn.Calls))
		for _, edge := range fn.Calls {
			if edge != nil && inModule[edge.Caller] && reachable[edge.Caller] && (edge.Callee == nil || (inModule[edge.Callee] && reachable[edge.Callee])) {
				keptFnCalls = append(keptFnCalls, edge)
			}
		}
		fn.Calls = keptFnCalls
	}
	keptEdges := make([]*mir.CallEdge, 0, len(module.CallEdges))
	for _, edge := range module.CallEdges {
		if edge != nil && inModule[edge.Caller] && reachable[edge.Caller] && (edge.Callee == nil || (inModule[edge.Callee] && reachable[edge.Callee])) {
			keptEdges = append(keptEdges, edge)
		}
	}
	edgesRemoved := len(module.CallEdges) - len(keptEdges)
	module.CallEdges = keptEdges
	if removed == 0 && edgesRemoved == 0 {
		return 0
	}
	for param := range module.FunctionParameterIR {
		if param == nil || !reachable[param.Function] {
			delete(module.FunctionParameterIR, param)
		}
	}
	return removed + edgesRemoved
}

// SweepUnreachableFunctionsIR removes non-entry functions unreachable from
// entrySet across live calls and live ValFunc references.
func SweepUnreachableFunctionsIR(module *mir.Module, entrySet map[*mir.Func]bool) int {
	return pruneUnreachableFunctionsIR(module, entrySet)
}

// FoldUnsafeRoundTripsIR folds identity round-trips of the form:
//   - unsafe.String(unsafe.StringData(s), len(s)) -> s
//   - unsafe.Slice(unsafe.SliceData(sl), len(sl)) -> sl
//
// (through any intermediate OpChangeType casts such as named pointer types)
// and erases now-dead pure unsafe.StringData / unsafe.SliceData calls.
func FoldUnsafeRoundTripsIR(module *mir.Module) int {
	if module == nil {
		return 0
	}
	isUnsafeBuiltin := func(inst *mir.Inst, name string) bool {
		if inst == nil || inst.Operation != mir.OpCall || inst.Call == nil {
			return false
		}
		if inst.Call.StaticExt != nil && inst.Call.StaticExt.PkgPath == "unsafe" && inst.Call.StaticExt.Name == name {
			return true
		}
		return inst.Call.Builtin == name
	}
	unwrapChangeType := func(fn *mir.Func, id mir.ValueID) *mir.Value {
		v := fn.Value(id)
		for v != nil && v.Def != nil && v.Def.Operation == mir.OpChangeType && len(v.Def.Args) == 1 {
			v = fn.Value(v.Def.Args[0])
		}
		return v
	}
	matchesSeqLen := func(fn *mir.Func, lenID, seqID mir.ValueID) bool {
		v := fn.Value(lenID)
		for v != nil && v.Def != nil && (v.Def.Operation == mir.OpConvert || v.Def.Operation == mir.OpChangeType) && len(v.Def.Args) == 1 {
			v = fn.Value(v.Def.Args[0])
		}
		if v == nil {
			return false
		}
		if v.Def != nil && v.Def.Operation == mir.OpCall && v.Def.Call != nil && v.Def.Call.Builtin == "len" &&
			len(v.Def.Call.Args) == 1 && v.Def.Call.Args[0] == seqID {
			return true
		}
		if c, ok := mir.ConstantInt64(fn, v.ID); ok {
			if n, nok := staticConstSeqLenIR(fn, seqID); nok && c == n {
				return true
			}
		}
		return false
	}
	total := 0
	for _, fn := range module.Functions {
		if fn == nil {
			continue
		}
		removed := make(map[*mir.Inst]bool)
		for _, blk := range fn.Blocks {
			for _, inst := range blk.Instructions {
				if inst == nil || inst.ID == mir.NoValue {
					continue
				}
				if isUnsafeBuiltin(inst, "String") && len(inst.Call.Args) == 2 {
					ptrV := unwrapChangeType(fn, inst.Call.Args[0])
					if ptrV != nil && ptrV.Def != nil && isUnsafeBuiltin(ptrV.Def, "StringData") && len(ptrV.Def.Call.Args) == 1 {
						seqID := ptrV.Def.Call.Args[0]
						if matchesSeqLen(fn, inst.Call.Args[1], seqID) {
							replaceValueUsesIR(fn, inst.ID, seqID)
							removed[inst] = true
							total++
						}
					}
				} else if isUnsafeBuiltin(inst, "Slice") && len(inst.Call.Args) == 2 {
					ptrV := unwrapChangeType(fn, inst.Call.Args[0])
					if ptrV != nil && ptrV.Def != nil && isUnsafeBuiltin(ptrV.Def, "SliceData") && len(ptrV.Def.Call.Args) == 1 {
						seqID := ptrV.Def.Call.Args[0]
						if sv := fn.Value(seqID); sv != nil && sv.Type != nil && inst.Type != nil && mir.SameType(sv.Type, inst.Type) {
							if matchesSeqLen(fn, inst.Call.Args[1], seqID) {
								replaceValueUsesIR(fn, inst.ID, seqID)
								removed[inst] = true
								total++
							}
						}
					}
				}
			}
		}
		if len(removed) > 0 {
			mir.RemoveCallEdgesForSites(module, fn, removed)
			eraseRemovedInsts(fn, removed)
			eraseWriteOnlyAllocsIR(fn)
		}
		// Erase dead pure unsafe.StringData / unsafe.SliceData calls (0 users).
		deadData := make(map[*mir.Inst]bool)
		for _, blk := range fn.Blocks {
			for _, inst := range blk.Instructions {
				if inst == nil || inst.ID == mir.NoValue {
					continue
				}
				if isUnsafeBuiltin(inst, "StringData") || isUnsafeBuiltin(inst, "SliceData") {
					if v := fn.Value(inst.ID); v != nil && len(v.Users) == 0 {
						deadData[inst] = true
						total++
					}
				}
			}
		}
		if len(deadData) > 0 {
			mir.RemoveCallEdgesForSites(module, fn, deadData)
			eraseRemovedInsts(fn, deadData)
		}
	}
	return total
}

// ElideLocalSyncMutexIR removes (*sync.Mutex).Lock and (*sync.Mutex).Unlock
// calls whose receiver traces to an invocation-local non-escaping OpAlloc.
// Map-backed sync.Mutex fields are left intact for BPF spin-lock validation.
func ElideLocalSyncMutexIR(module *mir.Module) int {
	if module == nil {
		return 0
	}
	total := 0
	for _, fn := range module.Functions {
		if fn == nil {
			continue
		}
		removed := make(map[*mir.Inst]bool)
		for _, blk := range fn.Blocks {
			for _, inst := range blk.Instructions {
				if inst == nil || inst.Operation != mir.OpCall || inst.Call == nil || len(inst.Call.Args) != 1 {
					continue
				}
				op, isMutex := syncMutexOperationIR(inst.Call)
				if !isMutex || (op != "Lock" && op != "Unlock") {
					continue
				}
				alloc := localAllocRootIR(fn, inst.Call.Args[0])
				if alloc == nil {
					continue
				}
				if !PointerDoesNotEscapeIR(module, fn, alloc) && !localMutexAllocOnlyUsedByLockUnlock(fn, alloc) {
					continue
				}
				removed[inst] = true
				total++
			}
		}
		if len(removed) > 0 {
			mir.RemoveCallEdgesForSites(module, fn, removed)
			eraseRemovedInsts(fn, removed)
			eraseWriteOnlyAllocsIR(fn)
		}
	}
	return total
}

func localMutexAllocOnlyUsedByLockUnlock(fn *mir.Func, alloc *mir.Inst) bool {
	if fn == nil || alloc == nil || alloc.ID == mir.NoValue {
		return false
	}
	v := fn.Value(alloc.ID)
	if v == nil || len(v.Users) == 0 {
		return false
	}
	for _, u := range v.Users {
		if u == nil {
			return false
		}
		if u.Operation == mir.OpStore && len(u.Args) == 2 && u.Args[1] == alloc.ID {
			if dst := fn.Value(u.Args[0]); dst != nil && dst.Def != nil &&
				(dst.Def.Operation == mir.OpFieldAddr || dst.Def.Operation == mir.OpAlloc) {
				writeOnly := true
				for _, du := range dst.Users {
					if du != nil && (du.Operation != mir.OpStore || len(du.Args) != 2 || du.Args[0] != dst.ID) {
						writeOnly = false
						break
					}
				}
				if writeOnly {
					continue
				}
			}
		}
		if u.Operation != mir.OpCall || u.Call == nil || len(u.Call.Args) != 1 || u.Call.Args[0] != alloc.ID {
			return false
		}
		op, isMutex := syncMutexOperationIR(u.Call)
		if !isMutex || (op != "Lock" && op != "Unlock") {
			return false
		}
	}
	return true
}

func localAllocRootIR(fn *mir.Func, id mir.ValueID) *mir.Inst {
	cur := id
	for range 16 {
		v := fn.Value(cur)
		if v == nil || v.Def == nil {
			return nil
		}
		switch v.Def.Operation {
		case mir.OpAlloc:
			return v.Def
		case mir.OpFieldAddr, mir.OpIndexAddr, mir.OpChangeType, mir.OpConvert:
			if len(v.Def.Args) == 0 {
				return nil
			}
			cur = v.Def.Args[0]
		default:
			return nil
		}
	}
	return nil
}

func allocOnlyDirectLoadStoreIR(fn *mir.Func, alloc *mir.Inst) bool {
	if fn == nil || alloc == nil || alloc.ID == mir.NoValue {
		return false
	}
	v := fn.Value(alloc.ID)
	if v == nil || len(v.Users) == 0 {
		return false
	}
	for _, u := range v.Users {
		switch u.Operation {
		case mir.OpStore:
			if len(u.Args) != 2 || u.Args[0] != alloc.ID || u.Args[1] == alloc.ID {
				return false
			}
		case mir.OpUnOp:
			if u.Token != token.MUL || len(u.Args) != 1 || u.Args[0] != alloc.ID {
				return false
			}
		default:
			return false
		}
	}
	return true
}

// ForwardLocalStructFieldsIR forwards loads from immutable fields of local
// struct allocations when a single dominating constructor store (or zero
// initialization) defines the field and no non-direct pointer anywhere in the
// module mutates or takes an escaping address of that struct field.
func ForwardLocalStructFieldsIR(module *mir.Module) int {
	if module == nil {
		return 0
	}
	type fieldKey struct {
		typ   types.Type
		index int
	}
	extMutatedField := make(map[fieldKey]bool)
	extMutatedStruct := make(map[types.Type]bool)

	directAllocPath := func(fn *mir.Func, id mir.ValueID) (*mir.Inst, []fieldKey, bool) {
		var rev []fieldKey
		cur := id
		for {
			v := fn.Value(cur)
			if v == nil || v.Def == nil {
				return nil, nil, false
			}
			switch v.Def.Operation {
			case mir.OpAlloc:
				slices.Reverse(rev)
				return v.Def, rev, true
			case mir.OpFieldAddr:
				if len(v.Def.Args) != 1 {
					return nil, nil, false
				}
				base := fn.Value(v.Def.Args[0])
				if base == nil || base.Type == nil {
					return nil, nil, false
				}
				ptr, ok := types.Unalias(base.Type).Underlying().(*types.Pointer)
				if !ok {
					return nil, nil, false
				}
				st, ok := types.Unalias(ptr.Elem()).Underlying().(*types.Struct)
				if !ok {
					return nil, nil, false
				}
				rev = append(rev, fieldKey{typ: st, index: v.Def.FieldIdx})
				cur = v.Def.Args[0]
			case mir.OpIndexAddr:
				if len(v.Def.Args) != 2 {
					return nil, nil, false
				}
				base := fn.Value(v.Def.Args[0])
				if base == nil || base.Type == nil {
					return nil, nil, false
				}
				ptr, ok := types.Unalias(base.Type).Underlying().(*types.Pointer)
				if !ok {
					return nil, nil, false
				}
				arr, ok := types.Unalias(ptr.Elem()).Underlying().(*types.Array)
				if !ok || arr.Len() > 16 {
					return nil, nil, false
				}
				c, ok := mir.ConstantInt64(fn, v.Def.Args[1])
				if !ok || c < 0 || c >= arr.Len() {
					return nil, nil, false
				}
				rev = append(rev, fieldKey{typ: arr, index: int(c)})
				cur = v.Def.Args[0]
			default:
				return nil, nil, false
			}
		}
	}

	allocHasNonDirectStore := func(fn *mir.Func, alloc *mir.Inst) bool {
		if fn == nil || alloc == nil || alloc.ID == mir.NoValue {
			return true
		}
		seen := map[mir.ValueID]bool{alloc.ID: true}
		work := []mir.ValueID{alloc.ID}
		for len(work) > 0 {
			cur := work[len(work)-1]
			work = work[:len(work)-1]
			v := fn.Value(cur)
			if v == nil {
				continue
			}
			for _, u := range v.Users {
				switch u.Operation {
				case mir.OpFieldAddr, mir.OpIndexAddr, mir.OpSlice, mir.OpChangeType:
					if u.ID != mir.NoValue && !seen[u.ID] {
						seen[u.ID] = true
						work = append(work, u.ID)
					}
				case mir.OpUnOp:
					if u.Token != token.MUL {
						return true
					}
				case mir.OpStore:
					if len(u.Args) != 2 || u.Args[1] == cur {
						return true
					}
					if _, _, direct := directAllocPath(fn, u.Args[0]); !direct {
						return true
					}
				case mir.OpCall:
					if u.Call == nil || (u.Call.Builtin != "len" && u.Call.Builtin != "cap") {
						return true
					}
				default:
					return true
				}
			}
		}
		return false
	}

	// Pass 1: mark struct types/fields that may be mutated through any
	// non-direct pointer or whose address escapes.
	for _, fn := range module.Functions {
		if fn == nil {
			continue
		}
		for _, blk := range fn.Blocks {
			for _, inst := range blk.Instructions {
				if inst == nil {
					continue
				}
				switch inst.Operation {
				case mir.OpStore:
					if len(inst.Args) != 2 {
						continue
					}
					if _, _, direct := directAllocPath(fn, inst.Args[0]); direct {
						continue
					}
					if addr := fn.Value(inst.Args[0]); addr != nil && addr.Type != nil {
						if ptr, ok := types.Unalias(addr.Type).Underlying().(*types.Pointer); ok {
							switch u := types.Unalias(ptr.Elem()).Underlying().(type) {
							case *types.Struct:
								extMutatedStruct[u] = true
							case *types.Array:
								extMutatedStruct[u] = true
							}
						}
						if addr.Def != nil && addr.Def.Operation == mir.OpFieldAddr && len(addr.Def.Args) == 1 {
							if base := fn.Value(addr.Def.Args[0]); base != nil && base.Type != nil {
								if ptr, ok := types.Unalias(base.Type).Underlying().(*types.Pointer); ok {
									if st, ok := types.Unalias(ptr.Elem()).Underlying().(*types.Struct); ok {
										extMutatedField[fieldKey{typ: st, index: addr.Def.FieldIdx}] = true
									}
								}
							}
						}
						if addr.Def != nil && addr.Def.Operation == mir.OpIndexAddr && len(addr.Def.Args) >= 1 {
							if base := fn.Value(addr.Def.Args[0]); base != nil && base.Type != nil {
								if ptr, ok := types.Unalias(base.Type).Underlying().(*types.Pointer); ok {
									if arr, ok := types.Unalias(ptr.Elem()).Underlying().(*types.Array); ok {
										extMutatedStruct[arr] = true
									}
								}
							}
						}
					}
				case mir.OpFieldAddr:
					if len(inst.Args) != 1 || inst.ID == mir.NoValue {
						continue
					}
					v := fn.Value(inst.ID)
					if v == nil {
						continue
					}
					base := fn.Value(inst.Args[0])
					if base == nil || base.Type == nil {
						continue
					}
					ptr, ok := types.Unalias(base.Type).Underlying().(*types.Pointer)
					if !ok {
						continue
					}
					st, ok := types.Unalias(ptr.Elem()).Underlying().(*types.Struct)
					if !ok {
						continue
					}
					fk := fieldKey{typ: st, index: inst.FieldIdx}
					for _, u := range v.Users {
						if u == nil {
							continue
						}
						switch u.Operation {
						case mir.OpUnOp:
							if u.Token == token.MUL {
								continue
							}
						case mir.OpFieldAddr:
							continue
						case mir.OpStore:
							if len(u.Args) == 2 && u.Args[0] == inst.ID {
								if _, _, direct := directAllocPath(fn, inst.ID); direct {
									continue
								}
							}
						}
						// Address of this field escapes (passed to call, stored, phi, etc.).
						extMutatedField[fk] = true
					}
				}
			}
		}
	}

	// Pass 2: for each function, collect direct stores per (alloc, path) and
	// forward matching loads when the field path is immutable.
	total := 0
	for _, fn := range module.Functions {
		if fn == nil || len(fn.Blocks) == 0 {
			continue
		}
		pathKey := func(path []fieldKey) string {
			var b strings.Builder
			for i, fk := range path {
				if i > 0 {
					b.WriteByte('.')
				}
				fmt.Fprintf(&b, "%d", fk.index)
			}
			return b.String()
		}
		// Intra-block store-to-load forwarding on direct local allocation paths.
		// Handles mutable local structs (e.g. a.Value = a.Value.Resolve()) where
		// a field is stored and immediately reloaded in the same block before
		// any clobbering store or escaping call.
		nonDirectCache := make(map[*mir.Inst]bool)
		hasNonDirect := func(alloc *mir.Inst) bool {
			if v, ok := nonDirectCache[alloc]; ok {
				return v
			}
			v := allocHasNonDirectStore(fn, alloc)
			nonDirectCache[alloc] = v
			return v
		}
		intraRemoved := make(map[*mir.Inst]bool)
		intraChanged := 0
		for _, blk := range fn.Blocks {
			if blk == nil {
				continue
			}
			localVal := make(map[*mir.Inst]map[string]mir.ValueID)
			clobberAliased := func() {
				for a := range localVal {
					if hasNonDirect(a) {
						delete(localVal, a)
					}
				}
			}
			for _, inst := range blk.Instructions {
				if inst == nil {
					continue
				}
				switch inst.Operation {
				case mir.OpStore:
					if len(inst.Args) != 2 {
						continue
					}
					if alloc, path, direct := directAllocPath(fn, inst.Args[0]); direct {
						if len(path) == 0 {
							delete(localVal, alloc)
							if val := fn.Value(inst.Args[1]); val != nil && val.Type != nil &&
								(isScalar(val.Type) || isStringType(val.Type) || isNilableIRType(val.Type)) {
								localVal[alloc] = map[string]mir.ValueID{"": inst.Args[1]}
							}
						} else {
							m := localVal[alloc]
							if m == nil {
								m = make(map[string]mir.ValueID)
								localVal[alloc] = m
							}
							m[pathKey(path)] = inst.Args[1]
						}
					} else {
						clobberAliased()
					}
				case mir.OpCall:
					if inst.Call == nil || (inst.Call.Builtin != "len" && inst.Call.Builtin != "cap") {
						clobberAliased()
					}
				case mir.OpRunDefers:
					clobberAliased()
				case mir.OpUnOp:
					if inst.Token != token.MUL || len(inst.Args) != 1 || inst.ID == mir.NoValue || inst.Type == nil {
						continue
					}
					if !isScalar(inst.Type) && !isStringType(inst.Type) && !isNilableIRType(inst.Type) {
						continue
					}
					if alloc, path, direct := directAllocPath(fn, inst.Args[0]); direct {
						if m := localVal[alloc]; m != nil {
							if repl, ok := m[pathKey(path)]; ok && repl != mir.NoValue {
								if rv := fn.Value(repl); rv != nil && rv.Type != nil && mir.SameType(types.Unalias(rv.Type), types.Unalias(inst.Type)) {
									mir.ReplaceValueUses(fn, inst.ID, repl)
									intraRemoved[inst] = true
									intraChanged++
								}
							}
						}
					}
				}
			}
		}
		if intraChanged > 0 {
			eraseRemovedInsts(fn, intraRemoved)
			mir.RebuildValueUsers(fn)
			total += intraChanged
		}
		type storeInfo struct {
			count   int
			sameVal bool
			inst    *mir.Inst
			index   int
			all     []*mir.Inst
		}
		allocStores := make(map[*mir.Inst]map[string]*storeInfo)
		allocWholeStore := make(map[*mir.Inst]bool)
		instOrder := make(map[*mir.Inst]int)
		for _, blk := range fn.Blocks {
			for idx, inst := range blk.Instructions {
				if inst == nil {
					continue
				}
				instOrder[inst] = idx
				if inst.Operation != mir.OpStore || len(inst.Args) != 2 {
					continue
				}
				alloc, path, direct := directAllocPath(fn, inst.Args[0])
				if !direct {
					continue
				}
				if len(path) == 0 {
					val := fn.Value(inst.Args[1])
					if val == nil || val.Type == nil || (!isScalar(val.Type) && !isStringType(val.Type) && !isNilableIRType(val.Type)) {
						allocWholeStore[alloc] = true
						continue
					}
					if !allocOnlyDirectLoadStoreIR(fn, alloc) {
						allocWholeStore[alloc] = true
						continue
					}
				} else if val := fn.Value(inst.Args[1]); val != nil && val.Type != nil {
					if _, isSt := types.Unalias(val.Type).Underlying().(*types.Struct); isSt {
						allocWholeStore[alloc] = true
						continue
					}
				}
				m := allocStores[alloc]
				if m == nil {
					m = make(map[string]*storeInfo)
					allocStores[alloc] = m
				}
				pk := pathKey(path)
				si := m[pk]
				if si == nil {
					si = &storeInfo{inst: inst, index: idx, sameVal: true}
					m[pk] = si
				} else if si.inst.Args[1] != inst.Args[1] {
					si.sameVal = false
				}
				si.count++
				si.all = append(si.all, inst)
			}
		}

		var dt *domTree
		if len(fn.Blocks) > 1 {
			dt = buildDomTree(fn)
		}
		blockInCycle := func(target *mir.Block) bool {
			seen := make(map[*mir.Block]bool)
			var queue []*mir.Block
			for _, s := range target.Successors {
				if s == target {
					return true
				}
				if s != nil && !seen[s] {
					seen[s] = true
					queue = append(queue, s)
				}
			}
			for len(queue) > 0 {
				cur := queue[0]
				queue = queue[1:]
				for _, s := range cur.Successors {
					if s == target {
						return true
					}
					if s != nil && !seen[s] {
						seen[s] = true
						queue = append(queue, s)
					}
				}
			}
			return false
		}
		removed := make(map[*mir.Inst]bool)
		for _, blk := range fn.Blocks {
			for idx, inst := range blk.Instructions {
				if inst == nil || inst.Operation != mir.OpUnOp || inst.Token != token.MUL || len(inst.Args) != 1 || inst.ID == mir.NoValue || inst.Type == nil {
					continue
				}
				if !isScalar(inst.Type) && !isStringType(inst.Type) && !isNilableIRType(inst.Type) {
					continue
				}
				alloc, path, direct := directAllocPath(fn, inst.Args[0])
				if !direct || allocWholeStore[alloc] {
					continue
				}
				if len(path) == 0 && !allocOnlyDirectLoadStoreIR(fn, alloc) {
					continue
				}
				mutated := false
				if allocHasNonDirectStore(fn, alloc) {
					if av := fn.Value(alloc.ID); av != nil && av.Type != nil {
						if ptr, ok := types.Unalias(av.Type).Underlying().(*types.Pointer); ok {
							if _, isArr := types.Unalias(ptr.Elem()).Underlying().(*types.Array); isArr {
								mutated = true
							}
						}
					}
					for _, fk := range path {
						if extMutatedStruct[fk.typ] || extMutatedField[fk] {
							mutated = true
							break
						}
					}
				}
				if mutated {
					continue
				}
				pk := pathKey(path)
				var si *storeInfo
				if m := allocStores[alloc]; m != nil {
					si = m[pk]
				}
				var repl mir.ValueID
				if si == nil {
					repl = fn.NewConst(sroaZeroConst(inst.Type), inst.Type)
				} else if (si.count == 1 || si.sameVal) && !blockInCycle(si.inst.Block) {
					if blk == si.inst.Block {
						if idx <= si.index {
							continue
						}
					} else if dt == nil || !dt.dominates(si.inst.Block.Index, blk.Index) {
						continue
					}
					repl = si.inst.Args[1]
				} else if !hasNonDirect(alloc) && dt != nil && len(si.all) > 1 {
					// General reaching-store forwarding for non-aliased local
					// allocations with multiple stores (e.g. a peeled loop
					// iteration before a loop body that updates the same struct).
					// Find the deepest dominating store block B_S != blk and verify
					// via backward BFS from blk to B_S that no other store to
					// (alloc, pk) can execute between B_S and this load.
					var domStore *mir.Inst
					hasStoreInBlk := false
					hasStoreBeforeLoad := false
					storeBlocks := make(map[*mir.Block]bool, len(si.all))
					for _, st := range si.all {
						if st == nil || st.Block == nil {
							continue
						}
						storeBlocks[st.Block] = true
						if st.Block == blk {
							hasStoreInBlk = true
							if instOrder[st] < idx {
								hasStoreBeforeLoad = true
							}
							continue
						}
						if !dt.dominates(st.Block.Index, blk.Index) {
							continue
						}
						if domStore == nil ||
							(st.Block == domStore.Block && instOrder[st] > instOrder[domStore]) ||
							(st.Block != domStore.Block && dt.dominates(domStore.Block.Index, st.Block.Index)) {
							domStore = st
						}
					}
					if domStore == nil || hasStoreBeforeLoad {
						continue
					}
					clobbered := false
					visited := make(map[*mir.Block]bool)
					queue := make([]*mir.Block, 0, len(blk.Predecessors))
					for _, p := range blk.Predecessors {
						if p == nil || p == domStore.Block || visited[p] {
							continue
						}
						visited[p] = true
						queue = append(queue, p)
					}
					for len(queue) > 0 {
						cur := queue[0]
						queue = queue[1:]
						if cur == blk {
							if hasStoreInBlk {
								clobbered = true
								break
							}
						} else if storeBlocks[cur] {
							clobbered = true
							break
						}
						for _, p := range cur.Predecessors {
							if p == nil || p == domStore.Block || visited[p] {
								continue
							}
							visited[p] = true
							queue = append(queue, p)
						}
					}
					if clobbered {
						continue
					}
					repl = domStore.Args[1]
				} else {
					continue
				}
				if repl == mir.NoValue {
					continue
				}
				replaceValueUsesIR(fn, inst.ID, repl)
				removed[inst] = true
				total++
			}
		}
		if len(removed) > 0 {
			eraseRemovedInsts(fn, removed)
		}
	}
	return total
}

func findNextInlinableCallIR(
	module *mir.Module,
	caller *mir.Func,
	funcIdx map[*mir.Func]int,
	entrySet map[*mir.Func]bool,
	callSiteCount map[*mir.Func]int,
	recursive map[*mir.Func]bool,
	sizes types.Sizes,
	hooks InlineHooks,
) (*mir.Block, int, *mir.Func) {
	if caller.Synthetic != "" && len(caller.TypeArgs) == 0 {
		return nil, -1, nil
	}
	for _, blk := range caller.Blocks {
		if blk == nil {
			continue
		}
		for idx, inst := range blk.Instructions {
			if inst == nil || inst.Operation != mir.OpCall || inst.Call == nil {
				continue
			}
			if inst.Call.IsInvoke || inst.Call.StaticCallee == nil {
				continue
			}
			// Only inline direct syntactic calls (not closed function-value calls).
			if inst.Call.Value != mir.NoValue {
				if cv := caller.Value(inst.Call.Value); cv == nil || cv.Kind != mir.ValFunc {
					continue
				}
			}
			callee := inst.Call.StaticCallee
			if _, ok := funcIdx[callee]; !ok {
				continue
			}
			if entrySet[callee] {
				continue
			}
			if !isInlineEligibleCalleeIR(module, caller, callee, inst, callSiteCount[callee], recursive[callee], sizes, hooks) {
				continue
			}
			return blk, idx, callee
		}
	}
	return nil, -1, nil
}

// matchEndianWriteCalleeIR recognizes any pure single-block leaf function
// whose body writes a 16-, 32-, or 64-bit unsigned integer into a []byte
// parameter in little- or big-endian byte order, regardless of package origin.
func matchEndianWriteCalleeIR(fn *mir.Func) (width int, big bool, sliceArgIdx, valArgIdx int, ok bool) {
	if !isByteSliceLeafCalleeIR(fn) {
		return 0, false, -1, -1, false
	}
	sliceArgIdx, valArgIdx = -1, -1
	for i, pID := range fn.Params {
		pv := fn.Value(pID)
		if pv == nil {
			continue
		}
		if sl, isSlice := types.Unalias(pv.Type).Underlying().(*types.Slice); isSlice && isByteType(sl.Elem()) {
			sliceArgIdx = i
		} else if isInteger(pv.Type) && !isSigned(pv.Type) {
			switch scalarWidth(pv.Type) {
			case 16, 32, 64:
				valArgIdx = i
				width = scalarWidth(pv.Type) / 8
			}
		}
	}
	if sliceArgIdx < 0 || valArgIdx < 0 || width == 0 {
		return 0, false, -1, -1, false
	}
	sliceParamID := fn.Params[sliceArgIdx]
	valParamID := fn.Params[valArgIdx]
	shifts := make(map[int64]int64, width)
	for _, inst := range fn.Blocks[0].Instructions {
		if inst == nil || inst.Operation != mir.OpStore || len(inst.Args) != 2 {
			continue
		}
		addr := fn.Value(inst.Args[0])
		if addr == nil || addr.Def == nil || addr.Def.Operation != mir.OpIndexAddr || len(addr.Def.Args) != 2 || addr.Def.Args[0] != sliceParamID {
			return 0, false, -1, -1, false
		}
		byteIdx, isConst := constantInt64ValueIR(fn.Value(addr.Def.Args[1]))
		if !isConst || byteIdx < 0 || byteIdx >= int64(width) {
			return 0, false, -1, -1, false
		}
		stored := fn.Value(inst.Args[1])
		if stored == nil || stored.Def == nil || stored.Def.Operation != mir.OpConvert || len(stored.Def.Args) != 1 {
			return 0, false, -1, -1, false
		}
		src := fn.Value(stored.Def.Args[0])
		if src == nil {
			return 0, false, -1, -1, false
		}
		if src.ID == valParamID {
			shifts[byteIdx] = 0
			continue
		}
		if src.Def != nil && src.Def.Operation == mir.OpBinOp && src.Def.Token == token.SHR &&
			len(src.Def.Args) == 2 && src.Def.Args[0] == valParamID {
			sh, shConst := constantInt64ValueIR(fn.Value(src.Def.Args[1]))
			if !shConst {
				return 0, false, -1, -1, false
			}
			shifts[byteIdx] = sh
			continue
		}
		return 0, false, -1, -1, false
	}
	if len(shifts) != width {
		return 0, false, -1, -1, false
	}
	isLE, isBE := true, true
	for i := int64(0); i < int64(width); i++ {
		sh, present := shifts[i]
		if !present {
			return 0, false, -1, -1, false
		}
		if sh != i*8 {
			isLE = false
		}
		if sh != (int64(width)-1-i)*8 {
			isBE = false
		}
	}
	if !isLE && !isBE {
		return 0, false, -1, -1, false
	}
	return width, isBE, sliceArgIdx, valArgIdx, true
}

// isPureStringHelperCalleeIR reports whether callee is a small pure function
// taking and returning strings (such as a prefix/suffix trimmer) with no
// allocations or panics. Inlining these helpers avoids returning a stack-backed
// string pointer through a caller-frame result slot, which the Linux BPF
// verifier rejects ("cannot spill pointers to stack into stack frame of the caller").
func isPureStringHelperCalleeIR(caller, callee *mir.Func) bool {
	if callee == nil || len(callee.Blocks) == 0 || callee.Recover != nil || len(callee.FreeVars) != 0 {
		return false
	}
	if callee.Signature == nil || callee.Signature.Results().Len() == 0 {
		return false
	}
	res := callee.Signature.Results()
	if res.Len() > 1 && (caller == nil || caller.PkgPath == callee.PkgPath) {
		return false
	}
	hasStringResult := false
	for i := range res.Len() {
		rt := res.At(i).Type()
		if isStringType(rt) {
			hasStringResult = true
		} else if !isInlineSafeScalarReturnTypeIR(rt) {
			return false
		}
	}
	if !hasStringResult {
		return false
	}
	for _, pID := range callee.Params {
		pv := callee.Value(pID)
		if pv == nil || (!isStringType(pv.Type) && !isInlineSafeParamTypeIR(pv.Type)) {
			return false
		}
	}
	for _, blk := range callee.Blocks {
		if blk == nil {
			continue
		}
		for _, inst := range blk.Instructions {
			if inst == nil {
				continue
			}
			switch inst.Operation {
			case mir.OpAlloc, mir.OpMakeSlice, mir.OpMakeMap, mir.OpMakeChan, mir.OpMakeClosure, mir.OpDefer, mir.OpGo, mir.OpPanic, mir.OpRunDefers:
				return false
			}
		}
	}
	return true
}

// isForwardingWrapperCalleeIR reports whether callee is a trivial single-block
// forwarding wrapper (`return target(params...)`), regardless of package
// origin. Inlining forwarding wrappers eliminates redundant BPF call frames
// (and avoids spilling stack pointers across caller frames).
func isForwardingWrapperCalleeIR(callee *mir.Func) bool {
	if callee == nil || len(callee.Blocks) != 1 || callee.Recover != nil || len(callee.FreeVars) != 0 {
		return false
	}
	insns := callee.Blocks[0].Instructions
	if len(insns) != 2 {
		return false
	}
	call, ret := insns[0], insns[1]
	if call == nil || ret == nil || call.Operation != mir.OpCall || call.Call == nil ||
		call.Call.IsInvoke || call.Call.StaticCallee == nil || ret.Operation != mir.OpReturn {
		return false
	}
	if len(call.Call.Args) != len(callee.Params) {
		return false
	}
	for i, arg := range call.Call.Args {
		if arg != callee.Params[i] {
			return false
		}
	}
	if len(ret.Args) == 0 {
		return call.ID == mir.NoValue
	}
	return len(ret.Args) == 1 && ret.Args[0] == call.ID
}

// isByteSliceLeafCalleeIR reports whether callee is a pure single-block leaf
// function taking at least one []byte parameter (such as an endian reader/writer
// or packet-header helper) with no calls, allocations, or control flow.
// Inlining these leaves across packages preserves packet-view bounds proofs
// without package-specific special cases.
func isByteSliceLeafCalleeIR(callee *mir.Func) bool {
	if callee == nil || len(callee.Blocks) != 1 || callee.Recover != nil || len(callee.FreeVars) != 0 {
		return false
	}
	hasByteSliceParam := false
	for _, pID := range callee.Params {
		pv := callee.Value(pID)
		if pv == nil {
			return false
		}
		if sl, ok := types.Unalias(pv.Type).Underlying().(*types.Slice); ok && isByteType(sl.Elem()) {
			hasByteSliceParam = true
		}
	}
	if !hasByteSliceParam {
		return false
	}
	for _, inst := range callee.Blocks[0].Instructions {
		if inst == nil {
			continue
		}
		switch inst.Operation {
		case mir.OpCall, mir.OpAlloc, mir.OpMakeSlice, mir.OpMakeMap, mir.OpMakeChan, mir.OpMakeClosure, mir.OpDefer, mir.OpGo, mir.OpPanic, mir.OpRunDefers:
			return false
		}
	}
	return true
}

func calleeReturnsLocalBackingIR(callee *mir.Func) bool {
	if callee == nil {
		return false
	}
	// Collect local allocations and check if any returned string or slice
	// traces back to a local alloc/makeslice inside callee.
	localAllocs := make(map[mir.ValueID]bool)
	for _, blk := range callee.Blocks {
		if blk == nil {
			continue
		}
		for _, inst := range blk.Instructions {
			if inst != nil && (inst.Operation == mir.OpAlloc || inst.Operation == mir.OpMakeSlice) && inst.ID != mir.NoValue {
				localAllocs[inst.ID] = true
			}
		}
	}
	if len(localAllocs) == 0 {
		return false
	}
	var tracesToLocal func(id mir.ValueID, seen map[mir.ValueID]bool) bool
	tracesToLocal = func(id mir.ValueID, seen map[mir.ValueID]bool) bool {
		if id == mir.NoValue || seen[id] {
			return false
		}
		if localAllocs[id] {
			return true
		}
		seen[id] = true
		v := callee.Value(id)
		if v == nil || v.Def == nil {
			return false
		}
		switch v.Def.Operation {
		case mir.OpSlice, mir.OpConvert, mir.OpChangeType, mir.OpIndexAddr, mir.OpFieldAddr:
			if len(v.Def.Args) > 0 && tracesToLocal(v.Def.Args[0], seen) {
				return true
			}
		case mir.OpPhi:
			for _, edge := range v.Def.PhiEdges {
				if tracesToLocal(edge.Value, seen) {
					return true
				}
			}
		}
		return false
	}
	for _, blk := range callee.Blocks {
		if blk == nil {
			continue
		}
		for _, inst := range blk.Instructions {
			if inst == nil || inst.Operation != mir.OpReturn {
				continue
			}
			for _, arg := range inst.Args {
				av := callee.Value(arg)
				if av == nil || av.Type == nil {
					continue
				}
				_, isSlice := types.Unalias(av.Type).Underlying().(*types.Slice)
				_, isPtr := types.Unalias(av.Type).Underlying().(*types.Pointer)
				if (isStringType(av.Type) || isSlice || isPtr) && tracesToLocal(arg, make(map[mir.ValueID]bool)) {
					return true
				}
			}
		}
	}
	return false
}

// isTinyStringToScalarCalleeIR reports whether callee is a tiny pure function
// taking a string parameter and returning a scalar (such as a keyword lookup
// or predicate). Inlining avoids spilling stack-backed string pointers across
// BPF subprogram call frames.
func isTinyStringToScalarCalleeIR(callee *mir.Func) bool {
	if callee == nil || len(callee.Blocks) == 0 || callee.Recover != nil || len(callee.FreeVars) != 0 ||
		callee.Signature == nil || callee.Signature.Results().Len() != 1 || functionIRInsnCount(callee) > 32 {
		return false
	}
	if !isInlineSafeScalarReturnTypeIR(callee.Signature.Results().At(0).Type()) {
		return false
	}
	hasString := false
	for _, pID := range callee.Params {
		pv := callee.Value(pID)
		if pv == nil {
			return false
		}
		if isStringType(pv.Type) {
			hasString = true
		} else if !isInlineSafeNonSliceParamTypeIR(pv.Type) {
			return false
		}
	}
	if !hasString {
		return false
	}
	for _, blk := range callee.Blocks {
		if blk == nil {
			continue
		}
		for _, inst := range blk.Instructions {
			if inst == nil {
				continue
			}
			switch inst.Operation {
			case mir.OpAlloc, mir.OpMakeSlice, mir.OpMakeMap, mir.OpMakeChan, mir.OpMakeClosure, mir.OpDefer, mir.OpGo, mir.OpPanic, mir.OpRunDefers:
				return false
			}
		}
	}
	return true
}

func isInlineEligibleCalleeIR(module *mir.Module, caller, callee *mir.Func, call *mir.Inst, callSiteCount int, recursive bool, sizes types.Sizes, hooks InlineHooks) bool {
	if !canInlineCalleeIR(module, caller, callee, call, callSiteCount, recursive, sizes, hooks) {
		return false
	}
	mandatoryNonABI := calleeNeedsMandatoryNonABIInlineIR(module, caller, callee, call, sizes)
	returnsFunc := calleeReturnsFuncIR(callee)
	byteSliceLeaf := isByteSliceLeafCalleeIR(callee)
	forwardingWrapper := isForwardingWrapperCalleeIR(callee)
	stringHelper := isPureStringHelperCalleeIR(caller, callee) || isTinyStringToScalarCalleeIR(callee)
	provenanceInline := calleeNeedsProvenanceInlineIR(module, caller, callee, call, sizes, hooks) || mandatoryNonABI
	microInline := provenanceInline && isMicroInlineCalleeIR(module, caller, callee, call)
	pureLeafMicro := isPureLeafMicroCalleeIR(module, caller, callee, call)
	if caller.PkgPath != callee.PkgPath && !microInline && !pureLeafMicro && !byteSliceLeaf && !forwardingWrapper && !stringHelper && !provenanceInline && !isConstructorCalleeIR(module, caller, callee, call) {
		return false
	}
	recoverOnlyDefer := module != nil && module.Entry != nil && caller.PkgPath == module.Entry.PkgPath && isRecoverOnlyDeferCalleeIR(callee)
	if (callee.Synthetic != "" && !pureLeafMicro && (!provenanceInline || len(callee.TypeArgs) == 0)) || len(callee.FreeVars) != 0 || len(callee.Blocks) == 0 || (callee.Recover != nil && !recoverOnlyDefer) {
		return false
	}
	if hasNoInlineDirectiveIR(callee) {
		return false
	}
	if len(callee.BoundedRecursionIR) != 0 {
		return false
	}
	if len(call.Call.Args) != len(callee.Params) {
		return false
	}
	constructorInline := isConstructorCalleeIR(module, caller, callee, call)
	if !forwardingWrapper && !stringHelper && !microInline && callee.Signature != nil {
		res := callee.Signature.Results()
		if !provenanceInline && !constructorInline {
			if res.Len() > 1 {
				return false
			}
			if res.Len() == 1 && !isInlineSafeScalarReturnTypeIR(res.At(0).Type()) {
				return false
			}
		} else if !constructorInline {
			for i := range res.Len() {
				rt := res.At(i).Type()
				if returnsFunc {
					if _, isSig := types.Unalias(rt).Underlying().(*types.Signature); isSig {
						continue
					}
				}
				if !isInlineSafeReturnTypeIR(rt) {
					return false
				}
			}
		}
		if res.Len() > 1 && call.ID != mir.NoValue {
			cv := caller.Value(call.ID)
			if cv == nil {
				return false
			}
			for _, u := range cv.Users {
				if u == nil || u.Operation != mir.OpExtract || u.FieldIdx < 0 || u.FieldIdx >= res.Len() {
					return false
				}
			}
		}
		if res.Len() == 1 && !constructorInline && calleeReturnsLocalBackingIR(callee) {
			_, returnsSlice := types.Unalias(res.At(0).Type()).Underlying().(*types.Slice)
			returnsString := isStringType(res.At(0).Type())
			nonRoot := module == nil || module.Entry == nil || callee.PkgPath != module.Entry.PkgPath
			if !(provenanceInline && (returnsSlice || returnsString) && nonRoot) {
				return false
			}
		}
	}
	resolver := mir.RegionResolver{Module: module, Sizes: sizes}
	for k, pID := range callee.Params {
		pv := callee.Value(pID)
		if pv == nil {
			return false
		}
		if forwardingWrapper || (stringHelper && isStringType(pv.Type)) {
			continue
		}
		if byteSliceLeaf {
			if sl, ok := types.Unalias(pv.Type).Underlying().(*types.Slice); ok && isByteType(sl.Elem()) {
				continue
			}
		}
		if !provenanceInline && !microInline && !pureLeafMicro && !constructorInline {
			if !isInlineSafeNonSliceParamTypeIR(pv.Type) {
				return false
			}
		} else if _, isSig := types.Unalias(pv.Type).Underlying().(*types.Signature); isSig {
			av := caller.Value(call.Call.Args[k])
			isStaticFunc := av != nil && av.Kind == mir.ValFunc && av.Callee != nil
			if !isStaticFunc {
				return false
			}
		} else if !isInlineSafeParamTypeIR(pv.Type) {
			return false
		}
		argID := call.Call.Args[k]
		if arg := caller.Value(argID); arg != nil && arg.IsNil() {
			continue
		}
		// Never inline calls passing kernel-field/borrowed kernel pointers so
		// kernel field escape diagnostics remain intact.
		if _, isPtr := types.Unalias(pv.Type).Underlying().(*types.Pointer); isPtr {
			ref := resolver.Reference(caller, argID)
			for _, reg := range ref.Regions {
				if reg.Kind == mir.RegionKernel || reg.Kernel != nil {
					return false
				}
			}
		}
	}
	// Do not inline callees referenced by closures in caller.
	for _, blk := range caller.Blocks {
		if blk == nil {
			continue
		}
		for _, inst := range blk.Instructions {
			if inst != nil && inst.Operation == mir.OpMakeClosure {
				for _, arg := range inst.Args {
					if v := caller.Value(arg); v != nil && v.Kind == mir.ValFunc && v.Callee == callee {
						return false
					}
				}
			}
		}
	}
	hasReturn := false
	for _, blk := range callee.Blocks {
		if blk == nil {
			continue
		}
		for _, inst := range blk.Instructions {
			if inst == nil {
				continue
			}
			switch inst.Operation {
			case mir.OpDefer, mir.OpRunDefers:
				if !recoverOnlyDefer {
					return false
				}
			case mir.OpGo, mir.OpMakeChan:
				return false
			case mir.OpMakeClosure:
				if !returnsFunc && !recoverOnlyDefer {
					return false
				}
			case mir.OpPanic:
				if !provenanceInline {
					return false
				}
			case mir.OpReturn:
				hasReturn = true
			case mir.OpCall:
				if inst.Call == nil || inst.Call.Builtin == "recover" {
					return false
				}
				if inst.Call.IsInvoke {
					if !provenanceInline {
						return false
					}
					continue
				}
				if inst.Call.StaticCallee == nil && inst.Call.StaticExt == nil && inst.Call.Builtin == "" {
					isFuncParam := false
					for _, pID := range callee.Params {
						if pID == inst.Call.Value {
							isFuncParam = true
							break
						}
					}
					if !isFuncParam && !provenanceInline {
						return false
					}
				}
			}
		}
	}
	return hasReturn
}

func isInlineSafeScalarReturnTypeIR(typ types.Type) bool {
	if typ == nil {
		return true
	}
	basic, ok := types.Unalias(typ).Underlying().(*types.Basic)
	if !ok {
		return false
	}
	info := basic.Info()
	return info&(types.IsBoolean|types.IsInteger) != 0
}

func isInlineSafeNonSliceParamTypeIR(typ types.Type) bool {
	return isInlineSafeTypeSeenIR(typ, make(map[types.Type]bool), false, false, false)
}

func isInlineSafeReturnTypeIR(typ types.Type) bool {
	return isInlineSafeTypeSeenIR(typ, make(map[types.Type]bool), false, true, true)
}

func isInlineSafeParamTypeIR(typ types.Type) bool {
	return isInlineSafeTypeSeenIR(typ, make(map[types.Type]bool), false, false, true)
}

func isInlineSafeTypeSeenIR(typ types.Type, seen map[types.Type]bool, inStruct, allowNil, allowSlice bool) bool {
	if typ == nil {
		return allowNil
	}
	typ = types.Unalias(typ)
	if seen[typ] {
		return true
	}
	seen[typ] = true
	defer delete(seen, typ)
	if named, ok := typ.(*types.Named); ok {
		if obj := named.Obj(); obj != nil {
			if allowSlice && obj.Pkg() == nil && obj.Name() == "error" {
				return true
			}
			if obj.Pkg() != nil && obj.Pkg().Path() == "ruraq.dev" {
				return false
			}
		}
	}
	switch u := typ.Underlying().(type) {
	case *types.Basic:
		info := u.Info()
		if allowSlice {
			return info&(types.IsBoolean|types.IsInteger|types.IsString) != 0 || u.Kind() == types.UnsafePointer
		}
		return info&(types.IsBoolean|types.IsInteger) != 0
	case *types.Slice:
		return allowSlice && isInlineSafeTypeSeenIR(u.Elem(), seen, inStruct, allowNil, allowSlice)
	case *types.Pointer:
		return isInlineSafeTypeSeenIR(u.Elem(), seen, inStruct, allowNil, allowSlice)
	case *types.Array:
		if allowSlice && u.Len() == 0 {
			return true
		}
		return isInlineSafeTypeSeenIR(u.Elem(), seen, inStruct, allowNil, allowSlice)
	case *types.Interface:
		return allowSlice
	case *types.Signature:
		return allowSlice && inStruct
	case *types.Struct:
		for i := 0; i < u.NumFields(); i++ {
			if !isInlineSafeTypeSeenIR(u.Field(i).Type(), seen, true, allowNil, allowSlice) {
				return false
			}
		}
		return true
	default:
		return false
	}
}

func remapInstOperandsIR(ci, oi *mir.Inst, mapVal func(mir.ValueID) mir.ValueID, blockMap map[*mir.Block]*mir.Block) {
	if len(oi.Args) > 0 {
		ci.Args = make([]mir.ValueID, len(oi.Args))
		for k, a := range oi.Args {
			ci.Args[k] = mapVal(a)
		}
	}
	if len(oi.PhiEdges) > 0 {
		ci.PhiEdges = make([]mir.PhiEdge, len(oi.PhiEdges))
		for k, e := range oi.PhiEdges {
			ci.PhiEdges[k] = mir.PhiEdge{Pred: blockMap[e.Pred], Value: mapVal(e.Value)}
		}
	}
	if oi.Call != nil {
		cc := *oi.Call
		cc.Value = mapVal(oi.Call.Value)
		if len(oi.Call.Args) > 0 {
			cc.Args = make([]mir.ValueID, len(oi.Call.Args))
			for k, a := range oi.Call.Args {
				cc.Args[k] = mapVal(a)
			}
		}
		ci.Call = &cc
		syncCallArgsIR(ci)
	}
	if oi.Select != nil {
		sel := &mir.SelectData{Blocking: oi.Select.Blocking, States: make([]mir.SelectState, len(oi.Select.States))}
		for k, st := range oi.Select.States {
			st.Chan, st.Send = mapVal(st.Chan), mapVal(st.Send)
			sel.States[k] = st
		}
		ci.Select = sel
	}
	if len(oi.Targets) > 0 {
		ci.Targets = make([]*mir.Block, len(oi.Targets))
		for k, t := range oi.Targets {
			ci.Targets[k] = blockMap[t]
		}
	}
}

func inlineCallSiteIR(module *mir.Module, caller *mir.Func, callBlock *mir.Block, callIdx int, callee *mir.Func) bool {
	call := callBlock.Instructions[callIdx]
	stripRecoverDefers := isRecoverOnlyDeferCalleeIR(callee)
	caller.NoPanicDefer = caller.NoPanicDefer || callee.NoPanicDefer || stripRecoverDefers
	skipInsts := make(map[*mir.Inst]bool)
	if stripRecoverDefers {
		for _, blk := range callee.Blocks {
			if blk == nil || blk == callee.Recover {
				continue
			}
			for _, inst := range blk.Instructions {
				if inst == nil {
					continue
				}
				if inst.Operation == mir.OpDefer || inst.Operation == mir.OpRunDefers {
					skipInsts[inst] = true
					if inst.Operation == mir.OpDefer && inst.Call != nil {
						if fv := callee.Value(inst.Call.Value); fv != nil && fv.Def != nil && fv.Def.Operation == mir.OpMakeClosure && len(fv.Users) == 1 {
							skipInsts[fv.Def] = true
						}
					}
				}
			}
		}
	}
	if len(caller.Values) == 0 {
		caller.Values = []*mir.Value{nil}
	}

	valMap := make([]mir.ValueID, len(callee.Values))
	for k, pID := range callee.Params {
		if int(pID) < len(valMap) {
			valMap[pID] = call.Call.Args[k]
		}
	}
	for id := mir.ValueID(1); int(id) < len(callee.Values); id++ {
		v := callee.Values[id]
		if v == nil || valMap[id] != mir.NoValue || v.Kind == mir.ValInstr || v.Kind == mir.ValParam || v.Kind == mir.ValFreeVar {
			continue
		}
		newID := mir.ValueID(len(caller.Values))
		caller.Values = append(caller.Values, &mir.Value{
			ID:       newID,
			Kind:     v.Kind,
			Name:     v.Name,
			Type:     v.Type,
			Pos:      call.Position,
			Function: caller,
			Index:    v.Index,
			Const:    v.Const,
			Global:   v.Global,
			Callee:   v.Callee,
			ExtFunc:  v.ExtFunc,
			Builtin:  v.Builtin,
		})
		valMap[id] = newID
	}

	// Split callBlock into before (stays in callBlock) and after (new afterBlock).
	beforeInstrs := append([]*mir.Inst(nil), callBlock.Instructions[:callIdx]...)
	afterInstrs := append([]*mir.Inst(nil), callBlock.Instructions[callIdx+1:]...)
	afterBlock := &mir.Block{
		Function:     caller,
		Instructions: afterInstrs,
		Successors:   append([]*mir.Block(nil), callBlock.Successors...),
	}
	for _, inst := range afterBlock.Instructions {
		inst.Block = afterBlock
	}
	for _, succ := range afterBlock.Successors {
		for _, inst := range succ.Instructions {
			if inst.Operation == mir.OpPhi {
				for eIdx := range inst.PhiEdges {
					if inst.PhiEdges[eIdx].Pred == callBlock {
						inst.PhiEdges[eIdx].Pred = afterBlock
					}
				}
			}
		}
	}

	// Allocate cloned callee blocks and instructions (pass 1: ValueIDs).
	clonedBlocks := make([]*mir.Block, 0, len(callee.Blocks))
	blockMap := make(map[*mir.Block]*mir.Block, len(callee.Blocks))
	for _, oldBlk := range callee.Blocks {
		if stripRecoverDefers && oldBlk == callee.Recover {
			continue
		}
		nb := &mir.Block{Function: caller}
		clonedBlocks = append(clonedBlocks, nb)
		blockMap[oldBlk] = nb
	}

	instMap := make(map[*mir.Inst]*mir.Inst, functionIRInsnCount(callee))
	for _, oldBlk := range callee.Blocks {
		newBlk, ok := blockMap[oldBlk]
		if !ok {
			continue
		}
		newBlk.Instructions = make([]*mir.Inst, 0, len(oldBlk.Instructions))
		for _, oldInst := range oldBlk.Instructions {
			if oldInst.Operation == mir.OpReturn || skipInsts[oldInst] {
				continue
			}
			ci := &mir.Inst{
				Token:     oldInst.Token,
				CommaOk:   oldInst.CommaOk,
				FieldIdx:  oldInst.FieldIdx,
				Heap:      oldInst.Heap,
				ChanDir:   oldInst.ChanDir,
				IsString:  oldInst.IsString,
				Asserted:  oldInst.Asserted,
				Operation: oldInst.Operation,
				Type:      oldInst.Type,
				Position:  oldInst.Position,
				Block:     newBlk,
			}
			if oldInst.ID != mir.NoValue {
				newID := mir.ValueID(len(caller.Values))
				pos := oldInst.Position
				if oldVal := callee.Value(oldInst.ID); oldVal != nil && oldVal.Pos.IsValid() {
					pos = oldVal.Pos
				}
				caller.Values = append(caller.Values, &mir.Value{
					ID:       newID,
					Kind:     mir.ValInstr,
					Type:     oldInst.Type,
					Pos:      pos,
					Function: caller,
					Def:      ci,
				})
				ci.ID = newID
				valMap[oldInst.ID] = newID
			}
			instMap[oldInst] = ci
			newBlk.Instructions = append(newBlk.Instructions, ci)
		}
	}

	mapVal := func(id mir.ValueID) mir.ValueID {
		if id == mir.NoValue || int(id) >= len(valMap) {
			return mir.NoValue
		}
		return valMap[id]
	}

	// Pass 2: remap operands, phi edges, call operands, targets, and returns.
	numResults := 0
	if callee.Signature != nil {
		numResults = callee.Signature.Results().Len()
	}
	var returns []mir.PhiEdge
	var multiReturns [][]mir.PhiEdge
	if numResults > 1 {
		multiReturns = make([][]mir.PhiEdge, numResults)
	}
	for _, oldBlk := range callee.Blocks {
		newBlk, ok := blockMap[oldBlk]
		if !ok {
			continue
		}
		hasReturn := false
		for _, oldInst := range oldBlk.Instructions {
			if skipInsts[oldInst] {
				continue
			}
			if oldInst.Operation == mir.OpReturn {
				hasReturn = true
				if numResults > 1 {
					for f := 0; f < numResults; f++ {
						var rv mir.ValueID
						if f < len(oldInst.Args) {
							rv = mapVal(oldInst.Args[f])
						}
						multiReturns[f] = append(multiReturns[f], mir.PhiEdge{Pred: newBlk, Value: rv})
					}
				} else {
					retVal := mir.NoValue
					if len(oldInst.Args) == 1 {
						retVal = mapVal(oldInst.Args[0])
					}
					returns = append(returns, mir.PhiEdge{Pred: newBlk, Value: retVal})
				}
				newBlk.Instructions = append(newBlk.Instructions, &mir.Inst{
					Operation: mir.OpJump,
					Position:  call.Position,
					Block:     newBlk,
					Targets:   []*mir.Block{afterBlock},
				})
				newBlk.Successors = []*mir.Block{afterBlock}
				continue
			}
			ci := instMap[oldInst]
			remapInstOperandsIR(ci, oldInst, mapVal, blockMap)
			if cc := ci.Call; cc != nil && cc.StaticCallee == nil && cc.StaticExt == nil && cc.Builtin == "" && !cc.IsInvoke && cc.Value != mir.NoValue {
				if target := caller.Value(cc.Value); target != nil {
					if target.Kind == mir.ValFunc && target.Callee != nil {
						cc.Value = mir.NoValue
						cc.StaticCallee = target.Callee
						cc.StaticTargets = []*mir.Func{target.Callee}
						cc.StaticResolution = mir.CallResolution{Kind: mir.CallResolveOrdinaryBody}
						cc.TargetResolutions = []mir.CallResolution{{Kind: mir.CallResolveOrdinaryBody}}
						syncCallArgsIR(ci)
					} else if target.Def != nil && target.Def.Operation == mir.OpMakeClosure && len(target.Def.Args) > 0 {
						if fnVal := caller.Value(target.Def.Args[0]); fnVal != nil && fnVal.Kind == mir.ValFunc && fnVal.Callee != nil {
							cc.StaticCallee = fnVal.Callee
							cc.StaticTargets = []*mir.Func{fnVal.Callee}
							cc.StaticResolution = mir.CallResolution{Kind: mir.CallResolveOrdinaryBody}
							cc.TargetResolutions = []mir.CallResolution{{Kind: mir.CallResolveOrdinaryBody}}
							syncCallArgsIR(ci)
						}
					}
				}
			}
		}
		if !hasReturn && len(oldBlk.Successors) > 0 {
			newBlk.Successors = make([]*mir.Block, len(oldBlk.Successors))
			for k, s := range oldBlk.Successors {
				newBlk.Successors[k] = blockMap[s]
			}
		}
	}

	// Connect callBlock -> clonedBlocks[0].
	beforeInstrs = append(beforeInstrs, &mir.Inst{
		Operation: mir.OpJump,
		Position:  call.Position,
		Block:     callBlock,
		Targets:   []*mir.Block{clonedBlocks[0]},
	})
	callBlock.Instructions = beforeInstrs
	callBlock.Successors = []*mir.Block{clonedBlocks[0]}

	// Insert clonedBlocks and afterBlock immediately after callBlock so
	// caller.Blocks preserves RPO/dominator-before-use order for regalloc.
	insertAt := len(caller.Blocks)
	for i, blk := range caller.Blocks {
		if blk == callBlock {
			insertAt = i + 1
			break
		}
	}
	tail := append([]*mir.Block(nil), caller.Blocks[insertAt:]...)
	caller.Blocks = append(caller.Blocks[:insertAt], clonedBlocks...)
	caller.Blocks = append(caller.Blocks, afterBlock)
	caller.Blocks = append(caller.Blocks, tail...)

	// Wire return value(s) into caller.
	replaceCallUses := func(oldID, newID mir.ValueID) {
		replaceValueUsesIR(caller, oldID, newID)
		for _, edge := range caller.Calls {
			if edge == nil {
				continue
			}
			for i, arg := range edge.Arguments {
				if arg == oldID {
					edge.Arguments[i] = newID
				}
			}
			for i, cap := range edge.Captures {
				if cap == oldID {
					edge.Captures[i] = newID
				}
			}
		}
	}
	if call.ID != mir.NoValue {
		if numResults > 1 {
			cv := caller.Value(call.ID)
			var extracts []*mir.Inst
			if cv != nil {
				extracts = append(extracts, cv.Users...)
			}
			var phis []*mir.Inst
			removeSet := make(map[*mir.Inst]bool, len(extracts))
			for _, ext := range extracts {
				if ext == nil || ext.Operation != mir.OpExtract || ext.FieldIdx < 0 || ext.FieldIdx >= numResults {
					continue
				}
				removeSet[ext] = true
				edges := multiReturns[ext.FieldIdx]
				if len(edges) > 1 && edges[0].Value != mir.NoValue {
					phiEdges := append([]mir.PhiEdge(nil), edges...)
					phiArgs := make([]mir.ValueID, len(phiEdges))
					for k, edge := range phiEdges {
						phiArgs[k] = edge.Value
					}
					phi := &mir.Inst{
						ID:        ext.ID,
						Args:      phiArgs,
						Operation: mir.OpPhi,
						Type:      ext.Type,
						Position:  ext.Position,
						Block:     afterBlock,
						PhiEdges:  phiEdges,
					}
					phis = append(phis, phi)
					if ev := caller.Value(ext.ID); ev != nil {
						ev.Def = phi
					}
				} else if len(edges) == 1 && edges[0].Value != mir.NoValue {
					replaceCallUses(ext.ID, edges[0].Value)
					if ev := caller.Value(ext.ID); ev != nil {
						ev.Kind = mir.ValConst
						ev.Const = nil
						ev.Def = nil
						ev.Users = nil
					}
				}
			}
			if len(removeSet) > 0 {
				for _, blk := range caller.Blocks {
					if blk == nil {
						continue
					}
					kept := blk.Instructions[:0]
					for _, bi := range blk.Instructions {
						if !removeSet[bi] {
							kept = append(kept, bi)
						}
					}
					blk.Instructions = kept
				}
			}
			if len(phis) > 0 {
				afterBlock.Instructions = append(phis, afterBlock.Instructions...)
			}
			if cv != nil {
				cv.Kind = mir.ValConst
				cv.Const = nil
				cv.Def = nil
				cv.Users = nil
			}
		} else if len(returns) > 1 && returns[0].Value != mir.NoValue {
			phiArgs := make([]mir.ValueID, len(returns))
			for k, edge := range returns {
				phiArgs[k] = edge.Value
			}
			phi := &mir.Inst{
				ID:        call.ID,
				Args:      phiArgs,
				Operation: mir.OpPhi,
				Type:      call.Type,
				Position:  call.Position,
				Block:     afterBlock,
				PhiEdges:  returns,
			}
			afterBlock.Instructions = append([]*mir.Inst{phi}, afterBlock.Instructions...)
			if v := caller.Value(call.ID); v != nil {
				v.Def = phi
			}
		} else {
			if len(returns) == 1 && returns[0].Value != mir.NoValue {
				replaceCallUses(call.ID, returns[0].Value)
			}
			if v := caller.Value(call.ID); v != nil {
				v.Kind = mir.ValConst
				v.Const = nil
				v.Def = nil
				v.Users = nil
			}
		}
	}

	// Update module.CallEdges and caller.Calls.
	removedEdges := make(map[*mir.CallEdge]bool)
	keptCallerCalls := caller.Calls[:0]
	for _, edge := range caller.Calls {
		if edge.CallSite == call {
			removedEdges[edge] = true
			continue
		}
		keptCallerCalls = append(keptCallerCalls, edge)
	}
	caller.Calls = keptCallerCalls
	if len(removedEdges) > 0 {
		keptModEdges := module.CallEdges[:0]
		for _, edge := range module.CallEdges {
			if removedEdges[edge] {
				continue
			}
			keptModEdges = append(keptModEdges, edge)
		}
		module.CallEdges = keptModEdges
	}
	copiedSites := make(map[*mir.Inst]bool, len(callee.Calls))
	for _, oldEdge := range callee.Calls {
		clonedSite, ok := instMap[oldEdge.CallSite]
		if !ok {
			continue
		}
		copiedSites[clonedSite] = true
		newEdge := &mir.CallEdge{
			Caller:     caller,
			Callee:     oldEdge.Callee,
			CallSite:   clonedSite,
			Kind:       oldEdge.Kind,
			External:   oldEdge.External,
			TargetName: oldEdge.TargetName,
			Position:   call.Position,
		}
		if newEdge.Callee == nil && clonedSite.Call != nil && clonedSite.Call.StaticCallee != nil {
			newEdge.Callee = clonedSite.Call.StaticCallee
			newEdge.External = false
			newEdge.Kind = mir.CallDirect
			newEdge.TargetName = qualifiedFunctionIR(newEdge.Callee)
		}
		if len(oldEdge.Arguments) > 0 {
			newEdge.Arguments = make([]mir.ValueID, len(oldEdge.Arguments))
			for k, a := range oldEdge.Arguments {
				newEdge.Arguments[k] = mapVal(a)
			}
		} else if clonedSite.Call != nil && len(clonedSite.Call.Args) > 0 {
			newEdge.Arguments = append([]mir.ValueID(nil), clonedSite.Call.Args...)
		}
		if len(oldEdge.Captures) > 0 {
			newEdge.Captures = make([]mir.ValueID, len(oldEdge.Captures))
			for k, c := range oldEdge.Captures {
				newEdge.Captures[k] = mapVal(c)
			}
		}
		caller.Calls = append(caller.Calls, newEdge)
		module.CallEdges = append(module.CallEdges, newEdge)
	}
	for _, oldBlk := range callee.Blocks {
		for _, oldInst := range oldBlk.Instructions {
			ci, ok := instMap[oldInst]
			if !ok || copiedSites[ci] || ci.Operation != mir.OpCall || ci.Call == nil || ci.Call.StaticCallee == nil {
				continue
			}
			newEdge := &mir.CallEdge{
				Caller:     caller,
				Callee:     ci.Call.StaticCallee,
				CallSite:   ci,
				Kind:       mir.CallDirect,
				Arguments:  append([]mir.ValueID(nil), ci.Call.Args...),
				TargetName: qualifiedFunctionIR(ci.Call.StaticCallee),
				Position:   call.Position,
			}
			caller.Calls = append(caller.Calls, newEdge)
			module.CallEdges = append(module.CallEdges, newEdge)
		}
	}

	rebuildCFGAndDomIR(caller)
	rebuildValueUsersIR(caller)
	return true
}

func hasNoInlineDirectiveIR(fn *mir.Func) bool {
	if fn == nil {
		return false
	}
	decl, ok := fn.Syntax.(*ast.FuncDecl)
	if !ok || decl == nil || decl.Doc == nil {
		return false
	}
	for _, comment := range decl.Doc.List {
		if comment != nil && comment.Text == "//go:noinline" {
			return true
		}
	}
	return false
}

func rebuildCFGAndDomIR(fn *mir.Func) {
	for i, blk := range fn.Blocks {
		blk.Index = i
		blk.Predecessors = blk.Predecessors[:0]
		blk.Idom = nil
		blk.Dominees = blk.Dominees[:0]
		blk.SetDomInterval(0, 0)
	}
	for _, blk := range fn.Blocks {
		for _, succ := range blk.Successors {
			succ.Predecessors = append(succ.Predecessors, blk)
		}
	}
	// Align every mir.OpPhi's PhiEdges and Args with the exact Predecessors order.
	for _, blk := range fn.Blocks {
		for _, inst := range blk.Instructions {
			if inst.Operation != mir.OpPhi || len(inst.PhiEdges) == 0 {
				continue
			}
			orderedEdges := make([]mir.PhiEdge, 0, len(blk.Predecessors))
			orderedArgs := make([]mir.ValueID, 0, len(blk.Predecessors))
			for _, pred := range blk.Predecessors {
				for _, edge := range inst.PhiEdges {
					if edge.Pred == pred {
						orderedEdges = append(orderedEdges, edge)
						orderedArgs = append(orderedArgs, edge.Value)
						break
					}
				}
			}
			if len(orderedEdges) == len(blk.Predecessors) {
				inst.PhiEdges = orderedEdges
				inst.Args = orderedArgs
			}
		}
	}
	dt := buildDomTree(fn)
	for i, blk := range fn.Blocks {
		if i > 0 && dt.idom[i] >= 0 && dt.idom[i] < len(fn.Blocks) {
			blk.Idom = fn.Blocks[dt.idom[i]]
			blk.Idom.Dominees = append(blk.Idom.Dominees, blk)
		}
	}
	clock := 0
	var visit func(*mir.Block)
	visit = func(block *mir.Block) {
		clock++
		pre := clock
		for _, child := range block.Dominees {
			visit(child)
		}
		clock++
		block.SetDomInterval(pre, clock)
	}
	if len(fn.Blocks) > 0 {
		visit(fn.Blocks[0])
	}
}

func syncCallArgsIR(inst *mir.Inst) {
	if inst == nil || inst.Call == nil {
		return
	}
	if inst.Call.Value != mir.NoValue {
		args := make([]mir.ValueID, 0, 1+len(inst.Call.Args))
		args = append(args, inst.Call.Value)
		args = append(args, inst.Call.Args...)
		inst.Args = args
		return
	}
	inst.Args = append([]mir.ValueID(nil), inst.Call.Args...)
}

func isNonEscapingClosureIR(fn *mir.Func, v *mir.Value, seen map[mir.ValueID]bool) bool {
	if fn == nil || v == nil || v.ID == mir.NoValue {
		return false
	}
	if seen[v.ID] {
		return true
	}
	seen[v.ID] = true
	for _, u := range v.Users {
		if u == nil {
			continue
		}
		switch u.Operation {
		case mir.OpChangeType:
			if len(u.Args) != 1 || u.Args[0] != v.ID || !isNonEscapingClosureIR(fn, fn.Value(u.ID), seen) {
				return false
			}
		case mir.OpCall:
			if u.Call == nil || u.Call.IsInvoke {
				return false
			}
		default:
			return false
		}
	}
	return true
}

func resolveStaticFuncArgIR(fn *mir.Func, id mir.ValueID) (*mir.Func, []mir.ValueID, bool) {
	seen := make(map[mir.ValueID]bool)
	for id != mir.NoValue && !seen[id] {
		seen[id] = true
		v := fn.Value(id)
		if v == nil {
			return nil, nil, false
		}
		if v.Kind == mir.ValFunc {
			if v.Callee != nil && len(v.Callee.Blocks) > 0 && len(v.Callee.FreeVars) == 0 &&
				v.Callee.Synthetic != "range-over-func yield" {
				return v.Callee, nil, true
			}
			return nil, nil, false
		}
		if v.Kind != mir.ValInstr || v.Def == nil {
			return nil, nil, false
		}
		switch v.Def.Operation {
		case mir.OpChangeType:
			if len(v.Def.Args) != 1 {
				return nil, nil, false
			}
			id = v.Def.Args[0]
		case mir.OpMakeClosure:
			if len(v.Def.Args) == 0 || !isNonEscapingClosureIR(fn, v, make(map[mir.ValueID]bool)) {
				return nil, nil, false
			}
			fv := fn.Value(v.Def.Args[0])
			if fv == nil || fv.Kind != mir.ValFunc || fv.Callee == nil || len(fv.Callee.Blocks) == 0 ||
				fv.Callee.Synthetic == "range-over-func yield" {
				return nil, nil, false
			}
			caps := v.Def.Args[1:]
			if len(caps) != len(fv.Callee.FreeVars) {
				return nil, nil, false
			}
			return fv.Callee, append([]mir.ValueID(nil), caps...), true
		default:
			return nil, nil, false
		}
	}
	return nil, nil, false
}

func funcParamCanSpecializeIR(fn *mir.Func, pID mir.ValueID) bool {
	pv := fn.Value(pID)
	if pv == nil {
		return false
	}
	seen := make(map[mir.ValueID]bool)
	var check func(id mir.ValueID) bool
	check = func(id mir.ValueID) bool {
		if seen[id] {
			return true
		}
		seen[id] = true
		v := fn.Value(id)
		if v == nil {
			return false
		}
		for _, u := range v.Users {
			if u == nil {
				continue
			}
			switch u.Operation {
			case mir.OpChangeType:
				if len(u.Args) != 1 || u.Args[0] != id || !check(u.ID) {
					return false
				}
			case mir.OpCall:
				if u.Call == nil || u.Call.IsInvoke {
					return false
				}
				if u.Call.Value == id {
					continue
				}
				if u.Call.StaticCallee != nil {
					forwarded := false
					for _, a := range u.Call.Args {
						if a == id {
							forwarded = true
							break
						}
					}
					if forwarded {
						continue
					}
				}
				return false
			default:
				return false
			}
		}
		return true
	}
	return check(pID)
}

func computeRecursiveFunctionsIR(m *mir.Module) map[*mir.Func]bool {
	rec := make(map[*mir.Func]bool, len(m.Functions))
	idx := make(map[*mir.Func]int, len(m.Functions))
	for i, fn := range m.Functions {
		if fn != nil {
			idx[fn] = i
		}
	}
	adj := make([][]int, len(m.Functions))
	for i, fn := range m.Functions {
		if fn == nil {
			continue
		}
		for _, blk := range fn.Blocks {
			if blk == nil {
				continue
			}
			for _, inst := range blk.Instructions {
				if inst == nil || inst.Call == nil {
					continue
				}
				if c := inst.Call.StaticCallee; c != nil {
					if j, ok := idx[c]; ok {
						adj[i] = append(adj[i], j)
					}
				}
				for _, tgt := range inst.Call.StaticTargets {
					if j, ok := idx[tgt]; ok {
						adj[i] = append(adj[i], j)
					}
				}
			}
		}
	}
	color := make([]uint8, len(m.Functions))
	var stack []int
	var dfs func(u int)
	dfs = func(u int) {
		color[u] = 1
		stack = append(stack, u)
		for _, v := range adj[u] {
			if color[v] == 1 {
				for k := len(stack) - 1; k >= 0; k-- {
					rec[m.Functions[stack[k]]] = true
					if stack[k] == v {
						break
					}
				}
			} else if color[v] == 0 {
				dfs(v)
			}
		}
		stack = stack[:len(stack)-1]
		color[u] = 2
	}
	for i := range m.Functions {
		if m.Functions[i] != nil && color[i] == 0 {
			dfs(i)
		}
	}
	return rec
}

type funcParamBindingIR struct {
	target       *mir.Func
	closedTarget *mir.Func
	captures     []mir.ValueID
}

// monomorphizeFuncParamsIR specializes reachable direct calls where an argument
// has *types.Signature underlying type and resolves statically to a bare mir.ValFunc
// or a non-escaping mir.OpMakeClosure, propagating bindings transitively across
// multiple hops while leaving recursive functions and range-over-func yield
// callbacks untouched.
func monomorphizeFuncParamsIR(m *mir.Module, skipMemoryRefs bool) {
	if m == nil || len(m.Functions) == 0 {
		return
	}
	recursive := computeRecursiveFunctionsIR(m)
	closedClones := make(map[*mir.Func]*mir.Func)
	specCache := make(map[string]*mir.Func)
	specializedOriginals := make(map[*mir.Func]bool)
	origOf := make(map[*mir.Func]*mir.Func, len(m.Functions))
	for _, fn := range m.Functions {
		if fn != nil {
			origOf[fn] = fn
		}
	}
	const maxSpecClones = 256
	clonesCreated := 0

	queue := append([]*mir.Func(nil), m.Functions...)
	inQueue := make(map[*mir.Func]bool, len(queue))
	for _, fn := range queue {
		if fn != nil {
			inQueue[fn] = true
		}
	}
	enqueue := func(fn *mir.Func) {
		if fn != nil && !inQueue[fn] {
			inQueue[fn] = true
			queue = append(queue, fn)
		}
	}

	anySpecialized := false
	for len(queue) > 0 && clonesCreated < maxSpecClones {
		caller := queue[0]
		queue = queue[1:]
		delete(inQueue, caller)
		if caller == nil || len(caller.Blocks) == 0 {
			continue
		}
		callerChanged := false
		for _, blk := range caller.Blocks {
			if blk == nil {
				continue
			}
			for _, inst := range blk.Instructions {
				if inst == nil || inst.Operation != mir.OpCall || inst.Call == nil ||
					inst.Call.IsInvoke || inst.Call.StaticCallee == nil {
					continue
				}
				callee := inst.Call.StaticCallee
				if callee == nil || len(callee.Blocks) == 0 || len(callee.FreeVars) != 0 ||
					callee.Recover != nil || len(inst.Call.Args) != len(callee.Params) {
					continue
				}
				origCallee := origOf[callee]
				if recursive[callee] || (origCallee != nil && recursive[origCallee]) {
					continue
				}
				var bindings map[int]funcParamBindingIR
				for i, pID := range callee.Params {
					pv := callee.Value(pID)
					if pv == nil || pv.Type == nil {
						continue
					}
					if _, isSig := types.Unalias(pv.Type).Underlying().(*types.Signature); !isSig {
						continue
					}
					if !funcParamCanSpecializeIR(callee, pID) {
						continue
					}
					target, caps, ok := resolveStaticFuncArgIR(caller, inst.Call.Args[i])
					if !ok || target == nil {
						continue
					}
					closedTarget := target
					if len(target.FreeVars) > 0 {
						if cached, exists := closedClones[target]; exists {
							closedTarget = cached
						} else {
							if clonesCreated >= maxSpecClones {
								break
							}
							closedTarget = cloneWithoutFreeVarsIR(m, target, skipMemoryRefs)
							closedClones[target] = closedTarget
							origOf[closedTarget] = target
							specializedOriginals[target] = true
							clonesCreated++
							enqueue(closedTarget)
						}
					}
					if bindings == nil {
						bindings = make(map[int]funcParamBindingIR)
					}
					bindings[i] = funcParamBindingIR{
						target:       target,
						closedTarget: closedTarget,
						captures:     caps,
					}
				}
				if len(bindings) == 0 {
					continue
				}
				var keyBuf strings.Builder
				fmt.Fprintf(&keyBuf, "%p:", callee)
				for i := range callee.Params {
					if b, ok := bindings[i]; ok {
						fmt.Fprintf(&keyBuf, "%d=%p(%d);", i, b.closedTarget, len(b.captures))
					}
				}
				key := keyBuf.String()
				specFn, exists := specCache[key]
				if !exists {
					if clonesCreated >= maxSpecClones {
						continue
					}
					specFn = specializeCalleeFuncParamsIR(m, callee, bindings, skipMemoryRefs)
					specCache[key] = specFn
					origOf[specFn] = origCallee
					specializedOriginals[callee] = true
					clonesCreated++
					enqueue(specFn)
				}

				// Rewrite call site in caller: unbound args + appended captures.
				newArgs := make([]mir.ValueID, 0, len(inst.Call.Args))
				for i, a := range inst.Call.Args {
					if _, bound := bindings[i]; !bound {
						newArgs = append(newArgs, a)
					}
				}
				for i := range callee.Params {
					if b, bound := bindings[i]; bound {
						newArgs = append(newArgs, b.captures...)
					}
				}
				inst.Call.Value = mir.NoValue
				inst.Call.StaticCallee = specFn
				inst.Call.StaticTargets = []*mir.Func{specFn}
				inst.Call.StaticResolution = mir.CallResolution{Kind: mir.CallResolveOrdinaryBody}
				inst.Call.TargetResolutions = []mir.CallResolution{{Kind: mir.CallResolveOrdinaryBody}}
				inst.Call.Args = newArgs
				syncCallArgsIR(inst)

				updatedEdge := false
				for _, edge := range caller.Calls {
					if edge != nil && edge.CallSite == inst {
						edge.Callee = specFn
						edge.External = false
						edge.Kind = mir.CallDirect
						edge.TargetName = qualifiedFunctionIR(specFn)
						edge.Arguments = append([]mir.ValueID(nil), newArgs...)
						edge.Captures = nil
						updatedEdge = true
					}
				}
				if !updatedEdge {
					edge := &mir.CallEdge{
						Caller:     caller,
						Callee:     specFn,
						CallSite:   inst,
						Kind:       mir.CallDirect,
						Arguments:  append([]mir.ValueID(nil), newArgs...),
						TargetName: qualifiedFunctionIR(specFn),
						Position:   inst.Position,
					}
					caller.Calls = append(caller.Calls, edge)
					m.CallEdges = append(m.CallEdges, edge)
				}
				callerChanged = true
				anySpecialized = true
			}
		}
		if callerChanged {
			rebuildValueUsersIR(caller)
			cleanupDeadClosuresIR(caller)
			if !skipMemoryRefs {
				for _, blk := range caller.Blocks {
					for _, inst := range blk.Instructions {
						if inst != nil {
							inst.Reads = nil
							inst.Writes = nil
						}
					}
				}
				mir.PopulateMemoryRefs(m, caller)
			}
		}
	}
	if anySpecialized {
		pruneSpecializedOriginalsIR(m, specializedOriginals)
	}
}

func cloneWithoutFreeVarsIR(m *mir.Module, orig *mir.Func, skipMemoryRefs bool) *mir.Func {
	nf := &mir.Func{
		ID:         len(m.Functions),
		Name:       fmt.Sprintf("%s$closed%d", orig.Name, len(m.Functions)),
		RelName:    fmt.Sprintf("%s$closed%d", orig.RelName, len(m.Functions)),
		PkgPath:    orig.PkgPath,
		Object:     orig.Object,
		Pos:        orig.Pos,
		Parent:     orig.Parent,
		Origin:     orig,
		TypeArgs:   append([]types.Type(nil), orig.TypeArgs...),
		TypeParams: orig.TypeParams,
		Source:     orig.Source,
		Values:     []*mir.Value{nil},
	}
	// Build signature with FreeVars appended as extra parameters.
	var recv *types.Var
	var sigParams []*types.Var
	if orig.Signature != nil {
		recv = orig.Signature.Recv()
		for i := range orig.Signature.Params().Len() {
			sigParams = append(sigParams, orig.Signature.Params().At(i))
		}
	}
	for _, fvID := range orig.FreeVars {
		if fv := orig.Value(fvID); fv != nil {
			sigParams = append(sigParams, types.NewVar(fv.Pos, nil, fv.Name, fv.Type))
		}
	}
	var results *types.Tuple
	variadic := false
	if orig.Signature != nil {
		results = orig.Signature.Results()
		variadic = orig.Signature.Variadic()
	}
	nf.Signature = types.NewSignatureType(recv, nil, nil, types.NewTuple(sigParams...), results, variadic)

	valMap := make([]mir.ValueID, len(orig.Values))
	for _, pID := range orig.Params {
		pv := orig.Value(pID)
		newID := mir.ValueID(len(nf.Values))
		idx := len(nf.Params)
		nf.Values = append(nf.Values, &mir.Value{
			ID: newID, Kind: mir.ValParam, Name: pv.Name, Type: pv.Type, Pos: pv.Pos,
			Function: nf, Index: idx,
		})
		nf.Params = append(nf.Params, newID)
		valMap[pID] = newID
	}
	for _, fvID := range orig.FreeVars {
		fv := orig.Value(fvID)
		newID := mir.ValueID(len(nf.Values))
		idx := len(nf.Params)
		nf.Values = append(nf.Values, &mir.Value{
			ID: newID, Kind: mir.ValParam, Name: fv.Name, Type: fv.Type, Pos: fv.Pos,
			Function: nf, Index: idx,
		})
		nf.Params = append(nf.Params, newID)
		valMap[fvID] = newID
	}
	cloneFunctionBodyIR(m, orig, nf, valMap, nil, nil, skipMemoryRefs)
	m.Functions = append(m.Functions, nf)
	return nf
}

func specializeCalleeFuncParamsIR(m *mir.Module, orig *mir.Func, bindings map[int]funcParamBindingIR, skipMemoryRefs bool) *mir.Func {
	nf := &mir.Func{
		ID:         len(m.Functions),
		Name:       fmt.Sprintf("%s$spec%d", orig.Name, len(m.Functions)),
		RelName:    fmt.Sprintf("%s$spec%d", orig.RelName, len(m.Functions)),
		PkgPath:    orig.PkgPath,
		Object:     orig.Object,
		Pos:        orig.Pos,
		Parent:     orig.Parent,
		Origin:     orig,
		TypeArgs:   append([]types.Type(nil), orig.TypeArgs...),
		TypeParams: orig.TypeParams,
		Source:     orig.Source,
		Values:     []*mir.Value{nil},
	}

	var recv *types.Var
	paramOffset := 0
	if orig.Signature != nil && orig.Signature.Recv() != nil {
		recv = orig.Signature.Recv()
		paramOffset = 1
	}
	var sigParams []*types.Var
	valMap := make([]mir.ValueID, len(orig.Values))
	for i, pID := range orig.Params {
		if _, bound := bindings[i]; bound {
			continue
		}
		pv := orig.Value(pID)
		newID := mir.ValueID(len(nf.Values))
		idx := len(nf.Params)
		nf.Values = append(nf.Values, &mir.Value{
			ID: newID, Kind: mir.ValParam, Name: pv.Name, Type: pv.Type, Pos: pv.Pos,
			Function: nf, Index: idx,
		})
		nf.Params = append(nf.Params, newID)
		valMap[pID] = newID
		if i >= paramOffset && orig.Signature != nil && i-paramOffset < orig.Signature.Params().Len() {
			sigParams = append(sigParams, orig.Signature.Params().At(i-paramOffset))
		} else if i >= paramOffset {
			sigParams = append(sigParams, types.NewVar(pv.Pos, nil, pv.Name, pv.Type))
		}
	}

	capParamIDs := make(map[int][]mir.ValueID, len(bindings))
	for i := range orig.Params {
		b, bound := bindings[i]
		if !bound {
			continue
		}
		for _, fvID := range b.target.FreeVars {
			fv := b.target.Value(fvID)
			newID := mir.ValueID(len(nf.Values))
			idx := len(nf.Params)
			nf.Values = append(nf.Values, &mir.Value{
				ID: newID, Kind: mir.ValParam, Name: fv.Name, Type: fv.Type, Pos: fv.Pos,
				Function: nf, Index: idx,
			})
			nf.Params = append(nf.Params, newID)
			capParamIDs[i] = append(capParamIDs[i], newID)
			sigParams = append(sigParams, types.NewVar(fv.Pos, nil, fv.Name, fv.Type))
		}
	}
	var results *types.Tuple
	variadic := false
	if orig.Signature != nil {
		results = orig.Signature.Results()
		variadic = orig.Signature.Variadic()
	}
	nf.Signature = types.NewSignatureType(recv, nil, nil, types.NewTuple(sigParams...), results, variadic)

	// Map bound params: mir.ValFunc for 0-capture targets; for captured closures
	// that are forwarded to another call, synthesize a local MakeClosure at
	// nf.Blocks[0] so the worklist specializes the next hop too.
	type pendingClosure struct {
		origParamID mir.ValueID
		target      *mir.Func
		capIDs      []mir.ValueID
		typ         types.Type
		pos         token.Pos
	}
	var pendingClosures []pendingClosure
	boundByOrigParam := make(map[mir.ValueID]int, len(bindings))
	for i := range orig.Params {
		b, bound := bindings[i]
		if !bound {
			continue
		}
		pID := orig.Params[i]
		boundByOrigParam[pID] = i
		pv := orig.Value(pID)
		if len(b.target.FreeVars) == 0 {
			fnValID := mir.ValueID(len(nf.Values))
			nf.Values = append(nf.Values, &mir.Value{
				ID: fnValID, Kind: mir.ValFunc, Name: b.closedTarget.Name, Type: pv.Type,
				Pos: pv.Pos, Function: nf, Callee: b.closedTarget,
			})
			valMap[pID] = fnValID
		} else {
			forwarded := false
			for _, u := range pv.Users {
				if u != nil && (u.Operation != mir.OpCall || u.Call == nil || u.Call.Value != pID) {
					forwarded = true
					break
				}
			}
			if forwarded {
				pendingClosures = append(pendingClosures, pendingClosure{
					origParamID: pID, target: b.target, capIDs: capParamIDs[i],
					typ: pv.Type, pos: pv.Pos,
				})
			}
		}
	}

	var entryPrefix []*mir.Inst
	for _, pc := range pendingClosures {
		fnValID := mir.ValueID(len(nf.Values))
		nf.Values = append(nf.Values, &mir.Value{
			ID: fnValID, Kind: mir.ValFunc, Name: pc.target.Name, Type: pc.target.Signature,
			Pos: pc.pos, Function: nf, Callee: pc.target,
		})
		args := make([]mir.ValueID, 0, 1+len(pc.capIDs))
		args = append(args, fnValID)
		args = append(args, pc.capIDs...)
		cid := mir.ValueID(len(nf.Values))
		ci := &mir.Inst{
			ID: cid, Args: args, Operation: mir.OpMakeClosure, Type: pc.typ, Position: pc.pos,
		}
		nf.Values = append(nf.Values, &mir.Value{
			ID: cid, Kind: mir.ValInstr, Type: pc.typ, Pos: pc.pos, Function: nf, Def: ci,
		})
		valMap[pc.origParamID] = cid
		entryPrefix = append(entryPrefix, ci)
	}

	cloneFunctionBodyIR(m, orig, nf, valMap, func(oldInst *mir.Inst) (funcParamBindingIR, []mir.ValueID, bool) {
		if oldInst == nil || oldInst.Operation != mir.OpCall || oldInst.Call == nil ||
			oldInst.Call.IsInvoke || oldInst.Call.StaticCallee != nil || oldInst.Call.StaticExt != nil ||
			oldInst.Call.Builtin != "" || oldInst.Call.Value == mir.NoValue {
			return funcParamBindingIR{}, nil, false
		}
		// Trace through ChangeType to find if Call.Value is a bound param.
		cur := oldInst.Call.Value
		for range 8 {
			if idx, ok := boundByOrigParam[cur]; ok {
				return bindings[idx], capParamIDs[idx], true
			}
			v := orig.Value(cur)
			if v == nil || v.Def == nil || v.Def.Operation != mir.OpChangeType || len(v.Def.Args) != 1 {
				break
			}
			cur = v.Def.Args[0]
		}
		return funcParamBindingIR{}, nil, false
	}, entryPrefix, skipMemoryRefs)

	m.Functions = append(m.Functions, nf)
	return nf
}

func cloneFunctionBodyIR(
	m *mir.Module,
	orig *mir.Func,
	nf *mir.Func,
	valMap []mir.ValueID,
	matchBoundIndirect func(*mir.Inst) (funcParamBindingIR, []mir.ValueID, bool),
	entryPrefix []*mir.Inst,
	skipMemoryRefs bool,
) {
	// Copy non-instruction, non-param, non-freevar values.
	for id := mir.ValueID(1); int(id) < len(orig.Values); id++ {
		v := orig.Values[id]
		if v == nil || valMap[id] != mir.NoValue || v.Kind == mir.ValInstr || v.Kind == mir.ValParam || v.Kind == mir.ValFreeVar {
			continue
		}
		newID := mir.ValueID(len(nf.Values))
		nf.Values = append(nf.Values, &mir.Value{
			ID: newID, Kind: v.Kind, Name: v.Name, Type: v.Type, Pos: v.Pos,
			Function: nf, Index: v.Index, Const: v.Const, Global: v.Global,
			Callee: v.Callee, ExtFunc: v.ExtFunc, Builtin: v.Builtin,
		})
		valMap[id] = newID
	}

	nf.Blocks = make([]*mir.Block, len(orig.Blocks))
	blockMap := make(map[*mir.Block]*mir.Block, len(orig.Blocks))
	for i, ob := range orig.Blocks {
		nb := &mir.Block{Function: nf, Index: i}
		nf.Blocks[i] = nb
		blockMap[ob] = nb
	}
	if orig.Recover != nil {
		nf.Recover = blockMap[orig.Recover]
	}
	if len(entryPrefix) > 0 && len(nf.Blocks) > 0 {
		for _, pi := range entryPrefix {
			pi.Block = nf.Blocks[0]
			nf.Blocks[0].Instructions = append(nf.Blocks[0].Instructions, pi)
		}
	}

	// Pass 1: create cloned instructions and allocate their ValueIDs.
	instMap := make(map[*mir.Inst]*mir.Inst, functionIRInsnCount(orig))
	for i, ob := range orig.Blocks {
		nb := nf.Blocks[i]
		for _, oi := range ob.Instructions {
			ci := &mir.Inst{
				Token: oi.Token, CommaOk: oi.CommaOk, FieldIdx: oi.FieldIdx,
				Heap: oi.Heap, ChanDir: oi.ChanDir, IsString: oi.IsString,
				Asserted: oi.Asserted, Operation: oi.Operation, Type: oi.Type,
				Position: oi.Position, Block: nb,
			}
			if oi.ID != mir.NoValue {
				newID := mir.ValueID(len(nf.Values))
				pos := oi.Position
				if ov := orig.Value(oi.ID); ov != nil && ov.Pos.IsValid() {
					pos = ov.Pos
				}
				nf.Values = append(nf.Values, &mir.Value{
					ID: newID, Kind: mir.ValInstr, Type: oi.Type, Pos: pos, Function: nf, Def: ci,
				})
				ci.ID = newID
				valMap[oi.ID] = newID
			}
			instMap[oi] = ci
			nb.Instructions = append(nb.Instructions, ci)
		}
	}

	mapVal := func(id mir.ValueID) mir.ValueID {
		if id == mir.NoValue || int(id) >= len(valMap) {
			return mir.NoValue
		}
		return valMap[id]
	}

	// Pass 2: remap operands, phi edges, calls, targets, successors.
	rewrittenIndirect := make(map[*mir.Inst]bool)
	for i, ob := range orig.Blocks {
		nb := nf.Blocks[i]
		for _, oi := range ob.Instructions {
			ci := instMap[oi]
			if matchBoundIndirect != nil {
				if b, capIDs, ok := matchBoundIndirect(oi); ok {
					rewrittenIndirect[oi] = true
					newArgs := make([]mir.ValueID, 0, len(oi.Call.Args)+len(capIDs))
					for _, a := range oi.Call.Args {
						newArgs = append(newArgs, mapVal(a))
					}
					newArgs = append(newArgs, capIDs...)
					cc := *oi.Call
					cc.Value = mir.NoValue
					cc.StaticCallee = b.closedTarget
					cc.StaticTargets = []*mir.Func{b.closedTarget}
					cc.StaticResolution = mir.CallResolution{Kind: mir.CallResolveOrdinaryBody}
					cc.TargetResolutions = []mir.CallResolution{{Kind: mir.CallResolveOrdinaryBody}}
					cc.Args = newArgs
					ci.Call = &cc
					syncCallArgsIR(ci)
					edge := &mir.CallEdge{
						Caller:     nf,
						Callee:     b.closedTarget,
						CallSite:   ci,
						Kind:       mir.CallDirect,
						Arguments:  append([]mir.ValueID(nil), newArgs...),
						TargetName: qualifiedFunctionIR(b.closedTarget),
						Position:   ci.Position,
					}
					nf.Calls = append(nf.Calls, edge)
					m.CallEdges = append(m.CallEdges, edge)
					continue
				}
			}
			remapInstOperandsIR(ci, oi, mapVal, blockMap)
		}
		if len(ob.Successors) > 0 {
			nb.Successors = make([]*mir.Block, len(ob.Successors))
			for k, s := range ob.Successors {
				nb.Successors[k] = blockMap[s]
			}
		}
	}

	for _, oe := range orig.Calls {
		if oe == nil || rewrittenIndirect[oe.CallSite] {
			continue
		}
		cs, ok := instMap[oe.CallSite]
		if !ok {
			continue
		}
		ne := &mir.CallEdge{
			Caller:     nf,
			Callee:     oe.Callee,
			CallSite:   cs,
			Kind:       oe.Kind,
			External:   oe.External,
			TargetName: oe.TargetName,
			Position:   oe.Position,
		}
		if len(oe.Arguments) > 0 {
			ne.Arguments = make([]mir.ValueID, len(oe.Arguments))
			for k, a := range oe.Arguments {
				ne.Arguments[k] = mapVal(a)
			}
		}
		if len(oe.Captures) > 0 {
			ne.Captures = make([]mir.ValueID, len(oe.Captures))
			for k, c := range oe.Captures {
				ne.Captures[k] = mapVal(c)
			}
		}
		nf.Calls = append(nf.Calls, ne)
		m.CallEdges = append(m.CallEdges, ne)
	}

	rebuildCFGAndDomIR(nf)
	rebuildValueUsersIR(nf)
	if !skipMemoryRefs {
		mir.PopulateMemoryRefs(m, nf)
	}
}

func cleanupDeadClosuresIR(fn *mir.Func) {
	if fn == nil {
		return
	}
	for {
		removed := false
		for _, blk := range fn.Blocks {
			if blk == nil {
				continue
			}
			kept := blk.Instructions[:0]
			for _, inst := range blk.Instructions {
				if inst != nil && (inst.Operation == mir.OpMakeClosure || inst.Operation == mir.OpChangeType) && inst.ID != mir.NoValue {
					if v := fn.Value(inst.ID); v != nil && len(v.Users) == 0 {
						if inst.Operation == mir.OpMakeClosure ||
							(v.Type != nil && func() bool { _, ok := types.Unalias(v.Type).Underlying().(*types.Signature); return ok }()) {
							v.Kind = mir.ValConst
							v.Const = nil
							v.Def = nil
							v.Users = nil
							removed = true
							continue
						}
					}
				}
				kept = append(kept, inst)
			}
			blk.Instructions = kept
		}
		if !removed {
			break
		}
		rebuildValueUsersIR(fn)
	}
}

func pruneSpecializedOriginalsIR(m *mir.Module, originals map[*mir.Func]bool) {
	if m == nil || len(originals) == 0 {
		return
	}
	for {
		referenced := make(map[*mir.Func]bool, len(m.Functions))
		referenced[m.Entry] = true
		for _, fn := range m.Functions {
			if fn == nil {
				continue
			}
			for _, edge := range fn.Calls {
				if edge != nil && edge.Callee != nil && edge.Callee != fn {
					referenced[edge.Callee] = true
				}
			}
			for _, v := range fn.Values {
				if v != nil && v.Kind == mir.ValFunc && v.Callee != nil && v.Callee != fn && len(v.Users) > 0 {
					referenced[v.Callee] = true
				}
			}
			for _, blk := range fn.Blocks {
				if blk == nil {
					continue
				}
				for _, inst := range blk.Instructions {
					if inst == nil || inst.Call == nil {
						continue
					}
					if inst.Call.StaticCallee != nil && inst.Call.StaticCallee != fn {
						referenced[inst.Call.StaticCallee] = true
					}
					for _, tgt := range inst.Call.StaticTargets {
						if tgt != nil && tgt != fn {
							referenced[tgt] = true
						}
					}
				}
			}
		}
		removed := make(map[*mir.Func]bool)
		kept := make([]*mir.Func, 0, len(m.Functions))
		for _, fn := range m.Functions {
			if originals[fn] && !referenced[fn] {
				removed[fn] = true
				continue
			}
			kept = append(kept, fn)
		}
		if len(removed) == 0 {
			break
		}
		m.Functions = kept
		keptEdges := make([]*mir.CallEdge, 0, len(m.CallEdges))
		for _, edge := range m.CallEdges {
			if edge != nil && !removed[edge.Caller] && !removed[edge.Callee] {
				keptEdges = append(keptEdges, edge)
			}
		}
		m.CallEdges = keptEdges
	}
	for i, fn := range m.Functions {
		if fn != nil {
			fn.ID = i
		}
	}
}

// fuseFuncReturningProducersIR inlines non-recursive functions returning a
// *types.Signature (such as iter.Seq / iter.Seq2 producers) into their callers
// and rewrites direct calls through local MakeClosure values into direct static
// calls so range-over-func iterators fuse without closure allocation.
func fuseFuncReturningProducersIR(m *mir.Module, skipMemoryRefs bool) int {
	if m == nil || len(m.Functions) == 0 {
		return 0
	}
	recursive := computeRecursiveFunctionsIR(m)
	closedClones := make(map[*mir.Func]*mir.Func)
	fused := 0

	// Pass 1: inline func-returning producer functions (e.g. strings.SplitSeq,
	// strings.splitSeq, slices.All, slices.Chunk) up to 4 hops deep.
	for range 4 {
		passChanged := 0
		for _, caller := range m.Functions {
			if caller == nil || len(caller.Blocks) == 0 {
				continue
			}
			for {
				var targetBlk *mir.Block
				targetIdx := -1
				var targetCallee *mir.Func
				for _, blk := range caller.Blocks {
					if blk == nil {
						continue
					}
					for idx, inst := range blk.Instructions {
						if inst == nil || inst.Operation != mir.OpCall || inst.Call == nil ||
							inst.Call.IsInvoke || inst.Call.StaticCallee == nil {
							continue
						}
						callee := inst.Call.StaticCallee
						if callee == caller || callee == m.Entry || recursive[callee] ||
							len(callee.Blocks) == 0 || len(callee.FreeVars) != 0 || callee.Recover != nil ||
							!calleeReturnsFuncIR(callee) || len(inst.Call.Args) != len(callee.Params) {
							continue
						}
						if functionIRInsnCount(callee) > maxMandatoryNonABIInlineOps {
							continue
						}
						targetBlk, targetIdx, targetCallee = blk, idx, callee
						break
					}
					if targetBlk != nil {
						break
					}
				}
				if targetBlk == nil || targetCallee == nil {
					break
				}
				if !inlineCallSiteIR(m, caller, targetBlk, targetIdx, targetCallee) {
					break
				}
				if !skipMemoryRefs {
					mir.PopulateMemoryRefs(m, caller)
				}
				passChanged++
				fused++
			}
		}
		if passChanged == 0 {
			break
		}
	}

	// Pass 2: rewrite indirect calls through local mir.OpMakeClosure values
	// (`seq(yield)` where `seq = MakeClosure(splitSeq$1, s, sep, sepSave)`)
	// into direct static calls `splitSeq$1$closed(yield, s, sep, sepSave)`.
	for _, fn := range m.Functions {
		if fn == nil || len(fn.Blocks) == 0 {
			continue
		}
		changed := false
		for _, blk := range fn.Blocks {
			if blk == nil {
				continue
			}
			for _, inst := range blk.Instructions {
				if inst == nil || inst.Operation != mir.OpCall || inst.Call == nil ||
					inst.Call.IsInvoke || (inst.Call.StaticCallee != nil && len(inst.Call.StaticCallee.FreeVars) == 0) ||
					inst.Call.StaticExt != nil || inst.Call.Builtin != "" || inst.Call.Value == mir.NoValue {
					continue
				}
				target, caps, ok := resolveLocalClosureCallTargetIR(fn, inst.Call.Value)
				if !ok || target == nil {
					continue
				}
				// Only rewrite closure calls that take a function parameter (e.g.
				// iter.Seq yield) or originate outside the entry package so ordinary
				// root-package direct closures keep their native CallClosure ABI.
				takesFuncParam := false
				for _, pID := range target.Params {
					if pv := target.Value(pID); pv != nil && pv.Type != nil {
						if _, isSig := types.Unalias(pv.Type).Underlying().(*types.Signature); isSig {
							takesFuncParam = true
							break
						}
					}
				}
				isRootTarget := m.Entry != nil && target.PkgPath == m.Entry.PkgPath
				if isRootTarget && !takesFuncParam {
					continue
				}
				closedTarget := target
				if len(target.FreeVars) > 0 {
					if cached, exists := closedClones[target]; exists {
						closedTarget = cached
					} else {
						closedTarget = cloneWithoutFreeVarsIR(m, target, skipMemoryRefs)
						closedClones[target] = closedTarget
					}
				}
				newArgs := make([]mir.ValueID, 0, len(inst.Call.Args)+len(caps))
				newArgs = append(newArgs, inst.Call.Args...)
				newArgs = append(newArgs, caps...)
				inst.Call.Value = mir.NoValue
				inst.Call.StaticCallee = closedTarget
				inst.Call.StaticTargets = []*mir.Func{closedTarget}
				inst.Call.StaticResolution = mir.CallResolution{Kind: mir.CallResolveOrdinaryBody}
				inst.Call.TargetResolutions = []mir.CallResolution{{Kind: mir.CallResolveOrdinaryBody}}
				inst.Call.Args = newArgs
				syncCallArgsIR(inst)

				updatedEdge := false
				for _, edge := range fn.Calls {
					if edge != nil && edge.CallSite == inst {
						edge.Callee = closedTarget
						edge.External = false
						edge.Kind = mir.CallDirect
						edge.TargetName = qualifiedFunctionIR(closedTarget)
						edge.Arguments = append([]mir.ValueID(nil), newArgs...)
						edge.Captures = nil
						updatedEdge = true
					}
				}
				if !updatedEdge {
					edge := &mir.CallEdge{
						Caller:     fn,
						Callee:     closedTarget,
						CallSite:   inst,
						Kind:       mir.CallDirect,
						Arguments:  append([]mir.ValueID(nil), newArgs...),
						TargetName: qualifiedFunctionIR(closedTarget),
						Position:   inst.Position,
					}
					fn.Calls = append(fn.Calls, edge)
					m.CallEdges = append(m.CallEdges, edge)
				}
				changed = true
				fused++
			}
		}
		if changed {
			rebuildValueUsersIR(fn)
			cleanupDeadClosuresIR(fn)
			if !skipMemoryRefs {
				for _, blk := range fn.Blocks {
					for _, inst := range blk.Instructions {
						if inst != nil {
							inst.Reads = nil
							inst.Writes = nil
						}
					}
				}
				mir.PopulateMemoryRefs(m, fn)
			}
		}
	}
	return fused
}

func resolveLocalClosureCallTargetIR(fn *mir.Func, id mir.ValueID) (*mir.Func, []mir.ValueID, bool) {
	seen := make(map[mir.ValueID]bool)
	for id != mir.NoValue && !seen[id] {
		seen[id] = true
		v := fn.Value(id)
		if v == nil {
			return nil, nil, false
		}
		if v.Kind == mir.ValFunc && v.Callee != nil && len(v.Callee.Blocks) > 0 && len(v.Callee.FreeVars) == 0 {
			return v.Callee, nil, true
		}
		if v.Kind != mir.ValInstr || v.Def == nil {
			return nil, nil, false
		}
		switch v.Def.Operation {
		case mir.OpChangeType:
			if len(v.Def.Args) != 1 {
				return nil, nil, false
			}
			id = v.Def.Args[0]
		case mir.OpMakeClosure:
			if len(v.Def.Args) == 0 {
				return nil, nil, false
			}
			fv := fn.Value(v.Def.Args[0])
			if fv == nil || fv.Kind != mir.ValFunc || fv.Callee == nil || len(fv.Callee.Blocks) == 0 {
				return nil, nil, false
			}
			caps := v.Def.Args[1:]
			if len(caps) != len(fv.Callee.FreeVars) {
				return nil, nil, false
			}
			return fv.Callee, append([]mir.ValueID(nil), caps...), true
		default:
			return nil, nil, false
		}
	}
	return nil, nil, false
}

// fuseRangeYieldCallsIR monomorphizes direct calls passing a synthetic
// `range-over-func yield` closure (during post-BuildModuleIR inlining) so that
// `!yield(v)` inside push iterators becomes a direct static call to the yield
// body and can be inlined in-place into the caller.
func fuseRangeYieldCallsIR(m *mir.Module, entrySet map[*mir.Func]bool, skipMemoryRefs bool) int {
	if m == nil || len(m.Functions) == 0 {
		return 0
	}
	fused := fuseFuncReturningProducersIR(m, skipMemoryRefs)
	recursive := computeRecursiveFunctionsIR(m)
	closedClones := make(map[*mir.Func]*mir.Func)
	specCache := make(map[string]*mir.Func)
	specializedOriginals := make(map[*mir.Func]bool)

	for _, caller := range append([]*mir.Func(nil), m.Functions...) {
		if caller == nil || len(caller.Blocks) == 0 {
			continue
		}
		callerChanged := false
		for _, blk := range caller.Blocks {
			if blk == nil {
				continue
			}
			for _, inst := range blk.Instructions {
				if inst == nil || inst.Operation != mir.OpCall || inst.Call == nil ||
					inst.Call.IsInvoke || inst.Call.StaticCallee == nil {
					continue
				}
				callee := inst.Call.StaticCallee
				if callee == nil || len(callee.Blocks) == 0 || len(callee.FreeVars) != 0 ||
					callee.Recover != nil || len(inst.Call.Args) != len(callee.Params) ||
					recursive[callee] || entrySet[callee] {
					continue
				}
				// Preserve native FunctionParameterIR BTF callbacks and loop
				// validation for ordinary root-package range-over-func iterators
				// unless they came from a fused func-returning producer ($closed).
				if m.Entry != nil && callee.PkgPath == m.Entry.PkgPath && !strings.Contains(callee.Name, "$closed") {
					continue
				}
				var bindings map[int]funcParamBindingIR
				for i, pID := range callee.Params {
					pv := callee.Value(pID)
					if pv == nil || pv.Type == nil {
						continue
					}
					if _, isSig := types.Unalias(pv.Type).Underlying().(*types.Signature); !isSig {
						continue
					}
					if !funcParamCanSpecializeIR(callee, pID) {
						continue
					}
					target, caps, ok := resolveRangeYieldClosureArgIR(caller, inst.Call.Args[i])
					if !ok || target == nil {
						continue
					}
					closedTarget := target
					if len(target.FreeVars) > 0 {
						if cached, exists := closedClones[target]; exists {
							closedTarget = cached
						} else {
							closedTarget = cloneWithoutFreeVarsIR(m, target, skipMemoryRefs)
							closedClones[target] = closedTarget
							specializedOriginals[target] = true
						}
					}
					if bindings == nil {
						bindings = make(map[int]funcParamBindingIR)
					}
					bindings[i] = funcParamBindingIR{
						target:       target,
						closedTarget: closedTarget,
						captures:     caps,
					}
				}
				if len(bindings) == 0 {
					continue
				}
				var keyBuf strings.Builder
				fmt.Fprintf(&keyBuf, "%p:", callee)
				for i := range callee.Params {
					if b, ok := bindings[i]; ok {
						fmt.Fprintf(&keyBuf, "%d=%p(%d);", i, b.closedTarget, len(b.captures))
					}
				}
				key := keyBuf.String()
				specFn, exists := specCache[key]
				if !exists {
					specFn = specializeCalleeFuncParamsIR(m, callee, bindings, skipMemoryRefs)
					specCache[key] = specFn
					specializedOriginals[callee] = true
				}
				newArgs := make([]mir.ValueID, 0, len(inst.Call.Args))
				for i, a := range inst.Call.Args {
					if _, bound := bindings[i]; !bound {
						newArgs = append(newArgs, a)
					}
				}
				for i := range callee.Params {
					if b, bound := bindings[i]; bound {
						newArgs = append(newArgs, b.captures...)
					}
				}
				inst.Call.Value = mir.NoValue
				inst.Call.StaticCallee = specFn
				inst.Call.StaticTargets = []*mir.Func{specFn}
				inst.Call.StaticResolution = mir.CallResolution{Kind: mir.CallResolveOrdinaryBody}
				inst.Call.TargetResolutions = []mir.CallResolution{{Kind: mir.CallResolveOrdinaryBody}}
				inst.Call.Args = newArgs
				syncCallArgsIR(inst)
				for _, edge := range caller.Calls {
					if edge != nil && edge.CallSite == inst {
						edge.Callee = specFn
						edge.External = false
						edge.Kind = mir.CallDirect
						edge.TargetName = qualifiedFunctionIR(specFn)
						edge.Arguments = append([]mir.ValueID(nil), newArgs...)
						edge.Captures = nil
					}
				}
				callerChanged = true
				fused++
			}
		}
		if callerChanged {
			rebuildValueUsersIR(caller)
			cleanupDeadClosuresIR(caller)
		}
	}
	if len(specializedOriginals) > 0 {
		pruneSpecializedOriginalsIR(m, specializedOriginals)
	}
	return fused
}

func resolveRangeYieldClosureArgIR(fn *mir.Func, id mir.ValueID) (*mir.Func, []mir.ValueID, bool) {
	seen := make(map[mir.ValueID]bool)
	for id != mir.NoValue && !seen[id] {
		seen[id] = true
		v := fn.Value(id)
		if v == nil || v.Kind != mir.ValInstr || v.Def == nil {
			return nil, nil, false
		}
		switch v.Def.Operation {
		case mir.OpChangeType:
			if len(v.Def.Args) != 1 {
				return nil, nil, false
			}
			id = v.Def.Args[0]
		case mir.OpMakeClosure:
			if len(v.Def.Args) == 0 || !isNonEscapingClosureIR(fn, v, make(map[mir.ValueID]bool)) {
				return nil, nil, false
			}
			fv := fn.Value(v.Def.Args[0])
			if fv == nil || fv.Kind != mir.ValFunc || fv.Callee == nil || len(fv.Callee.Blocks) == 0 ||
				fv.Callee.Synthetic != "range-over-func yield" {
				return nil, nil, false
			}
			caps := v.Def.Args[1:]
			if len(caps) != len(fv.Callee.FreeVars) {
				return nil, nil, false
			}
			return fv.Callee, append([]mir.ValueID(nil), caps...), true
		default:
			return nil, nil, false
		}
	}
	return nil, nil, false
}

// promoteSingleFrameAllocsIR scalarizes single-frame non-escaping scalar
// mir.OpAlloc slots (including previously heap-flagged range-over-func jump-state
// and return-slot allocs after yield inlining) into SSA values and mir.OpPhis.
func promoteSingleFrameAllocsIR(fn *mir.Func) int {
	if fn == nil || len(fn.Blocks) == 0 {
		return 0
	}
	dt := buildDomTree(fn)
	if len(dt.rpo) == 0 {
		return 0
	}
	type candidate struct {
		alloc    *mir.Inst
		elemType types.Type
		zeroID   mir.ValueID
		stores   []int
	}
	var cands []candidate
	for _, blk := range fn.Blocks {
		if blk == nil {
			continue
		}
		for _, inst := range blk.Instructions {
			if inst == nil || inst.Operation != mir.OpAlloc || inst.ID == mir.NoValue {
				continue
			}
			val := fn.Value(inst.ID)
			if val == nil || val.Type == nil || len(val.Users) == 0 {
				continue
			}
			ptr, ok := types.Unalias(val.Type).Underlying().(*types.Pointer)
			if !ok {
				continue
			}
			elem := ptr.Elem()
			isInt := isInteger(elem)
			isB := isBool(elem)
			if !isInt && !isB {
				continue
			}
			eligible := true
			storeBlocks := make(map[int]bool)
			for _, u := range val.Users {
				if u == nil || u.Block == nil {
					eligible = false
					break
				}
				bIdx, ok := dt.blockIdx[u.Block]
				if !ok || dt.rpoPos[bIdx] < 0 {
					eligible = false
					break
				}
				switch u.Operation {
				case mir.OpStore:
					if len(u.Args) != 2 || u.Args[0] != inst.ID || u.Args[1] == inst.ID {
						eligible = false
					} else {
						storeBlocks[bIdx] = true
					}
				case mir.OpUnOp:
					if u.Token != token.MUL || len(u.Args) != 1 || u.Args[0] != inst.ID || u.ID == mir.NoValue {
						eligible = false
					} else if uv := fn.Value(u.ID); uv == nil || !types.Identical(types.Unalias(uv.Type), types.Unalias(elem)) {
						eligible = false
					}
				default:
					eligible = false
				}
				if !eligible {
					break
				}
			}
			if !eligible {
				continue
			}
			var zeroConst constant.Value
			if isB {
				zeroConst = constant.MakeBool(false)
			} else {
				zeroConst = constant.MakeInt64(0)
			}
			zeroID := fn.NewConst(zeroConst, elem)
			sb := make([]int, 0, len(storeBlocks))
			for bIdx := range storeBlocks {
				sb = append(sb, bIdx)
			}
			cands = append(cands, candidate{
				alloc:    inst,
				elemType: elem,
				zeroID:   zeroID,
				stores:   sb,
			})
		}
	}
	if len(cands) == 0 {
		return 0
	}
	changed := 0
	for _, cand := range cands {
		allocID := cand.alloc.ID
		hasPhi := make(map[int]*mir.Inst)
		inWork := make(map[int]bool)
		work := append([]int(nil), cand.stores...)
		for _, b := range work {
			inWork[b] = true
		}
		for len(work) > 0 {
			b := work[len(work)-1]
			work = work[:len(work)-1]
			for _, f := range dt.df[b] {
				if hasPhi[f] != nil {
					continue
				}
				fBlk := fn.Blocks[f]
				phiID := mir.ValueID(len(fn.Values))
				edges := make([]mir.PhiEdge, len(fBlk.Predecessors))
				args := make([]mir.ValueID, len(fBlk.Predecessors))
				for i, p := range fBlk.Predecessors {
					edges[i] = mir.PhiEdge{Pred: p, Value: cand.zeroID}
					args[i] = cand.zeroID
				}
				phi := &mir.Inst{
					ID:        phiID,
					Args:      args,
					Operation: mir.OpPhi,
					Type:      cand.elemType,
					Block:     fBlk,
					PhiEdges:  edges,
				}
				fn.Values = append(fn.Values, &mir.Value{
					ID:       phiID,
					Kind:     mir.ValInstr,
					Type:     cand.elemType,
					Function: fn,
					Def:      phi,
				})
				fBlk.Instructions = append([]*mir.Inst{phi}, fBlk.Instructions...)
				hasPhi[f] = phi
				if !inWork[f] {
					inWork[f] = true
					work = append(work, f)
				}
			}
		}

		valStack := []mir.ValueID{cand.zeroID}
		removed := make(map[*mir.Inst]bool)
		var rename func(bIdx int)
		rename = func(bIdx int) {
			depth := len(valStack)
			blk := fn.Blocks[bIdx]
			if phi := hasPhi[bIdx]; phi != nil {
				valStack = append(valStack, phi.ID)
			}
			for _, inst := range blk.Instructions {
				if inst == cand.alloc {
					removed[inst] = true
					continue
				}
				if inst.Operation == mir.OpStore && len(inst.Args) == 2 && inst.Args[0] == allocID {
					valStack = append(valStack, inst.Args[1])
					removed[inst] = true
					continue
				}
				if inst.Operation == mir.OpUnOp && inst.Token == token.MUL && len(inst.Args) == 1 && inst.Args[0] == allocID {
					replaceValueUsesIR(fn, inst.ID, valStack[len(valStack)-1])
					removed[inst] = true
				}
			}
			curVal := valStack[len(valStack)-1]
			for _, succ := range blk.Successors {
				sIdx, ok := dt.blockIdx[succ]
				if !ok {
					continue
				}
				if phi := hasPhi[sIdx]; phi != nil {
					for i := range phi.PhiEdges {
						if phi.PhiEdges[i].Pred == blk {
							phi.PhiEdges[i].Value = curVal
							phi.Args[i] = curVal
						}
					}
				}
			}
			for _, child := range dt.children[bIdx] {
				rename(child)
			}
			valStack = valStack[:depth]
		}
		rename(dt.rpo[0])

		for _, blk := range fn.Blocks {
			kept := blk.Instructions[:0]
			for _, inst := range blk.Instructions {
				if removed[inst] {
					if inst.ID != mir.NoValue {
						if v := fn.Value(inst.ID); v != nil {
							v.Kind = mir.ValConst
							v.Const = nil
							v.Def = nil
							v.Users = nil
						}
					}
					changed++
					continue
				}
				kept = append(kept, inst)
			}
			blk.Instructions = kept
		}
	}
	if changed > 0 {
		rebuildValueUsersIR(fn)
	}
	return changed
}

// elideSingleAssignAggregateCopiesIR eliminates duplicate aggregate stack
// temporaries produced by inlining aggregate-returning helpers (such as Go
// 1.27's 256-byte `asciiSet [256]bool` returned from `makeASCIISet`):
//
//	src := Alloc(*T); ...; v := *src; dst := Alloc(*T); *dst = v
//
// When src dominates dst, src is never mutated after v := *src, and dst is
// written only by `*dst = v` (never read before it), dst is replaced by src.
func elideSingleAssignAggregateCopiesIR(fn *mir.Func) int {
	if fn == nil || len(fn.Blocks) == 0 {
		return 0
	}
	changed := 0
	for _, blk := range fn.Blocks {
		if blk == nil {
			continue
		}
		for _, store := range blk.Instructions {
			if store == nil || store.Operation != mir.OpStore || len(store.Args) != 2 {
				continue
			}
			dstVal := fn.Value(store.Args[0])
			loadVal := fn.Value(store.Args[1])
			if dstVal == nil || dstVal.Def == nil || dstVal.Def.Operation != mir.OpAlloc ||
				loadVal == nil || loadVal.Def == nil || loadVal.Def.Operation != mir.OpUnOp ||
				loadVal.Def.Token != token.MUL || len(loadVal.Def.Args) != 1 || len(loadVal.Users) != 1 {
				continue
			}
			srcVal := fn.Value(loadVal.Def.Args[0])
			if srcVal == nil || srcVal.Def == nil || srcVal.Def.Operation != mir.OpAlloc || srcVal.ID == dstVal.ID {
				continue
			}
			if !types.Identical(types.Unalias(srcVal.Type), types.Unalias(dstVal.Type)) {
				continue
			}
			ptr, ok := types.Unalias(srcVal.Type).Underlying().(*types.Pointer)
			if !ok {
				continue
			}
			switch types.Unalias(ptr.Elem()).Underlying().(type) {
			case *types.Array, *types.Struct:
			default:
				continue
			}
			dstAlloc := dstVal.Def
			srcAlloc := srcVal.Def
			loadInst := loadVal.Def
			if srcAlloc.Block == nil || dstAlloc.Block == nil || !srcAlloc.Block.Dominates(dstAlloc.Block) {
				continue
			}
			// Verify dstAlloc is written only by `store` and every other use of
			// dstAlloc is a read dominated by `store.Block` (or after `store` in the same block).
			dstSafe := true
			for _, u := range dstVal.Users {
				if u == store {
					continue
				}
				if u == nil || u.Block == nil {
					dstSafe = false
					break
				}
				if u.Operation == mir.OpMakeClosure || u.Operation == mir.OpCall {
					dstSafe = false
					break
				}
				if u.Operation == mir.OpStore && len(u.Args) >= 1 && u.Args[0] == dstVal.ID {
					dstSafe = false
					break
				}
				if u.Block == store.Block {
					if instructionIndexInBlockIR(store.Block, u) < instructionIndexInBlockIR(store.Block, store) {
						dstSafe = false
						break
					}
				} else if !store.Block.Dominates(u.Block) {
					dstSafe = false
					break
				}
			}
			if !dstSafe {
				continue
			}
			// Verify srcAlloc is not used after `loadInst` (i.e. all other uses
			// of srcAlloc are in blocks dominated by srcAlloc and strictly before
			// `loadInst` / not dominated by `loadInst.Block`).
			srcSafe := true
			for _, u := range srcVal.Users {
				if u == loadInst {
					continue
				}
				if u == nil || u.Block == nil {
					srcSafe = false
					break
				}
				if u.Block == loadInst.Block {
					if instructionIndexInBlockIR(loadInst.Block, u) > instructionIndexInBlockIR(loadInst.Block, loadInst) {
						srcSafe = false
						break
					}
				} else if loadInst.Block.Dominates(u.Block) {
					srcSafe = false
					break
				}
			}
			if !srcSafe {
				continue
			}

			replaceValueUsesIR(fn, dstVal.ID, srcVal.ID)
			removed := map[*mir.Inst]bool{dstAlloc: true, loadInst: true, store: true}
			for _, b := range fn.Blocks {
				if b == nil {
					continue
				}
				kept := b.Instructions[:0]
				for _, bi := range b.Instructions {
					if removed[bi] {
						if bi.ID != mir.NoValue {
							if v := fn.Value(bi.ID); v != nil {
								v.Kind = mir.ValConst
								v.Const = nil
								v.Def = nil
								v.Users = nil
							}
						}
						continue
					}
					kept = append(kept, bi)
				}
				b.Instructions = kept
			}
			rebuildValueUsersIR(fn)
			changed++
			break
		}
	}
	return changed
}

func instructionIndexInBlockIR(blk *mir.Block, target *mir.Inst) int {
	for i, inst := range blk.Instructions {
		if inst == target {
			return i
		}
	}
	return -1
}

// IsLocalAllocStructTypeIR reports whether typ is a fixed-size type eligible
// for non-escaping local mir.OpAlloc (scalars, pointers, fixed arrays, strings,
// slices, unique.Handle[T], [0]T, and closed-world tagged any/error fields).
func IsLocalAllocStructTypeIR(typ types.Type, isMemoryType func(types.Type) bool) bool {
	return isLocalAllocStructTypeSeenIR(typ, make(map[types.Type]bool), isMemoryType)
}

func isLocalAllocStructTypeSeenIR(typ types.Type, seen map[types.Type]bool, isMemoryType func(types.Type) bool) bool {
	if typ == nil {
		return false
	}
	typ = types.Unalias(typ)
	if seen[typ] {
		return true
	}
	seen[typ] = true
	defer delete(seen, typ)
	if (isMemoryType != nil && isMemoryType(typ)) || isStringType(typ) || isErrorType(typ) {
		return true
	}
	switch u := typ.Underlying().(type) {
	case *types.Slice:
		return isLocalAllocStructTypeSeenIR(u.Elem(), seen, isMemoryType)
	case *types.Pointer:
		return isLocalAllocStructTypeSeenIR(u.Elem(), seen, isMemoryType)
	case *types.Array:
		if u.Len() == 0 {
			return true
		}
		return isLocalAllocStructTypeSeenIR(u.Elem(), seen, isMemoryType)
	case *types.Interface:
		return u.NumMethods() == 0
	case *types.Struct:
		for i := range u.NumFields() {
			if !isLocalAllocStructTypeSeenIR(u.Field(i).Type(), seen, isMemoryType) {
				return false
			}
		}
		return true
	default:
		return false
	}
}

// buildClosedWorldTypeTableIR assigns deterministic 1-based compile-time type
// IDs to every concrete type boxed into an interface (any/error) across module.
func buildClosedWorldTypeTableIR(module *mir.Module) {
	if module == nil {
		return
	}
	ids := make(map[string]uint64)
	var list []types.Type
	for _, fn := range module.Functions {
		if fn == nil {
			continue
		}
		for _, blk := range fn.Blocks {
			if blk == nil {
				continue
			}
			for _, inst := range blk.Instructions {
				if inst == nil || inst.Operation != mir.OpMakeInterface || len(inst.Args) != 1 {
					continue
				}
				src := fn.Value(inst.Args[0])
				if src == nil || src.Type == nil {
					continue
				}
				t := types.Unalias(src.Type)
				key := types.TypeString(t, nil)
				if _, exists := ids[key]; !exists {
					list = append(list, t)
					ids[key] = uint64(len(list))
				}
			}
		}
	}
	module.ClosedWorldTypeIDs = ids
	module.ClosedWorldTypes = list
}

// closedWorldTypeIDIR returns the deterministic compile-time type ID for typ.
func closedWorldTypeIDIR(module *mir.Module, typ types.Type) (uint64, bool) {
	if module == nil || typ == nil || len(module.ClosedWorldTypeIDs) == 0 {
		return 0, false
	}
	id, ok := module.ClosedWorldTypeIDs[types.TypeString(types.Unalias(typ), nil)]
	return id, ok
}

// closedWorldInterfaceImplementersIR returns all concrete types in the module's
// closed world that implement iface.
func closedWorldInterfaceImplementersIR(module *mir.Module, iface *types.Interface) []types.Type {
	if module == nil || iface == nil || len(module.ClosedWorldTypes) == 0 {
		return nil
	}
	var impls []types.Type
	for _, t := range module.ClosedWorldTypes {
		if types.Implements(t, iface) {
			impls = append(impls, t)
		}
	}
	return impls
}

// foldClosedWorldInterfaceOpsIR folds closed-world comma-ok TypeAsserts whose
// asserted interface has zero reachable implementers (e.g. `Unwrap() error`,
// `Unwrap() []error`, `As(any) bool`) or whose operand is a direct MakeInterface.
func foldClosedWorldInterfaceOpsIR(module *mir.Module) int {
	if module == nil {
		return 0
	}
	buildClosedWorldTypeTableIR(module)
	total := 0
	for _, fn := range module.Functions {
		if fn == nil {
			continue
		}
		changed := false
		for _, blk := range fn.Blocks {
			if blk == nil {
				continue
			}
			removed := make(map[*mir.Inst]bool)
			for _, inst := range blk.Instructions {
				if inst == nil || inst.Operation != mir.OpTypeAssert || !inst.CommaOk || len(inst.Args) != 1 || inst.ID == mir.NoValue || inst.Asserted == nil {
					continue
				}
				asserted := types.Unalias(inst.Asserted)
				foldKnown := false
				matched := false
				var matchedVal mir.ValueID

				src := fn.Value(inst.Args[0])
				isRootFn := module.Entry != nil && fn.PkgPath == module.Entry.PkgPath
				if src != nil && src.IsConst() && src.Const == nil {
					foldKnown = true
					matched = false
				} else if src != nil && src.Def != nil && src.Def.Operation == mir.OpMakeInterface && len(src.Def.Args) == 1 {
					cv := fn.Value(src.Def.Args[0])
					if cv != nil && cv.Type != nil {
						allowRootFold := !isRootFn || isErrorType(src.Type)
						if !allowRootFold && fn.Source != nil && fn.Source.Fset != nil && inst.Position.IsValid() && fn.Pos.IsValid() {
							allowRootFold = fn.Source.Fset.File(inst.Position) != fn.Source.Fset.File(fn.Pos)
						}
						if allowRootFold {
							foldKnown = true
							if mir.SameType(types.Unalias(cv.Type), asserted) || types.AssignableTo(cv.Type, asserted) {
								matched = true
								matchedVal = cv.ID
							}
						}
					}
				} else if src != nil && src.Def != nil && src.Def.Operation == mir.OpPhi && len(src.Def.PhiEdges) > 0 {
					// Collect concrete types already excluded by dominating
					// false edges of `_, ok := src.(T)` type assertions.
					var excludedTypes []types.Type
					curBlk := blk
					for steps := 0; curBlk != nil && steps < 16; steps++ {
						if len(curBlk.Predecessors) != 1 {
							break
						}
						pred := curBlk.Predecessors[0]
						if len(pred.Instructions) > 0 {
							term := pred.Instructions[len(pred.Instructions)-1]
							if term.Operation == mir.OpIf && len(term.Args) == 1 && len(term.Targets) == 2 && term.Targets[1] == curBlk {
								if cond := fn.Value(term.Args[0]); cond != nil && cond.Def != nil &&
									cond.Def.Operation == mir.OpExtract && cond.Def.FieldIdx == 1 && len(cond.Def.Args) == 1 {
									if ta := fn.Value(cond.Def.Args[0]); ta != nil && ta.Def != nil &&
										ta.Def.Operation == mir.OpTypeAssert && ta.Def.CommaOk &&
										len(ta.Def.Args) == 1 && ta.Def.Args[0] == src.ID && ta.Def.Asserted != nil {
										excludedTypes = append(excludedTypes, types.Unalias(ta.Def.Asserted))
									}
								}
							}
						}
						curBlk = pred
					}
					isExcluded := func(ct types.Type) bool {
						for _, ex := range excludedTypes {
							if mir.SameType(types.Unalias(ct), ex) || types.AssignableTo(ct, ex) {
								return true
							}
						}
						return false
					}
					var remVals []mir.ValueID
					var remTypes []types.Type
					hasNilEdge := false
					allKnown := true
					var collectEdges func(id mir.ValueID, depth int)
					collectEdges = func(id mir.ValueID, depth int) {
						if !allKnown || depth > 4 {
							allKnown = false
							return
						}
						v := fn.Value(id)
						if v == nil {
							allKnown = false
							return
						}
						if v.IsConst() && v.Const == nil {
							hasNilEdge = true
							return
						}
						if v.Def == nil {
							allKnown = false
							return
						}
						switch v.Def.Operation {
						case mir.OpChangeType, mir.OpChangeInterface:
							if len(v.Def.Args) == 1 {
								collectEdges(v.Def.Args[0], depth+1)
								return
							}
						case mir.OpMakeInterface:
							if len(v.Def.Args) == 1 {
								if cv := fn.Value(v.Def.Args[0]); cv != nil && cv.Type != nil {
									if !isExcluded(cv.Type) {
										remVals = append(remVals, cv.ID)
										remTypes = append(remTypes, cv.Type)
									}
									return
								}
							}
						case mir.OpPhi:
							if len(v.Def.PhiEdges) == 0 {
								allKnown = false
								return
							}
							for _, pe := range v.Def.PhiEdges {
								collectEdges(pe.Value, depth+1)
							}
							return
						}
						allKnown = false
					}
					collectEdges(src.ID, 0)
					if allKnown {
						anyMatch := false
						allMatch := !hasNilEdge && len(remTypes) > 0
						for _, ct := range remTypes {
							if mir.SameType(types.Unalias(ct), asserted) || types.AssignableTo(ct, asserted) {
								anyMatch = true
							} else {
								allMatch = false
							}
						}
						if !anyMatch {
							foldKnown = true
							matched = false
						} else if allMatch {
							// If only the ok boolean is used (extract 1) or all
							// remaining edges carry the same value, fold to true.
							allSameVal := true
							for _, rv := range remVals[1:] {
								if rv != remVals[0] {
									allSameVal = false
									break
								}
							}
							valUsed := false
							if taVal := fn.Value(inst.ID); taVal != nil {
								for _, u := range taVal.Users {
									if u != nil && (u.Operation != mir.OpExtract || u.FieldIdx != 1) {
										valUsed = true
										break
									}
								}
							}
							if allSameVal || !valUsed {
								foldKnown = true
								matched = true
								matchedVal = remVals[0]
							}
						}
					}
				}
				if !foldKnown {
					if iface, isIface := asserted.Underlying().(*types.Interface); isIface && iface.NumMethods() > 0 {
						if !isRootFn || isErrorType(src.Type) || (src != nil && src.Kind != mir.ValParam) {
							if len(closedWorldInterfaceImplementersIR(module, iface)) == 0 {
								foldKnown = true
								matched = false
							}
						}
					}
				}
				if !foldKnown {
					continue
				}
				tv := fn.Value(inst.ID)
				if tv == nil {
					continue
				}
				allExtracts := true
				for _, u := range tv.Users {
					if u == nil || u.Operation != mir.OpExtract || (u.FieldIdx != 0 && u.FieldIdx != 1) {
						allExtracts = false
						break
					}
				}
				if !allExtracts {
					continue
				}
				for _, u := range append([]*mir.Inst(nil), tv.Users...) {
					if u.FieldIdx == 1 {
						cID := fn.NewConst(constant.MakeBool(matched), u.Type)
						replaceValueUsesIR(fn, u.ID, cID)
					} else {
						if matched && matchedVal != mir.NoValue {
							replaceValueUsesIR(fn, u.ID, matchedVal)
						} else {
							cID := fn.NewConst(nil, u.Type)
							replaceValueUsesIR(fn, u.ID, cID)
						}
					}
					removed[u] = true
				}
				removed[inst] = true
				changed = true
				total++
			}
			if len(removed) > 0 {
				for _, b := range fn.Blocks {
					if b == nil {
						continue
					}
					kept := b.Instructions[:0]
					for _, bi := range b.Instructions {
						if removed[bi] {
							if bi.ID != mir.NoValue {
								if v := fn.Value(bi.ID); v != nil {
									v.Kind = mir.ValConst
									v.Const = nil
									v.Def = nil
									v.Users = nil
								}
							}
							continue
						}
						kept = append(kept, bi)
					}
					b.Instructions = kept
				}
			}
		}
		if changed {
			rebuildValueUsersIR(fn)
		}
	}
	return total
}

func isKnownFalseBoolGlobalIR(g *mir.Global, globalData *mir.GlobalLayout) bool {
	return isKnownFalseBoolGlobalInPackageIR(g, globalData, rootPackagePathFromLayout(globalData))
}

func rootPackagePathFromLayout(globalData *mir.GlobalLayout) string {
	if globalData != nil && globalData.Module != nil && globalData.Module.Entry != nil {
		return globalData.Module.Entry.PkgPath
	}
	return ""
}

func isKnownFalseBoolGlobalInPackageIR(g *mir.Global, globalData *mir.GlobalLayout, rootPkgPath string) bool {
	if g == nil || g.Object == nil {
		return false
	}
	if !isBool(g.Object.Type()) {
		return false
	}
	pkgPath := g.PkgPath
	if pkgPath == "" && g.Object.Pkg() != nil {
		pkgPath = g.Object.Pkg().Path()
	}
	switch pkgPath {
	case "crypto/internal/fips140", "internal/race", "internal/asan", "internal/msan":
		if g.Object.Name() == "Enabled" {
			return true
		}
	case "internal/runtime/sys":
		if g.Object.Name() == "DITSupported" {
			return true
		}
	}
	// Exported booleans in the compiled root package are load-time configurable
	// in .rodata and must not be constant-folded to false.
	if g.Object.Exported() && rootPkgPath != "" && pkgPath == rootPkgPath {
		return false
	}
	if globalData != nil && globalData.Locations != nil {
		if addr, ok := globalData.Locations[g]; ok && addr.Section == ".rodata" && addr.Size == 1 && addr.Offset >= 0 {
			for _, sec := range globalData.Sections {
				if sec.Name == ".rodata" && addr.Offset < int64(len(sec.Data)) && sec.Data[addr.Offset] == 0 {
					return true
				}
			}
		}
	}
	return false
}

func isInternalCPUGlobalRootIR(fn *mir.Func, val *mir.Value) bool {
	for steps := 0; steps < 8 && val != nil; steps++ {
		switch val.Kind {
		case mir.ValGlobal:
			g := val.Global
			if g == nil {
				return false
			}
			if g.PkgPath == "internal/cpu" {
				return true
			}
			return g.Object != nil && g.Object.Pkg() != nil && g.Object.Pkg().Path() == "internal/cpu"
		case mir.ValInstr:
			if val.Def == nil || len(val.Def.Args) != 1 {
				return false
			}
			switch val.Def.Operation {
			case mir.OpFieldAddr, mir.OpField:
				val = fn.Value(val.Def.Args[0])
			case mir.OpUnOp:
				if val.Def.Token != token.MUL {
					return false
				}
				val = fn.Value(val.Def.Args[0])
			default:
				return false
			}
		default:
			return false
		}
	}
	return false
}

// pruneDeadBranchesIR constant-folds boolean guards and immutable false globals
// (such as fips140.Enabled and sys.DITSupported), rewrites constant mir.OpIf
// terminators to mir.OpJump, and drops unreachable blocks (and their dead panics
// and call edges) before semantic validation.
func pruneDeadBranchesIR(module *mir.Module, entrySet map[*mir.Func]bool, globalData *mir.GlobalLayout) int {
	if module == nil {
		return 0
	}
	rootPkgPath := ""
	if module.Entry != nil {
		rootPkgPath = module.Entry.PkgPath
	}
	if rootPkgPath == "" {
		rootPkgPath = rootPackagePathFromLayout(globalData)
	}
	totalPruned := 0
	for _, fn := range module.Functions {
		if fn == nil || len(fn.Blocks) == 0 {
			continue
		}
		fnChanged := false
		for range 4 {
			folded := false
			// Fold constant boolean ops and immutable false bool global loads.
			for _, blk := range fn.Blocks {
				if blk == nil {
					continue
				}
				removed := make(map[*mir.Inst]bool)
				for _, inst := range blk.Instructions {
					if inst == nil || inst.ID == mir.NoValue {
						continue
					}
					switch inst.Operation {
					case mir.OpPhi:
						if len(inst.PhiEdges) > 0 {
							common := mir.NoValue
							allSame := true
							allNil := true
							for _, e := range inst.PhiEdges {
								if e.Value == inst.ID {
									continue
								}
								ev := fn.Value(e.Value)
								if ev == nil || !ev.IsNil() {
									allNil = false
								}
								if common == mir.NoValue {
									common = e.Value
								} else if common != e.Value {
									allSame = false
								}
							}
							if common != mir.NoValue && (allSame || allNil) {
								replaceValueUsesIR(fn, inst.ID, common)
								removed[inst] = true
								folded = true
							}
						}
					case mir.OpUnOp:
						if len(inst.Args) != 1 {
							continue
						}
						op := fn.Value(inst.Args[0])
						if op == nil {
							continue
						}
						if inst.Token == token.NOT && op.IsConst() && op.Const != nil && op.Const.Kind() == constant.Bool {
							cID := fn.NewConst(constant.MakeBool(!constant.BoolVal(op.Const)), inst.Type)
							replaceValueUsesIR(fn, inst.ID, cID)
							removed[inst] = true
							folded = true
						} else if inst.Token == token.MUL && isBool(inst.Type) &&
							((op.Kind == mir.ValGlobal && isKnownFalseBoolGlobalInPackageIR(op.Global, globalData, rootPkgPath)) ||
								(op.Kind == mir.ValInstr && op.Def != nil && op.Def.Operation == mir.OpFieldAddr && isInternalCPUGlobalRootIR(fn, op))) {
							cID := fn.NewConst(constant.MakeBool(false), inst.Type)
							replaceValueUsesIR(fn, inst.ID, cID)
							removed[inst] = true
							folded = true
						}
					case mir.OpField:
						if len(inst.Args) != 1 || !isBool(inst.Type) {
							continue
						}
						if isInternalCPUGlobalRootIR(fn, fn.Value(inst.Args[0])) {
							cID := fn.NewConst(constant.MakeBool(false), inst.Type)
							replaceValueUsesIR(fn, inst.ID, cID)
							removed[inst] = true
							folded = true
						}
					case mir.OpBinOp:
						if len(inst.Args) != 2 || !isBool(inst.Type) {
							continue
						}
						lhs, rhs := fn.Value(inst.Args[0]), fn.Value(inst.Args[1])
						if lhs != nil && rhs != nil && (inst.Token == token.EQL || inst.Token == token.NEQ) {
							var nonNil func(*mir.Value) bool
							nonNil = func(v *mir.Value) bool {
								if v == nil {
									return false
								}
								if v.Kind == mir.ValFunc {
									return true
								}
								if v.Def == nil {
									return false
								}
								switch v.Def.Operation {
								case mir.OpAlloc, mir.OpMakeInterface, mir.OpMakeClosure:
									return true
								case mir.OpChangeType:
									if len(v.Def.Args) == 1 {
										return nonNil(fn.Value(v.Def.Args[0]))
									}
								}
								return false
							}
							bothNil := lhs.IsNil() && rhs.IsNil() && isNilableIRType(lhs.Type) && isNilableIRType(rhs.Type)
							different := lhs.IsNil() && nonNil(rhs) || rhs.IsNil() && nonNil(lhs)
							if bothNil || different {
								equal := bothNil
								if inst.Token == token.NEQ {
									equal = !equal
								}
								cID := fn.NewConst(constant.MakeBool(equal), inst.Type)
								replaceValueUsesIR(fn, inst.ID, cID)
								removed[inst], folded = true, true
								continue
							}
							// Non-empty tail subslice s[i:] under dominating i < len(s) (or any
							// string s under dominating len(s) > 0 / s != "") is never "".
							isEmptyStr := func(v *mir.Value) bool {
								return v.IsConst() && v.Const != nil && v.Const.Kind() == constant.String && constant.StringVal(v.Const) == ""
							}
							if (isEmptyStr(lhs) && (isNonEmptyTailSubsliceIR(fn, rhs) || isNonEmptyStringUnderDomIR(fn, rhs, inst.Block))) ||
								(isEmptyStr(rhs) && (isNonEmptyTailSubsliceIR(fn, lhs) || isNonEmptyStringUnderDomIR(fn, lhs, inst.Block))) {
								cID := fn.NewConst(constant.MakeBool(inst.Token == token.NEQ), inst.Type)
								replaceValueUsesIR(fn, inst.ID, cID)
								removed[inst], folded = true, true
								continue
							}
						}
						// len(s[i:]) under dominating i < len(s) or len(s) under dominating len(s) > 0 is >= 1.
						if lhs != nil && rhs != nil {
							isNonEmptyLen := func(v *mir.Value) bool {
								if v.Def == nil || v.Def.Operation != mir.OpCall || v.Def.Call == nil || v.Def.Call.Builtin != "len" || len(v.Def.Call.Args) != 1 {
									return false
								}
								arg := fn.Value(v.Def.Call.Args[0])
								return isNonEmptyTailSubsliceIR(fn, arg) || isNonEmptyStringUnderDomIR(fn, arg, inst.Block)
							}
							if isNonEmptyLen(lhs) && rhs.IsConst() && rhs.Const != nil && rhs.Const.Kind() == constant.Int {
								if c, ok := constant.Int64Val(rhs.Const); ok {
									var res bool
									var known bool
									switch inst.Token {
									case token.LSS:
										if c <= 1 {
											res, known = false, true
										}
									case token.LEQ, token.EQL:
										if c <= 0 {
											res, known = false, true
										}
									case token.GEQ:
										if c <= 1 {
											res, known = true, true
										}
									case token.GTR, token.NEQ:
										if c <= 0 {
											res, known = true, true
										}
									}
									if known {
										cID := fn.NewConst(constant.MakeBool(res), inst.Type)
										replaceValueUsesIR(fn, inst.ID, cID)
										removed[inst], folded = true, true
										continue
									}
								}
							}
							if inst.Token == token.GEQ && rhs.IsConst() && rhs.Const != nil && rhs.Const.Kind() == constant.Int {
								if bound, ok := constant.Int64Val(rhs.Const); ok {
									if maxVal, ok := monotonicPhiUpperBoundIR(fn, lhs); ok && maxVal < bound {
										cID := fn.NewConst(constant.MakeBool(false), inst.Type)
										replaceValueUsesIR(fn, inst.ID, cID)
										removed[inst], folded = true, true
										continue
									}
								}
							}
							// Monotonic loop phi: if every non-backedge input is >= c and
							// every backedge input is phi + k (k >= 0), then phi < c is always false.
							if inst.Token == token.LSS {
								var bound int64
								var hasBound bool
								if rhs.IsConst() && rhs.Const != nil && rhs.Const.Kind() == constant.Int {
									bound, hasBound = constant.Int64Val(rhs.Const)
									if hasBound {
										if minVal, ok := monotonicPhiLowerBoundIR(fn, lhs); ok && minVal >= bound {
											cID := fn.NewConst(constant.MakeBool(false), inst.Type)
											replaceValueUsesIR(fn, inst.ID, cID)
											removed[inst], folded = true, true
											continue
										}
									}
								} else if rhs.Def != nil && rhs.Def.Operation == mir.OpCall && rhs.Def.Call != nil && rhs.Def.Call.Builtin == "len" && len(rhs.Def.Call.Args) == 1 {
									bound, hasBound = staticSeqLenUpperBoundIR(fn, rhs.Def.Call.Args[0], make(map[mir.ValueID]bool), 0)
								}
								if hasBound {
									if headroom, ok := staticSliceHeadroomLowerBoundIR(fn, lhs); ok && headroom >= bound {
										cID := fn.NewConst(constant.MakeBool(false), inst.Type)
										replaceValueUsesIR(fn, inst.ID, cID)
										removed[inst], folded = true, true
										continue
									}
								}
							}
						}
						if lhs != nil && rhs != nil && lhs.IsConst() && rhs.IsConst() && lhs.Const != nil && rhs.Const != nil {
							if lhs.Const.Kind() == rhs.Const.Kind() {
								var res bool
								ok := true
								switch inst.Token {
								case token.EQL, token.NEQ, token.LSS, token.LEQ, token.GTR, token.GEQ:
									res = constant.Compare(lhs.Const, inst.Token, rhs.Const)
								default:
									ok = false
								}
								if ok {
									cID := fn.NewConst(constant.MakeBool(res), inst.Type)
									replaceValueUsesIR(fn, inst.ID, cID)
									removed[inst] = true
									folded = true
								}
							}
						}
					}
				}
				if len(removed) > 0 {
					kept := blk.Instructions[:0]
					for _, inst := range blk.Instructions {
						if removed[inst] {
							if inst.ID != mir.NoValue {
								if v := fn.Value(inst.ID); v != nil {
									v.Kind = mir.ValConst
									v.Const = nil
									v.Def = nil
									v.Users = nil
								}
							}
							continue
						}
						kept = append(kept, inst)
					}
					blk.Instructions = kept
				}
			}

			// Rewrite constant mir.OpIf terminators to mir.OpJump.
			rewroteBranch := false
			for _, blk := range fn.Blocks {
				if blk == nil || len(blk.Instructions) == 0 {
					continue
				}
				term := blk.Instructions[len(blk.Instructions)-1]
				if term == nil || term.Operation != mir.OpIf || len(term.Args) != 1 || len(term.Targets) != 2 {
					continue
				}
				cond := fn.Value(term.Args[0])
				if cond == nil || !cond.IsConst() || cond.Const == nil || cond.Const.Kind() != constant.Bool {
					continue
				}
				taken := term.Targets[1]
				if constant.BoolVal(cond.Const) {
					taken = term.Targets[0]
				}
				term.Operation = mir.OpJump
				term.Args = nil
				term.Targets = []*mir.Block{taken}
				blk.Successors = []*mir.Block{taken}
				rewroteBranch = true
				folded = true
			}

			if rewroteBranch {
				// BFS reachable blocks from fn.Blocks[0].
				reach := make(map[*mir.Block]bool, len(fn.Blocks))
				queue := []*mir.Block{fn.Blocks[0]}
				reach[fn.Blocks[0]] = true
				for len(queue) > 0 {
					cur := queue[0]
					queue = queue[1:]
					for _, s := range cur.Successors {
						if s != nil && !reach[s] {
							reach[s] = true
							queue = append(queue, s)
						}
					}
				}
				if len(reach) < len(fn.Blocks) {
					deadSites := make(map[*mir.Inst]bool)
					keptBlocks := make([]*mir.Block, 0, len(reach))
					for _, blk := range fn.Blocks {
						if reach[blk] {
							keptBlocks = append(keptBlocks, blk)
							continue
						}
						totalPruned++
						for _, inst := range blk.Instructions {
							if inst == nil {
								continue
							}
							if mir.IsCallOperation(inst.Operation) {
								deadSites[inst] = true
							}
							if inst.ID != mir.NoValue {
								if v := fn.Value(inst.ID); v != nil {
									v.Kind = mir.ValConst
									v.Const = nil
									v.Def = nil
									v.Users = nil
								}
							}
						}
					}
					fn.Blocks = keptBlocks
					mir.RemoveCallEdgesForSites(module, fn, deadSites)
					// Trim phi edges from pruned predecessors.
					for _, blk := range fn.Blocks {
						for _, inst := range blk.Instructions {
							if inst == nil || inst.Operation != mir.OpPhi || len(inst.PhiEdges) == 0 {
								continue
							}
							keptEdges := inst.PhiEdges[:0]
							keptArgs := inst.Args[:0]
							for _, e := range inst.PhiEdges {
								if reach[e.Pred] {
									keptEdges = append(keptEdges, e)
									keptArgs = append(keptArgs, e.Value)
								}
							}
							inst.PhiEdges = keptEdges
							inst.Args = keptArgs
						}
					}
					rebuildCFGAndDomIR(fn)
				}
			}

			if folded {
				fnChanged = true
				rebuildValueUsersIR(fn)
			} else {
				break
			}
		}
		if fnChanged {
			rebuildCFGAndDomIR(fn)
			rebuildValueUsersIR(fn)
		}
	}
	if totalPruned > 0 {
		pruneUnreachableFunctionsIR(module, entrySet)
	}
	return totalPruned
}

// MonomorphizeFuncParamsIR specializes functions with statically resolved
// function-valued parameters across m.
func MonomorphizeFuncParamsIR(m *mir.Module, skipMemoryRefs bool) {
	monomorphizeFuncParamsIR(m, skipMemoryRefs)
}

// FuseFuncReturningProducersIR fuses calls to functions that return closures or
// function values into their callers.
func FuseFuncReturningProducersIR(m *mir.Module, skipMemoryRefs bool) int {
	return fuseFuncReturningProducersIR(m, skipMemoryRefs)
}

// FoldClosedWorldInterfaceOpsIR folds interface type assertions and switches
// using the module's closed-world type table.
func FoldClosedWorldInterfaceOpsIR(module *mir.Module) int {
	return foldClosedWorldInterfaceOpsIR(module)
}

// ClosedWorldTypeIDIR looks up the deterministic 1-based closed-world type ID
// for typ in module.
func ClosedWorldTypeIDIR(module *mir.Module, typ types.Type) (uint64, bool) {
	return closedWorldTypeIDIR(module, typ)
}

// staticSliceHeadroomLowerBoundIR proves a lower bound on either `cap(buf)` or
// `cap(buf) - len(buf)` for fixed-capacity scratchpad buffers so stdlib
// pre-allocation checks (`if cap(buf)-len(buf) < len(s)`) fold to false when
// the scratchpad is provably large enough.
func staticSliceHeadroomLowerBoundIR(fn *mir.Func, v *mir.Value) (int64, bool) {
	if fn == nil || v == nil || v.Def == nil {
		return 0, false
	}
	if v.Def.Operation == mir.OpCall && v.Def.Call != nil && v.Def.Call.Builtin == "cap" && len(v.Def.Call.Args) == 1 {
		return staticSeqCapLowerBoundIR(fn, v.Def.Call.Args[0], make(map[mir.ValueID]bool))
	}
	if v.Def.Operation == mir.OpBinOp && v.Def.Token == token.SUB && len(v.Def.Args) == 2 {
		lv, rv := fn.Value(v.Def.Args[0]), fn.Value(v.Def.Args[1])
		if rv != nil && rv.Def != nil && rv.Def.Operation == mir.OpCall && rv.Def.Call != nil && rv.Def.Call.Builtin == "len" && len(rv.Def.Call.Args) == 1 {
			bufID := rv.Def.Call.Args[0]
			var capMin int64
			var capOK bool
			if lv != nil && lv.IsConst() && lv.Const != nil && lv.Const.Kind() == constant.Int {
				capMin, capOK = constant.Int64Val(lv.Const)
			} else if lv != nil && lv.Def != nil && lv.Def.Operation == mir.OpCall && lv.Def.Call != nil && lv.Def.Call.Builtin == "cap" && len(lv.Def.Call.Args) == 1 &&
				lv.Def.Call.Args[0] == bufID {
				capMin, capOK = staticSeqCapLowerBoundIR(fn, bufID, make(map[mir.ValueID]bool))
			}
			if !capOK {
				return 0, false
			}
			lenMax, lenOK := staticSeqLenUpperBoundIR(fn, bufID, make(map[mir.ValueID]bool), 0)
			if !lenOK || lenMax < 0 || capMin < lenMax {
				return 0, false
			}
			return capMin - lenMax, true
		}
	}
	return 0, false
}

func staticSeqCapLowerBoundIR(fn *mir.Func, id mir.ValueID, seen map[mir.ValueID]bool) (int64, bool) {
	if fn == nil || id == mir.NoValue || seen[id] {
		return 0, false
	}
	seen[id] = true
	defer delete(seen, id)
	v := fn.Value(id)
	if v == nil || v.Def == nil {
		return 0, false
	}
	switch v.Def.Operation {
	case mir.OpChangeType:
		if len(v.Def.Args) == 1 {
			return staticSeqCapLowerBoundIR(fn, v.Def.Args[0], seen)
		}
	case mir.OpAlloc:
		if v.Type != nil {
			if ptr, ok := types.Unalias(v.Type).Underlying().(*types.Pointer); ok {
				if arr, ok := types.Unalias(ptr.Elem()).Underlying().(*types.Array); ok {
					return arr.Len(), true
				}
			}
		}
	case mir.OpMakeSlice:
		capIdx := 1
		if len(v.Def.Args) < 2 || v.Def.Args[1] == mir.NoValue {
			capIdx = 0
		}
		if capIdx < len(v.Def.Args) {
			return mir.ConstantInt64(fn, v.Def.Args[capIdx])
		}
	case mir.OpSlice:
		if len(v.Def.Args) >= 1 {
			base := fn.Value(v.Def.Args[0])
			if base == nil || base.Type == nil {
				return 0, false
			}
			var baseCap int64
			var ok bool
			if ptr, isPtr := types.Unalias(base.Type).Underlying().(*types.Pointer); isPtr {
				if arr, isArr := types.Unalias(ptr.Elem()).Underlying().(*types.Array); isArr {
					baseCap, ok = arr.Len(), true
				}
			} else if arr, isArr := types.Unalias(base.Type).Underlying().(*types.Array); isArr {
				baseCap, ok = arr.Len(), true
			} else {
				baseCap, ok = staticSeqCapLowerBoundIR(fn, v.Def.Args[0], seen)
			}
			if !ok {
				return 0, false
			}
			low := int64(0)
			if len(v.Def.Args) >= 2 && v.Def.Args[1] != mir.NoValue {
				c, cOK := mir.ConstantInt64(fn, v.Def.Args[1])
				if !cOK || c < 0 {
					return 0, false
				}
				low = c
			}
			if len(v.Def.Args) >= 4 && v.Def.Args[3] != mir.NoValue {
				c, cOK := mir.ConstantInt64(fn, v.Def.Args[3])
				if !cOK || c < low {
					return 0, false
				}
				baseCap = c
			}
			if baseCap >= low {
				return baseCap - low, true
			}
		}
	case mir.OpCall:
		if v.Def.Call != nil && v.Def.Call.Builtin == "append" && len(v.Def.Call.Args) >= 1 {
			return staticSeqCapLowerBoundIR(fn, v.Def.Call.Args[0], seen)
		}
	case mir.OpPhi:
		var minCap int64
		hasEdge := false
		for _, e := range v.Def.PhiEdges {
			if e.Value == id || seen[e.Value] || phiEdgeDependsOnIR(fn, e.Value, id, 0) {
				continue
			}
			c, ok := staticSeqCapLowerBoundIR(fn, e.Value, seen)
			if !ok {
				return 0, false
			}
			if !hasEdge || c < minCap {
				minCap = c
				hasEdge = true
			}
		}
		return minCap, hasEdge
	}
	return 0, false
}

type seqLenBoundResult struct {
	val int64
	ok  bool
}

func staticSeqLenUpperBoundIR(fn *mir.Func, id mir.ValueID, seen map[mir.ValueID]bool, depth int) (int64, bool) {
	return staticSeqLenUpperBoundWithQueryIR(fn, id, seen, depth, nil)
}

func staticSeqLenUpperBoundWithQueryIR(fn *mir.Func, id mir.ValueID, seen map[mir.ValueID]bool, depth int, q *loopPlanQuery) (int64, bool) {
	if seen == nil {
		seen = make(map[mir.ValueID]bool)
	}
	res := staticSeqLenUpperBoundMemoIR(fn, id, seen, make(map[mir.ValueID]seqLenBoundResult), depth, q)
	return res.val, res.ok
}

func staticSeqLenUpperBoundMemoIR(fn *mir.Func, id mir.ValueID, seen map[mir.ValueID]bool, memo map[mir.ValueID]seqLenBoundResult, depth int, q *loopPlanQuery) seqLenBoundResult {
	if fn == nil || id == mir.NoValue || depth > 96 {
		return seqLenBoundResult{}
	}
	if cached, ok := memo[id]; ok {
		return cached
	}
	if seen[id] {
		return seqLenBoundResult{}
	}
	if n, ok := staticConstSeqLenIR(fn, id); ok {
		res := seqLenBoundResult{n, true}
		memo[id] = res
		return res
	}
	seen[id] = true
	var out seqLenBoundResult
	defer func() {
		delete(seen, id)
		memo[id] = out
	}()
	v := fn.Value(id)
	if v == nil || v.Def == nil {
		return seqLenBoundResult{}
	}
	switch v.Def.Operation {
	case mir.OpChangeType:
		if len(v.Def.Args) == 1 {
			out = staticSeqLenUpperBoundMemoIR(fn, v.Def.Args[0], seen, memo, depth+1, q)
			return out
		}
	case mir.OpAlloc:
		if v.Type != nil {
			if ptr, ok := types.Unalias(v.Type).Underlying().(*types.Pointer); ok {
				if arr, ok := types.Unalias(ptr.Elem()).Underlying().(*types.Array); ok {
					out = seqLenBoundResult{arr.Len(), true}
					return out
				}
			}
		}
	case mir.OpMakeSlice:
		if len(v.Def.Args) >= 1 {
			n, ok := mir.ConstantInt64(fn, v.Def.Args[0])
			out = seqLenBoundResult{n, ok}
			return out
		}
	case mir.OpSlice:
		if len(v.Def.Args) >= 1 {
			if len(v.Def.Args) >= 3 && v.Def.Args[2] != mir.NoValue {
				if hi, ok := mir.ConstantInt64(fn, v.Def.Args[2]); ok && hi >= 0 {
					out = seqLenBoundResult{hi, true}
					return out
				}
			}
			out = staticSeqLenUpperBoundMemoIR(fn, v.Def.Args[0], seen, memo, depth+1, q)
			return out
		}
	case mir.OpCall:
		if v.Def.Call != nil && v.Def.Call.Builtin == "append" && len(v.Def.Call.Args) == 2 {
			base := staticSeqLenUpperBoundMemoIR(fn, v.Def.Call.Args[0], seen, memo, depth+1, q)
			if !base.ok {
				return seqLenBoundResult{}
			}
			add := staticSeqLenUpperBoundMemoIR(fn, v.Def.Call.Args[1], seen, memo, depth+1, q)
			if !add.ok {
				return seqLenBoundResult{}
			}
			out = seqLenBoundResult{base.val + add.val, true}
			return out
		}
	case mir.OpPhi:
		// Separate non-cyclic entry edges from cyclic back-edges.
		var entryMax int64
		hasEntry := false
		var backEdges []mir.ValueID
		for _, e := range v.Def.PhiEdges {
			if e.Value == id {
				continue
			}
			if phiEdgeDependsOnIR(fn, e.Value, id, 0) {
				backEdges = append(backEdges, e.Value)
			} else {
				m := staticSeqLenUpperBoundMemoIR(fn, e.Value, seen, memo, depth+1, q)
				if !m.ok {
					return seqLenBoundResult{}
				}
				if !hasEntry || m.val > entryMax {
					entryMax = m.val
					hasEntry = true
				}
			}
		}
		if !hasEntry {
			return seqLenBoundResult{}
		}
		if len(backEdges) == 0 {
			out = seqLenBoundResult{entryMax, true}
			return out
		}
		// Shrinking string/slice phi (e.g. `s = s[width:]`) never grows beyond entryMax.
		if isStringType(v.Type) {
			out = seqLenBoundResult{entryMax, true}
			return out
		}
		// Loop-carried append phi: find a sibling shrinking string/slice phi or
		// bounded induction phi in the same header block to bound total growth.
		maxTrips, ok := headerLoopMaxTripsWithQueryIR(fn, v.Def.Block, q)
		if !ok || maxTrips < 0 || maxTrips > 256 {
			return seqLenBoundResult{}
		}
		var maxDelta int64
		for _, be := range backEdges {
			d, ok := appendDeltaFromPhiWithQueryIR(fn, be, id, 0, q)
			if !ok {
				return seqLenBoundResult{}
			}
			if d > maxDelta {
				maxDelta = d
			}
		}
		out = seqLenBoundResult{entryMax + maxTrips*maxDelta, true}
		return out
	}
	return seqLenBoundResult{}
}

func phiEdgeDependsOnIR(fn *mir.Func, id, target mir.ValueID, depth int) bool {
	return phiEdgeDependsOnSeenIR(fn, id, target, mir.NoValue, make(map[mir.ValueID]bool))
}

func phiEdgeDependsOnStopIR(fn *mir.Func, id, target, stopAt mir.ValueID) bool {
	return phiEdgeDependsOnSeenIR(fn, id, target, stopAt, make(map[mir.ValueID]bool))
}

func phiEdgeDependsOnSeenIR(fn *mir.Func, id, target, stopAt mir.ValueID, seen map[mir.ValueID]bool) bool {
	if id == target {
		return true
	}
	if id == mir.NoValue || id == stopAt || seen[id] {
		return false
	}
	seen[id] = true
	v := fn.Value(id)
	if v == nil || v.Def == nil {
		return false
	}
	switch v.Def.Operation {
	case mir.OpChangeType, mir.OpSlice:
		if len(v.Def.Args) >= 1 {
			return phiEdgeDependsOnSeenIR(fn, v.Def.Args[0], target, stopAt, seen)
		}
	case mir.OpCall:
		if v.Def.Call != nil && v.Def.Call.Builtin == "append" && len(v.Def.Call.Args) >= 1 {
			return phiEdgeDependsOnSeenIR(fn, v.Def.Call.Args[0], target, stopAt, seen)
		}
	case mir.OpPhi:
		for _, e := range v.Def.PhiEdges {
			if phiEdgeDependsOnSeenIR(fn, e.Value, target, stopAt, seen) {
				return true
			}
		}
	}
	return false
}

type appendDeltaResult struct {
	delta int64
	ok    bool
}

func appendDeltaFromPhiIR(fn *mir.Func, id, target mir.ValueID, depth int) (int64, bool) {
	return appendDeltaFromPhiWithQueryIR(fn, id, target, depth, nil)
}

func appendDeltaFromPhiWithQueryIR(fn *mir.Func, id, target mir.ValueID, _ int, q *loopPlanQuery) (int64, bool) {
	r := appendDeltaFromPhiMemoIR(fn, id, target, make(map[mir.ValueID]appendDeltaResult), make(map[mir.ValueID]bool), q)
	return r.delta, r.ok
}

func appendDeltaFromPhiMemoIR(fn *mir.Func, id, target mir.ValueID, memo map[mir.ValueID]appendDeltaResult, active map[mir.ValueID]bool, q *loopPlanQuery) appendDeltaResult {
	if id == target {
		return appendDeltaResult{0, true}
	}
	if id == mir.NoValue || active[id] {
		return appendDeltaResult{}
	}
	if cached, ok := memo[id]; ok {
		return cached
	}
	active[id] = true
	defer delete(active, id)
	v := fn.Value(id)
	if v == nil || v.Def == nil {
		return appendDeltaResult{}
	}
	var out appendDeltaResult
	switch v.Def.Operation {
	case mir.OpChangeType:
		if len(v.Def.Args) == 1 {
			out = appendDeltaFromPhiMemoIR(fn, v.Def.Args[0], target, memo, active, q)
		}
	case mir.OpCall:
		if v.Def.Call != nil && v.Def.Call.Builtin == "append" && len(v.Def.Call.Args) == 2 {
			baseRes := appendDeltaFromPhiMemoIR(fn, v.Def.Call.Args[0], target, memo, active, q)
			if baseRes.ok {
				if addLen, ok := staticSeqLenUpperBoundWithQueryIR(fn, v.Def.Call.Args[1], make(map[mir.ValueID]bool), 0, q); ok {
					out = appendDeltaResult{baseRes.delta + addLen, true}
				}
			}
		}
	case mir.OpPhi:
		var entryDelta int64
		hasEntry := false
		var backEdges []mir.ValueID
		entryOK := true
		for _, e := range v.Def.PhiEdges {
			if e.Value == id {
				continue
			}
			if phiEdgeDependsOnStopIR(fn, e.Value, id, target) {
				backEdges = append(backEdges, e.Value)
			} else {
				r := appendDeltaFromPhiMemoIR(fn, e.Value, target, memo, active, q)
				if !r.ok {
					entryOK = false
					break
				}
				if !hasEntry || r.delta > entryDelta {
					entryDelta = r.delta
					hasEntry = true
				}
			}
		}
		if entryOK && hasEntry {
			if len(backEdges) == 0 {
				out = appendDeltaResult{entryDelta, true}
			} else if innerTrips, ok := headerLoopMaxTripsWithQueryIR(fn, v.Def.Block, q); ok && innerTrips >= 0 && innerTrips <= 32 {
				var innerDelta int64
				backOK := true
				for _, be := range backEdges {
					d, ok := appendDeltaFromPhiWithQueryIR(fn, be, id, 0, q)
					if !ok {
						backOK = false
						break
					}
					if d > innerDelta {
						innerDelta = d
					}
				}
				if backOK {
					out = appendDeltaResult{entryDelta + innerTrips*innerDelta, true}
				}
			}
		}
	}
	memo[id] = out
	return out
}

func headerLoopMaxTripsWithQueryIR(fn *mir.Func, header *mir.Block, q *loopPlanQuery) (int64, bool) {
	if fn == nil || header == nil {
		return 0, false
	}
	for _, inst := range header.Instructions {
		if inst.Operation != mir.OpPhi {
			break
		}
		if isStringType(inst.Type) {
			for _, e := range inst.PhiEdges {
				if n, ok := staticConstSeqLenIR(fn, e.Value); ok && n >= 0 {
					return n, true
				}
			}
		}
	}
	if q == nil {
		q = newLoopPlanQuery(fn, nil)
	}
	if nl := q.prove(header); nl != nil && nl.Proven && nl.Plan.MaximumIterations >= 0 {
		return int64(nl.Plan.MaximumIterations), true
	}
	return 0, false
}

// monotonicPhiUpperBoundIR returns an upper bound maxVal when v is an OpPhi
// whose non-inductive edges are all constants <= maxVal and whose inductive
// edges are v - k (or v + (-k)) with k >= 0 (or v itself).
func monotonicPhiUpperBoundIR(fn *mir.Func, v *mir.Value) (int64, bool) {
	if fn == nil || v == nil || v.Def == nil || v.Def.Operation != mir.OpPhi || len(v.Def.PhiEdges) == 0 {
		return 0, false
	}
	var maxVal int64
	hasBase := false
	for _, e := range v.Def.PhiEdges {
		if e.Value == v.ID {
			continue
		}
		if c, ok := mir.ConstantInt64(fn, e.Value); ok {
			if !hasBase || c > maxVal {
				maxVal = c
				hasBase = true
			}
			continue
		}
		ev := fn.Value(e.Value)
		if ev != nil && ev.Def != nil && ev.Def.Operation == mir.OpBinOp && len(ev.Def.Args) == 2 {
			if ev.Def.Token == token.SUB && ev.Def.Args[0] == v.ID {
				if delta, ok := mir.ConstantInt64(fn, ev.Def.Args[1]); ok && delta >= 0 {
					continue
				}
			}
			if ev.Def.Token == token.ADD {
				var delta int64
				var ok bool
				if ev.Def.Args[0] == v.ID {
					delta, ok = mir.ConstantInt64(fn, ev.Def.Args[1])
				} else if ev.Def.Args[1] == v.ID {
					delta, ok = mir.ConstantInt64(fn, ev.Def.Args[0])
				}
				if ok && delta <= 0 {
					continue
				}
			}
		}
		return 0, false
	}
	return maxVal, hasBase
}

// monotonicPhiLowerBoundIR returns a lower bound minVal when v is an OpPhi
// whose non-inductive edges are all constants >= minVal and whose inductive
// edges are v + k with constant k >= 0 (or v itself), or when v is (phi + c)
// for such a phi (the Go SSA `for range` induction form `idx = -1; next = idx + 1`).
func monotonicPhiLowerBoundIR(fn *mir.Func, v *mir.Value) (int64, bool) {
	if fn == nil || v == nil || v.Def == nil {
		return 0, false
	}
	if v.Def.Operation == mir.OpBinOp && v.Def.Token == token.ADD && len(v.Def.Args) == 2 {
		if c, ok := mir.ConstantInt64(fn, v.Def.Args[1]); ok {
			if baseMin, ok := monotonicPhiLowerBoundIR(fn, fn.Value(v.Def.Args[0])); ok {
				return baseMin + c, true
			}
		}
		if c, ok := mir.ConstantInt64(fn, v.Def.Args[0]); ok {
			if baseMin, ok := monotonicPhiLowerBoundIR(fn, fn.Value(v.Def.Args[1])); ok {
				return baseMin + c, true
			}
		}
		return 0, false
	}
	if v.Def.Operation != mir.OpPhi || len(v.Def.PhiEdges) == 0 {
		return 0, false
	}
	var minVal int64
	hasBase := false
	for _, e := range v.Def.PhiEdges {
		if e.Value == v.ID {
			continue
		}
		if c, ok := mir.ConstantInt64(fn, e.Value); ok {
			if !hasBase || c < minVal {
				minVal = c
				hasBase = true
			}
			continue
		}
		ev := fn.Value(e.Value)
		if ev != nil && ev.Def != nil && ev.Def.Operation == mir.OpBinOp && ev.Def.Token == token.ADD && len(ev.Def.Args) == 2 {
			var delta int64
			var ok bool
			if ev.Def.Args[0] == v.ID {
				delta, ok = mir.ConstantInt64(fn, ev.Def.Args[1])
			} else if ev.Def.Args[1] == v.ID {
				delta, ok = mir.ConstantInt64(fn, ev.Def.Args[0])
			}
			if ok && delta >= 0 {
				continue
			}
		}
		return 0, false
	}
	return minVal, hasBase
}

// isNonEmptyStringUnderDomIR reports whether string v is proven non-empty at
// atBlk by a dominating branch guard len(v) > 0, len(v) >= 1, len(v) != 0, or v != "".
func isNonEmptyStringUnderDomIR(fn *mir.Func, v *mir.Value, atBlk *mir.Block) bool {
	if fn == nil || v == nil || atBlk == nil || !isStringType(v.Type) {
		return false
	}
	var sliceBaseID, sliceLoID mir.ValueID
	if v.Def != nil && v.Def.Operation == mir.OpSlice && len(v.Def.Args) >= 3 &&
		v.Def.Args[1] != mir.NoValue && v.Def.Args[2] == mir.NoValue {
		sliceBaseID = v.Def.Args[0]
		sliceLoID = v.Def.Args[1]
	}
	isLenOf := func(x *mir.Value, seqID mir.ValueID) bool {
		if x == nil || seqID == mir.NoValue {
			return false
		}
		if x.Def != nil && x.Def.Operation == mir.OpCall &&
			x.Def.Call != nil && x.Def.Call.Builtin == "len" &&
			len(x.Def.Call.Args) == 1 && x.Def.Call.Args[0] == seqID {
			return true
		}
		if sv := fn.Value(seqID); sv != nil && sv.IsConst() && sv.Const != nil && sv.Const.Kind() == constant.String {
			if c, ok := mir.ConstantInt64(fn, x.ID); ok && c == int64(len(constant.StringVal(sv.Const))) {
				return true
			}
		}
		return false
	}
	cur := atBlk
	for steps := 0; cur != nil && steps < 16; steps++ {
		if len(cur.Predecessors) != 1 {
			break
		}
		pred := cur.Predecessors[0]
		if len(pred.Instructions) > 0 {
			term := pred.Instructions[len(pred.Instructions)-1]
			if term.Operation == mir.OpIf && len(term.Args) == 1 && len(term.Targets) == 2 {
				cond := fn.Value(term.Args[0])
				if cond != nil && cond.Def != nil && cond.Def.Operation == mir.OpBinOp && len(cond.Def.Args) == 2 {
					isTrueEdge := term.Targets[0] == cur
					isFalseEdge := term.Targets[1] == cur
					if isTrueEdge != isFalseEdge {
						op := cond.Def.Token
						a0, a1 := fn.Value(cond.Def.Args[0]), fn.Value(cond.Def.Args[1])
						isLenOfV := func(x *mir.Value) bool {
							return isLenOf(x, v.ID)
						}
						isEmpty := func(x *mir.Value) bool {
							return x != nil && x.IsConst() && x.Const != nil && x.Const.Kind() == constant.String && constant.StringVal(x.Const) == ""
						}
						if sliceBaseID != mir.NoValue {
							if isTrueEdge {
								if (cond.Def.Args[0] == sliceLoID && op == token.LSS && isLenOf(a1, sliceBaseID)) ||
									(cond.Def.Args[1] == sliceLoID && op == token.GTR && isLenOf(a0, sliceBaseID)) {
									return true
								}
							} else {
								if (cond.Def.Args[0] == sliceLoID && op == token.GEQ && isLenOf(a1, sliceBaseID)) ||
									(cond.Def.Args[1] == sliceLoID && op == token.LEQ && isLenOf(a0, sliceBaseID)) {
									return true
								}
							}
						}
						if isTrueEdge {
							if (a0 == v && isEmpty(a1) && op == token.NEQ) || (a1 == v && isEmpty(a0) && op == token.NEQ) {
								return true
							}
							if isLenOfV(a0) {
								if c, ok := mir.ConstantInt64(fn, cond.Def.Args[1]); ok {
									if (c == 0 && (op == token.GTR || op == token.NEQ)) || (c >= 1 && op == token.GEQ) {
										return true
									}
								}
							}
						} else {
							if (a0 == v && isEmpty(a1) && op == token.EQL) || (a1 == v && isEmpty(a0) && op == token.EQL) {
								return true
							}
							if isLenOfV(a0) {
								if c, ok := mir.ConstantInt64(fn, cond.Def.Args[1]); ok {
									if (c == 0 && (op == token.LEQ || op == token.EQL)) || (c == 1 && op == token.LSS) {
										return true
									}
								}
							}
						}
					}
				}
			}
		}
		cur = pred
	}
	return false
}

// isNonEmptyTailSubsliceIR reports whether v is a tail subslice s[i:] whose
// slice instruction is dominated by the true branch of i < len(s).
func isNonEmptyTailSubsliceIR(fn *mir.Func, v *mir.Value) bool {
	if fn == nil || v == nil || v.Def == nil || v.Def.Operation != mir.OpSlice || len(v.Def.Args) < 3 {
		return false
	}
	if v.Def.Args[1] == mir.NoValue || v.Def.Args[2] != mir.NoValue {
		return false
	}
	return sliceIndexGuardDominatesIR(fn, v.Def.Args[0], v.Def.Args[1], v.Def)
}

// PruneDeadBranchesIR folds statically known conditional branches and prunes
// unreachable blocks and functions.
func PruneDeadBranchesIR(module *mir.Module, entrySet map[*mir.Func]bool, globalData *mir.GlobalLayout) int {
	return pruneDeadBranchesIR(module, entrySet, globalData)
}

// MatchEndianWriteCalleeIR recognizes a pure single-block leaf function that
// writes a 16-, 32-, or 64-bit unsigned integer into a []byte parameter.
func MatchEndianWriteCalleeIR(fn *mir.Func) (width int, big bool, sliceArgIdx, valArgIdx int, ok bool) {
	return matchEndianWriteCalleeIR(fn)
}

func isByteType(typ types.Type) bool {
	if typ == nil {
		return false
	}
	basic, ok := types.Unalias(typ).Underlying().(*types.Basic)
	return ok && basic.Kind() == types.Uint8
}

func constantInt64ValueIR(value *mir.Value) (int64, bool) {
	if value == nil || value.Kind != mir.ValConst || value.Const == nil {
		return 0, false
	}
	return constant.Int64Val(constant.ToInt(value.Const))
}

func implementationError(fset *token.FileSet, pos token.Pos, message string) error {
	specs := diag.Specs()
	category := "is unsupported"
	code := ""
	if len(specs) > 1 {
		category = specs[1].Category
		code = specs[1].Code
	}
	cause := diag.Errorf("%s", message)
	diagnostic := sourceError(fset, pos, diag.Errorf("%v (%s)", cause, category).Error())
	diagnostic.Phase = diag.Analyze
	diagnostic.Code = code
	diagnostic.Cause = cause
	return diagnostic
}

const (
	// MaxStackBytes is the Linux BPF stack limit per function frame.
	MaxStackBytes = isa.MaxStackBytes
	// MaxProgramInstructions is the maximum emitted instruction budget.
	MaxProgramInstructions = 100_000
	// MaxCallDepth is the maximum subprogram call depth accepted by the compiler.
	MaxCallDepth = mir.MaxCallDepth
	// MaxFunctions is the maximum number of functions in one compiled call graph.
	MaxFunctions = mir.MaxFunctions
)

// ReentrancyClass classifies whether a compiled program's scratch storage is
// isolated per invocation or shared across concurrent invocations.
type ReentrancyClass uint8

const (
	ReentrancyPerInvocation ReentrancyClass = iota
	ReentrancySharedState
)

type (
	// FunctionBudget is the target-facing resource contract for one source function.
	FunctionBudget = mir.FunctionBudget
	// CallSiteIRPlan is the lowering contract for one statically resolved call.
	CallSiteIRPlan = mir.CallSiteIRPlan
	// CallSitePlan is the resource planner's IR call-edge contract for backend lowering.
	CallSitePlan = mir.CallSitePlan
	// FunctionPlan binds one function's verified IR, effects, lifetime facts, calling convention, and resource budget.
	FunctionPlan = mir.FunctionPlan
)

// SelectResourcePlan records the planned stack and channel requirements for
// one buffered select statement.
type SelectResourcePlan struct {
	Function           *mir.Func
	CommunicationCases int
	DistinctChannels   int
	MinimumStackBytes  int
}

// LocalChannelInput summarizes one invocation-local channel for resource planning.
type LocalChannelInput struct {
	Function    *mir.Func
	Bytes       uint64
	Dynamic     bool
	Minimum     int
	Capacity    int
	MakePos     token.Pos
	MissingFunc bool
}

// ChannelRangeInput summarizes one closed-channel range receive for resource planning.
type ChannelRangeInput struct {
	Function    *mir.Func
	Position    token.Pos
	Capacity    int
	MissingFunc bool
}

// ChannelSelectInput summarizes one buffered select statement for resource planning.
type ChannelSelectInput struct {
	Instruction        *mir.Inst
	Function           *mir.Func
	CommunicationCases int
	DistinctChannels   int
	MinimumStackBytes  int
}

// OwnershipFunctionInput carries opaque per-function ownership/arena metadata
// and its associated proofs into resource planning.
type OwnershipFunctionInput struct {
	Plan            any
	Proofs          []mir.ProofWitness
	AllocationCount int
}

// ResourcePlanInput supplies subsystem-specific resource commitments collected
// before module resource planning.
type ResourcePlanInput struct {
	GoMapStackBytes    map[*mir.Func]uint64
	HasNilGoMapOwner   bool
	OwnershipByFunc    map[*mir.Func]OwnershipFunctionInput
	HasOwnership       bool
	ArenaByFunc        map[*mir.Func]OwnershipFunctionInput
	HasArena           bool
	AsyncWorkItemSlots int
	AsyncMaxCapture    int
	AsyncHasSites      bool
	AsyncFailureFuncs  map[*mir.Func]bool
	LocalChannels      []LocalChannelInput
	ChannelRanges      []ChannelRangeInput
	HasGlobalChannels  bool
	ChannelSelects     []ChannelSelectInput
	ChannelSelectError error
}

// ResourcePlan holds the limits and statically known resource commitments for
// one compilation.
type ResourcePlan struct {
	ProgramType         ebpf.ProgramType
	StackLimit          int
	InstructionLimit    int
	FunctionLimit       int
	CallDepthLimit      int
	MaxCallDepth        int
	StackPeak           int
	InstructionEstimate int
	MapPayloadBytes     uint64
	MapEntries          uint64
	LocalMapBytes       uint64
	LocalChannelBytes   uint64
	ObjectRefs          int
	ScratchSlots        int
	LockIntervals       int
	Reentrancy          ReentrancyClass
	AsyncWorkItemSlots  int
	AsyncMaxCapture     int
	Selects             map[*mir.Inst]SelectResourcePlan
	FunctionPlans       map[*mir.Func]FunctionPlan
	Proofs              []mir.ProofWitness
}

// PlanModuleResources resolves source-level resource obligations before code
// generation.
func PlanModuleResources(module *mir.Module, programType ebpf.ProgramType, input ResourcePlanInput, maps map[string]*ebpf.MapSpec) (*ResourcePlan, error) {
	if module == nil || module.Entry == nil {
		return nil, diag.Errorf("ruraq: resource planning requires a verified module IR")
	}
	plan := &ResourcePlan{
		ProgramType: programType, StackLimit: MaxStackBytes, InstructionLimit: MaxProgramInstructions,
		FunctionLimit: MaxFunctions, CallDepthLimit: MaxCallDepth, Reentrancy: ReentrancyPerInvocation,
		Selects:       make(map[*mir.Inst]SelectResourcePlan),
		FunctionPlans: make(map[*mir.Func]FunctionPlan, len(module.Functions)),
		Proofs:        append([]mir.ProofWitness(nil), module.Proofs...),
	}
	if len(module.Functions) > plan.FunctionLimit {
		return nil, diag.Errorf("ruraq: resource plan has %d functions; target limit is %d", len(module.Functions), plan.FunctionLimit)
	}
	if input.HasNilGoMapOwner {
		return nil, diag.Errorf("ruraq: native Go map table owner is outside the module resource plan")
	}
	localMapBytesByFunction := make(map[*mir.Func]uint64)
	for function, size := range input.GoMapStackBytes {
		if function == nil {
			return nil, diag.Errorf("ruraq: native Go map table owner is outside the module resource plan")
		}
		if size > uint64(plan.StackLimit) {
			return nil, diag.Errorf("ruraq: native Go map tables in %s require %d stack bytes; target limit is %d", function.QualifiedName(), size, plan.StackLimit)
		}
		if size > math.MaxUint64-localMapBytesByFunction[function] {
			return nil, diag.Errorf("ruraq: native Go map table reservations overflow in %s", function.QualifiedName())
		}
		if size > math.MaxUint64-plan.LocalMapBytes {
			return nil, diag.Errorf("ruraq: total native Go map table reservations overflow")
		}
		localMapBytesByFunction[function] += size
		plan.LocalMapBytes += size
		if localMapBytesByFunction[function] > uint64(plan.StackLimit) {
			return nil, diag.Errorf("ruraq: native Go map tables in %s require %d stack bytes; target limit is %d", function.QualifiedName(), localMapBytesByFunction[function], plan.StackLimit)
		}
	}
	depths, depth, err := moduleCallDepths(module)
	if err != nil {
		return nil, err
	}
	if depth > plan.CallDepthLimit {
		return nil, diag.Errorf("ruraq: resource plan call depth %d exceeds target limit %d", depth, plan.CallDepthLimit)
	}
	plan.MaxCallDepth = depth
	for _, function := range module.Functions {
		if function == nil {
			return nil, diag.Errorf("ruraq: resource plan contains a nil function")
		}
		fp := FunctionPlan{
			Function: function, Entry: function == module.Entry,
			Effects: CloneEffectSummary(function.Effects), FunctionParameters: make(map[*mir.Value]mir.FunctionParameterPlan),
			Budget: FunctionBudget{StackLimit: plan.StackLimit, InstructionLimit: plan.InstructionLimit, CallDepthLimit: plan.CallDepthLimit, CallDepth: depths[function]},
		}
		if own, ok := input.OwnershipByFunc[function]; ok && own.Plan != nil {
			fp.Ownership, fp.Proofs = own.Plan, append(fp.Proofs, own.Proofs...)
		}
		if ar, ok := input.ArenaByFunc[function]; ok && ar.Plan != nil {
			fp.Arena, fp.Proofs = ar.Plan, append(fp.Proofs, ar.Proofs...)
		}
		for parameter, callback := range module.FunctionParameterIR {
			if parameter.Function == function {
				fp.FunctionParameters[parameter] = callback
			}
		}
		if escapes, ok := module.EscapeSummaries[function]; ok {
			fp.Escapes = CloneEscapeSummary(escapes)
		}
		plan.FunctionPlans[function] = fp
	}
	for function, bytes := range localMapBytesByFunction {
		fp, ok := plan.FunctionPlans[function]
		if !ok {
			return nil, diag.Errorf("ruraq: native Go map table owner %s is outside the module resource plan", function.QualifiedName())
		}
		fp.Budget.CommittedStackBytes = int(bytes)
		plan.FunctionPlans[function] = fp
	}
	for name, spec := range maps {
		if spec == nil || spec.ValueSize == 0 || spec.MaxEntries == 0 {
			continue
		}
		payload := uint64(spec.ValueSize) * uint64(spec.MaxEntries)
		if payload > math.MaxUint64-plan.MapPayloadBytes {
			return nil, diag.Errorf("ruraq: resource plan map payload overflows for %q", name)
		}
		plan.MapPayloadBytes += payload
		entries := uint64(spec.MaxEntries)
		if entries > math.MaxUint64-plan.MapEntries {
			return nil, diag.Errorf("ruraq: resource plan map entry count overflows for %q", name)
		}
		plan.MapEntries += entries
	}
	if len(maps) != 0 || input.AsyncHasSites {
		plan.Reentrancy = ReentrancySharedState
	}
	plan.AsyncWorkItemSlots, plan.AsyncMaxCapture = input.AsyncWorkItemSlots, input.AsyncMaxCapture

	localChannelBytesByFunction := make(map[*mir.Func]uint64)
	for _, local := range input.LocalChannels {
		if local.MissingFunc || local.Function == nil {
			return nil, diag.Errorf("ruraq: resource plan found a local channel without a function owner")
		}
		fn := local.Function
		if _, ok := plan.FunctionPlans[fn]; !ok {
			return nil, diag.Errorf("ruraq: local channel owner %s is outside the module resource plan", fn.QualifiedName())
		}
		if local.Bytes > math.MaxUint64-localChannelBytesByFunction[fn] {
			return nil, diag.Errorf("ruraq: local channel backing size overflows in %s", fn.QualifiedName())
		}
		localChannelBytesByFunction[fn] += local.Bytes
		plan.LocalChannelBytes += local.Bytes
		if local.Dynamic {
			plan.Proofs = append(plan.Proofs, mir.ProofWitness{
				Rule: mir.ProofBoundedResource, Function: fn.QualifiedName(), Position: local.MakePos,
				Subject: "invocation-local channel capacity", Target: "invocation stack",
				Reason: fmt.Sprintf("flow analysis proves make capacity is within %d..%d; stack backing reserves the maximum of %d elements", local.Minimum, local.Capacity, local.Capacity),
			})
		}
	}
	rangedFunctions := make(map[*mir.Func]bool)
	for _, receive := range input.ChannelRanges {
		if receive.MissingFunc || receive.Function == nil {
			return nil, diag.Errorf("ruraq: resource plan found a channel range without a local channel identity")
		}
		fn := receive.Function
		fp, ok := plan.FunctionPlans[fn]
		if !ok {
			return nil, diag.Errorf("ruraq: channel range owner %s is outside the module resource plan", fn.QualifiedName())
		}
		if !rangedFunctions[fn] {
			fp.Budget.ReservedGeneralRegisters++
			rangedFunctions[fn] = true
		}
		plan.FunctionPlans[fn] = fp
		plan.Proofs = append(plan.Proofs, mir.ProofWitness{
			Rule: mir.ProofBoundedResource, Function: fn.QualifiedName(), Position: receive.Position,
			Subject: "closed local channel range iteration count", Target: "reserved callee-saved register",
			Reason: fmt.Sprintf("the closed queue can yield at most %d values; a reserved verifier-visible induction register bounds the terminal receive", receive.Capacity),
		})
	}
	for fn, bytes := range localChannelBytesByFunction {
		fp, ok := plan.FunctionPlans[fn]
		if !ok {
			return nil, diag.Errorf("ruraq: local channel owner %s is outside the module resource plan", fn.QualifiedName())
		}
		if bytes > uint64(plan.StackLimit) || uint64(fp.Budget.CommittedStackBytes)+bytes > uint64(plan.StackLimit) {
			return nil, diag.Errorf("ruraq: local map and buffered-channel storage in %s require %d stack bytes; target limit is %d", fn.QualifiedName(), uint64(fp.Budget.CommittedStackBytes)+bytes, plan.StackLimit)
		}
		fp.Budget.CommittedStackBytes += int(bytes)
		plan.FunctionPlans[fn] = fp
	}
	if input.HasGlobalChannels {
		plan.Reentrancy, plan.LockIntervals = ReentrancySharedState, 1
	}
	if input.ChannelSelectError != nil {
		return nil, input.ChannelSelectError
	}
	for _, sel := range input.ChannelSelects {
		if sel.Instruction == nil || sel.Function == nil {
			return nil, diag.Errorf("ruraq: resource plan cannot locate channel select in module IR")
		}
		plan.Selects[sel.Instruction] = SelectResourcePlan{
			Function: sel.Function, CommunicationCases: sel.CommunicationCases,
			DistinctChannels: sel.DistinctChannels, MinimumStackBytes: sel.MinimumStackBytes,
		}
		plan.ScratchSlots = max(plan.ScratchSlots, (sel.MinimumStackBytes+7)/8)
		plan.LockIntervals = max(plan.LockIntervals, sel.DistinctChannels)
		plan.Proofs = append(plan.Proofs, mir.ProofWitness{
			Rule: mir.ProofBoundedResource, Function: sel.Function.QualifiedName(), Position: sel.Instruction.Position,
			Subject: "buffered select scratch",
			Reason:  fmt.Sprintf("%d cases across %d channel maps require at least %d stack bytes", sel.CommunicationCases, sel.DistinctChannels, sel.MinimumStackBytes),
		})
	}

	plan.ObjectRefs = countOwnedRegionReferences(module, input)
	for _, function := range module.Functions {
		if summary, ok := module.EscapeSummaries[function]; ok {
			for _, fact := range EscapeFactsSorted(summary) {
				origin := "<unknown>"
				if fact.Origin != nil {
					origin = fact.Origin.String()
				}
				plan.Proofs = append(plan.Proofs, mir.ProofWitness{
					Rule: mir.ProofEscapeAnalysis, Function: function.QualifiedName(), Position: fact.Position,
					Subject: fmt.Sprintf("%s rooted at %s crosses a lifetime boundary", origin, mir.MemoryRegionOwnerName(fact.Region)),
					Reason:  fact.Reason, Origin: fact.Origin, Target: "Go object lifetime",
				})
			}
		}
		if function == module.Entry {
			continue
		}
		if function.Source == nil || function.Source.TypesSizes == nil {
			return nil, diag.Errorf("ruraq: resource plan has no target type sizes for %s", function.QualifiedName())
		}
		fp := plan.FunctionPlans[function]
		layout, err := mir.PlanSubprogramABI(function, function.Source.TypesSizes, input.AsyncFailureFuncs[function], fp.FunctionParameters, module.InterfaceParamIR)
		if err != nil {
			wrapped := diag.Wrap(fmt.Sprintf("ruraq: resource plan ABI for %s", function.QualifiedName()), err)
			if function.Source.Fset != nil && function.Pos != token.NoPos {
				return nil, wrapSourceError(function.Source.Fset, function.Pos, wrapped)
			}
			return nil, wrapped
		}
		fp.ABI, fp.HasABI = layout, true
		kind, reason := "register", "arguments and results fit the BPF subprogram register convention"
		if layout.Kind == mir.FrameABI {
			kind = "typed frame"
			reason = fmt.Sprintf("%d typed argument fields and %d result fields use compiler-owned frames", len(layout.Arguments.Fields), len(layout.Results.Fields))
		}
		proof := mir.ProofWitness{Rule: mir.ProofSubprogramABI, Function: function.QualifiedName(), Position: function.Pos, Subject: kind, Reason: reason}
		plan.Proofs = append(plan.Proofs, proof)
		fp.Proofs = append(fp.Proofs, proof)
		plan.FunctionPlans[function] = fp
	}
	for _, edge := range module.CallEdges {
		if edge == nil || edge.Caller == nil || edge.Kind == mir.CallAsynchronous || edge.Callee == nil {
			continue
		}
		if edge.CallSite == nil {
			return nil, diag.Errorf("ruraq: resource plan found a call edge without an IR call site in %s", edge.Caller.QualifiedName())
		}
		callerPlan, callerOK := plan.FunctionPlans[edge.Caller]
		calleePlan, calleeOK := plan.FunctionPlans[edge.Callee]
		if !callerOK || !calleeOK || !calleePlan.HasABI {
			return nil, diag.Errorf("ruraq: resource plan cannot resolve ABI for call from %s to %s", edge.Caller.QualifiedName(), edge.Callee.QualifiedName())
		}
		callerPlan.CallSites = append(callerPlan.CallSites, CallSitePlan{
			Kind: edge.Kind, Layout: calleePlan.ABI,
			IR: CallSiteIRPlan{
				Site: edge.CallSite, Callee: edge.Callee,
				Arguments: append([]mir.ValueID(nil), edge.Arguments...), Captures: append([]mir.ValueID(nil), edge.Captures...),
				Layout: calleePlan.ABI, FunctionParameter: edge.FunctionParameter,
			},
			CallSiteIR: edge.CallSite, CalleeIR: edge.Callee,
			ArgumentsIR: append([]mir.ValueID(nil), edge.Arguments...), CapturesIR: append([]mir.ValueID(nil), edge.Captures...),
			FunctionParameterIR: edge.FunctionParameter,
		})
		plan.FunctionPlans[edge.Caller] = callerPlan
	}
	for function, fp := range plan.FunctionPlans {
		sort.SliceStable(fp.CallSites, func(i, j int) bool {
			l, r := fp.CallSites[i], fp.CallSites[j]
			if l.CallSiteIR.Position != r.CallSiteIR.Position {
				return l.CallSiteIR.Position < r.CallSiteIR.Position
			}
			return l.CalleeIR.QualifiedName() < r.CalleeIR.QualifiedName()
		})
		for _, proof := range plan.Proofs {
			if proof.Function == function.QualifiedName() && !containsProof(fp.Proofs, proof) {
				fp.Proofs = append(fp.Proofs, proof)
			}
		}
		plan.FunctionPlans[function] = fp
	}
	return plan, nil
}

// ContainsProof reports whether proofs already contains an entry matching candidate.
func ContainsProof(proofs []mir.ProofWitness, candidate mir.ProofWitness) bool {
	return containsProof(proofs, candidate)
}

func containsProof(proofs []mir.ProofWitness, c mir.ProofWitness) bool {
	return slices.ContainsFunc(proofs, func(p mir.ProofWitness) bool {
		return p.Rule == c.Rule && p.Function == c.Function && p.Position == c.Position && p.Subject == c.Subject && p.Reason == c.Reason
	})
}

// RecordFunctionAnalysis adds range and dereference facts to the per-function resource contract.
func (plan *ResourcePlan) RecordFunctionAnalysis(function *mir.Func, deferBytes int, proofs []mir.ProofWitness) error {
	if plan == nil || function == nil {
		return diag.Errorf("ruraq: missing function plan or analysis while recording proofs")
	}
	fp, ok := plan.FunctionPlans[function]
	if !ok || fp.Function != function {
		return diag.Errorf("ruraq: %s is absent from the semantic resource plan", function.QualifiedName())
	}
	committed := fp.Budget.CommittedStackBytes - fp.Budget.RepeatedDeferBytes + deferBytes
	if committed > fp.Budget.StackLimit {
		return diag.Errorf("ruraq: %s repeated defer records require %d stack bytes; target limit is %d", function.QualifiedName(), committed, fp.Budget.StackLimit)
	}
	fp.Budget.CommittedStackBytes, fp.Budget.RepeatedDeferBytes = committed, deferBytes
	for _, proof := range proofs {
		if !containsProof(fp.Proofs, proof) {
			fp.Proofs = append(fp.Proofs, proof)
			plan.Proofs = append(plan.Proofs, proof)
		}
	}
	plan.FunctionPlans[function] = fp
	return nil
}

func moduleCallDepths(module *mir.Module) (map[*mir.Func]int, int, error) {
	state := make(map[*mir.Func]uint8, len(module.Functions))
	depths := make(map[*mir.Func]int, len(module.Functions))
	var visit func(*mir.Func) (int, error)
	visit = func(fn *mir.Func) (int, error) {
		if state[fn] == 1 {
			return 0, diag.Errorf("ruraq: resource plan found recursive call cycle at %s", fn.QualifiedName())
		}
		if state[fn] == 2 {
			return depths[fn], nil
		}
		state[fn] = 1
		depth := 1
		for _, edge := range fn.Calls {
			if edge.Kind == mir.CallAsynchronous || edge.Callee == nil {
				continue
			}
			childDepth, err := visit(edge.Callee)
			if err != nil {
				return 0, err
			}
			depth = max(depth, childDepth+1)
		}
		state[fn], depths[fn] = 2, depth
		return depth, nil
	}
	maximum := 0
	for _, fn := range module.Functions {
		depth, err := visit(fn)
		if err != nil {
			return nil, 0, err
		}
		maximum = max(maximum, depth)
	}
	return depths, maximum, nil
}

// RecordFunctionUsage records measured stack and instruction usage for function
// and validates it against the pre-codegen budget.
func (plan *ResourcePlan) RecordFunctionUsage(function *mir.Func, stackBytes, instructionSlots int) error {
	if plan == nil || function == nil {
		return diag.Errorf("ruraq: missing resource plan or function during code generation")
	}
	if stackBytes < 0 || stackBytes > plan.StackLimit {
		return diag.Errorf("ruraq: %s uses %d stack bytes; resource plan limit is %d", function.QualifiedName(), stackBytes, plan.StackLimit)
	}
	if instructionSlots < 0 || instructionSlots > plan.InstructionLimit {
		return diag.Errorf("ruraq: %s uses %d instruction slots; resource plan limit is %d", function.QualifiedName(), instructionSlots, plan.InstructionLimit)
	}
	fp, ok := plan.FunctionPlans[function]
	if !ok {
		return diag.Errorf("ruraq: %s is absent from the resource plan", function.QualifiedName())
	}
	if fp.Budget.Measured {
		return diag.Errorf("ruraq: resource usage for %s was recorded more than once", function.QualifiedName())
	}
	if stackBytes < fp.Budget.CommittedStackBytes {
		return diag.Errorf("ruraq: %s emitted frame uses %d stack bytes but its resource plan reserves %d", function.QualifiedName(), stackBytes, fp.Budget.CommittedStackBytes)
	}
	fp.Budget.MeasuredStackBytes, fp.Budget.MeasuredInstructionCount, fp.Budget.Measured = stackBytes, instructionSlots, true
	plan.FunctionPlans[function] = fp
	plan.StackPeak = max(plan.StackPeak, stackBytes)
	plan.InstructionEstimate += instructionSlots
	return nil
}

// VerifyEmitted verifies that all planned functions have recorded usage within
// their planned stack and instruction budgets.
func (plan *ResourcePlan) VerifyEmitted(instructionCount int) error {
	if plan == nil {
		return diag.Errorf("ruraq: missing resource plan after code generation")
	}
	if instructionCount < 0 || instructionCount > plan.InstructionLimit {
		return diag.Errorf("ruraq: generated program uses %d instructions; resource plan limit is %d", instructionCount, plan.InstructionLimit)
	}
	plan.InstructionEstimate = instructionCount
	for fn, fp := range plan.FunctionPlans {
		if !fp.Budget.Measured {
			return diag.Errorf("ruraq: resource usage for %s was not recorded", fn.QualifiedName())
		}
		if fp.Budget.MeasuredStackBytes > fp.Budget.StackLimit {
			return diag.Errorf("ruraq: %s measured stack use %d exceeds planned limit %d", fn.QualifiedName(), fp.Budget.MeasuredStackBytes, fp.Budget.StackLimit)
		}
		if fp.Budget.MeasuredInstructionCount > fp.Budget.InstructionLimit {
			return diag.Errorf("ruraq: %s measured instruction use %d exceeds planned limit %d", fn.QualifiedName(), fp.Budget.MeasuredInstructionCount, fp.Budget.InstructionLimit)
		}
	}
	return nil
}

func countOwnedRegionReferences(module *mir.Module, input ResourcePlanInput) int {
	if input.HasOwnership || input.HasArena {
		count := 0
		for _, own := range input.OwnershipByFunc {
			count += own.AllocationCount
		}
		for _, ar := range input.ArenaByFunc {
			count += ar.AllocationCount
		}
		return count
	}
	owners := make(map[mir.MemoryRegion]struct{})
	for _, fn := range module.Functions {
		for _, blk := range fn.Blocks {
			for _, inst := range blk.Instructions {
				for _, refs := range [][]mir.MemoryRef{inst.Reads, inst.Writes} {
					for _, ref := range refs {
						for _, region := range ref.Regions {
							if region.Kind == mir.RegionOwnedObject || region.Kind == mir.RegionArena {
								owners[region] = struct{}{}
							}
						}
					}
				}
			}
		}
	}
	return len(owners)
}

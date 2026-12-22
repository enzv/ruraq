// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

// # Bounded recursion
//
// Unbounded recursion is rejected. A pure scalar recursive strongly connected component
// is accepted when every synchronous entry call takes one integer argument, returns one
// integer result, has no captures, and has a flow-sensitive integer range of at most 16
// distinct values that each terminate within 64 recursive calls and 100,000 IR
// evaluation steps.
//
//	func fact(n uint32) uint32 {
//		if n <= 1 {
//			return 1
//		}
//		return n * fact(n-1)
//	}
//
//	func Compute(ctx *ruraq.XDP) ruraq.XDPAction {
//		packet := ctx.Bytes()
//		if len(packet) == 0 {
//			return ruraq.XDPDrop
//		}
//		n := uint32(packet[0])
//		if n > 12 {
//			return ruraq.XDPDrop
//		}
//		_ = fact(n) // valid: domain [0..12] has 13 <= 16 values; lowered to finite dispatch
//		return ruraq.XDPPass
//	}
//
// Every value in the proven domain is evaluated at compile time under Go integer wrap
// semantics, and lowering emits a direct dispatch over the exact results with zero
// recursive BPF frames.
package internal

import (
	"go/constant"
	"go/token"
	"go/types"
	"math/big"
	"runtime"

	"github.com/cilium/ebpf/asm"
)

const (
	// MaxRecursionDepth is the maximum depth used for constant recursion evaluation.
	MaxRecursionDepth         = 64
	maxConstantRecursionDepth = MaxRecursionDepth
	maxConstantEvalSteps      = 100_000
	maxSpecializedInputs      = 16
)

// boundedRecursiveCall is a finite specialization of one recursive call site.
// Every input in [minInput, minInput+len(results)) was evaluated with Go's
// integer rules before lowering, and the call's argument range is proven to
// stay inside that interval.
type boundedRecursiveCall struct {
	minInput int64
	results  []constant.Value
	maxDepth int
}

// planBoundedRecursiveCallsIR proves that every synchronous edge entering a
// recursive component has a small integer input range and that every input
// evaluates to one integer result. The returned plans are keyed by MIR call
// instructions so recursion specialization is owned by the compiler IR.
func planBoundedRecursiveCallsIR(module *ModuleIR, cycle []*CallEdgeIR) map[*InstructionIR]boundedRecursiveCall {
	if module == nil || len(cycle) == 0 {
		return nil
	}
	component := make(map[*FunctionIR]bool, len(cycle)*2)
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

	plans := make(map[*InstructionIR]boundedRecursiveCall)
	for _, edge := range module.CallEdges {
		if edge == nil || edge.Callee == nil || edge.Caller == nil ||
			!component[edge.Callee] || component[edge.Caller] {
			continue
		}
		call := edge.CallSite
		if edge.Kind == CallAsynchronous || call == nil || call.Operation != IROpCall ||
			call.Call == nil || call.Call.IsInvoke || call.Call.StaticCallee != edge.Callee ||
			len(call.Call.Args) != 1 {
			return nil
		}
		if _, duplicate := plans[call]; duplicate {
			return nil
		}
		caller := edge.Caller
		if caller.Source == nil {
			return nil
		}
		sizes := caller.Source.TypesSizes
		if sizes == nil {
			sizes = types.SizesFor("gc", runtime.GOARCH)
		}
		analysis, err := newFunctionAnalysisIR(caller, module.SourcePackagePath, sizes, caller.Source.TypesInfo,
			nil, nil, nil, module.InterfaceParamIR, nil)
		if err != nil {
			return nil
		}
		argument := analysis.rangeBeforeIR(call, call.Call.Args[0])
		if argument.min == nil || argument.max == nil || !argument.min.IsInt64() || !argument.max.IsInt64() {
			return nil
		}
		span := new(big.Int).Sub(argument.max, argument.min)
		if span.Sign() < 0 || !span.IsInt64() || span.Int64() >= maxSpecializedInputs {
			return nil
		}
		minimum := argument.min.Int64()
		if !isInteger(call.Type) {
			return nil
		}
		values := make([]constant.Value, int(span.Int64())+1)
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
		plans[call] = boundedRecursiveCall{minInput: minimum, results: values, maxDepth: evaluator.maxDepth}
	}
	if len(plans) == 0 {
		return nil
	}
	for _, edge := range module.CallEdges {
		if edge == nil || edge.Callee == nil || edge.Caller == nil ||
			!component[edge.Callee] || component[edge.Caller] {
			continue
		}
		if edge.Kind == CallAsynchronous || edge.CallSite == nil {
			return nil
		}
		if _, planned := plans[edge.CallSite]; !planned {
			return nil
		}
	}
	return plans
}

type constantRecursionEvaluator struct {
	sizes    types.Sizes
	steps    int
	maxDepth int
}

func (evaluator *constantRecursionEvaluator) call(function *FunctionIR, arguments []constant.Value, depth int) ([]constant.Value, error) {
	if depth > evaluator.maxDepth {
		evaluator.maxDepth = depth
	}
	if depth > maxConstantRecursionDepth {
		return nil, FormatError("constant recursion exceeds evaluation depth %d", maxConstantRecursionDepth)
	}
	if function == nil || len(function.Blocks) == 0 || len(function.FreeVars) != 0 || len(function.Params) != len(arguments) {
		return nil, FormatError("recursive function has an unsupported body or signature")
	}
	if evaluator.sizes == nil {
		return nil, FormatError("Go type sizes are unavailable")
	}
	if len(arguments) != len(function.Params) {
		return nil, FormatError("constant recursion argument count mismatch")
	}
	values := make(map[ValueID]constant.Value, len(function.Params)+16)
	tuples := make(map[ValueID][]constant.Value)
	for index, parameter := range function.Params {
		parameterValue := function.Value(parameter)
		if parameterValue == nil {
			return nil, FormatError("constant recursion parameter is missing from IR")
		}
		if index >= len(arguments) {
			return nil, FormatError("constant recursion argument count mismatch")
		}
		value, err := normalizeRecursionConstant(arguments[index], parameterValue.Type, evaluator.sizes) //nolint:gosec // length verified above
		if err != nil {
			return nil, err
		}
		values[parameter] = value
	}

	var predecessor *BlockIR
	block := function.Blocks[0]
	for block != nil {
		var next *BlockIR
		for _, instruction := range block.Instructions {
			evaluator.steps++
			if evaluator.steps > maxConstantEvalSteps {
				return nil, FormatError("constant recursion exceeds evaluation budget")
			}
			switch instruction.Operation {
			case IROpPhi:
				index := -1
				for candidate, edge := range instruction.PhiEdges {
					if edge.Pred == predecessor {
						index = candidate
						break
					}
				}
				if index < 0 || index >= len(instruction.PhiEdges) {
					return nil, FormatError("constant recursion has an unresolved control-flow merge")
				}
				value, err := recursionValue(function, instruction.PhiEdges[index].Value, values)
				if err != nil {
					return nil, err
				}
				values[instruction.ID] = value
			case IROpBinOp:
				if len(instruction.Args) != 2 {
					return nil, FormatError("constant recursion has a malformed binary operation")
				}
				left, err := recursionValue(function, instruction.Args[0], values)
				if err != nil {
					return nil, err
				}
				right, err := recursionValue(function, instruction.Args[1], values)
				if err != nil {
					return nil, err
				}
				value, err := recursionBinaryOp(left, right, instruction.Token)
				if err != nil {
					return nil, err
				}
				value, err = normalizeRecursionConstant(value, instruction.Type, evaluator.sizes)
				if err != nil {
					return nil, err
				}
				values[instruction.ID] = value
			case IROpUnOp:
				if len(instruction.Args) != 1 {
					return nil, FormatError("constant recursion has a malformed unary operation")
				}
				operand, err := recursionValue(function, instruction.Args[0], values)
				if err != nil {
					return nil, err
				}
				var value constant.Value
				switch instruction.Token {
				case token.ADD:
					value = operand
				case token.SUB, token.XOR:
					value = constant.UnaryOp(instruction.Token, operand, 0)
				case token.NOT:
					if operand.Kind() != constant.Bool {
						return nil, FormatError("constant recursion uses non-boolean negation")
					}
					value = constant.MakeBool(!constant.BoolVal(operand))
				default:
					return nil, FormatError("constant recursion uses unsupported unary operation %s", instruction.Token)
				}
				value, err = normalizeRecursionConstant(value, instruction.Type, evaluator.sizes)
				if err != nil {
					return nil, err
				}
				values[instruction.ID] = value
			case IROpChangeType:
				if len(instruction.Args) != 1 {
					return nil, FormatError("constant recursion has a malformed type change")
				}
				operand, err := recursionValue(function, instruction.Args[0], values)
				if err != nil {
					return nil, err
				}
				values[instruction.ID] = operand
			case IROpConvert, IROpMultiConvert:
				if len(instruction.Args) != 1 {
					return nil, FormatError("constant recursion has a malformed conversion")
				}
				operand, err := recursionValue(function, instruction.Args[0], values)
				if err != nil {
					return nil, err
				}
				value, err := normalizeRecursionConstant(operand, instruction.Type, evaluator.sizes)
				if err != nil {
					return nil, err
				}
				values[instruction.ID] = value
			case IROpCall:
				if instruction.Call == nil {
					return nil, FormatError("constant recursion has an unresolved call")
				}
				callee := instruction.Call.StaticCallee
				if callee == nil {
					return nil, FormatError("constant recursion calls an unresolved function")
				}
				callArguments := make([]constant.Value, len(instruction.Call.Args))
				for index, argument := range instruction.Call.Args {
					value, err := recursionValue(function, argument, values)
					if err != nil {
						return nil, err
					}
					callArguments[index] = value
				}
				result, err := evaluator.call(callee, callArguments, depth+1)
				if err != nil {
					return nil, err
				}
				if len(result) == 1 {
					values[instruction.ID] = result[0]
				} else {
					tuples[instruction.ID] = result
				}
			case IROpExtract:
				if len(instruction.Args) != 1 {
					return nil, FormatError("constant recursion has a malformed tuple extraction")
				}
				result, ok := tuples[instruction.Args[0]]
				if !ok || instruction.FieldIdx < 0 || instruction.FieldIdx >= len(result) {
					return nil, FormatError("constant recursion has an unresolved tuple result")
				}
				values[instruction.ID] = result[instruction.FieldIdx]
			case IROpIf:
				if len(instruction.Args) != 1 {
					return nil, FormatError("constant recursion has a malformed branch")
				}
				condition, err := recursionValue(function, instruction.Args[0], values)
				if err != nil || condition.Kind() != constant.Bool || len(instruction.Targets) != 2 {
					return nil, FormatError("constant recursion has an unresolved branch condition")
				}
				if constant.BoolVal(condition) {
					next = instruction.Targets[0]
				} else {
					next = instruction.Targets[1]
				}
			case IROpJump:
				if len(instruction.Targets) != 1 {
					return nil, FormatError("constant recursion has an invalid jump")
				}
				next = instruction.Targets[0]
			case IROpReturn:
				results := make([]constant.Value, len(instruction.Args))
				for index, result := range instruction.Args {
					value, err := recursionValue(function, result, values)
					if err != nil {
						return nil, err
					}
					results[index] = value
				}
				return results, nil
			default:
				return nil, FormatError("constant recursion uses unsupported IR operation %d", instruction.Operation)
			}
			if next != nil {
				break
			}
		}
		if next == nil {
			return nil, FormatError("constant recursion block has no supported terminator")
		}
		predecessor, block = block, next
	}
	return nil, FormatError("constant recursion did not return")
}

func recursionValue(function *FunctionIR, id ValueID, values map[ValueID]constant.Value) (constant.Value, error) {
	if value := function.Value(id); value != nil && value.Kind == ValConst {
		if value.Const == nil {
			return nil, FormatError("constant recursion uses nil")
		}
		return value.Const, nil
	}
	if result, ok := values[id]; ok {
		return result, nil
	}
	value := function.Value(id)
	if value == nil {
		return nil, FormatError("constant recursion references missing IR value %d", id)
	}
	return nil, FormatError("constant recursion uses a non-constant value %s", value.Name)
}

func recursionBinaryOp(left, right constant.Value, operation token.Token) (constant.Value, error) {
	if operation == token.EQL || operation == token.NEQ || operation == token.LSS || operation == token.LEQ || operation == token.GTR || operation == token.GEQ {
		if left.Kind() != constant.Int && left.Kind() != constant.Bool || right.Kind() != left.Kind() {
			return nil, FormatError("constant recursion compares unsupported values")
		}
		return constant.MakeBool(constant.Compare(left, operation, right)), nil
	}
	switch operation {
	case token.ADD, token.SUB, token.MUL, token.QUO, token.REM,
		token.AND, token.OR, token.XOR, token.AND_NOT, token.SHL, token.SHR:
		if left.Kind() != constant.Int || right.Kind() != constant.Int {
			return nil, FormatError("constant recursion applies %s to non-integers", operation)
		}
		if (operation == token.QUO || operation == token.REM) && constant.Sign(right) == 0 {
			return nil, FormatError("constant recursion divides by zero")
		}
		if operation == token.SHL || operation == token.SHR {
			shift, ok := constant.Uint64Val(right)
			if !ok || shift > 64 {
				return nil, FormatError("constant recursion shift exceeds the evaluation bound")
			}
		}
		return constant.BinaryOp(left, operation, right), nil
	default:
		return nil, FormatError("constant recursion uses unsupported binary operation %s", operation)
	}
}

func normalizeRecursionConstant(value constant.Value, typ types.Type, sizes types.Sizes) (constant.Value, error) {
	basic, ok := types.Unalias(typ).Underlying().(*types.Basic)
	if !ok {
		return nil, FormatError("constant recursion uses unsupported type %s", typ)
	}
	if basic.Kind() == types.Bool {
		if value.Kind() != constant.Bool {
			return nil, FormatError("constant recursion value is not representable as bool")
		}
		return value, nil
	}
	if basic.Info()&types.IsInteger == 0 || value.Kind() != constant.Int {
		return nil, FormatError("constant recursion uses unsupported value type %s", typ)
	}
	bits := sizes.Sizeof(typ) * 8
	if bits < 1 || bits > 64 {
		return nil, FormatError("constant recursion integer width %d is unsupported", bits)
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

// lowerBoundedRecursiveCall lowers a proven finite input domain to a sequence
// of comparisons and precomputed results. The final zero case is unreachable
// when the range proof used to create the plan is sound.
func (b *backend) lowerBoundedRecursiveCall(call *InstructionIR, plan boundedRecursiveCall) error {
	if call == nil || call.Call == nil || len(call.Call.Args) != 1 || len(plan.results) == 0 {
		return FormatError("bounded recursive call has an invalid specialization plan")
	}
	if b.irFunction == nil {
		return FormatError("bounded recursive call is missing from module IR")
	}
	callValue := b.irFunction.Value(call.ID)
	if callValue == nil {
		return FormatError("bounded recursive call result is missing from module IR")
	}
	resultRegister, ok := b.registersIR[callValue.ID]
	if !ok {
		return FormatError("bounded recursive call result has no allocated register")
	}
	argument := b.irFunction.Value(call.Call.Args[0])
	if argument == nil {
		return FormatError("bounded recursive call argument is missing from module IR")
	}
	if err := b.loadIR(call.Call.Args[0], asm.R0); err != nil {
		return err
	}
	done := b.newLabel("bounded_recursion_done")
	for index, result := range plan.results {
		if result == nil || result.Kind() != constant.Int {
			return FormatError("bounded recursive result %d is not an integer constant", index)
		}
		next := b.newLabel("bounded_recursion_next")
		input := plan.minInput + int64(index)
		inputID := b.irFunction.NewConst(constant.MakeInt64(input), argument.Type)
		if err := b.loadIR(inputID, asm.R1); err != nil {
			return err
		}
		b.emit(asm.JNE.Reg(asm.R0, asm.R1, next))
		resultID := b.irFunction.NewConst(result, call.Type)
		if err := b.loadIR(resultID, resultRegister); err != nil {
			return err
		}
		b.emit(asm.Ja.Label(done))
		b.mark(next)
	}
	// The call site's incoming value is proven to match one of the cases above.
	zeroID := b.irFunction.NewConst(constant.MakeInt64(0), call.Type)
	if err := b.loadIR(zeroID, resultRegister); err != nil {
		return err
	}
	b.mark(done)
	return nil
}

// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

// # Borrowed tasks
//
// On task-aware hooks, ctx.Task() returns a borrowed read-only *[ruraq.Task] backed by
// task_struct BTF identity and CO-RE relocations (requiring a GPL-compatible license;
// controlled by Options.EnableCORE in the compiler API). ctx.PID() reports the process
// ID (TGID), while ctx.TID() reports
// the thread ID (PID). XDP and Netfilter contexts omit task identity methods. Mutation,
// escapes, and unsafe conversions of borrowed references are rejected.
//
// # Arena memory
//
// [ruraq.Arena] provides explicit BPF arena memory backed by Linux BPF arena kfuncs.
// [ruraq.Arena.Alloc], [ruraq.Arena.AllocPages], and [ruraq.Arena.Free] track the
// allocation's originating arena, statically bounded size, and page count so a release
// cannot target another resource. Defer Free after checking the allocation for nil.
//
// Lowering emits the Linux arena address-space cast (MOV64 with offset = 1) after the
// nil check.
//
// Implementation restriction: because some loaders strip this reserved offset when
// re-marshaling instructions, arena entries must be compiled with CompileObject and
// loaded from raw ELF bytes.
package internal

import (
	"go/constant"
	"go/token"
	"go/types"
	"strings"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/asm"
	"github.com/cilium/ebpf/btf"
)

type arenaOperationKind uint8

const (
	arenaAllocatePages arenaOperationKind = iota + 1
	arenaFree
)

type arenaOperation struct {
	Kind        arenaOperationKind
	MapName     string
	MapGlobal   *GlobalIR
	ValueType   types.Type
	Pages       uint32
	Origin      *InstructionIR
	Instruction *InstructionIR
}

type arenaFunctionPlan struct {
	function    *FunctionIR
	calls       map[*InstructionIR]arenaOperation
	defers      map[*InstructionIR]arenaOperation
	Defers      map[*InstructionIR]arenaOperation
	Allocations []*InstructionIR
	Proofs      []ProofWitness
}

type arenaCompilation struct {
	Functions map[*FunctionIR]*arenaFunctionPlan
}

func (plan *arenaFunctionPlan) call(call *InstructionIR) (arenaOperation, bool) {
	if plan == nil {
		return arenaOperation{}, false
	}
	operation, ok := plan.calls[call]
	return operation, ok
}

func isArenaResourceMethod(target any, packagePath string) bool {
	var signature *types.Signature
	var name string
	switch target := target.(type) {
	case *CallCommonIR:
		if target == nil {
			return false
		}
		name = arenaCallMethodName(target)
		signature = arenaCallSignature(target)
	case interface {
		Name() string
		Type() types.Type
	}:
		name = target.Name()
		signature, _ = target.Type().(*types.Signature)
	default:
		return false
	}
	if signature == nil || signature.Recv() == nil {
		return false
	}
	if index := strings.IndexByte(name, '['); index >= 0 {
		name = name[:index]
	}
	if name != "Alloc" && name != "AllocPages" && name != "Free" {
		return false
	}
	receiver := types.Unalias(signature.Recv().Type())
	if pointer, ok := receiver.(*types.Pointer); ok {
		receiver = types.Unalias(pointer.Elem())
	}
	named, ok := receiver.(*types.Named)
	return ok && named.Obj() != nil && named.Obj().Pkg() != nil &&
		named.Obj().Pkg().Path() == packagePath && named.Obj().Name() == "Arena"
}

// planArenaOwnership accepts only fixed, explicitly allocated arena regions
// whose allocation and release can be paired along every reachable CFG path.
func planArenaOwnership(module *ModuleIR, resources map[string]mapResource, packagePath string, objectOutput bool) (*arenaCompilation, error) {
	if module == nil || module.Entry == nil {
		return nil, FormatError("ruraq: arena analysis requires a verified module IR")
	}
	compilation := &arenaCompilation{
		Functions: make(map[*FunctionIR]*arenaFunctionPlan),
	}
	for _, functionIR := range module.Functions {
		var calls []*InstructionIR
		var defers []*InstructionIR
		for _, block := range functionIR.Blocks {
			for _, instruction := range block.Instructions {
				if instruction.Call == nil || !isArenaResourceMethod(instruction.Call, packagePath) {
					continue
				}
				switch instruction.Operation {
				case IROpCall:
					calls = append(calls, instruction)
				case IROpDefer:
					defers = append(defers, instruction)
				}
			}
		}
		if len(calls) == 0 && len(defers) == 0 {
			continue
		}
		var firstPos token.Pos
		if len(calls) != 0 {
			firstPos = calls[0].Position
		} else {
			firstPos = defers[0].Position
		}
		if !objectOutput {
			return nil, arenaSourceError(functionIR, firstPos, "Arena allocation requires CompileObject so the BPF_MAP_TYPE_ARENA map and kfunc references remain intact")
		}
		if functionIR.Source == nil || functionIR.Source.TypesSizes == nil || functionIR.Source.Fset == nil {
			return nil, arenaSourceError(functionIR, firstPos, "arena layout requires source metadata and target Go type sizes")
		}
		functionPlan := &arenaFunctionPlan{
			function: functionIR,
			calls:    make(map[*InstructionIR]arenaOperation),
			defers:   make(map[*InstructionIR]arenaOperation),
			Defers:   make(map[*InstructionIR]arenaOperation),
		}
		compilation.Functions[functionIR] = functionPlan
		for _, call := range calls {
			if len(call.Call.Args) == 0 {
				return nil, arenaSourceError(functionIR, call.Position, "Arena methods require a package-level Arena declaration")
			}
			global := arenaGlobalFromValue(functionIR, call.Call.Args[0])
			if global == nil {
				return nil, arenaSourceError(functionIR, call.Position, "Arena receiver must be a static package-level declaration")
			}
			resource, ok := resources[global.Name]
			if !ok || resource.kind != ebpf.Arena {
				return nil, arenaSourceError(functionIR, call.Position, "Arena declaration was not discovered as a BPF arena map")
			}
			methodName := arenaCallMethodName(call.Call)
			if methodName == "Alloc" || methodName == "AllocPages" {
				wantArgs, pages := 1, uint32(1)
				if methodName == "AllocPages" {
					wantArgs = 2
				}
				if len(call.Call.Args) != wantArgs || arenaCallResults(call.Call) != 1 {
					return nil, arenaSourceError(functionIR, call.Position, "Arena allocation requires a pointer result and a compile-time page count")
				}
				objectType, err := dynamicObjectType(call.Type)
				if err != nil {
					return nil, arenaSourceError(functionIR, call.Position, "Arena.AllocPages: "+err.Error())
				}
				if !dynamicObjectFieldsSupported(objectType, make(map[types.Type]bool)) {
					return nil, arenaSourceError(functionIR, call.Position, "Arena.AllocPages supports only fixed scalar, array, and struct fields")
				}
				if methodName == "AllocPages" {
					var err error
					pages, err = arenaPageCount(functionIR, call.Call.Args[1], resource.maxEntries)
					if err != nil {
						return nil, arenaSourceError(functionIR, call.Position, err.Error())
					}
				}
				objectSize := functionIR.Source.TypesSizes.Sizeof(objectType)
				pageCapacity := uint64(pages) * 4096
				if objectSize <= 0 || uint64(objectSize) > pageCapacity {
					if methodName == "Alloc" {
						return nil, arenaSourceError(functionIR, call.Position, "Arena.Alloc element layout must fit in one 4 KiB page; use AllocPages[T](n) for larger values")
					}
					return nil, arenaSourceError(functionIR, call.Position, "Arena.AllocPages element layout must fit in its allocated pages")
				}
				operation := arenaOperation{
					Kind: arenaAllocatePages, MapName: resource.name, MapGlobal: global,
					ValueType: objectType, Pages: pages, Instruction: call,
				}
				functionPlan.addCall(call, operation)
				functionPlan.Allocations = append(functionPlan.Allocations, call)
				continue
			}
			if methodName != "Free" || len(call.Call.Args) != 2 || arenaCallResults(call.Call) != 0 {
				return nil, arenaSourceError(functionIR, call.Position, "Arena.Free requires an owned pointer")
			}
			operation, err := planArenaFree(functionIR, functionPlan, global, resource, call.Call.Args[1], call.Position, call)
			if err != nil {
				return nil, err
			}
			functionPlan.addCall(call, operation)
		}
		for _, deferred := range defers {
			if arenaCallMethodName(deferred.Call) != "Free" || len(deferred.Call.Args) != 2 || arenaCallResults(deferred.Call) != 0 {
				return nil, arenaSourceError(functionIR, deferred.Position, "deferred Arena.Free requires an owned pointer")
			}
			global := arenaGlobalFromValue(functionIR, deferred.Call.Args[0])
			if global == nil {
				return nil, arenaSourceError(functionIR, deferred.Position, "Arena receiver must be a static package-level declaration")
			}
			resource, ok := resources[global.Name]
			if !ok || resource.kind != ebpf.Arena {
				return nil, arenaSourceError(functionIR, deferred.Position, "Arena declaration was not discovered as a BPF arena map")
			}
			operation, err := planArenaFree(functionIR, functionPlan, global, resource, deferred.Call.Args[1], deferred.Position, deferred)
			if err != nil {
				return nil, err
			}
			functionPlan.addDefer(deferred, operation)
		}
		for _, allocation := range functionPlan.Allocations {
			if err := validateArenaLifetime(functionIR, functionPlan, allocation); err != nil {
				return nil, err
			}
			proof := ProofWitness{
				Rule: ProofOwnership, Function: arenaQualifiedFunction(functionIR),
				Position: allocation.Position, Subject: "BPF arena allocation lifetime",
				Reason: "the nullable arena pointer is checked before access, accesses remain within the typed element, and every reachable exit frees the matching page allocation exactly once",
				Origin: functionIR.Value(allocation.ID), Target: "bpf_arena_alloc_pages / bpf_arena_free_pages",
			}
			functionPlan.Proofs = append(functionPlan.Proofs, proof)
			module.Proofs = append(module.Proofs, proof)
		}
	}
	if len(compilation.Functions) == 0 {
		return nil, nil
	}
	return compilation, nil
}

func (plan *arenaFunctionPlan) addCall(instruction *InstructionIR, operation arenaOperation) {
	plan.calls[instruction] = operation
}

func (plan *arenaFunctionPlan) addDefer(instruction *InstructionIR, operation arenaOperation) {
	plan.defers[instruction] = operation
	plan.Defers[instruction] = operation
}

func (plan *arenaFunctionPlan) deferOperation(instruction *InstructionIR) (arenaOperation, bool) {
	if plan == nil {
		return arenaOperation{}, false
	}
	operation, ok := plan.defers[instruction]
	return operation, ok
}

func planArenaFree(function *FunctionIR, plan *arenaFunctionPlan, global *GlobalIR, resource mapResource, pointer ValueID, position token.Pos, instruction *InstructionIR) (arenaOperation, error) {
	origin := arenaAllocationOrigin(function, pointer, plan)
	if origin == nil {
		return arenaOperation{}, arenaSourceError(function, position, "Arena.Free requires the original local result of Arena.Alloc or Arena.AllocPages")
	}
	allocation := plan.calls[origin]
	pointerValue := function.Value(pointer)
	originValue := function.Value(origin.ID)
	if allocation.MapGlobal != global || pointerValue == nil || originValue == nil || !types.Identical(types.Unalias(originValue.Type), types.Unalias(pointerValue.Type)) {
		return arenaOperation{}, arenaSourceError(function, position, "Arena.Free receiver and pointer type must match the originating allocation")
	}
	return arenaOperation{
		Kind: arenaFree, MapName: resource.name, MapGlobal: global,
		ValueType: allocation.ValueType, Pages: allocation.Pages, Origin: origin, Instruction: instruction,
	}, nil
}

func arenaPageCount(function *FunctionIR, value ValueID, maxPages uint32) (uint32, error) {
	constantValue := function.Value(value)
	if constantValue == nil || constantValue.Kind != ValConst || constantValue.Const == nil || constantValue.Const.Kind() != constant.Int {
		return 0, FormatError("arena page count must be a positive compile-time constant")
	}
	pages, ok := constant.Uint64Val(constantValue.Const)
	if !ok || pages == 0 || pages > uint64(maxPages) || pages > uint64(^uint32(0)) {
		return 0, FormatError("arena page count must be between 1 and the arena MaxPages capacity")
	}
	return uint32(pages), nil
}

func arenaAllocationOrigin(function *FunctionIR, value ValueID, plan *arenaFunctionPlan) *InstructionIR {
	if function == nil || plan == nil {
		return nil
	}
	valueIR := function.Value(value)
	if valueIR == nil || valueIR.Def == nil {
		return nil
	}
	if plan.calls[valueIR.Def].Kind == arenaAllocatePages {
		return valueIR.Def
	}
	return nil
}

func arenaValueHasOrigin(function *FunctionIR, value ValueID, allocation ValueID, seen map[ValueID]bool) bool {
	if value == NoValue {
		return false
	}
	if value == allocation {
		return true
	}
	if seen[value] {
		return false
	}
	seen[value] = true
	valueIR := function.Value(value)
	if valueIR == nil || valueIR.Def == nil {
		return false
	}
	instruction := valueIR.Def
	switch instruction.Operation {
	case IROpFieldAddr, IROpIndexAddr, IROpConvert, IROpChangeType, IROpChangeInterface, IROpMakeInterface:
		return len(instruction.Args) != 0 && arenaValueHasOrigin(function, instruction.Args[0], allocation, seen)
	case IROpMakeClosure:
		for _, binding := range instruction.Args[1:] {
			if arenaValueHasOrigin(function, binding, allocation, seen) {
				return true
			}
		}
	case IROpPhi:
		for _, edge := range instruction.PhiEdges {
			if arenaValueHasOrigin(function, edge.Value, allocation, seen) {
				return true
			}
		}
	}
	return false
}

func arenaInstructionUsesOrigin(function *FunctionIR, instruction *InstructionIR, allocation ValueID) bool {
	for _, operand := range instruction.Args {
		if arenaValueHasOrigin(function, operand, allocation, make(map[ValueID]bool)) {
			return true
		}
	}
	return false
}

func validateArenaLifetime(function *FunctionIR, plan *arenaFunctionPlan, allocation *InstructionIR) error {
	for _, block := range function.Blocks {
		for _, instruction := range block.Instructions {
			if !arenaInstructionUsesOrigin(function, instruction, allocation.ID) {
				continue
			}
			switch instruction.Operation {
			case IROpBinOp:
				if arenaIsNilComparison(function, instruction, allocation.ID) {
					continue
				}
			case IROpFieldAddr:
				if len(instruction.Args) > 0 && arenaValueHasOrigin(function, instruction.Args[0], allocation.ID, make(map[ValueID]bool)) {
					continue
				}
			case IROpIndexAddr:
				if len(instruction.Args) > 0 && arenaValueHasOrigin(function, instruction.Args[0], allocation.ID, make(map[ValueID]bool)) {
					continue
				}
			case IROpStore:
				if len(instruction.Args) > 1 && arenaValueHasOrigin(function, instruction.Args[0], allocation.ID, make(map[ValueID]bool)) &&
					!arenaValueHasOrigin(function, instruction.Args[1], allocation.ID, make(map[ValueID]bool)) {
					continue
				}
			case IROpUnOp:
				if instruction.Token == token.MUL && len(instruction.Args) != 0 && arenaValueHasOrigin(function, instruction.Args[0], allocation.ID, make(map[ValueID]bool)) {
					continue
				}
			case IROpCall:
				if operation, ok := plan.calls[instruction]; ok && operation.Kind == arenaFree && operation.Origin == allocation {
					continue
				}
			case IROpDefer:
				if operation, ok := plan.deferOperation(instruction); ok && operation.Origin == allocation {
					continue
				}
			}
			return arenaSourceError(function, instruction.Position, "arena pointer may only be nil-checked, accessed while live, and released with Arena.Free or defer Arena.Free; aliases, returns, stores, callbacks, and ordinary calls are not proven safe")
		}
	}
	return validateArenaFlow(function, plan, allocation)
}

func validateArenaFlow(function *FunctionIR, plan *arenaFunctionPlan, allocation *InstructionIR) error {
	if len(function.Blocks) == 0 {
		return arenaSourceError(function, allocation.Position, "arena allocation has no reachable control-flow graph")
	}
	entry := function.Blocks[0]
	incoming := map[*BlockIR]objectLifeState{entry: objectLifeAbsent}
	queued := map[*BlockIR]bool{entry: true}
	queue := []*BlockIR{entry}
	for len(queue) != 0 {
		block := queue[0]
		queue = queue[1:]
		queued[block] = false
		state := transferArenaLife(block, incoming[block], plan, allocation)
		if len(block.Instructions) != 0 {
			branch := block.Instructions[len(block.Instructions)-1]
			if branch.Operation == IROpIf && len(branch.Args) == 1 && len(branch.Targets) == 2 {
				trueState, falseState := splitArenaLife(function, state, branch.Args[0], allocation.ID)
				if mergeArenaLife(incoming, branch.Targets[0], trueState) && !queued[branch.Targets[0]] {
					queue = append(queue, branch.Targets[0])
					queued[branch.Targets[0]] = true
				}
				if mergeArenaLife(incoming, branch.Targets[1], falseState) && !queued[branch.Targets[1]] {
					queue = append(queue, branch.Targets[1])
					queued[branch.Targets[1]] = true
				}
				continue
			}
		}
		for _, successor := range block.Successors {
			if mergeArenaLife(incoming, successor, state) && !queued[successor] {
				queue = append(queue, successor)
				queued[successor] = true
			}
		}
	}
	for _, block := range function.Blocks {
		state, reachable := incoming[block]
		if !reachable {
			continue
		}
		for _, instruction := range block.Instructions {
			if instruction.Operation == IROpDefer {
				if operation, ok := plan.deferOperation(instruction); ok && operation.Origin == allocation {
					if state != objectLifeOwned {
						message := "deferred Arena.Free requires a nil-check proving the allocation is live"
						if state&objectLifeDeferred != 0 {
							message = "deferred Arena.Free may be registered more than once for the same allocation"
						} else if state&objectLifeReleased != 0 {
							message = "cannot defer Arena.Free for an already released allocation"
						}
						return arenaSourceError(function, instruction.Position, message)
					}
					state = objectLifeDeferred
					continue
				}
			}
			if instruction.Operation == IROpCall {
				if instruction == allocation {
					if state&(objectLifeOwned|objectLifeDeferred) != 0 {
						return arenaSourceError(function, instruction.Position, "Arena.AllocPages may execute again while an earlier allocation from this site is live")
					}
					state = objectLifeNil | objectLifeOwned
					continue
				}
				if operation, ok := plan.calls[instruction]; ok && operation.Kind == arenaFree && operation.Origin == allocation {
					if state != objectLifeOwned {
						message := "Arena.Free requires a nil-check proving the allocation is live"
						if state&objectLifeDeferred != 0 {
							message = "Arena.Free conflicts with a deferred release of the same allocation"
						} else if state&objectLifeReleased != 0 {
							message = "Arena.Free may release the same allocation more than once"
						}
						return arenaSourceError(function, instruction.Position, message)
					}
					state = objectLifeReleased
					continue
				}
			}
			if arenaInstructionUsesOrigin(function, instruction, allocation.ID) {
				switch instruction.Operation {
				case IROpBinOp:
					if state&(objectLifeReleased|objectLifeAbsent) != 0 {
						return arenaSourceError(function, instruction.Position, "arena nil-check occurs outside its live allocation")
					}
				case IROpFieldAddr, IROpIndexAddr, IROpUnOp:
					if state != objectLifeOwned && state != objectLifeDeferred {
						return arenaSourceError(function, instruction.Position, "arena dereference requires a non-nil check and a live allocation")
					}
				}
			}
			if instruction.Operation == IROpReturn && state&objectLifeOwned != 0 {
				return arenaSourceError(function, instruction.Position, "arena allocation is not freed on this return path")
			}
			if instruction.Operation == IROpPanic && state&objectLifeOwned != 0 {
				return arenaSourceError(function, instruction.Position, "arena allocation is not freed on this panic path")
			}
		}
		if len(block.Successors) == 0 && state&objectLifeOwned != 0 {
			return arenaSourceError(function, allocation.Position, "arena allocation may reach a function exit without Arena.Free or defer Arena.Free")
		}
	}
	return nil
}

func transferArenaLife(block *BlockIR, state objectLifeState, plan *arenaFunctionPlan, allocation *InstructionIR) objectLifeState {
	for _, instruction := range block.Instructions {
		if instruction.Operation == IROpDefer {
			if operation, ok := plan.deferOperation(instruction); ok && operation.Origin == allocation {
				state &^= objectLifeOwned
				state |= objectLifeDeferred
				continue
			}
		}
		if instruction.Operation != IROpCall {
			continue
		}
		if instruction == allocation {
			state = objectLifeNil | objectLifeOwned
			continue
		}
		if operation, ok := plan.calls[instruction]; ok && operation.Kind == arenaFree && operation.Origin == allocation {
			state &^= objectLifeOwned
			state |= objectLifeReleased
		}
	}
	return state
}

func splitArenaLife(function *FunctionIR, state objectLifeState, condition, allocation ValueID) (objectLifeState, objectLifeState) {
	value := function.Value(condition)
	if value == nil || value.Def == nil || value.Def.Operation != IROpBinOp ||
		(value.Def.Token != token.EQL && value.Def.Token != token.NEQ) || len(value.Def.Args) != 2 {
		return state, state
	}
	left, right := value.Def.Args[0], value.Def.Args[1]
	if !((left == allocation && arenaIsNilValue(function, right)) || (right == allocation && arenaIsNilValue(function, left))) {
		return state, state
	}
	nilState := state & objectLifeNil
	nonNilState := state & (objectLifeOwned | objectLifeDeferred | objectLifeReleased | objectLifeAbsent)
	if value.Def.Token == token.EQL {
		return nilState, nonNilState
	}
	return nonNilState, nilState
}

func mergeArenaLife(states map[*BlockIR]objectLifeState, block *BlockIR, state objectLifeState) bool {
	if state == 0 {
		return false
	}
	merged := states[block] | state
	if merged == states[block] {
		return false
	}
	states[block] = merged
	return true
}

func arenaIsNilComparison(function *FunctionIR, instruction *InstructionIR, allocation ValueID) bool {
	if instruction.Token != token.EQL && instruction.Token != token.NEQ || len(instruction.Args) != 2 {
		return false
	}
	left, right := instruction.Args[0], instruction.Args[1]
	return left == allocation && arenaIsNilValue(function, right) || right == allocation && arenaIsNilValue(function, left)
}

func arenaIsNilValue(function *FunctionIR, value ValueID) bool {
	constant := function.Value(value)
	return constant != nil && constant.Kind == ValConst && constant.Const == nil
}

func arenaGlobalFromValue(function *FunctionIR, id ValueID) *GlobalIR {
	value := function.Value(id)
	if value == nil {
		return nil
	}
	if value.Kind == ValGlobal {
		return value.Global
	}
	if value.Def == nil || len(value.Def.Args) == 0 {
		return nil
	}
	switch value.Def.Operation {
	case IROpUnOp:
		if value.Def.Token == token.MUL {
			return arenaGlobalFromValue(function, value.Def.Args[0])
		}
	case IROpChangeType, IROpConvert:
		return arenaGlobalFromValue(function, value.Def.Args[0])
	}
	return nil
}

func arenaCallMethodName(call *CallCommonIR) string {
	if call == nil {
		return ""
	}
	name := ""
	if call.StaticCallee != nil {
		name = call.StaticCallee.Name
	} else if call.StaticExt != nil {
		name = call.StaticExt.Name
	}
	if index := strings.IndexByte(name, '['); index >= 0 {
		name = name[:index]
	}
	return name
}

func arenaCallResults(call *CallCommonIR) int {
	signature := arenaCallSignature(call)
	if signature == nil {
		return -1
	}
	return signature.Results().Len()
}

func arenaCallSignature(call *CallCommonIR) *types.Signature {
	if call == nil {
		return nil
	}
	if call.StaticCallee != nil {
		return call.StaticCallee.Signature
	}
	if call.StaticExt != nil {
		return call.StaticExt.Signature
	}
	return nil
}

func arenaQualifiedFunction(function *FunctionIR) string {
	if function == nil {
		return "<unknown function>"
	}
	if function.PkgPath == "" {
		return function.Name
	}
	return function.PkgPath + "." + function.Name
}

func arenaSourceError(function *FunctionIR, position token.Pos, message string) error {
	if function != nil && function.Source != nil && function.Source.Fset != nil {
		return wrapSourceError(function.Source.Fset, position, FormatError("%s", message))
	}
	return FormatError("%s", message)
}

// arenaAddressSpaceCast converts an arena pointer into the verifier's arena
// pointer register class. Emit it only after the source nil check because the
// address-space conversion rebases the value.
func arenaAddressSpaceCast(register asm.Register) asm.Instruction {
	return asm.Instruction{
		OpCode:   asm.Mov.Reg(register, register).OpCode,
		Dst:      register,
		Src:      register,
		Offset:   1, // BPF_ADDR_SPACE_CAST
		Constant: 1, // (dst_as << 16) | src_as == (0 << 16) | 1
	}
}

func isArenaAddressSpaceCast(instruction asm.Instruction) bool {
	return instruction.OpCode == asm.Mov.Reg(instruction.Dst, instruction.Dst).OpCode &&
		instruction.Dst == instruction.Src && instruction.Offset == 1 && instruction.Constant == 1
}

// validateArenaInstructionMarshaling ensures the Cilium asm version used by
// this build preserves the kernel's reserved arena-pointer cast encoding.
// CompileCollection returns Cilium instructions that the caller's loader will
// marshal later, unlike CompileObject which restores the raw ELF bytes itself.
func arenaKfuncBTFTypes() []btf.Type {
	voidPointer := &btf.Pointer{Target: &btf.Void{}}
	u32 := &btf.Int{Name: "u32", Size: 4, Encoding: btf.Unsigned}
	i32 := &btf.Int{Name: "int", Size: 4, Encoding: btf.Signed}
	u64 := &btf.Int{Name: "u64", Size: 8, Encoding: btf.Unsigned}
	return []btf.Type{
		&btf.Func{Name: "bpf_arena_alloc_pages", Linkage: btf.ExternFunc, Type: &btf.FuncProto{
			Return: voidPointer,
			Params: []btf.FuncParam{
				{Name: "p__map", Type: voidPointer}, {Name: "addr__ign", Type: voidPointer},
				{Name: "page_cnt", Type: u32}, {Name: "node_id", Type: i32}, {Name: "flags", Type: u64},
			},
		}},
		&btf.Func{Name: "bpf_arena_free_pages", Linkage: btf.ExternFunc, Type: &btf.FuncProto{
			Return: &btf.Void{},
			Params: []btf.FuncParam{
				{Name: "p__map", Type: voidPointer}, {Name: "ptr__ign", Type: voidPointer}, {Name: "page_cnt", Type: u32},
			},
		}},
	}
}

func (b *backend) lowerArenaCall(call *InstructionIR, resource mapResource) error {
	arena := functionPlanArena(b.functionPlan)
	if call == nil || resource.kind != ebpf.Arena || arena == nil {
		return FormatError("arena operation has no arena-map ownership plan")
	}
	operation, ok := arena.call(call)
	if !ok || operation.MapName != resource.name || operation.MapGlobal == nil || operation.Instruction == nil || operation.Instruction.Call == nil {
		return FormatError("arena operation has no matching ownership proof")
	}
	instruction := operation.Instruction
	registers, err := currentBPF.Helper.Arguments(5)
	if err != nil {
		return err
	}
	if err := b.validateCallStorage(currentBPF.Helper); err != nil {
		return err
	}
	b.emit(asm.LoadMapPtr(registers[0], 0).WithReference(operation.MapName))
	switch operation.Kind {
	case arenaAllocatePages:
		b.emit(
			asm.Mov.Imm(registers[1], 0),
			asm.Mov.Imm(registers[2], int32(operation.Pages)),
			asm.Mov.Imm(registers[3], -1), // NUMA_NO_NODE
			asm.Mov.Imm(registers[4], 0),
			kfuncCall("bpf_arena_alloc_pages"),
		)
		if err := b.storeIR(instruction.ID, currentBPF.Helper.ResultRegister); err != nil {
			return err
		}
	case arenaFree:
		if len(instruction.Call.Args) != 2 {
			return FormatError("Arena.Free lost its checked arguments")
		}
		if err := b.loadIR(instruction.Call.Args[1], registers[1]); err != nil {
			return err
		}
		b.castArenaAllocationResultIR(instruction.Call.Args[1], registers[1])
		b.emit(asm.Mov.Imm(registers[2], int32(operation.Pages)), kfuncCall("bpf_arena_free_pages"))
	default:
		return FormatError("unknown arena operation %d", operation.Kind)
	}
	return nil
}

func (b *backend) lowerArenaDeferredCall(deferred *InstructionIR, operation arenaOperation) error {
	if deferred == nil || operation.Kind != arenaFree || operation.MapGlobal == nil || operation.Origin == nil || operation.Instruction == nil || operation.Instruction.Call == nil || len(operation.Instruction.Call.Args) != 2 {
		return FormatError("deferred Arena.Free has no matching ownership proof")
	}
	registers, err := currentBPF.Helper.Arguments(3)
	if err != nil {
		return err
	}
	if err := b.validateCallStorage(currentBPF.Helper); err != nil {
		return err
	}
	b.emit(asm.LoadMapPtr(registers[0], 0).WithReference(operation.MapName))
	if err := b.loadIR(operation.Instruction.Call.Args[1], registers[1]); err != nil {
		return err
	}
	b.castArenaAllocationResultIR(operation.Instruction.Call.Args[1], registers[1])
	b.emit(
		asm.Mov.Imm(registers[2], int32(operation.Pages)),
		kfuncCall("bpf_arena_free_pages"),
	)
	return nil
}

func (b *backend) castArenaAllocationResultIR(value ValueID, register asm.Register) {
	arena := functionPlanArena(b.functionPlan)
	if arena == nil {
		return
	}
	for _, allocation := range arena.Allocations {
		if value == allocation.ID {
			b.emit(arenaAddressSpaceCast(register))
			return
		}
	}
}

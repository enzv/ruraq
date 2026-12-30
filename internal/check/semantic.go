// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package check

import (
	"errors"
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"maps"
	"math"
	"net/netip"
	"reflect"
	"slices"
	"sort"
	"strconv"
	"strings"

	"github.com/cilium/ebpf"

	"ruraq.dev/internal/diag"
	"ruraq.dev/internal/isa"
	"ruraq.dev/internal/loader"
	"ruraq.dev/internal/mir"
)

type rejectionReason = mir.RejectionReason

const (
	rejectRuntime        = mir.RejectRuntime
	rejectImplementation = mir.RejectImplementation
	rejectTarget         = mir.RejectTarget
	rejectProof          = mir.RejectProof
)

func semanticError(fset *token.FileSet, pos token.Pos, reason rejectionReason, message string) error {
	return wrapSemanticError(fset, pos, reason, FormatError("%s", message))
}

func wrapSemanticError(fset *token.FileSet, pos token.Pos, reason rejectionReason, err error) error {
	diagnostic := sourceError(fset, pos, FormatError("%v (%s)", err, reason).Error())
	diagnostic.Phase = PhaseAnalyze
	specs := Diagnostics()
	if index := int(reason) - 1; index >= 0 && index < len(specs) {
		diagnostic.Code = specs[index].Code
	}
	diagnostic.Cause = err
	if reason == rejectTarget {
		return diag.WrapCode(diag.CodeCapability, diagnostic)
	}
	return diagnostic
}

func validateKernelProjectionDeclarations(pkg *types.Package, fset *token.FileSet, packagePath string) error {
	if pkg == nil || fset == nil {
		return nil
	}
	for _, name := range pkg.Scope().Names() {
		object, ok := pkg.Scope().Lookup(name).(*types.TypeName)
		if !ok {
			continue
		}
		named, ok := types.Unalias(object.Type()).(*types.Named)
		if !ok {
			continue
		}
		structure, ok := named.Underlying().(*types.Struct)
		if !ok {
			continue
		}
		markerIndices := make([]int, 0, 1)
		for index := 0; index < structure.NumFields(); index++ {
			if isKernelTypeMarker(structure.Field(index).Type(), packagePath) {
				markerIndices = append(markerIndices, index)
			}
		}
		if len(markerIndices) == 0 {
			continue
		}
		position := object.Pos()
		if len(markerIndices) != 1 {
			return sourceError(fset, position, FormatError("KernelType projection %s must contain exactly one _ ruraq.KernelType marker", name).Error())
		}
		markerIndex := markerIndices[0]
		marker := structure.Field(markerIndex)
		markerType, ok := types.Unalias(marker.Type()).(*types.Named)
		if marker.Name() != "_" || !ok || markerType.Obj().Pkg() == nil || markerType.Obj().Pkg().Path() != packagePath {
			return sourceError(fset, marker.Pos(), FormatError("KernelType marker in %s must be a blank field", name).Error())
		}
		root, ok := reflect.StructTag(structure.Tag(markerIndex)).Lookup("btf")
		if !ok || !validKernelBTFPath(root, true) {
			return sourceError(fset, marker.Pos(), FormatError("KernelType marker in %s requires a btf tag with one kernel struct name", name).Error())
		}
		for index := 0; index < structure.NumFields(); index++ {
			if index == markerIndex {
				continue
			}
			field := structure.Field(index)
			fieldPath, exists := reflect.StructTag(structure.Tag(index)).Lookup("btf")
			if !exists {
				return sourceError(fset, field.Pos(), FormatError("KernelType projection field %s.%s is missing its btf tag", name, field.Name()).Error())
			}
			if !validKernelBTFPath(fieldPath, false) {
				return sourceError(fset, field.Pos(), FormatError("KernelType projection field %s.%s has invalid btf path %q", name, field.Name(), fieldPath).Error())
			}
			if !supportedKernelProjectionFieldType(field.Type(), packagePath) {
				return sourceError(fset, field.Pos(), FormatError("KernelType projection field %s.%s has unsupported Go type %s", name, field.Name(), field.Type()).Error())
			}
		}
	}
	return nil
}

func validKernelBTFPath(value string, root bool) bool {
	if value == "" || strings.TrimSpace(value) != value {
		return false
	}
	parts := strings.Split(value, ".")
	if root && len(parts) != 1 {
		return false
	}
	for _, part := range parts {
		if part == "" || !token.IsIdentifier(part) || part == "_" {
			return false
		}
	}
	return true
}

func supportedKernelProjectionFieldType(typ types.Type, packagePath string) bool {
	typ = types.Unalias(typ)
	switch typ := typ.(type) {
	case *types.Basic:
		switch typ.Kind() {
		case types.Bool, types.Int8, types.Int16, types.Int32, types.Int64,
			types.Uint8, types.Uint16, types.Uint32, types.Uint64:
			return true
		default:
			return false
		}
	case *types.Array:
		if typ.Len() < 0 || typ.Len() > math.MaxUint32 {
			return false
		}
		element, ok := types.Unalias(typ.Elem()).Underlying().(*types.Basic)
		return ok && (element.Kind() == types.Uint8 || element.Kind() == types.Uint32)
	case *types.Pointer:
		return isKernelTypeProjectionType(typ.Elem(), packagePath)
	case *types.Named:
		return isKernelTypeProjectionType(typ, packagePath)
	default:
		return false
	}
}

func isKernelTypeProjectionType(typ types.Type, packagePath string) bool {
	if pointer, ok := types.Unalias(typ).Underlying().(*types.Pointer); ok {
		typ = pointer.Elem()
	}
	_, ok := kernelTypeRootName(typ, packagePath)
	return ok
}

type spinLockFlowIR struct {
	locked   bool
	deferred bool
	receiver ValueID
}

func syncMutexOperationIR(call *CallCommonIR) (string, bool) {
	if call == nil {
		return "", false
	}
	external := call.ExternalFunction()
	if external == nil || external.Signature == nil || external.Signature.Recv() == nil ||
		external.PkgPath != "sync" || external.Name != "Lock" && external.Name != "Unlock" {
		return "", false
	}
	receiver := types.Unalias(external.Signature.Recv().Type())
	if pointer, ok := receiver.(*types.Pointer); ok {
		receiver = types.Unalias(pointer.Elem())
	}
	if !isSyncMutexType(receiver) {
		return "", false
	}
	return external.Name, true
}

func validateSyncMutexFlowIR(function *FunctionIR, blocks []*BlockIR, resources map[string]mapResource, packagePath string, fset *token.FileSet, contract programContract, target *isa.Target, analysis *functionAnalysis) error {
	if function == nil || len(blocks) == 0 {
		return nil
	}
	sleepableBlocked := contract.Flags&bpfFlagSleepable != 0 && (target == nil || !target.HasSleepableSpinLock)
	if !supportsMapSpinLock(contract.Kind) || sleepableBlocked {
		for _, block := range blocks {
			for _, instruction := range block.Instructions {
				if (instruction.Operation == IROpCall || instruction.Operation == IROpDefer) && instruction.Call != nil {
					if _, isMutex := syncMutexOperationIR(instruction.Call); isMutex {
						if sleepableBlocked {
							return wrapSemanticError(fset, instruction.Position, rejectTarget, FormatError("sync.Mutex in sleepable programs requires kernel support for sleepable spin locks"))
						}
						return wrapSemanticError(fset, instruction.Position, rejectTarget, FormatError("sync.Mutex requires a target that supports BPF spin locks"))
					}
				}
			}
		}
	}

	var (
		joinErr error
		lastTo  *BlockIR
	)
	_, err := solveFuncCFG(function, blocks, spinLockFlowIR{},
		func(dst *spinLockFlowIR, src spinLockFlowIR, _ uint8) bool {
			if *dst != src && joinErr == nil {
				joinErr = wrapSemanticError(fset, spinLockBlockPositionIR(lastTo, function), rejectProof, FormatError("spin lock state differs across control-flow paths"))
			}
			return false
		},
		func(block *BlockIR, state spinLockFlowIR, emit func(*BlockIR, spinLockFlowIR)) error {
			for _, instruction := range block.Instructions {
				switch instruction.Operation {
				case IROpCall:
					operation, isMutex := syncMutexOperationIR(instruction.Call)
					if isMutex {
						if instruction.Call == nil || len(instruction.Call.Args) != 1 {
							return wrapSemanticError(fset, instruction.Position, rejectProof, FormatError("sync.Mutex.%s has no statically known receiver", operation))
						}
						receiver := instruction.Call.Args[0]
						resource := spinLockReceiverResourceIR(function, receiver, instruction, resources, packagePath, analysis)
						if resource == nil || resource.Kind != ebpf.Hash && resource.Kind != ebpf.Array ||
							syncMutexFieldCount(resource.ValueType, make(map[types.Type]bool)) != 1 {
							return wrapSemanticError(fset, instruction.Position, rejectTarget, FormatError("sync.Mutex requires a pointer to a supported map value containing exactly one lock"))
						}
						switch operation {
						case "Lock":
							if state.locked {
								return wrapSemanticError(fset, instruction.Position, rejectProof, FormatError("nested sync.Mutex.Lock is not supported"))
							}
							state.locked, state.receiver = true, receiver
						case "Unlock":
							if !state.locked || state.deferred || !sameSpinLockReceiverIR(function, state.receiver, receiver) {
								return wrapSemanticError(fset, instruction.Position, rejectProof, FormatError("sync.Mutex.Unlock does not match the active lock"))
							}
							state = spinLockFlowIR{}
						}
						continue
					}
					if state.locked {
						isStaticSubprog := instruction.Call != nil && !instruction.Call.IsInvoke &&
							instruction.Call.StaticCallee != nil && instruction.Call.StaticExt == nil &&
							instruction.Call.Builtin == ""
						if !(isStaticSubprog && target != nil && target.HasMayGoto) {
							return wrapSemanticError(fset, instruction.Position, rejectProof, FormatError("calls are not allowed while a BPF spin lock is held"))
						}
					}
				case IROpDefer:
					operation, isMutex := syncMutexOperationIR(instruction.Call)
					if state.locked && isMutex && operation == "Unlock" && instruction.Call != nil &&
						len(instruction.Call.Args) == 1 && sameSpinLockReceiverIR(function, state.receiver, instruction.Call.Args[0]) && !state.deferred {
						state.deferred = true
						continue
					}
					if state.locked {
						return wrapSemanticError(fset, instruction.Position, rejectProof, FormatError("only defer of the active sync.Mutex.Unlock is allowed while a BPF spin lock is held"))
					}
				case IROpRunDefers:
					if state.deferred {
						state = spinLockFlowIR{}
					}
				case IROpLookup, IROpMapUpdate, IROpSelect, IROpSend:
					if state.locked {
						return wrapSemanticError(fset, instruction.Position, rejectProof, FormatError("map and channel operations are not allowed while a BPF spin lock is held"))
					}
				case IROpStore:
					if analysis == nil || len(instruction.Args) < 1 {
						continue
					}
					address := function.Value(instruction.Args[0])
					pointer, proven := analysis.PointerAtIR(address, instruction)
					if !proven || pointer.Kind != pointerMapValue || pointer.MapGlobal == nil {
						continue
					}
					resource, supported := resources[pointer.MapGlobal.Name]
					if !supported || syncMutexFieldCount(resource.ValueType, make(map[types.Type]bool)) == 0 {
						continue
					}
					if off, ok := pointer.Offset.ExactInt64(); ok {
						if slices.Contains(syncMutexFieldOffsets(resource.ValueType, analysis.Sizes), off) {
							return wrapSemanticError(fset, instruction.Position, rejectProof, FormatError("BPF spin-lock state cannot be written by Go code"))
						}
					}
					lockPointer, lockKnown := analysis.PointerAtIR(function.Value(state.receiver), instruction)
					if !state.locked || !lockKnown || pointer.Origin != lockPointer.Origin {
						return wrapSemanticError(fset, instruction.Position, rejectProof, FormatError("map value fields with sync.Mutex must be updated while holding that value's lock"))
					}
				case IROpUnOp:
					if state.locked && instruction.Token == token.ARROW {
						return wrapSemanticError(fset, instruction.Position, rejectProof, FormatError("channel operations are not allowed while a BPF spin lock is held"))
					}
				case IROpReturn, IROpPanic:
					if state.locked {
						return wrapSemanticError(fset, instruction.Position, rejectProof, FormatError("BPF spin lock is held on a function exit path"))
					}
				default:
				}
			}
			if len(block.Successors) == 0 && state.locked {
				return wrapSemanticError(fset, spinLockBlockPositionIR(block, function), rejectProof, FormatError("BPF spin lock is held on a function exit path"))
			}
			for _, successor := range block.Successors {
				lastTo = successor
				emit(successor, state)
				if joinErr != nil {
					return joinErr
				}
			}
			return nil
		},
	)
	if err != nil {
		return err
	}
	return joinErr
}

func spinLockBlockPositionIR(block *BlockIR, function *FunctionIR) token.Pos {
	if block != nil && len(block.Instructions) != 0 {
		return block.Instructions[0].Position
	}
	if function != nil {
		return function.Pos
	}
	return token.NoPos
}

func sameSpinLockReceiverIR(function *FunctionIR, left, right ValueID) bool {
	if left == right {
		return true
	}
	leftValue, rightValue := function.Value(left), function.Value(right)
	if leftValue == nil || rightValue == nil || leftValue.Def == nil || rightValue.Def == nil {
		return false
	}
	leftDef, rightDef := leftValue.Def, rightValue.Def
	switch leftDef.Operation {
	case IROpFieldAddr:
		return rightDef.Operation == IROpFieldAddr && leftDef.FieldIdx == rightDef.FieldIdx && len(leftDef.Args) == 1 && len(rightDef.Args) == 1 &&
			sameSpinLockReceiverIR(function, leftDef.Args[0], rightDef.Args[0])
	case IROpIndexAddr:
		if rightDef.Operation != IROpIndexAddr || len(leftDef.Args) != 2 || len(rightDef.Args) != 2 ||
			!sameSpinLockReceiverIR(function, leftDef.Args[0], rightDef.Args[0]) {
			return false
		}
		if leftDef.Args[1] == rightDef.Args[1] {
			return true
		}
		leftIndex, leftConstant := constantInt64ValueIR(function.Value(leftDef.Args[1]))
		rightIndex, rightConstant := constantInt64ValueIR(function.Value(rightDef.Args[1]))
		return leftConstant && rightConstant && leftIndex == rightIndex
	case IROpChangeType, IROpConvert:
		return len(leftDef.Args) == 1 && sameSpinLockReceiverIR(function, leftDef.Args[0], right)
	}
	return false
}

func spinLockReceiverResourceIR(function *FunctionIR, receiver ValueID, instruction *InstructionIR, resources map[string]mapResource, packagePath string, analysis *functionAnalysis) *mapResource {
	if analysis != nil {
		if pointer, proven := analysis.PointerAtIR(function.Value(receiver), instruction); proven && pointer.Kind == pointerMapValue && pointer.MapGlobal != nil {
			if resource, ok := resources[pointer.MapGlobal.Name]; ok {
				return &resource
			}
		}
	}
	global, _, ok := loader.GlobalOrParameterRootIR(function, receiver, make(map[ValueID]bool))
	if !ok || global == nil {
		return nil
	}
	resource, ok := resources[global.Name]
	if !ok {
		return nil
	}
	return &resource
}

func reachableBlocksIR(function *FunctionIR) []*BlockIR {
	if function == nil || len(function.Blocks) == 0 {
		return nil
	}
	reachable := map[*BlockIR]bool{function.Blocks[0]: true}
	worklist := []*BlockIR{function.Blocks[0]}
	for len(worklist) != 0 {
		block := worklist[0]
		worklist = worklist[1:]
		for _, successor := range feasibleSuccessorsIR(function, block) {
			if reachable[successor] {
				continue
			}
			reachable[successor] = true
			worklist = append(worklist, successor)
		}
	}
	blocks := make([]*BlockIR, 0, len(reachable))
	for _, block := range function.Blocks {
		if reachable[block] {
			blocks = append(blocks, block)
		}
	}
	return blocks
}

func semanticDeferredCallsForAnalysisIR(function *FunctionIR, analysis *functionAnalysis) ([]*InstructionIR, bool) {
	if function == nil || analysis == nil {
		return nil, false
	}
	blocks := reachableBlocksIR(function)
	if unwind, ok := planExplicitPanicRecoveryIR(function, blocks); ok {
		return unwind.Defers, true
	}
	if deferred, ok := deferredCallsForBlocksIR(function, blocks); ok {
		return deferred, true
	}
	return deferredCallsForAnalysisIR(function, analysis)
}

func feasibleSuccessorsIR(function *FunctionIR, block *BlockIR) []*BlockIR {
	if function == nil || block == nil || len(block.Instructions) == 0 {
		if block == nil {
			return nil
		}
		return block.Successors
	}
	branch := block.Instructions[len(block.Instructions)-1]
	if branch == nil || branch.Operation != IROpIf || len(branch.Targets) != 2 || len(branch.Args) != 1 {
		return block.Successors
	}
	if condition, known := constantBoolIR(function, branch.Args[0]); known {
		if condition {
			return branch.Targets[:1]
		}
		return branch.Targets[1:]
	}
	if isEmptyRangeLoopIR(function, block) {
		return branch.Targets[1:]
	}
	return block.Successors
}

func isEmptyRangeLoopIR(function *FunctionIR, block *BlockIR) bool {
	if function == nil || block == nil || len(block.Instructions) == 0 || len(block.Successors) != 2 {
		return false
	}
	branch := block.Instructions[len(block.Instructions)-1]
	if branch == nil || branch.Operation != IROpIf || len(branch.Args) != 1 {
		return false
	}
	condition := function.Value(branch.Args[0])
	if condition == nil || condition.Def == nil || condition.Def.Operation != IROpBinOp || condition.Def.Token != token.LSS || len(condition.Def.Args) != 2 {
		return false
	}
	bound, constant := constantInt64ValueIR(function.Value(condition.Def.Args[1]))
	if !constant || bound != 0 {
		return false
	}
	next := function.Value(condition.Def.Args[0])
	if next == nil || next.Def == nil || next.Def.Operation != IROpBinOp || next.Def.Token != token.ADD || len(next.Def.Args) != 2 {
		return false
	}
	increment, constant := constantInt64ValueIR(function.Value(next.Def.Args[1]))
	if !constant || increment != 1 {
		return false
	}
	initialFound, backedgeFound := false, false
	phi := function.Value(next.Def.Args[0])
	if phi == nil || phi.Def == nil || phi.Def.Operation != IROpPhi || phi.Def.Block != block {
		return false
	}
	for _, edge := range phi.Def.PhiEdges {
		if edge.Value == next.ID {
			if edge.Pred == block {
				return false
			}
			backedgeFound = true
			continue
		}
		initial, isConstant := constantInt64ValueIR(function.Value(edge.Value))
		if !isConstant || initial != -1 {
			return false
		}
		initialFound = true
	}
	return initialFound && backedgeFound
}

func feasibleEdgeIR(function *FunctionIR, from, to *BlockIR) bool {
	for _, successor := range feasibleSuccessorsIR(function, from) {
		if successor == to {
			return true
		}
	}
	return false
}

func constantBoolIR(function *FunctionIR, id ValueID) (bool, bool) {
	return constantFlowBoolIR(function, id)
}

func hasSemanticReferrersIR(value *ValueIR) bool {
	return value != nil && len(value.Users) != 0
}

func isContextAllocationIR(instruction *InstructionIR, packagePath string) bool {
	if instruction == nil || instruction.Operation != IROpAlloc || instruction.Type == nil {
		return false
	}
	if _, ok := types.Unalias(instruction.Type).Underlying().(*types.Pointer); !ok {
		return false
	}
	return isContextPointerType(instruction.Type, packagePath)
}

func functionAnalysisProofsIR(function *FunctionIR, analysis *functionAnalysis, channelPlans ...*channelCompilation) []ProofWitness {
	if function == nil || analysis == nil {
		return nil
	}
	proofs := make([]ProofWitness, 0)
	add := func(rule ProofRule, position token.Pos, subject, reason, target string) {
		if position == token.NoPos {
			position = function.Pos
		}
		proofs = append(proofs, ProofWitness{
			Rule: rule, Function: qualifiedFunctionIR(function), Position: position,
			Subject: subject, Reason: reason, Target: target,
		})
	}
	var channels *channelCompilation
	if len(channelPlans) != 0 {
		channels = channelPlans[0]
	}
	if channels != nil {
		for send, resolution := range channels.PanicSendsIR {
			if !resolution.Ok || send == nil || send.Block == nil || send.Block.Function != function {
				continue
			}
			unwind, ok := planClosedChannelSendRecoveryIR(function, function.Blocks, send)
			if ok {
				add(ProofPanicRecovery, send.Position, "recovered send to closed local channel",
					fmt.Sprintf("the linear channel proof establishes a closed-channel panic, then %d LIFO defers update one named scalar result and the last direct defer discards recover's payload", len(unwind.Defers)),
					"Go channel panic/recovery lowering")
			}
		}
	}
	if unwind, ok := planExplicitPanicRecoveryIR(function, function.Blocks); ok {
		add(ProofPanicRecovery, unwind.Panic.Position, "recovered explicit panic",
			fmt.Sprintf("one constant panic is recovered by a direct deferred closure after %d LIFO defers update one named scalar result; the payload is discarded", len(unwind.Defers)),
			"Go panic/recovery lowering")
	}
	if parent := function.Parent; parent != nil {
		if unwind, ok := planExplicitPanicRecoveryIR(parent, parent.Blocks); ok && unwind.Recover != nil && unwind.Recover.Block != nil && unwind.Recover.Block.Function == function {
			add(ProofPanicRecovery, unwind.Recover.Position, "direct deferred recover",
				"recover is called directly by the last registered closure in the proven explicit-panic defer stack, and its payload is discarded",
				"Go panic/recovery lowering")
		}
		if channels != nil {
			for send, resolution := range channels.PanicSendsIR {
				if !resolution.Ok || send == nil || send.Block == nil || send.Block.Function != parent {
					continue
				}
				unwind, ok := planClosedChannelSendRecoveryIR(parent, parent.Blocks, send)
				if ok && unwind.Recover != nil && unwind.Recover.Block != nil && unwind.Recover.Block.Function == function {
					add(ProofPanicRecovery, unwind.Recover.Position, "direct deferred recover",
						"recover is called directly by the last registered closure in the proven closed-channel send defer stack, and its payload is discarded",
						"Go channel panic/recovery lowering")
				}
			}
		}
	}
	for deferred, plan := range analysis.DeferLoopPlansIR {
		if deferred != nil && deferred.Block != nil && deferred.Block.Function == function {
			add(ProofRepeatedDeferBound, deferred.Position, "repeated defer stack",
				fmt.Sprintf("one scalar packet-store defer executes at most %d times and has independent saved arguments per invocation", plan.MaxCalls),
				"BPF verifier memory model")
		}
	}
	for _, id := range function.Params {
		parameter := function.Value(id)
		if parameter == nil {
			continue
		}
		if proof, ok := analysis.ParameterSliceProofsIR[parameter]; ok {
			add(ProofMemoryRange, parameter.Pos, "slice parameter backing", fmt.Sprintf("all reachable call sites provide a fixed backing with capacity at most %d elements", proof.CapacityUpper), "BPF verifier memory model")
		}
		if bound, ok := analysis.ParameterStringBoundsIR[id]; ok {
			add(ProofMemoryRange, parameter.Pos, "string parameter byte length", fmt.Sprintf("all reachable call sites provide a string of at most %d bytes", bound), "BPF verifier memory model")
		}
	}
	for _, block := range function.Blocks {
		for _, instruction := range block.Instructions {
			if instruction == nil || analysis.OmittedRangeInstrsIR[instruction] {
				continue
			}
			switch instruction.Operation {
			case IROpMakeSlice:
				if capacity, ok := analysis.MakeSliceBoundsIR[instruction]; ok {
					add(ProofMemoryRange, instruction.Position, "slice allocation bounds", fmt.Sprintf("local slice backing is bounded to %d elements", capacity), "BPF verifier memory model")
				}
			case IROpSlice:
				if proof, ok := analysis.DynamicSliceBoundsIR[instruction]; ok {
					add(ProofMemoryRange, instruction.Position, "dynamic slice bounds", fmt.Sprintf("fixed backing is preserved and capacity is at most %d elements", proof.CapacityUpper), "BPF verifier memory model")
				}
			case IROpPhi:
				if proof, ok := analysis.DynamicPhiSlicesIR[instruction]; ok {
					add(ProofMemoryRange, instruction.Position, "slice phi backing", fmt.Sprintf("all incoming values share a fixed backing with capacity at most %d elements", proof.CapacityUpper), "BPF verifier memory model")
				}
			case IROpCall:
				if proof, ok := analysis.DynamicAppendBoundsIR[instruction]; ok {
					add(ProofMemoryRange, instruction.Position, "append result bounds", fmt.Sprintf("append result remains within a fixed backing; appended element count is at most %d", proof.AppendSize), "BPF verifier memory model")
				}
			case IROpIndexAddr:
				if analysis.IndexProofsIR[instruction] {
					var indexType types.Type
					if len(instruction.Args) > 1 {
						if index := function.Value(instruction.Args[1]); index != nil {
							indexType = index.Type
						}
					}
					add(ProofMemoryRange, instruction.Position, "indexed memory access", fmt.Sprintf("index range %s is within the backing length", indexRangeDescription(analysis.IndexRangesIR[instruction], indexType)), "BPF verifier memory model")
				}
			case IROpIndex:
				if analysis.IndexValueProofsIR[instruction] {
					subject, reason := "indexed value access", "index is proven within the backing length"
					if len(instruction.Args) != 0 {
						if base := function.Value(instruction.Args[0]); base != nil && isStringType(base.Type) {
							subject, reason = "string byte index", "byte index is within the runtime string byte length"
						}
					}
					add(ProofMemoryRange, instruction.Position, subject, reason, "BPF verifier memory model")
				}
			case IROpUnOp:
				if instruction.Token == token.MUL && analysis.SafeDereferencesIR[instruction] {
					add(ProofPointerClass, instruction.Position, "dereference pointer validity", "pointer is non-nil on every reachable path", "BPF verifier memory model")
				}
			}
		}
	}
	return proofs
}

func validateFunctionSemanticsIR(module *ModuleIR, function *FunctionIR, resources map[string]mapResource, packagePath string, functions map[*FunctionIR]struct{}, fset *token.FileSet, contract programContract, coreEnabled, localTypeIDEnabled bool, analysis *functionAnalysis, async *asyncCompilation, channels *channelCompilation, goMaps goMapCompilation, functionPlan *FunctionPlan, target *isa.Target, globalLayouts ...*globalLayout) error {
	if module == nil || function == nil || functionPlan == nil || functionPlan.Function != function {
		return semanticError(fset, token.NoPos, rejectProof, "function has no matching pre-codegen FunctionPlan")
	}
	if contract.Kind == ebpf.Extension {
		if err := ValidateFreplaceTargetIR(contract); err != nil {
			return semanticError(fset, function.Pos, rejectTarget, err.Error())
		}
	}
	if err := validateKernelProjectionSignature(function.Signature, packagePath); err != nil {
		return semanticError(fset, function.Pos, rejectProof, err.Error())
	}
	if functionPlan.Entry == functionPlan.HasABI {
		return semanticError(fset, function.Pos, rejectProof, "FunctionPlan entry classification and ABI do not match the Go call role")
	}
	if !equalEffectSummary(functionPlan.Effects, function.Effects) {
		return semanticError(fset, function.Pos, rejectProof, "FunctionPlan effect summary differs from the verified IR")
	}
	for _, proof := range functionAnalysisProofsIR(function, analysis, channels) {
		if !containsProof(functionPlan.Proofs, proof) {
			return semanticError(fset, proof.Position, rejectProof, fmt.Sprintf("FunctionPlan is missing analysis proof %q: %s", proof.Subject, proof.Reason))
		}
	}
	if analysis == nil {
		return semanticError(fset, function.Pos, rejectProof, "function has no IR analysis state")
	}
	if !functionPlan.Entry && function.PkgPath == packagePath {
		if err := validateLocalFunctionIR(module, function, fset); err != nil {
			return err
		}
	}
	analysis.IrFunction = function
	if err := planPacketsIR(analysis, function, contract, functionPlan.Entry, fset); err != nil {
		return err
	}
	blocks := function.Blocks
	if err := validateSyncMutexFlowIR(function, blocks, resources, packagePath, fset, contract, target, analysis); err != nil {
		return err
	}
	inWQ := functionInWorkqueueCallbackIR(module, function, async)
	inMapCB := functionInMapForEachCallbackIR(module, function)
	// Report unsupported standard-library operations and inadmissible kernel
	// calls before less specific allocation or entry-return diagnostics.
	for _, block := range blocks {
		for _, instruction := range block.Instructions {
			if instruction == nil || analysis.OmittedRangeInstrsIR[instruction] {
				continue
			}
			if instruction.Operation == IROpCall || instruction.Operation == IROpDefer {
				if handled, reason, err := validateSemanticStdlibCallIR(instruction, analysis); handled && err != nil && reason == rejectImplementation {
					return wrapSemanticError(fset, instruction.Position, reason, err)
				}
				if err := validatePlannedKernelCallContextIR(module, function, instruction, contract, inWQ, target, fset); err != nil {
					return err
				}
				if inMapCB {
					if err := validateMapCallbackNonSleepableIR(module, function, instruction, packagePath, fset); err != nil {
						return err
					}
				}
			}
		}
	}
	for _, block := range blocks {
		for _, instruction := range block.Instructions {
			if instruction == nil || analysis.OmittedRangeInstrsIR[instruction] {
				continue
			}
			if instruction.Operation == IROpCall && instruction.Call != nil {
				if _, supported := ResolveStringSequenceOperationIR(instruction.Call.ExternalFunction()); supported {
					if err := ValidateStringSequenceCallIR(instruction, analysis); err != nil {
						return wrapSemanticError(fset, instruction.Position, rejectProof, err)
					}
				}
			}
			switch instruction.Operation {
			case IROpSelect:
				if instruction.Select != nil && instruction.Select.Blocking {
					operations := make([]string, 0, len(instruction.Select.States))
					for _, state := range instruction.Select.States {
						op := "receive"
						if state.Dir == types.SendOnly {
							op = "send"
						}
						operations = append(operations, fmt.Sprintf("%s on %s", op, channelIdentityDescriptionIR(function, state.Chan, channels)))
					}
					return semanticError(fset, instruction.Position, rejectRuntime, fmt.Sprintf("blocking select requires channel suspension, which BPF callbacks do not provide; communications: %s; proof witness: there is no default and no path-complete proof that at least one case is ready", strings.Join(operations, "; ")))
				}
			case IROpSend:
				if channels == nil {
					return semanticError(fset, instruction.Position, rejectProof, "channel send has no IR channel plan")
				}
				if !channels.ReadySendsIR[instruction].Ok && !channels.PanicSendsIR[instruction].Ok && len(instruction.Args) > 1 {
					return semanticError(fset, instruction.Position, rejectRuntime, channelBlockingDiagnosticIR("send", function, instruction.Args[0], channels, "a local buffered channel has proven free capacity", "free capacity is not proven on every reachable path"))
				}
			case IROpUnOp:
				if instruction.Token == token.ARROW && channels != nil && len(instruction.Args) != 0 &&
					!channels.ReadyReceivesIR[instruction].Ok && !channels.ClosedReceivesIR[instruction].Ok &&
					channels.UserRingBufRangesIR[instruction] == "" {
					channel := function.Value(instruction.Args[0])
					if channel != nil && channel.Def != nil && channel.Def.Operation == IROpCall && channel.Def.Call != nil {
						if external := channel.Def.Call.ExternalFunction(); external != nil {
							if reason, unsupported := resolveTimeOperationExternal(external); unsupported && external.Name == "After" {
								return semanticError(fset, instruction.Position, rejectRuntime, reason)
							}
						}
					}
					return semanticError(fset, instruction.Position, rejectRuntime, channelBlockingDiagnosticIR("receive", function, instruction.Args[0], channels, "a local buffered channel has proven queued data or closed state", "queued data or closed state is not proven on every reachable path"))
				}
			}
			if instruction.Operation == IROpCall && instruction.Call != nil {
				if _, atomic := syncAtomicOperationObject(atomicCallObject(instruction.Call)); atomic &&
					(goMaps == nil || goMaps.Persistent() == nil || !PersistentHandlesIR(goMaps.Persistent(), instruction)) {
					if _, err := planAtomicCallIR(instruction, analysis); err != nil {
						reason := rejectProof
						if strings.Contains(err.Error(), "shared storage needs target-validated sequentially consistent ordering") || strings.Contains(err.Error(), "target-validated sequentially consistent") {
							reason = rejectTarget
						}
						return wrapSemanticError(fset, instruction.Position, reason, err)
					}
				}
			}
			if instruction.Operation == IROpPanic && !rangeFuncProtocolPanicProvenIR(instruction, analysis.FunctionParameterIR) &&
				!panicIsStaticallyUnreachableIR(function, instruction, analysis) &&
				!isSentinelErrorPanicIR(function, instruction, packagePath) {
				plan, supported := planExplicitPanicRecoveryIR(function, blocks)
				if !supported || plan.Panic != instruction {
					return semanticError(fset, instruction.Position, rejectRuntime, "panic requires Go panic and recovery semantics")
				}
			}
			if instruction.Operation == IROpCall && instruction.Call != nil && (instruction.Call.Builtin == "print" || instruction.Call.Builtin == "println") {
				maxArgs := 3
				if target != nil && target.HasBPFLoop {
					maxArgs = 12
				}
				if err := validateDebugPrintIRWithLimit(function, instruction, instruction.Call.Builtin, maxArgs); err != nil {
					return wrapSemanticError(fset, instruction.Position, rejectImplementation, err)
				}
			}
		}
	}
	for _, block := range blocks {
		for _, instruction := range block.Instructions {
			if instruction == nil || analysis.OmittedRangeInstrsIR[instruction] {
				continue
			}
			if err := rejectMutableGlobalIR(instruction, fset, packagePath, channels, globalLayouts...); err != nil {
				return err
			}
			if instruction.Operation == IROpReturn && functionPlan.Entry {
				if err := validateEntryReturnPolicyIR(function, instruction, blocks, packagePath, fset, contract, analysis); err != nil {
					return err
				}
			}
			if err := validateSemanticInstructionIR(module, function, instruction, resources, packagePath, functions, fset, contract, coreEnabled, localTypeIDEnabled, analysis, async, channels, goMaps, functionPlan, inWQ, target); err != nil {
				return err
			}
		}
	}
	return nil
}

func contractReadOnlyCtx(contract programContract) bool {
	if spec, ok := mir.LookupContractBySection(contract.Section); ok {
		return spec.Flags&mir.ContractReadOnlyCtx != 0
	}
	return contract.Kind == ebpf.LSM
}

// ValidateFreplaceTargetIR enforces freplace attach target guards.
func ValidateFreplaceTargetIR(contract programContract) error {
	if contract.Kind != ebpf.Extension {
		return nil
	}
	for _, name := range []string{contract.AttachTo, contract.TargetName} {
		if name == "" {
			continue
		}
		if spec, ok := mir.LookupContractBySection(name); ok {
			return mir.ValidateFreplaceTarget(spec)
		}
	}
	return nil
}

// ValidateKfuncExecutionForTarget validates kfunc execution against contract,
// allowing OpAllowInWQ kfuncs inside bpf_wq callbacks when
// Target.HasKsockWQAndSendto is enabled.
func ValidateKfuncExecutionForTarget(op KernelOperationContract, prog Contract, entryName string, inWQ bool, target *isa.Target) error {
	if op.Symbol == "bpf_ksock_sendto" && target != nil && !target.HasKsockWQAndSendto {
		return FormatError("bpf_ksock_sendto requires target support for ksock workqueue/sendto (HasKsockWQAndSendto)")
	}
	if inWQ && target != nil && target.HasKsockWQAndSendto {
		if spec, ok := mir.LookupOpByKfunc(op.Symbol); ok && spec.Flags&mir.OpAllowInWQ != 0 {
			return nil
		}
	}
	return validateKfuncExecutionContract(op, prog, entryName)
}

func functionReachableFromRootsIR(module *ModuleIR, roots []*FunctionIR, target *FunctionIR) bool {
	if module == nil || target == nil || len(roots) == 0 {
		return false
	}
	seen := make(map[*FunctionIR]bool, len(roots))
	queue := make([]*FunctionIR, 0, len(roots))
	for _, r := range roots {
		if r != nil && !seen[r] {
			seen[r] = true
			queue = append(queue, r)
		}
	}
	for len(queue) != 0 {
		cur := queue[0]
		queue = queue[1:]
		if cur == target {
			return true
		}
		for _, edge := range module.CallEdges {
			if edge != nil && edge.Caller == cur && edge.Callee != nil && !seen[edge.Callee] {
				seen[edge.Callee] = true
				queue = append(queue, edge.Callee)
			}
		}
	}
	return false
}

func functionInWorkqueueCallbackIR(module *ModuleIR, fn *FunctionIR, async *asyncCompilation) bool {
	if async == nil || fn == nil {
		return false
	}
	var roots []*FunctionIR
	for _, site := range async.Sites {
		if site != nil && site.Kind == mir.AsyncWorkqueueSite && site.TargetIR != nil {
			roots = append(roots, site.TargetIR)
		}
	}
	return functionReachableFromRootsIR(module, roots, fn)
}

func functionInMapForEachCallbackIR(module *ModuleIR, fn *FunctionIR) bool {
	if module == nil || fn == nil {
		return false
	}
	var roots []*FunctionIR
	addTarget := func(caller *FunctionIR, argID ValueID) {
		if target := staticFunctionTargetForCallIR(module, caller, caller.Value(argID), nil, make(map[ValueID]bool)); target != nil {
			roots = append(roots, target)
		}
	}
	for _, f := range module.Functions {
		if f == nil {
			continue
		}
		seqVals := map[ValueID]bool{}
		for _, blk := range f.Blocks {
			for _, inst := range blk.Instructions {
				if inst == nil || inst.Operation != IROpCall || inst.Call == nil {
					continue
				}
				if ext := inst.Call.ExternalFunction(); ext != nil {
					if kind, ok := ResolveRuntimeLeafOpIR(ext); ok && kind == RuntimeLeafMapsSeq {
						if inst.ID != NoValue {
							seqVals[inst.ID] = true
						}
						if len(inst.Call.Args) >= 2 {
							addTarget(f, inst.Call.Args[1])
						}
						continue
					}
				}
				if seqVals[inst.Call.Value] && len(inst.Call.Args) >= 1 {
					addTarget(f, inst.Call.Args[0])
				}
			}
		}
	}
	return functionReachableFromRootsIR(module, roots, fn)
}

func validateMapCallbackNonSleepableIR(module *ModuleIR, fn *FunctionIR, inst *InstructionIR, packagePath string, fset *token.FileSet) error {
	if inst == nil || inst.Call == nil {
		return nil
	}
	checkKfunc := func(sym string) error {
		if sym == "" {
			return nil
		}
		if spec, ok := mir.LookupOpByKfunc(sym); ok && spec.Flags&mir.RequireSleepable != 0 {
			return semanticError(fset, inst.Position, rejectTarget, fmt.Sprintf("sleepable operation %s is not allowed inside maps.All/Keys/Values hash-map callback", sym))
		}
		return nil
	}
	if ownership := moduleOwnership(module); ownership != nil {
		if plan := ownership.FunctionIRs[fn]; plan != nil {
			if c, ok := plan.Call(inst); ok {
				if err := checkKfunc(c.Kfunc); err != nil {
					return err
				}
			}
		}
	}
	callee := objectCalleeForCall(module, fn, inst)
	if op, ok := resolveKernelSocketOpIR(callee, packagePath); ok {
		for _, sym := range ksockSymbolsForOp(op) {
			if err := checkKfunc(sym); err != nil {
				return err
			}
		}
	}
	if ext := inst.Call.ExternalFunction(); ext != nil {
		if spec, ok := mir.LookupOpSpec(ext.PkgPath + "." + ext.Name); ok && spec.Flags&mir.RequireSleepable != 0 {
			return semanticError(fset, inst.Position, rejectTarget, fmt.Sprintf("sleepable operation %s is not allowed inside maps.All/Keys/Values hash-map callback", spec.GoSym))
		}
		if spec, ok := mir.LookupOpByKfunc(ext.Name); ok && spec.Flags&mir.RequireSleepable != 0 {
			return semanticError(fset, inst.Position, rejectTarget, fmt.Sprintf("sleepable operation %s is not allowed inside maps.All/Keys/Values hash-map callback", spec.Kfunc))
		}
	}
	return nil
}

func validatePlannedKernelCallContextIR(module *ModuleIR, function *FunctionIR, instruction *InstructionIR, contract programContract, inWQ bool, target *isa.Target, fset *token.FileSet) error {
	ownership := moduleOwnership(module)
	if ownership == nil || function == nil || instruction == nil {
		return nil
	}
	plan := ownership.FunctionIRs[function]
	if plan == nil {
		return nil
	}
	call, planned := plan.Call(instruction)
	if !planned || call.Kfunc == "" {
		return nil
	}
	op, ok := lookupKernelOperationContract(call.Kfunc)
	if !ok {
		return nil
	}
	entryName := function.Name
	if module.Entry != nil {
		entryName = module.Entry.Name
	}
	if err := ValidateKfuncExecutionForTarget(op, contract, entryName, inWQ, target); err != nil {
		return semanticError(fset, instruction.Position, rejectTarget, err.Error())
	}
	return nil
}

func validateSemanticInstructionIR(module *ModuleIR, function *FunctionIR, instruction *InstructionIR, resources map[string]mapResource, packagePath string, functions map[*FunctionIR]struct{}, fset *token.FileSet, contract programContract, coreEnabled, localTypeIDEnabled bool, analysis *functionAnalysis, async *asyncCompilation, channels *channelCompilation, goMaps goMapCompilation, functionPlan *FunctionPlan, inWQ bool, target *isa.Target) error {
	if instruction == nil {
		return nil
	}
	reject := func(reason rejectionReason, message string) error {
		return semanticError(fset, instruction.Position, reason, message)
	}
	if packetInstructionIR(analysis, instruction) {
		if contract.ContextClass == contextNetfilter && !coreEnabled {
			return reject(rejectTarget, "Netfilter packet slices require CO-RE")
		}
		return nil
	}
	if goMaps != nil && goMaps.Persistent() != nil && PersistentHandlesIR(goMaps.Persistent(), instruction) {
		return nil
	}
	switch instruction.Operation {
	case IROpAlloc:
		value := function.Value(instruction.ID)
		pointer, ok := types.Unalias(instruction.Type).Underlying().(*types.Pointer)
		captured := value != nil && async != nil && async.CapturedValues != nil && hasValueIR(async.CapturedValues, value)
		if instruction.Heap && !isContextPointerType(instruction.Type, packagePath) &&
			semanticOpaqueContextCaptureAllocationIR(instruction, packagePath) {
			return reject(rejectProof, "closure capture does not have proven local stack storage")
		}
		if instruction.Heap && !captured {
			keepOnStack := value != nil && pointer != nil && isMemoryType(pointer.Elem()) && pointerDoesNotEscapeIR(module, function, instruction)
			contextAllocation := ok && isContextPointerType(instruction.Type, packagePath)
			kernelSeqAlloc := functionHasKernelSeqInvocationIR(function, packagePath)
			sessionCaptureAlloc := module != nil && module.SessionProbe != nil && function == module.Entry
			if !keepOnStack && !contextAllocation && !kernelSeqAlloc && !sessionCaptureAlloc {
				return reject(rejectRuntime, "heap allocation")
			}
		}
		if ok {
			if opaqueName, opaque := isOpaqueNonAllocatableType(pointer.Elem(), packagePath); opaque {
				return diag.WrapCode(diag.CodeUnsupported, reject(rejectProof, fmt.Sprintf("opaque kernel type %s cannot be allocated or constructed in BPF", opaqueName)))
			}
			if _, isKptr := kptrElementType(pointer.Elem(), packagePath); isKptr {
				return reject(rejectProof, fmt.Sprintf("Kptr: local stack slot or value copy of %s is not supported; use a persistent slot by pointer", pointer.Elem()))
			}
			if !isContextPointerType(instruction.Type, packagePath) && !isMemoryType(pointer.Elem()) && !isLocalAllocStructTypeIR(pointer.Elem()) && !isChannelType(pointer.Elem()) && !isNetInterfaceType(pointer.Elem()) && !IsSessionRetProbeFuncType(pointer.Elem(), packagePath) {
				return reject(rejectImplementation, "local allocation of this type")
			}
		}
	case IROpStore:
		if len(instruction.Args) != 2 {
			return reject(rejectImplementation, "store has an invalid IR operand list")
		}
		address, value := function.Value(instruction.Args[0]), function.Value(instruction.Args[1])
		if address == nil || value == nil {
			return reject(rejectProof, "store has an invalid IR operand")
		}
		if IsXDPDataFieldAddrIR(function, instruction.Args[0], packagePath) {
			return nil
		}
		if module != nil && module.SessionProbe != nil && function == module.Entry && IsSessionRetProbeFuncType(value.Type, packagePath) {
			return nil
		}
		if address.Def != nil {
			if _, kernelField := analysis.KernelFieldsIR[address.Def]; kernelField {
				return reject(rejectProof, "kernel fields are read-only")
			}
		}
		if pointer, ok := analysis.PointerAtIR(value, instruction); ok && pointer.Kind == pointerKernel {
			return reject(rejectProof, "borrowed kernel reference cannot be stored in Go memory")
		}
		pointer, pointerKnown := analysis.PointerAtIR(address, instruction)
		if contractReadOnlyCtx(contract) && ((pointerKnown && pointer.Kind == pointerContext) || isContextPointerType(address.Type, packagePath)) {
			return reject(rejectTarget, "LSM context is read-only under verifier rules")
		}
		prov := provenanceForValueIR(address, instruction, analysis)
		if prov.ReadOnly {
			return reject(rejectProof, "write through a read-only pointer or slice")
		}
		if analysis.Globals != nil {
			if _, _, isFoldedPtr := mir.FoldedOnceValuePtrAddressForValue(function, address, analysis.Globals); isFoldedPtr {
				return reject(rejectProof, "write through a read-only pointer or slice")
			}
		}
		mutableByteElement := semanticMutableByteSliceElementIR(function, address, analysis)
		writeWidth := int64(0)
		if analysis.Sizes != nil {
			writeWidth = typeSizeof(value.Type, analysis.Sizes)
		}
		writableProv := mir.CanWriteProvenance(prov, writeWidth)
		if (!pointerKnown || !isAddressablePointerKind(pointer.Kind)) && !mutableByteElement && !writableProv {
			return reject(rejectProof, "write through a non-local pointer")
		} else if pointerKnown && pointer.Kind == pointerMapValue {
			resource, supported := mapResource{}, false
			if pointer.MapGlobal != nil {
				resource, supported = resources[pointer.MapGlobal.Name]
			}
			if !supported || resource.HasKptr || (!resource.PointerValue && resource.Kind != ebpf.Array && resource.Kind != ebpf.PerCPUArray) {
				return reject(rejectProof, "map Lookup results are read-only; mutate a Kptr field only through Kptr.Swap")
			}
		} else if pointer.Kind == pointerGlobalData && pointer.Global != nil && analysis.Globals != nil {
			if location, found := analysis.Globals.Address(pointer.Global); found && strings.HasPrefix(location.Section, ".rodata") {
				return reject(rejectProof, FormatError("package global %q is read-only in BPF", pointer.Global.Name).Error())
			}
		}
		if _, isKptr := kptrElementType(value.Type, packagePath); isKptr {
			return reject(rejectProof, "Kptr: value copies are not supported; pass the slot by pointer")
		}
		if addressable := analysis != nil && analysis.HasAddressPointerIR(address, instruction, writeWidth); !addressable &&
			!mutableByteElement && !writableProv && writeWidth != 0 {
			return reject(rejectProof, "write through a pointer without a valid local-storage proof")
		}
		if isChannelType(value.Type) || isErrorType(value.Type) || isScalar(value.Type) || isAggregateType(value.Type) ||
			isAggregateWithUniqueHandle(value.Type) || isLocalAllocStructTypeIR(value.Type) {
			return nil
		}
		return reject(rejectImplementation, "aggregate copy requires a fixed array or struct of supported values")
	case IROpUnOp:
		if instruction.Token == token.ARROW {
			return nil
		}
		if instruction.Token == token.MUL {
			operand := function.Value(firstValueID(instruction.Args))
			if operand == nil {
				return reject(rejectProof, "dereference has no IR pointer operand")
			}
			if isContextPointerType(operand.Type, packagePath) {
				return reject(rejectImplementation, "pointer dereferences are not supported")
			}
			if operand.Kind == ValGlobal && operand.Global != nil && analysis.Globals != nil {
				if img := analysis.Globals.Image; img != nil {
					if sym, ok := img.LookupFrozen(operand.Global); ok && sym.Kind != mir.FrozenMemory {
						return nil
					}
				}
				if analysis.Globals.FoldedOnceFuncsIR[operand.Global] || analysis.Globals.FoldedSyncOnceIR[operand.Global] {
					return nil
				}
				if _, isFoldedOnceVal := analysis.Globals.FoldedOnceValuesIR[operand.Global]; isFoldedOnceVal {
					return nil
				}
				if _, constant := analysis.Globals.NetipValuesIR[operand.Global]; constant {
					if pointer, ok := types.Unalias(operand.Type).Underlying().(*types.Pointer); ok &&
						types.Identical(types.Unalias(pointer.Elem()), types.Unalias(instruction.Type)) {
						return nil
					}
				}
			}
			if operand.Def != nil && operand.Def.Operation == IROpFieldAddr && len(operand.Def.Args) == 1 && analysis.Globals != nil {
				if _, _, isROStructPtr := mir.RodataStructPtrGlobalForValue(function, function.Value(operand.Def.Args[0]), analysis.Globals); isROStructPtr {
					return nil
				}
				if _, isROFieldPtr := mir.RodataStructValFieldPtrForValue(function, function.Value(instruction.ID), analysis.Globals); isROFieldPtr {
					return nil
				}
				if _, _, isROStructVal := mir.RodataStructValGlobalForValue(function, function.Value(operand.Def.Args[0]), analysis.Globals); isROStructVal {
					return nil
				}
			}
			if _, _, isROHandle := mir.RodataUniqueHandleGlobalForValue(function, function.Value(instruction.ID), analysis.Globals); isROHandle {
				return nil
			}
			if _, _, isROStrSlice := mir.RodataStringSliceGlobalForValue(function, function.Value(instruction.ID), analysis.Globals); isROStrSlice {
				return nil
			}
			if _, _, isROStructPtr := mir.RodataStructPtrGlobalForValue(function, function.Value(instruction.ID), analysis.Globals); isROStructPtr {
				return nil
			}
			if _, supported := analysis.KernelFieldsIR[instruction]; supported {
				return nil
			}
			if IsXDPDataFieldAddrIR(function, instruction.Args[0], packagePath) {
				return nil
			}
			if pointer, ok := analysis.PointerAtIR(operand, instruction); ok && pointer.Kind == pointerKernel {
				return reject(rejectProof, "borrowed kernel reference supports only projected scalar field reads")
			}
			safeDereference := analysis.SafeDereferencesIR[instruction]
			pointer, pointerKnown := analysis.PointerAtIR(operand, instruction)
			if !safeDereference && analysis.Globals != nil {
				if _, _, isFoldedPtr := mir.FoldedOnceValuePtrAddressForValue(function, operand, analysis.Globals); isFoldedPtr {
					safeDereference = true
				}
			}
			if !safeDereference && semanticMutableByteSliceElementIR(function, operand, analysis) {
				safeDereference = true
			}
			if !safeDereference && pointerKnown && isAddressablePointerKind(pointer.Kind) && analysis.Sizes != nil {
				safeDereference = analysis.HasAddressPointerIR(operand, instruction, analysis.Sizes.Sizeof(instruction.Type))
			}
			if pointerKnown && pointer.Kind == pointerMapValue && !safeDereference {
				return reject(rejectProof, "map lookup result is not checked against nil")
			}
			if !safeDereference && !isErrorType(instruction.Type) {
				if _, reachable := analysis.StateBeforeIR[instruction]; !reachable {
					return nil
				}
				return reject(rejectProof, "stack pointer dereference has no valid allocation and bounds proof")
			}
			if isChannelType(instruction.Type) || (module != nil && module.SessionProbe != nil && function == module.Entry && IsSessionRetProbeFuncType(instruction.Type, packagePath)) {
				return nil
			}
			if !isScalar(instruction.Type) && !isAggregateType(instruction.Type) && !isErrorType(instruction.Type) && !isNetInterfaceType(instruction.Type) {
				return reject(rejectImplementation, "map value type")
			}
			return nil
		}
		if !isInteger(instruction.Type) && instruction.Token != token.NOT && !isFloat(instruction.Type) && !isComplex(instruction.Type) {
			return reject(rejectImplementation, fmt.Sprintf("unary operation %s outside supported scalar values", instruction.Token))
		}
	case IROpBinOp:
		if _, proven := recoverNilComparisonIR(instruction, functions); proven {
			return nil
		}
		if len(instruction.Args) != 2 {
			return reject(rejectImplementation, "binary operation has an invalid IR operand list")
		}
		left, right := function.Value(instruction.Args[0]), function.Value(instruction.Args[1])
		if left == nil || right == nil {
			return reject(rejectImplementation, fmt.Sprintf("binary operation %s has incompatible operands", instruction.Token))
		}
		if instruction.Token == token.SHL || instruction.Token == token.SHR {
			integerType := func(typ types.Type) bool {
				if typ == nil {
					return false
				}
				basic, ok := types.Unalias(typ).Underlying().(*types.Basic)
				return ok && basic.Info()&types.IsInteger != 0
			}
			if !integerType(left.Type) || !integerType(right.Type) || !integerType(instruction.Type) {
				return reject(rejectImplementation, fmt.Sprintf("binary operation %s requires integer operands", instruction.Token))
			}
			if !right.IsConst() && isSigned(right.Type) {
				return reject(rejectImplementation, "runtime shift counts must be unsigned")
			}
		} else if !types.Identical(types.Unalias(left.Type), types.Unalias(right.Type)) && !types.AssignableTo(right.Type, left.Type) {
			return reject(rejectImplementation, fmt.Sprintf("binary operation %s has incompatible operands", instruction.Token))
		}
		if isComplex(instruction.Type) {
			if !isComplex(left.Type) || !isComplex(right.Type) ||
				!types.Identical(types.Unalias(left.Type), types.Unalias(right.Type)) ||
				!types.Identical(types.Unalias(left.Type), types.Unalias(instruction.Type)) ||
				instruction.Token != token.ADD && instruction.Token != token.SUB && instruction.Token != token.MUL && instruction.Token != token.QUO {
				return reject(rejectImplementation, fmt.Sprintf("complex operation %s is not supported", instruction.Token))
			}
		} else if !isScalar(instruction.Type) && !isStringType(instruction.Type) {
			return reject(rejectImplementation, fmt.Sprintf("binary operation %s outside supported scalar values", instruction.Token))
		}
	case IROpFieldAddr:
		base := function.Value(firstValueID(instruction.Args))
		if base == nil {
			return reject(rejectProof, "field address has no IR base value")
		}
		if pointer, ok := analysis.PointerAtIR(base, instruction); ok && pointer.Kind == pointerKernel {
			if !pointer.Trusted {
				return reject(rejectProof, "kernel projection field requires a trusted, non-nil borrowed reference")
			}
			if !valueIRKnownNonNil(analysis, base, instruction) {
				return reject(rejectProof, "kernel field access requires a non-nil borrowed reference")
			}
			if _, planned := analysis.KernelFieldsIR[instruction]; !planned {
				if _, err := planKernelFieldAccessIR(instruction, pointer.Kernel, packagePath); err != nil {
					return wrapSemanticError(fset, instruction.Position, rejectImplementation, err)
				}
			}
			if !coreEnabled && !(pointer.Kernel == &registersProjection && (contract.Context == "Probe" || contract.Context == "RetProbe")) {
				return reject(rejectTarget, "kernel field access requires CompileObject with CompileOptions.EnableCORE")
			}
			return nil
		}
		if _, _, isROStructPtr := mir.RodataStructPtrGlobalForValue(function, base, analysis.Globals); isROStructPtr {
			return nil
		}
		if _, ok := types.Unalias(base.Type).Underlying().(*types.Pointer); !ok {
			return reject(rejectImplementation, "field access requires a pointer to a local struct")
		}
	case IROpField:
		base := function.Value(firstValueID(instruction.Args))
		if base == nil {
			return reject(rejectProof, "field value has no IR base value")
		}
		structure, ok := types.Unalias(base.Type).Underlying().(*types.Struct)
		if !ok || instruction.FieldIdx < 0 || instruction.FieldIdx >= structure.NumFields() {
			return reject(rejectImplementation, "field value requires a supported struct")
		}
		fieldType := structure.Field(instruction.FieldIdx).Type()
		if !isScalar(fieldType) && !isAggregateType(fieldType) {
			return reject(rejectImplementation, "struct field has no supported value representation")
		}
	case IROpIndexAddr:
		if len(instruction.Args) == 2 {
			base := function.Value(instruction.Args[0])
			if base != nil && isProgramArrayType(base.Type, packagePath) &&
				!programArrayElementUsesValidIR(function, instruction.ID, packagePath) {
				return reject(rejectProof, "ProgramArray elements may only be compared with nil or invoked directly")
			}
		}
		if !analysis.IndexProofsIR[instruction] {
			if _, reachable := analysis.StateBeforeIR[instruction]; !reachable {
				return nil
			}
			return reject(rejectProof, semanticIndexBoundsDiagnosticIR(function, instruction, analysis))
		}
		if len(instruction.Args) != 2 {
			return reject(rejectImplementation, "index address has an invalid IR operand list")
		}
		base, index := function.Value(instruction.Args[0]), function.Value(instruction.Args[1])
		if base == nil || index == nil || !isInteger(index.Type) {
			return reject(rejectImplementation, "index address requires a supported array or slice and integer index")
		}
	case IROpIndex:
		if len(instruction.Args) == 2 {
			base := function.Value(instruction.Args[0])
			if base != nil && isProgramArrayType(base.Type, packagePath) &&
				!programArrayElementUsesValidIR(function, instruction.ID, packagePath) {
				return reject(rejectProof, "ProgramArray elements may only be compared with nil or invoked directly")
			}
		}
		if !analysis.IndexValueProofsIR[instruction] && !semanticExactStringIndexProvenIR(function, instruction, analysis) {
			if _, reachable := analysis.StateBeforeIR[instruction]; !reachable {
				return nil
			}
			return reject(rejectProof, semanticIndexBoundsDiagnosticIR(function, instruction, analysis))
		}
		if len(instruction.Args) != 2 {
			return reject(rejectImplementation, "index has an invalid IR operand list")
		}
		base, index := function.Value(instruction.Args[0]), function.Value(instruction.Args[1])
		if base == nil || index == nil || !isInteger(index.Type) || !isScalar(instruction.Type) && !isAggregateType(instruction.Type) {
			return reject(rejectImplementation, "index requires a supported array, slice, or string value and integer index")
		}
	case IROpSlice:
		if isStringType(function.Value(firstValueID(instruction.Args)).Type) {
			if !stringSliceBoundsWithAnalysis(instruction, analysis) {
				return reject(rejectProof, "string slice bounds must be statically valid or preserve the complete runtime string")
			}
			return nil
		}
		if _, packet := packetViewForIR(analysis, instruction.ID); packet {
			return nil
		}
		if _, _, isROSlice := mir.RodataSliceGlobalForValue(function, function.Value(instruction.ID), analysis.Globals); isROSlice {
			return nil
		}
		if _, bounded := analysis.DynamicSliceBoundsIR[instruction]; !bounded {
			if _, bounded = dynamicSliceProofForValueIR(function.Value(instruction.ID), analysis); !bounded {
				if _, bounded = boundedSliceLengthIR(function.Value(instruction.ID), analysis, make(map[*ValueIR]bool)); !bounded {
					return reject(rejectProof, "slice bounds and fixed backing storage must be statically representable or proven safe")
				}
			}
		}
	case IROpMakeSlice:
		if _, ok := analysis.MakeSliceBoundsIR[instruction]; !ok {
			if _, proven := dynamicMakeSliceProofIR(function.Value(instruction.ID), analysis); !proven {
				return reject(rejectProof, "slice allocation requires a nonnegative length and statically proven capacity within the eBPF stack budget")
			}
		}
	case IROpMakeMap:
		if goMaps == nil {
			return reject(rejectProof, "native map has no finite local table plan")
		}
		if !goMaps.HasInstance(instruction) {
			return reject(rejectProof, "native map has no finite local table plan")
		}
	case IROpMapUpdate, IROpLookup:
		if instruction.Operation == IROpLookup {
			if _, _, isROStringMap := mir.RodataStringMapForLookup(function, instruction, analysis.Globals); isROStringMap {
				return nil
			}
		}
		if goMaps == nil {
			return reject(rejectProof, "native map operation has no finite local table plan")
		}
		if goMaps.IsNilLookup(instruction) {
			return nil
		}
		if !goMaps.HasInstance(instruction) {
			return reject(rejectProof, "native map operation has no finite local table plan")
		}
	case IROpRange:
		if len(instruction.Args) == 0 {
			return reject(rejectImplementation, "range iteration has no IR source")
		}
		source := function.Value(instruction.Args[0])
		if source == nil {
			return reject(rejectProof, "range iteration has an invalid IR source")
		}
		switch valueType := types.Unalias(source.Type).Underlying().(type) {
		case *types.Chan:
			return reject(rejectRuntime, "channel range requires blocking receive and close semantics")
		case *types.Map:
			if goMaps == nil {
				return reject(rejectProof, "map range requires one local finite map identity and a bounded table plan")
			}
			if !goMaps.HasInstance(instruction) {
				return reject(rejectProof, "map range requires one local finite map identity and a bounded table plan")
			}
		case *types.Basic:
			if valueType.Kind() == types.String || valueType.Kind() == types.UntypedString {
				if _, bounded := boundedStringLengthIR(source, analysis, make(map[*ValueIR]bool)); !bounded {
					return reject(rejectProof, "string range requires a statically proven byte-length bound")
				}
			}
		default:
			return reject(rejectImplementation, "range iteration")
		}
	case IROpNext:
		if instruction.IsString {
			return nil
		}
		if goMaps == nil {
			return reject(rejectRuntime, "map iterator has no compiler-proven finite iteration plan")
		}
		if !goMaps.HasInstance(instruction) {
			return reject(rejectRuntime, "map iterator has no compiler-proven finite iteration plan")
		}
	case IROpMakeChan:
		if channels == nil || channels.ByLocalIR[instruction] == nil {
			return reject(rejectProof, "channel allocation must be a static package-level channel or a proven local make chan used by nonblocking select")
		}
	case IROpGo:
		if async == nil || async.ByLaunchIR[instruction] == nil {
			return reject(rejectRuntime, "go requires a planned asynchronous launch")
		}
	case IROpDefer:
		deferred, ok := semanticDeferredCallsForAnalysisIR(function, analysis)
		if !ok || !containsInstructionIR(deferred, instruction) {
			return reject(rejectRuntime, "defer requires Go panic and recovery semantics")
		}
		return validateSemanticCallIR(module, function, instruction, resources, packagePath, functions, fset, contract, coreEnabled, localTypeIDEnabled, analysis, async, channels, goMaps, functionPlan, inWQ, target)
	case IROpPanic:
		if !rangeFuncProtocolPanicProvenIR(instruction, analysis.FunctionParameterIR) &&
			!panicIsStaticallyUnreachableIR(function, instruction, analysis) &&
			!isSentinelErrorPanicIR(function, instruction, packagePath) {
			plan, supported := planExplicitPanicRecoveryIR(function, function.Blocks)
			if !supported || plan.Panic != instruction {
				return reject(rejectRuntime, "panic requires Go panic and recovery semantics")
			}
		}
	case IROpCall:
		return validateSemanticCallIR(module, function, instruction, resources, packagePath, functions, fset, contract, coreEnabled, localTypeIDEnabled, analysis, async, channels, goMaps, functionPlan, inWQ, target)
	case IROpSelect:
		if instruction.Select == nil || instruction.Select.Blocking || channels == nil {
			return reject(rejectProof, "select has no supported nonblocking IR plan")
		}
		if _, planned := channels.SelectsIR[instruction]; !planned {
			return reject(rejectProof, "select has no supported nonblocking IR plan")
		}
	case IROpRunDefers:
		if _, ok := semanticDeferredCallsForAnalysisIR(function, analysis); !ok {
			return reject(rejectRuntime, "defer requires a statically ordered normal-return path")
		}
	case IROpReturn:
		if function.Signature == nil || len(instruction.Args) != function.Signature.Results().Len() {
			return reject(rejectProof, "return values do not match the FunctionIR signature")
		}
		for index, id := range instruction.Args {
			value := function.Value(id)
			if value == nil || (!types.AssignableTo(value.Type, function.Signature.Results().At(index).Type()) &&
				!mir.SameHydratedType(value.Type, function.Signature.Results().At(index).Type(), make(map[[2]types.Type]bool))) {
				return reject(rejectProof, "return value does not match the FunctionIR signature")
			}
		}
	case IROpPhi:
		if semanticMixedKernelProjectionPhiIR(function, instruction, analysis, packagePath) {
			return reject(rejectProof, "Phi value has no supported scalar representation")
		}
		if _, slice := types.Unalias(instruction.Type).Underlying().(*types.Slice); slice {
			if v := function.Value(instruction.ID); v != nil && len(v.Users) == 0 {
				return nil
			}
			if _, fixed := analysis.DynamicPhiSlicesIR[instruction]; !fixed {
				proof, proven := semanticStaticSlicePhiProofIR(function, instruction, analysis, make(map[*InstructionIR]bool))
				if !proven {
					proof, proven = mergeDynamicSlicePhiProofIR(function.Value(instruction.ID), analysis, make(map[ValueID]bool))
				}
				if proven {
					analysis.DynamicPhiSlicesIR[instruction] = proof
				}
				if !proven {
					return reject(rejectProof, "slice phi requires one fixed backing across all incoming edges")
				}
			}
		}
	case IROpMakeClosure:
		if len(instruction.Args) == 0 {
			return reject(rejectProof, "closure has no statically known function target")
		}
		value := function.Value(instruction.Args[0])
		if value == nil || value.Callee == nil {
			closure := function.Value(instruction.ID)
			if closure != nil && (len(closure.Users) == 0 || functionHasKernelSeqInvocationIR(function, packagePath)) {
				// The compiler may retain a MakeClosure for an expression that
				// Go specifies is unevaluated, such as an unsafe.Alignof operand,
				// or for a kernel iter.Seq range body lowered directly.
				return nil
			}
			return reject(rejectProof, "closure has no statically known function target")
		}
		if len(instruction.Args)-1 != len(value.Callee.FreeVars) {
			return reject(rejectProof, "closure capture count differs from its FunctionIR target")
		}
		for index, bindingID := range instruction.Args[1:] {
			binding := function.Value(bindingID)
			freevar := value.Callee.Value(value.Callee.FreeVars[index])
			if binding == nil || freevar == nil || !types.AssignableTo(binding.Type, freevar.Type) {
				return reject(rejectProof, "closure capture does not match its FunctionIR target")
			}
			if pointer, ok := types.Unalias(freevar.Type).Underlying().(*types.Pointer); ok &&
				!analysis.HasStackPointerIR(binding, instruction, analysis.Sizes.Sizeof(pointer.Elem())) {
				return reject(rejectProof, "closure capture does not have proven local stack storage")
			}
		}
	case IROpMakeInterface:
		if v := function.Value(instruction.ID); v != nil && len(v.Users) == 0 {
			return nil
		}
		if isErrorType(instruction.Type) || supportedStaticInterfaceValueIR(function, instruction) ||
			staticInterfaceValueHasPlannedAssertionIR(function, instruction) ||
			semanticInterfaceValueHasRuntimeOperationIR(module, function, instruction) ||
			semanticInterfaceValueHasResolvedCallTargetsIR(module, function, instruction) ||
			semanticExplicitPanicInterfaceArgumentIR(function, instruction) ||
			isRangeFuncProtocolPanicArgumentIR(function.Value(instruction.ID), analysis.FunctionParameterIR) ||
			isUnreachablePanicArgumentIR(function, function.Value(instruction.ID), analysis) ||
			isSentinelErrorPanicArgValueIR(function, function.Value(instruction.ID), packagePath) {
			return nil
		}
		if module != nil && module.Entry != nil && function.PkgPath != module.Entry.PkgPath &&
			len(instruction.Args) == 1 && mir.IsInterfaceType(instruction.Type) {
			if concrete := function.Value(instruction.Args[0]); concrete != nil && concrete.Type != nil {
				if _, known := closedWorldTypeIDIR(module, concrete.Type); known {
					return nil
				}
			}
		}
		concreteType := "<missing>"
		if len(instruction.Args) != 0 {
			if concrete := function.Value(instruction.Args[0]); concrete != nil && concrete.Type != nil {
				concreteType = types.TypeString(concrete.Type, nil)
			}
		}
		return reject(rejectProof, fmt.Sprintf("interface value of type %s has no statically supported concrete representation", concreteType))
	case IROpTypeAssert:
		if recoverTypeAssertAlwaysFailsIR(instruction, functions) {
			return nil
		}
		if len(instruction.Args) == 0 || instruction.Asserted == nil {
			return reject(rejectImplementation, "type assertion has invalid IR operands")
		}
		if !instruction.CommaOk {
			source := function.Value(instruction.Args[0])
			if source != nil && source.Def != nil && isRecoverBuiltinCallIR(source.Def) && recoverAlwaysReturnsNilIR(source.Def, functions) {
				return reject(rejectRuntime, "single-result type assertion on recover outside a deferred function always panics")
			}
		}
		if plan, supported := planStaticTypeAssertIR(instruction); supported {
			if instruction.CommaOk || plan.AlwaysSucceeds() {
				return nil
			}
			return reject(rejectRuntime, "type assertion may panic and requires Go panic/recovery semantics")
		}
		source := function.Value(instruction.Args[0])
		if source == nil || source.Def == nil || source.Def.Operation != IROpMakeInterface || len(source.Def.Args) != 1 {
			return reject(rejectRuntime, "dynamic interface operation requires Go runtime type semantics")
		}
		concrete := function.Value(source.Def.Args[0])
		assertedIface, isIface := instruction.Asserted.Underlying().(*types.Interface)
		if concrete == nil || !types.AssignableTo(concrete.Type, instruction.Asserted) &&
			!(isIface && types.Implements(concrete.Type, assertedIface)) {
			if instruction.CommaOk {
				return reject(rejectRuntime, "dynamic interface operation requires Go runtime type semantics")
			}
			return reject(rejectRuntime, "type assertion may panic and requires Go panic/recovery semantics")
		}
	case IROpChangeType, IROpConvert, IROpMultiConvert:
		if len(instruction.Args) == 0 {
			return reject(rejectImplementation, "conversion has no IR source value")
		}
		source := function.Value(instruction.Args[0])
		if semanticStringConversionIR(instruction, source, analysis) {
			return nil
		}
		if instruction.Operation == IROpChangeType && source != nil && isSliceType(source.Type) &&
			types.Identical(types.Unalias(source.Type).Underlying(), types.Unalias(instruction.Type).Underlying()) {
			return nil
		}
		if source == nil || !types.ConvertibleTo(source.Type, instruction.Type) ||
			!isScalar(source.Type) && !isAggregateType(source.Type) && !isStringType(source.Type) &&
				(instruction.Operation == IROpMultiConvert || !isStaticFunctionValueConversionIR(source, instruction.Type)) {
			if source != nil && isUnsafePointerType(instruction.Type) && isInteger(source.Type) {
				if c, ok := constantInt64IR(function, source.ID); ok && c == 0 {
					return nil
				}
				return reject(rejectProof, "uintptr to unsafe.Pointer conversion is rejected unless constant 0")
			}
			if source != nil && isUnsafePointerType(source.Type) && isInteger(instruction.Type) {
				return nil
			}
			if source != nil && semanticUnsafePointerConversionIR(source.Type, instruction.Type) {
				accessType := source.Type
				if isUnsafePointerType(accessType) {
					accessType = instruction.Type
				}
				accessSize := int64(0)
				if pointer, ok := types.Unalias(accessType).Underlying().(*types.Pointer); ok && analysis.Sizes != nil {
					accessSize = typeSizeof(pointer.Elem(), analysis.Sizes)
				}
				prov := provenanceForValueIR(source, instruction, analysis)
				if prov.Region == regionPacket {
					if ptr, ok := types.Unalias(instruction.Type).Underlying().(*types.Pointer); ok {
						if err := mir.ValidateHostLayoutBoundary(ptr.Elem()); err != nil {
							return reject(rejectProof, err.Error())
						}
					}
					return nil
				}
				if prov.Region == regionNull {
					return nil
				}
				if mir.CanReadProvenance(prov, accessSize) {
					return nil
				}
				if ptr, ok := analysis.PointerAtIR(source, instruction); ok && ptr.Kind == pointerKernel && ptr.Kernel != nil && ptr.Kernel.Root != nil {
					if isUnsafePointerType(instruction.Type) {
						val := function.Value(instruction.ID)
						allCast := val != nil && len(val.Users) > 0
						for _, user := range val.Users {
							if user == nil || user.Operation != IROpConvert || len(user.Args) != 1 || user.Args[0] != instruction.ID {
								allCast = false
								break
							}
							if rootName, ok := kernelTypeRootName(user.Type, packagePath); !ok || rootName != ptr.Kernel.Root.Name {
								allCast = false
								break
							}
						}
						if allCast {
							return nil
						}
					} else if isUnsafePointerType(source.Type) {
						if rootName, ok := kernelTypeRootName(instruction.Type, packagePath); ok && rootName == ptr.Kernel.Root.Name {
							return nil
						}
					}
				}
				if accessSize <= 0 || !analysis.HasStackPointerIR(source, instruction, accessSize) {
					return reject(rejectProof, "unsafe.Pointer conversion requires a proven local stack pointer")
				}
				return nil
			}
			return reject(rejectImplementation, "conversion is outside the supported scalar and aggregate subset")
		}
	case IROpChangeInterface:
		if semanticInterfaceConversionHasStaticRepresentationIR(module, function, instruction) ||
			isSentinelErrorPanicArgValueIR(function, function.Value(instruction.ID), packagePath) {
			return nil
		}
		return reject(rejectRuntime, "dynamic interface operation requires Go runtime type semantics")
	case IROpTypeSwitch:
		if semanticTypeSwitchHasStaticRepresentationIR(module, function, instruction) {
			return nil
		}
		return reject(rejectRuntime, "dynamic interface operation requires Go runtime type semantics")
	case IROpSliceToArrayPointer:
		if len(instruction.Args) == 0 {
			return reject(rejectImplementation, "slice-to-array-pointer conversion has no source")
		}
		source := function.Value(instruction.Args[0])
		pointer, ok := types.Unalias(instruction.Type).Underlying().(*types.Pointer)
		array, arrayOK := types.Unalias(pointer.Elem()).Underlying().(*types.Array)
		if source == nil || !ok || !arrayOK {
			return reject(rejectImplementation, "slice-to-array-pointer conversion has unsupported types")
		}
		length, bounded := boundedSliceLengthIR(source, analysis, make(map[*ValueIR]bool))
		if (!bounded || length < array.Len()) && !dominatingSliceLengthAtLeastIR(function, source.ID, instruction, array.Len(), analysis) {
			return reject(rejectProof, "slice-to-array-pointer conversion may panic because the slice length is not proven")
		}
	case IROpExtract:
		if len(instruction.Args) == 1 {
			if tuple := function.Value(instruction.Args[0]); tuple != nil && tuple.Def != nil {
				if tuple.Def.Operation == IROpLookup && tuple.Def.CommaOk {
					if _, _, isROStringMap := mir.RodataStringMapForLookup(function, tuple.Def, analysis.Globals); isROStringMap {
						return nil
					}
				}
				if tuple.Def.Operation == IROpCall && analysis != nil && analysis.Globals != nil {
					if _, info, isFoldedOnceVal := mir.FoldedOnceValueCallForInst(function, tuple.Def, analysis.Globals); isFoldedOnceVal &&
						instruction.FieldIdx >= 0 && instruction.FieldIdx < len(info.Results) {
						return nil
					}
				}
			}
		}
		if !validTupleExtractIR(function, instruction, functions, channels, goMaps) {
			return reject(rejectImplementation, "tuple extraction is supported only for a validated operation with a compiler plan")
		}
	case IROpIf:
		if len(instruction.Args) != 1 {
			return reject(rejectImplementation, "branch has an invalid IR condition")
		}
		condition := function.Value(instruction.Args[0])
		if condition == nil || !isBool(condition.Type) {
			return reject(rejectImplementation, "branch condition must be boolean")
		}
	case IROpJump:
		if len(instruction.Targets) == 0 {
			return reject(rejectImplementation, "jump has no IR successor")
		}
	case IROpUnknown:
		return reject(rejectImplementation, "instruction has no supported MIR operation")
	}
	return nil
}

// isStaticFunctionValueConversionIR accepts only conversions of statically
// identified function values between function types with identical signatures.
// A function-typed parameter or another value whose type happens to be a
// function does not qualify.
func isStaticFunctionValueConversionIR(source *ValueIR, target types.Type) bool {
	if source == nil || source.Kind != ValFunc || source.Callee == nil || source.Type == nil || target == nil {
		return false
	}
	sourceSignature, sourceOK := types.Unalias(source.Type).Underlying().(*types.Signature)
	targetSignature, targetOK := types.Unalias(target).Underlying().(*types.Signature)
	return sourceOK && targetOK && types.Identical(sourceSignature, targetSignature) &&
		(source.Callee.Signature == nil || types.Identical(sourceSignature, source.Callee.Signature))
}

func semanticOpaqueContextCaptureAllocationIR(instruction *InstructionIR, packagePath string) bool {
	if instruction == nil || instruction.Operation != IROpAlloc || instruction.Type == nil {
		return false
	}
	if isContextPointerType(instruction.Type, packagePath) {
		return true
	}
	pointer, ok := types.Unalias(instruction.Type).Underlying().(*types.Pointer)
	if !ok {
		return false
	}
	// Capturing a context parameter can heap-promote the local slot that
	// stores the context pointer. In that case the allocation is **Context,
	// one pointer level above the context handle itself.
	if isContextPointerType(pointer.Elem(), packagePath) {
		return true
	}
	structure, ok := types.Unalias(pointer.Elem()).Underlying().(*types.Struct)
	if !ok {
		return false
	}
	for index := 0; index < structure.NumFields(); index++ {
		field := structure.Field(index)
		if field != nil {
			if isContextPointerType(field.Type(), packagePath) {
				return true
			}
			if fieldPointer, ok := types.Unalias(field.Type()).Underlying().(*types.Pointer); ok &&
				isContextPointerType(fieldPointer.Elem(), packagePath) {
				return true
			}
		}
	}
	return false
}

func semanticStringConversionIR(conversion *InstructionIR, source *ValueIR, analysis *functionAnalysis) bool {
	if conversion == nil || conversion.Operation != IROpConvert || source == nil || source.Type == nil || conversion.Type == nil ||
		!types.ConvertibleTo(source.Type, conversion.Type) {
		return false
	}
	if isStringType(conversion.Type) {
		if isInteger(source.Type) {
			return true
		}
		if isByteSliceType(source.Type) {
			_, bounded := boundedSliceLengthIR(source, analysis, make(map[*ValueIR]bool))
			return bounded && byteSliceBackingIsProven(source, analysis)
		}
	}
	if isByteSliceType(conversion.Type) && isStringType(source.Type) {
		_, bounded := boundedStringLengthIR(source, analysis, make(map[*ValueIR]bool))
		return bounded
	}
	return false
}

func semanticExactStringIndexProvenIR(function *FunctionIR, index *InstructionIR, analysis *functionAnalysis) bool {
	if function == nil || index == nil || index.Operation != IROpIndex || len(index.Args) != 2 {
		return false
	}
	base, subscript := function.Value(index.Args[0]), function.Value(index.Args[1])
	if base == nil || subscript == nil || !isStringType(base.Type) {
		return false
	}
	length, exact := exactStringLength(base)
	if !exact {
		return false
	}
	if position, constant := constantInt64ValueIR(subscript); constant {
		return position >= 0 && position < length
	}
	if analysis != nil {
		bounds := analysis.RangeBeforeIR(index, subscript.ID)
		if bounds.IsNonNeg() && bounds.IsInt64() && bounds.Max < length {
			return true
		}
	}
	return false
}

// isSentinelErrorPanicIR reports whether inst is a non-recovering panic whose
// payload is an immutable package-level sentinel error (such as divideError /
// overflowError precondition traps), lowered safely to the eBPF abort exit.
func isSentinelErrorPanicIR(fn *FunctionIR, inst *InstructionIR, packagePath string) bool {
	if fn == nil || inst == nil || inst.Operation != IROpPanic || len(inst.Args) != 1 || fn.Recover != nil {
		return false
	}
	arg := fn.Value(inst.Args[0])
	if arg == nil {
		return false
	}
	if arg.Def != nil && (arg.Def.Operation == IROpMakeInterface || arg.Def.Operation == IROpChangeInterface) && len(arg.Def.Args) == 1 {
		arg = fn.Value(arg.Def.Args[0])
	}
	if arg == nil {
		return false
	}
	if arg.Def != nil && arg.Def.Operation == IROpUnOp && arg.Def.Token == token.MUL && len(arg.Def.Args) == 1 {
		if op := fn.Value(arg.Def.Args[0]); op != nil && op.Kind == ValGlobal && op.Global != nil {
			_, ok := SentinelErrorCodeIR(op.Global, packagePath)
			return ok
		}
	}
	// Accept constant named types implementing Go's error interface (e.g. math/bits errorString).
	if arg.IsConst() {
		if errObj := types.Universe.Lookup("error"); errObj != nil {
			if errIface, ok := errObj.Type().Underlying().(*types.Interface); ok && types.Implements(arg.Type, errIface) {
				return true
			}
		}
		// Accept non-recovering constant-string precondition traps (e.g. invalid base)
		// when the function has no defers, has at least one normal return path,
		// and the panic is guarded by a scalar comparison (not a callback/yield).
		if isStringType(arg.Type) && functionHasNormalReturnWithoutDeferIR(fn) && panicGuardedByPureComparisonIR(fn, inst) {
			return true
		}
	}
	return false
}

func panicGuardedByPureComparisonIR(fn *FunctionIR, inst *InstructionIR) bool {
	if fn == nil || inst == nil || inst.Block == nil {
		return false
	}
	// Walk immediate dominators looking for a branching IROpIf whose condition
	// is a pure scalar comparison (IROpBinOp), excluding callback/yield results.
	for cur := inst.Block; cur != nil && cur.Idom != nil; cur = cur.Idom {
		dom := cur.Idom
		if len(dom.Instructions) == 0 {
			continue
		}
		term := dom.Instructions[len(dom.Instructions)-1]
		if term == nil || term.Operation != IROpIf || len(term.Args) != 1 {
			continue
		}
		cond := fn.Value(term.Args[0])
		if cond != nil && cond.Def != nil && cond.Def.Operation == IROpBinOp {
			return true
		}
		return false
	}
	return false
}

func functionHasNormalReturnWithoutDeferIR(fn *FunctionIR) bool {
	if fn == nil || fn.Recover != nil {
		return false
	}
	hasReturn := false
	for _, b := range fn.Blocks {
		if b == nil {
			continue
		}
		for _, inst := range b.Instructions {
			if inst == nil {
				continue
			}
			switch inst.Operation {
			case IROpDefer, IROpRunDefers:
				return false
			case IROpReturn:
				hasReturn = true
			}
		}
	}
	return hasReturn
}

func isSentinelErrorPanicArgValueIR(fn *FunctionIR, value *ValueIR, packagePath string) bool {
	if fn == nil || value == nil || len(value.Users) == 0 {
		return false
	}
	for _, user := range value.Users {
		if user == nil || user.Operation != IROpPanic || !isSentinelErrorPanicIR(fn, user, packagePath) {
			return false
		}
	}
	return true
}

func isUnreachablePanicArgumentIR(fn *FunctionIR, value *ValueIR, analysis *functionAnalysis) bool {
	if fn == nil || value == nil || len(value.Users) == 0 || analysis == nil {
		return false
	}
	for _, user := range value.Users {
		if user == nil || user.Operation != IROpPanic || !panicIsStaticallyUnreachableIR(fn, user, analysis) {
			return false
		}
	}
	return true
}

func panicIsStaticallyUnreachableIR(fn *FunctionIR, inst *InstructionIR, analysis *functionAnalysis) bool {
	if fn == nil || inst == nil || inst.Block == nil || analysis == nil {
		return false
	}
	for cur := inst.Block; cur != nil && cur.Idom != nil; cur = cur.Idom {
		dom := cur.Idom
		if len(dom.Instructions) == 0 || len(cur.Predecessors) != 1 || cur.Predecessors[0] != dom {
			continue
		}
		term := dom.Instructions[len(dom.Instructions)-1]
		if term == nil || term.Operation != IROpIf || len(term.Args) != 1 || len(term.Targets) != 2 {
			continue
		}
		cond := fn.Value(term.Args[0])
		if cond == nil || cond.Def == nil || cond.Def.Operation != IROpBinOp || len(cond.Def.Args) != 2 {
			continue
		}
		state, ok := analysis.StateBeforeIR[term]
		if !ok {
			continue
		}
		lhs := rangeOfValueIR(fn, cond.Def.Args[0], state)
		rhs := rangeOfValueIR(fn, cond.Def.Args[1], state)
		if !lhs.Valid || !rhs.Valid {
			continue
		}
		var alwaysTrue, alwaysFalse bool
		switch cond.Def.Token {
		case token.LSS:
			alwaysTrue = lhs.CmpMaxToMin(rhs) < 0
			alwaysFalse = lhs.CmpMinToMax(rhs) >= 0
		case token.LEQ:
			alwaysTrue = lhs.CmpMaxToMin(rhs) <= 0
			alwaysFalse = lhs.CmpMinToMax(rhs) > 0
		case token.GTR:
			alwaysTrue = lhs.CmpMinToMax(rhs) > 0
			alwaysFalse = lhs.CmpMaxToMin(rhs) <= 0
		case token.GEQ:
			alwaysTrue = lhs.CmpMinToMax(rhs) >= 0
			alwaysFalse = lhs.CmpMaxToMin(rhs) < 0
		case token.EQL:
			alwaysTrue = lhs.IsExact() && rhs.IsExact() && lhs.CmpMin(rhs) == 0
			alwaysFalse = lhs.CmpMaxToMin(rhs) < 0 || lhs.CmpMinToMax(rhs) > 0
		case token.NEQ:
			alwaysTrue = lhs.CmpMaxToMin(rhs) < 0 || lhs.CmpMinToMax(rhs) > 0
			alwaysFalse = lhs.IsExact() && rhs.IsExact() && lhs.CmpMin(rhs) == 0
		}
		if (term.Targets[0] == cur && alwaysFalse) || (term.Targets[1] == cur && alwaysTrue) {
			return true
		}
	}
	return false
}

func semanticIndexBoundsDiagnosticIR(function *FunctionIR, instruction *InstructionIR, analysis *functionAnalysis) string {
	if function == nil || instruction == nil || len(instruction.Args) < 2 {
		return "dynamic array or slice index range unknown; add an explicit bounds check"
	}
	base, index := function.Value(instruction.Args[0]), function.Value(instruction.Args[1])
	if base != nil && isStringType(base.Type) {
		return "string byte index is not proven within the runtime byte length; add an explicit bounds check"
	}
	if base != nil {
		if _, slice := types.Unalias(base.Type).Underlying().(*types.Slice); slice {
			return "slice index is not proven below its runtime length; add an explicit bounds check"
		}
	}
	if index == nil {
		return "dynamic array or slice index range unknown; add an explicit bounds check"
	}
	bounds, proven := integerRange{}, false
	if analysis != nil {
		bounds, proven = analysis.IndexRangesIR[instruction]
		if !proven {
			if state, ok := analysis.StateBeforeIR[instruction]; ok {
				bounds = rangeOfValueIR(function, index.ID, state)
				proven = true
			}
		}
	}
	description := "unknown"
	if proven && index.Type != nil {
		description = indexRangeDescription(bounds, index.Type)
	}
	return fmt.Sprintf("dynamic array or slice index range %s is not proven within its backing; add an explicit bounds check", description)
}

func validateSemanticAppendCallIR(instruction *InstructionIR, analysis *functionAnalysis) error {
	if instruction == nil || instruction.Operation != IROpCall || instruction.Call == nil ||
		instruction.Call.Builtin != "append" || instruction.Block == nil || instruction.Block.Function == nil || len(instruction.Call.Args) == 0 {
		return FormatError("built-in append has invalid MIR operands")
	}
	function := instruction.Block.Function
	base := function.Value(instruction.Call.Args[0])
	result := function.Value(instruction.ID)
	if base == nil || result == nil {
		return FormatError("built-in append has missing MIR slice values")
	}
	baseSlice, baseIsSlice := types.Unalias(base.Type).Underlying().(*types.Slice)
	resultSlice, resultIsSlice := types.Unalias(result.Type).Underlying().(*types.Slice)
	if !baseIsSlice || !resultIsSlice || !types.Identical(types.Unalias(baseSlice.Elem()), types.Unalias(resultSlice.Elem())) ||
		(!isScalar(baseSlice.Elem()) && !isScratchpadSliceElementType(baseSlice.Elem())) {
		return FormatError("built-in append requires a supported scalar slice element type")
	}
	if analysis != nil {
		if _, ok := analysis.DynamicAppendBoundsIR[instruction]; ok {
			return nil
		}
	}
	proof, proven := dynamicSliceProofForValueIR(result, analysis)
	if !proven || proof.Backing == NoValue || proof.Element == nil ||
		!types.Identical(types.Unalias(proof.Element), types.Unalias(baseSlice.Elem())) || !proof.Length.Valid ||
		!proof.Capacity.Valid || proof.Length.CmpMaxToMin(proof.Capacity) > 0 {
		return FormatError("built-in append requires fixed backing storage with a statically proven no-growth result")
	}
	return nil
}

func semanticMutableByteSliceElementIR(function *FunctionIR, address *ValueIR, analysis *functionAnalysis) bool {
	if function == nil || address == nil || address.Kind != ValInstr || address.Def == nil ||
		address.Def.Operation != IROpIndexAddr || len(address.Def.Args) != 2 || analysis == nil || !analysis.IndexProofsIR[address.Def] {
		return false
	}
	base := function.Value(address.Def.Args[0])
	if base == nil {
		return false
	}
	if _, _, isROSlice := mir.RodataSliceGlobalForValue(function, base, analysis.Globals); isROSlice {
		return false
	}
	if isByteSliceType(base.Type) && byteSliceBackingIsProven(base, analysis) {
		return true
	}
	if isSliceType(base.Type) {
		if proof, ok := dynamicSliceProofForValueIR(base, analysis); ok && proof.Backing != NoValue && proof.CapacityUpper > 0 {
			return true
		}
		if base.Kind == ValParam {
			if proof, ok := analysis.ParameterSliceProofsIR[base]; ok && proof.CapacityUpper > 0 {
				return true
			}
		}
	}
	if ptr, ok := types.Unalias(base.Type).Underlying().(*types.Pointer); ok {
		if arr, ok := types.Unalias(ptr.Elem()).Underlying().(*types.Array); ok && arr.Len() > 0 {
			if pf, known := analysis.PointerAtIR(base, address.Def); known && pf.Kind == pointerStack && !pf.Invalidated {
				return true
			}
		}
	}
	return false
}

func dominatingSliceLengthAtLeastIR(fn *FunctionIR, sliceID ValueID, at *InstructionIR, want int64, analysis *functionAnalysis) bool {
	if fn == nil || sliceID == NoValue || at == nil || at.Block == nil || want < 0 {
		return false
	}
	if want == 0 {
		return true
	}
	if analysis != nil {
		if state, ok := analysis.StateBeforeIR[at]; ok {
			if observed := observedSliceLengthAtIR(fn, sliceID, at); observed != nil {
				r := rangeOfValueIR(fn, observed.ID, state)
				if rMin, ok := r.MinInt64(); ok && rMin >= want {
					return true
				}
			}
		}
	}
	for cur := at.Block; cur != nil && cur.Idom != nil; cur = cur.Idom {
		dom := cur.Idom
		if len(dom.Instructions) == 0 || len(cur.Predecessors) != 1 || cur.Predecessors[0] != dom {
			continue
		}
		term := dom.Instructions[len(dom.Instructions)-1]
		if term == nil || term.Operation != IROpIf || len(term.Args) != 1 || len(term.Targets) != 2 {
			continue
		}
		cond := fn.Value(term.Args[0])
		if cond == nil || cond.Def == nil || cond.Def.Operation != IROpBinOp || len(cond.Def.Args) != 2 {
			continue
		}
		op := cond.Def.Token
		if cur == term.Targets[1] {
			op = inverseComparison(op)
		}
		lhsID, rhsID := cond.Def.Args[0], cond.Def.Args[1]
		lhsTarget, lhsIsLen := lenBuiltinTargetIR(fn, lhsID)
		rhsTarget, rhsIsLen := lenBuiltinTargetIR(fn, rhsID)
		var c int64
		var hasConst bool
		if lhsIsLen && lhsTarget == sliceID {
			c, hasConst = constantInt64IR(fn, rhsID)
		} else if rhsIsLen && rhsTarget == sliceID {
			op = reverseComparison(op)
			c, hasConst = constantInt64IR(fn, lhsID)
		}
		if !hasConst {
			continue
		}
		switch op {
		case token.EQL, token.GEQ:
			if c >= want {
				return true
			}
		case token.GTR:
			if c+1 >= want {
				return true
			}
		}
	}
	return false
}

func semanticCopyFromBoundedStringIR(call *InstructionIR, analysis *functionAnalysis) bool {
	if call == nil || call.Operation != IROpCall || call.Call == nil || len(call.Call.Args) != 2 ||
		analysis == nil || call.Block == nil || call.Block.Function == nil {
		return false
	}
	function := call.Block.Function
	destination, source := function.Value(call.Call.Args[0]), function.Value(call.Call.Args[1])
	if destination == nil || source == nil || !isByteSliceType(destination.Type) || !isStringType(source.Type) {
		return false
	}
	if analysis.Sizes == nil {
		return false
	}
	if _, bounded := boundedStringLengthIR(source, analysis, make(map[*ValueIR]bool)); !bounded {
		return false
	}
	layout, ok := localSliceMemoryLayoutOfIR(destination, analysis, analysis.Sizes)
	return ok && isByteType(layout.Element)
}

func semanticExplicitPanicInterfaceArgumentIR(function *FunctionIR, boxed *InstructionIR) bool {
	if function == nil || boxed == nil || boxed.Operation != IROpMakeInterface || boxed.ID == NoValue {
		return false
	}
	unwind, ok := planExplicitPanicRecoveryIR(function, function.Blocks)
	return ok && unwind.Panic != nil && unwind.Panic.Operation == IROpPanic && len(unwind.Panic.Args) == 1 && unwind.Panic.Args[0] == boxed.ID
}

// staticInterfaceValueHasPlannedAssertionIR accepts interface boxing only when
// every use is covered by an existing MIR type-assertion plan. This allows
// closed concrete sets, including sets joined through interface phis, while
// leaving open or otherwise unrepresented interface values rejected.
func staticInterfaceValueHasPlannedAssertionIR(function *FunctionIR, boxed *InstructionIR) bool {
	if function == nil || boxed == nil || boxed.Operation != IROpMakeInterface || boxed.ID == NoValue {
		return false
	}
	return staticInterfaceAssertionUsesIR(function, boxed.ID, make(map[ValueID]bool))
}

// semanticInterfaceValueHasRuntimeOperationIR lets an unsupported dynamic
// interface value reach the operation that owns its runtime-semantics error.
// It only follows interface-preserving MIR nodes and dynamic operations; other
// uses continue to fail at the boxing instruction.
func semanticInterfaceValueHasRuntimeOperationIR(module *ModuleIR, function *FunctionIR, boxed *InstructionIR) bool {
	if function == nil || boxed == nil || boxed.Operation != IROpMakeInterface || boxed.ID == NoValue {
		return false
	}
	found := false
	visiting := make(map[ValueID]bool)
	memo := make(map[ValueID]bool)
	var walk func(ValueID) bool
	walk = func(id ValueID) bool {
		if id == NoValue {
			return false
		}
		if cached, ok := memo[id]; ok {
			return cached
		}
		if visiting[id] {
			return false
		}
		value := function.Value(id)
		if value == nil || len(value.Users) == 0 {
			memo[id] = false
			return false
		}
		visiting[id] = true
		ok := true
		for _, user := range value.Users {
			if user == nil {
				ok = false
				break
			}
			switch user.Operation {
			case IROpPhi, IROpChangeInterface:
				if !mir.IsInterfaceType(user.Type) || !walk(user.ID) {
					ok = false
				}
			case IROpTypeAssert:
				if _, supported := planStaticTypeAssertIR(user); supported {
					ok = false
				} else {
					found = true
				}
			case IROpTypeSwitch:
				if semanticTypeSwitchHasStaticRepresentationIR(module, function, user) {
					ok = false
				} else {
					found = true
				}
			case IROpCall:
				call := user.Call
				if call == nil || !call.IsInvoke || call.Value != id ||
					len(call.StaticTargets) != 0 && len(call.ExternalTargets) == 0 {
					ok = false
				} else {
					found = true
				}
			default:
				ok = false
			}
			if !ok {
				break
			}
		}
		delete(visiting, id)
		memo[id] = ok
		return ok
	}
	return walk(boxed.ID) && found
}

func staticInterfaceAssertionUsesIR(fn *FunctionIR, id ValueID, _ map[ValueID]bool) bool {
	return mir.EvalValue(fn, id, false, func(v *ValueIR, rec func(ValueID) bool) bool {
		if len(v.Users) == 0 {
			return false
		}
		for _, u := range v.Users {
			if u == nil {
				return false
			}
			switch u.Operation {
			case IROpTypeAssert:
				if _, ok := planStaticTypeAssertIR(u); !ok {
					return false
				}
			case IROpPhi:
				if !mir.IsInterfaceType(u.Type) || !rec(u.ID) {
					return false
				}
			case IROpChangeInterface:
				if !rec(u.ID) {
					return false
				}
			default:
				return false
			}
		}
		return true
	})
}

func semanticInterfaceConversionHasStaticRepresentationIR(module *ModuleIR, function *FunctionIR, conversion *InstructionIR) bool {
	if conversion == nil || conversion.Operation != IROpChangeInterface || len(conversion.Args) != 1 || !mir.IsInterfaceType(conversion.Type) {
		return false
	}
	concreteTypes, ok := semanticStaticInterfaceConcreteTypesIR(module, function, conversion.Args[0], make(map[ValueID]bool))
	if !ok || len(concreteTypes) == 0 {
		return false
	}
	target, ok := types.Unalias(conversion.Type).Underlying().(*types.Interface)
	if !ok {
		return false
	}
	for _, concrete := range concreteTypes {
		if !types.Implements(concrete, target) {
			return false
		}
	}
	return true
}

func semanticTypeSwitchHasStaticRepresentationIR(module *ModuleIR, function *FunctionIR, typeSwitch *InstructionIR) bool {
	if typeSwitch == nil || typeSwitch.Operation != IROpTypeSwitch || len(typeSwitch.Args) != 1 {
		return false
	}
	concreteTypes, ok := semanticStaticInterfaceConcreteTypesIR(module, function, typeSwitch.Args[0], make(map[ValueID]bool))
	return ok && len(concreteTypes) != 0
}

type interfaceTypesResult struct {
	types []types.Type
	ok    bool
}

func semanticStaticInterfaceConcreteTypesIR(module *ModuleIR, fn *FunctionIR, id ValueID, _ map[ValueID]bool) ([]types.Type, bool) {
	if module == nil {
		return nil, false
	}
	r := mir.EvalValue(fn, id, interfaceTypesResult{}, func(v *ValueIR, rec func(ValueID) interfaceTypesResult) interfaceTypesResult {
		if c := module.InterfaceParamIR[v]; c != nil {
			return interfaceTypesResult{[]types.Type{c}, supportedInterfaceConcreteValue(c)}
		}
		if v.Kind != ValInstr || v.Def == nil {
			return interfaceTypesResult{}
		}
		switch d := v.Def; d.Operation {
		case IROpMakeInterface:
			if len(d.Args) == 1 {
				if c := fn.Value(d.Args[0]); c != nil && supportedInterfaceConcreteValue(c.Type) {
					return interfaceTypesResult{[]types.Type{c.Type}, true}
				}
			}
		case IROpPhi:
			if !mir.IsInterfaceType(v.Type) || len(d.PhiEdges) == 0 {
				return interfaceTypesResult{}
			}
			var out []types.Type
			for _, e := range d.PhiEdges {
				sub := rec(e.Value)
				if !sub.ok {
					return interfaceTypesResult{}
				}
				for _, c := range sub.types {
					if !mir.ContainsIdenticalType(out, c) {
						out = append(out, c)
					}
				}
			}
			return interfaceTypesResult{out, len(out) != 0}
		case IROpChangeInterface:
			if len(d.Args) == 1 {
				return rec(d.Args[0])
			}
		}
		return interfaceTypesResult{}
	})
	return r.types, r.ok
}

type interfaceValuesResult struct {
	values []*ValueIR
	ok     bool
}

func semanticStaticInterfaceConcreteValuesIR(fn *FunctionIR, id ValueID, _ map[ValueID]bool) ([]*ValueIR, bool) {
	r := mir.EvalValue(fn, id, interfaceValuesResult{}, func(v *ValueIR, rec func(ValueID) interfaceValuesResult) interfaceValuesResult {
		if v.Def == nil {
			return interfaceValuesResult{}
		}
		switch d := v.Def; d.Operation {
		case IROpMakeInterface:
			if len(d.Args) == 1 {
				c := fn.Value(d.Args[0])
				return interfaceValuesResult{[]*ValueIR{c}, c != nil && supportedInterfaceConcreteValue(c.Type)}
			}
		case IROpPhi:
			if !mir.IsInterfaceType(v.Type) || len(d.PhiEdges) == 0 {
				return interfaceValuesResult{}
			}
			var out []*ValueIR
			seen := make(map[ValueID]bool)
			for _, e := range d.PhiEdges {
				sub := rec(e.Value)
				if !sub.ok {
					return interfaceValuesResult{}
				}
				for _, c := range sub.values {
					if c != nil && !seen[c.ID] {
						seen[c.ID] = true
						out = append(out, c)
					}
				}
			}
			return interfaceValuesResult{out, len(out) != 0}
		case IROpChangeInterface:
			if len(d.Args) == 1 {
				return rec(d.Args[0])
			}
		}
		return interfaceValuesResult{}
	})
	return r.values, r.ok
}

func validTupleExtractIR(function *FunctionIR, extract *InstructionIR, functions map[*FunctionIR]struct{}, channels *channelCompilation, goMaps goMapCompilation) bool {
	if function == nil || extract == nil || extract.Operation != IROpExtract || len(extract.Args) != 1 || extract.FieldIdx < 0 {
		return false
	}
	tuple := function.Value(extract.Args[0])
	if tuple == nil || tuple.Def == nil {
		return false
	}
	resultTypes, ok := types.Unalias(tuple.Type).Underlying().(*types.Tuple)
	if !ok || extract.FieldIdx >= resultTypes.Len() {
		return false
	}

	producer := tuple.Def
	switch producer.Operation {
	case IROpCall:
		return producer.Call != nil
	case IROpLookup:
		if extract.FieldIdx > 1 || extract.FieldIdx == 1 && !producer.CommaOk {
			return false
		}
		return goMaps != nil && (goMaps.IsNilLookup(producer) || goMaps.SupportsCall(producer) ||
			goMaps.Persistent() != nil && PersistentHandlesIR(goMaps.Persistent(), producer))
	case IROpUnOp:
		if producer.Token != token.ARROW || extract.FieldIdx > 1 || extract.FieldIdx == 1 && !producer.CommaOk || channels == nil {
			return false
		}
		return channels.ReadyReceivesIR[producer].Ok || channels.ClosedReceivesIR[producer].Ok || channels.UserRingBufRangesIR[producer] != ""
	case IROpSelect:
		if channels != nil {
			if _, planned := channels.SelectsIR[producer]; planned {
				return true
			}
		}
		return goMaps != nil && goMaps.Persistent() != nil && PersistentHandlesIR(goMaps.Persistent(), producer)
	case IROpTypeAssert:
		return producer.CommaOk && extract.FieldIdx <= 1 || recoverTypeAssertAlwaysFailsIR(producer, functions) && extract.FieldIdx == 0
	case IROpNext:
		if producer.IsString {
			return extract.FieldIdx < resultTypes.Len()
		}
		if goMaps == nil {
			return false
		}
		return goMaps.HasInstance(producer) && extract.FieldIdx < resultTypes.Len()
	default:
		return false
	}
}

func firstValueID(values []ValueID) ValueID {
	if len(values) == 0 {
		return NoValue
	}
	return values[0]
}

func hasValueIR(values map[*ValueIR]struct{}, target *ValueIR) bool {
	_, ok := values[target]
	return ok
}

func containsInstructionIR(instructions []*InstructionIR, target *InstructionIR) bool {
	for _, instruction := range instructions {
		if instruction == target {
			return true
		}
	}
	return false
}

func valueIRKnownNonNil(analysis *functionAnalysis, value *ValueIR, instruction *InstructionIR) bool {
	if analysis == nil || value == nil || instruction == nil {
		return false
	}
	state, ok := analysis.StateBeforeIR[instruction]
	return ok && state.NonNil[value.ID]
}

func semanticUnsafePointerConversionIR(source, destination types.Type) bool {
	sourceUnsafe, destinationUnsafe := isUnsafePointerType(source), isUnsafePointerType(destination)
	if sourceUnsafe == destinationUnsafe {
		return false
	}
	other := source
	if sourceUnsafe {
		other = destination
	}
	_, ok := types.Unalias(other).Underlying().(*types.Pointer)
	return ok
}

type kernelPointerKindsResult struct {
	kernel bool
	other  bool
}

func semanticMixedKernelProjectionPhiIR(fn *FunctionIR, phi *InstructionIR, analysis *functionAnalysis, pkgPath string) bool {
	if fn == nil || phi == nil || phi.Operation != IROpPhi || analysis == nil ||
		(!taskProjection.Identifies(phi.Type, pkgPath) && !isKernelTypeProjectionType(phi.Type, pkgPath)) {
		return false
	}
	var hasKernel, hasOther bool
	for _, e := range phi.PhiEdges {
		r := mir.EvalValue(fn, e.Value, kernelPointerKindsResult{}, func(v *ValueIR, rec func(ValueID) kernelPointerKindsResult) kernelPointerKindsResult {
			if ptr, ok := analysis.PointerAtIR(v, phi); ok {
				if ptr.Kind == pointerKernel && ptr.Kernel != nil {
					return kernelPointerKindsResult{kernel: true}
				}
				if ptr.Kind != pointerUnknown {
					return kernelPointerKindsResult{other: true}
				}
			}
			if v.Kind == ValParam {
				if proof, ok := analysis.KernelParametersIR[v]; ok && proof.Projection != nil {
					return kernelPointerKindsResult{kernel: true}
				}
			}
			if v.Def == nil {
				return kernelPointerKindsResult{}
			}
			switch v.Def.Operation {
			case IROpAlloc:
				return kernelPointerKindsResult{other: true}
			case IROpConvert, IROpChangeType:
				if len(v.Def.Args) == 1 {
					return rec(v.Def.Args[0])
				}
			case IROpCall:
				if v.Def.Call != nil {
					if op, ok := kernelOperationForExternal(v.Def.Call.ExternalFunction(), pkgPath); ok && op.Result != nil && op.Result.Identifies(v.Type, pkgPath) {
						return kernelPointerKindsResult{kernel: true}
					}
				}
			case IROpPhi:
				var acc kernelPointerKindsResult
				for _, pe := range v.Def.PhiEdges {
					sub := rec(pe.Value)
					acc.kernel, acc.other = acc.kernel || sub.kernel, acc.other || sub.other
				}
				return acc
			}
			return kernelPointerKindsResult{}
		})
		hasKernel, hasOther = hasKernel || r.kernel, hasOther || r.other
		if hasKernel && hasOther {
			return true
		}
	}
	return false
}

func programArrayElementUsesValidIR(function *FunctionIR, elementID ValueID, packagePath string) bool {
	if function == nil {
		return false
	}
	global, index, ok := programArrayElementIR(function, elementID, packagePath)
	if !ok || global == nil {
		return false
	}
	seen := make(map[ValueID]bool)
	var visit func(ValueID) bool
	visit = func(id ValueID) bool {
		if seen[id] {
			return true
		}
		seen[id] = true
		value := function.Value(id)
		if value == nil || len(value.Users) == 0 {
			return false
		}
		for _, user := range value.Users {
			if user == nil {
				return false
			}
			switch user.Operation {
			case IROpUnOp:
				if user.Token != token.MUL || len(user.Args) != 1 || user.Args[0] != id || !visit(user.ID) {
					return false
				}
			case IROpConvert, IROpChangeType, IROpMultiConvert:
				if len(user.Args) != 1 || user.Args[0] != id || !visit(user.ID) {
					return false
				}
			case IROpCall:
				calleeGlobal, calleeIndex, _, invocation := programArrayInvocationIR(user, packagePath)
				if !invocation || calleeGlobal != global || calleeIndex != index {
					return false
				}
			case IROpBinOp:
				if user.Token != token.NEQ || !programArrayNonNilGuardIR(user, packagePath) {
					return false
				}
				matched := false
				for _, operand := range user.Args {
					operandGlobal, operandIndex, element := programArrayElementIR(function, operand, packagePath)
					if element && operandGlobal == global && operandIndex == index {
						matched = true
						break
					}
				}
				if !matched {
					return false
				}
			default:
				return false
			}
		}
		return true
	}
	return visit(elementID)
}

func validateSemanticCallIR(module *ModuleIR, function *FunctionIR, instruction *InstructionIR, resources map[string]mapResource, packagePath string, functions map[*FunctionIR]struct{}, fset *token.FileSet, contract programContract, coreEnabled, localTypeIDEnabled bool, analysis *functionAnalysis, async *asyncCompilation, channels *channelCompilation, goMaps goMapCompilation, functionPlan *FunctionPlan, inWQ bool, isaTarget *isa.Target) error {
	call := instruction.Call
	if call == nil {
		return semanticError(fset, instruction.Position, rejectProof, "call has no translated IR operands")
	}
	if external := call.ExternalFunction(); external != nil {
		if operation, ok := kernelOperationForExternal(external, packagePath); ok {
			if external.Name == "CurrentTask" && !taskIdentityAdmittedInContract(contract) {
				return semanticError(fset, instruction.Position, rejectTarget,
					fmt.Sprintf("CurrentTask requires a task context and is not supported in %s hooks", contract.Name))
			}
			if external.Name == "Registers" && operation.Receiver != nil && !taskIdentityAdmittedInContract(contract) {
				return semanticError(fset, instruction.Position, rejectTarget,
					fmt.Sprintf("Task.Registers requires a task-aware hook and is not supported in %s hooks", contract.Name))
			}
			if operation.Receiver != nil {
				var receiver *ValueIR
				if len(call.Args) != 0 {
					receiver = function.Value(call.Args[0])
				} else if call.IsInvoke {
					receiver = function.Value(call.Value)
				}
				pointer, proven := analysis.PointerAtIR(receiver, instruction)
				state := analysis.StateBeforeIR[instruction]
				if !proven || receiver == nil || pointer.Kind != pointerKernel || pointer.Kernel == nil ||
					!pointer.Trusted || !pointer.Kernel.Identifies(receiver.Type, packagePath) ||
					!isNonNilValueIR(receiver, pointer, state) {
					return semanticError(fset, instruction.Position, rejectProof, "kernel projection method requires a trusted, non-nil borrowed reference")
				}
			}
		}
		if external.PkgPath == packagePath && external.Name == "Comm" && external.Signature != nil &&
			external.Signature.Recv() != nil && taskProjection.Identifies(external.Signature.Recv().Type(), packagePath) {
			var receiver *ValueIR
			if len(call.Args) != 0 {
				receiver = function.Value(call.Args[0])
			} else if call.IsInvoke {
				receiver = function.Value(call.Value)
			}
			pointer, proven := analysis.PointerAtIR(receiver, instruction)
			state := analysis.StateBeforeIR[instruction]
			if !proven || receiver == nil || pointer.Kind != pointerKernel || pointer.Kernel == nil ||
				!pointer.Trusted || !pointer.Kernel.Identifies(receiver.Type, packagePath) ||
				!isNonNilValueIR(receiver, pointer, state) {
				return semanticError(fset, instruction.Position, rejectProof, "Task.Comm requires a trusted, non-nil task reference")
			}
		}
	}
	callee := objectCalleeForCall(module, function, instruction)
	if err := validateSemanticKernelSocketExecutionIR(callee, packagePath, contract, module, inWQ, isaTarget); err != nil {
		return wrapSemanticError(fset, instruction.Position, rejectTarget, err)
	}
	if ownership := moduleOwnership(module); ownership != nil {
		if ownership := ownership.FunctionIRs[function]; ownership != nil {
			if planned, ok := ownership.Call(instruction); ok && planned.Kind == dynamicObjectFileReadAt &&
				planned.Kfunc == "bpf_dynptr_from_xdp" && isObjectReaderAt(objectCalleeForCall(module, function, instruction), packagePath) {
				return nil
			}
		}
	}
	if external := call.ExternalFunction(); external != nil && !isTimeAfterFuncExternal(external) {
		if reason, unsupported := resolveTimeOperationExternal(external); unsupported {
			return semanticError(fset, instruction.Position, rejectRuntime, reason)
		}
	}
	if message := attachSpecificMethodViolationIR(objectCalleeForCall(module, function, instruction), contract, packagePath); message != "" {
		return semanticError(fset, instruction.Position, rejectTarget, message)
	}
	global, _, programArrayInvocation := programArrayElementIR(function, call.Value, packagePath)
	signature := call.Signature()
	if signature == nil {
		signature = call.CallSignature
	}
	if !call.IsInvoke && programArrayInvocation && global != nil && supportedProgramArraySignature(signature, packagePath) {
		resource, planned := resources[global.Name]
		if !planned || resource.Kind != ebpf.ProgramArray || signature == nil {
			return semanticError(fset, instruction.Position, rejectProof, "ProgramArray call requires a discovered static resource")
		}
		if len(call.Args) != signature.Params().Len() {
			return semanticError(fset, instruction.Position, rejectProof, "ProgramArray call arguments do not match its statically declared function signature")
		}
		for index, id := range call.Args {
			argument := function.Value(id)
			if argument == nil || !types.AssignableTo(argument.Type, signature.Params().At(index).Type()) {
				return semanticError(fset, instruction.Position, rejectProof, "ProgramArray call arguments do not match its statically declared function signature")
			}
		}
		return nil
	}
	if async != nil && async.ByTimerCallIR[instruction] != nil {
		return nil
	}
	if analysis != nil && analysis.Globals != nil {
		if _, _, isFoldedOnceVal := mir.FoldedOnceValueCallForInst(function, instruction, analysis.Globals); isFoldedOnceVal {
			return nil
		}
	}
	if constructor := FNVReceiver(instruction); constructor != nil {
		if err := ValidateHasher(constructor, analysis); err != nil {
			return wrapSemanticError(fset, instruction.Position, rejectProof, err)
		}
		return nil
	}
	if call.StaticResolution.Contract == exactContractTaskIdentity {
		if helperContract, ok := resolveTaskIdentityCallIR(call.StaticExt); ok {
			if !TaskIdentityAdmittedForTarget(contract, isaTarget) {
				return semanticError(fset, instruction.Position, rejectTarget,
					fmt.Sprintf("%s requires a task context and is not supported in %s hooks", helperContract.name, contract.Name))
			}
			return nil
		}
	}
	if handled, reason, err := validateSemanticStdlibCallIR(instruction, analysis); handled {
		if err != nil {
			return wrapSemanticError(fset, instruction.Position, reason, err)
		}
		return nil
	}
	if _, recursive := module.BoundedRecursionIR[instruction]; recursive {
		return nil
	}
	if call.Builtin != "" {
		switch call.Builtin {
		case "append":
			if err := validateSemanticAppendCallIR(instruction, analysis); err != nil {
				return wrapSemanticError(fset, instruction.Position, rejectProof, err)
			}
			return nil
		case "Add":
			if _, err := validateUnsafeAddCallIR(instruction, analysis); err != nil {
				return wrapSemanticError(fset, instruction.Position, rejectProof, err)
			}
			return nil
		case "Slice":
			if err := validateUnsafeSliceCallIR(instruction, analysis); err != nil {
				return wrapSemanticError(fset, instruction.Position, rejectProof, err)
			}
			return nil
		case "SliceData":
			if err := validateUnsafeSliceDataCallIR(instruction, analysis); err != nil {
				return wrapSemanticError(fset, instruction.Position, rejectProof, err)
			}
			return nil
		case "String":
			if err := validateUnsafeStringCallIR(instruction, analysis); err != nil {
				return wrapSemanticError(fset, instruction.Position, rejectProof, err)
			}
			return nil
		case "StringData":
			if err := validateUnsafeStringDataCallIR(instruction, analysis); err != nil {
				return wrapSemanticError(fset, instruction.Position, rejectProof, err)
			}
			return nil
		case "Sizeof", "Alignof", "Offsetof":
			if _, ok := evalUnsafeSizeAlignOffsetIR(instruction, analysis.Sizes); ok {
				return nil
			}
			return semanticError(fset, instruction.Position, rejectProof, fmt.Sprintf("unsafe.%s requires a statically known Go type layout", call.Builtin))
		case "complex", "real", "imag":
			if err := validateComplexBuiltinIR(instruction); err != nil {
				return wrapSemanticError(fset, instruction.Position, rejectImplementation, err)
			}
			return nil
		case "print", "println":
			return nil
		case "panic":
			return semanticError(fset, instruction.Position, rejectRuntime, "panic or recover requires Go runtime semantics")
		case "recover":
			if recoverCallHasExplicitPanicPlanIR(instruction, functions) || recoverAlwaysReturnsNilIR(instruction, functions) && recoverResultUsesSupportedOperationsIR(instruction, functions) {
				return nil
			}
			return semanticError(fset, instruction.Position, rejectRuntime, "recover requires Go panic and recovery semantics")
		case "close":
			if channels != nil && channels.CloseOpsIR[instruction].Ok {
				return nil
			}
			return semanticError(fset, instruction.Position, rejectRuntime, "close requires a proven invocation-local buffered channel with no send that may execute after close")
		case "delete":
			if goMaps != nil && goMaps.SupportsCall(instruction) {
				return nil
			}
			return semanticError(fset, instruction.Position, rejectProof, "delete requires a finite local map identity and an assignable key")
		case "len", "cap":
			if len(call.Args) != 1 {
				return semanticError(fset, instruction.Position, rejectProof, "built-in len or cap requires one argument")
			}
			argument := function.Value(call.Args[0])
			if argument == nil {
				return semanticError(fset, instruction.Position, rejectProof, "built-in len or cap has an invalid IR argument")
			}
			if call.Builtin == "len" {
				if global, _, ok := loader.GlobalOrParameterRootIR(function, argument.ID, make(map[ValueID]bool)); ok && global != nil && isMapDescriptorIR(global, packagePath) {
					if kind, ok := mapResourceTypeForGlobal(global, packagePath); ok && (kind.Kind == ebpf.Array || kind.Kind == ebpf.PerCPUArray) {
						return nil
					}
				}
				if global, _, ok := loader.GlobalOrParameterRootIR(function, argument.ID, make(map[ValueID]bool)); ok && global != nil &&
					isProgramArrayType(global.Type, packagePath) {
					resource, planned := resources[global.Name]
					if planned && resource.Kind == ebpf.ProgramArray && resource.MaxEntries > 0 {
						return nil
					}
					return semanticError(fset, instruction.Position, rejectProof,
						"ProgramArray length requires a discovered resource with a positive static MaxEntries")
				}
			}
			if _, ok := types.Unalias(argument.Type).Underlying().(*types.Map); ok {
				if call.Builtin == "len" && goMaps != nil && goMaps.SupportsCall(instruction) {
					return nil
				}
				if global, _, ok := loader.GlobalOrParameterRootIR(function, argument.ID, make(map[ValueID]bool)); ok && global != nil && isMapDescriptorIR(global, packagePath) {
					return semanticError(fset, instruction.Position, rejectImplementation, FormatError("len is unsupported for package-level ruraq maps").Error())
				}
				return semanticError(fset, instruction.Position, rejectProof, "len requires a finite local map identity")
			}
			if _, channel := channelTypeOf(argument.Type); channel {
				if channels == nil || !channels.LengthsIR[instruction].Ok {
					return semanticError(fset, instruction.Position, rejectProof, "channel operand must resolve to one static buffered channel identity")
				}
				if call.Builtin == "len" && channels.LengthsIR[instruction].Resource != nil && !supportsChannelSpinLock(contract.Kind) {
					return semanticError(fset, instruction.Position, rejectTarget, "len of a buffered channel requires XDP or TC because this target cannot use BPF spin locks")
				}
				return nil
			}
			if isStringType(argument.Type) {
				if call.Builtin == "len" {
					return nil
				}
				return semanticError(fset, instruction.Position, rejectImplementation, "cap is not defined for strings")
			}
			if argument.Kind == ValInstr && argument.Def != nil && argument.Def.Operation == IROpCall &&
				argument.Def.Call != nil && isCommCallIR(argument.Def.Call.StaticCallee, argument.Def.Call.StaticExt, analysis) {
				return nil
			}
			if _, bounded := boundedSliceLengthIR(argument, analysis, make(map[*ValueIR]bool)); bounded {
				return nil
			}
			return semanticError(fset, instruction.Position, rejectProof, "slice length or capacity is not statically bounded")
		case "clear":
			if goMaps != nil && goMaps.SupportsCall(instruction) {
				return nil
			}
			if len(call.Args) == 1 && analysis.Sizes != nil {
				argument := function.Value(call.Args[0])
				prov := provenanceForValueIR(argument, instruction, analysis)
				if prov.ReadOnly {
					return semanticError(fset, instruction.Position, rejectProof, "built-in clear cannot mutate a read-only slice")
				}
				if _, fixed := localSliceMemoryLayoutOfIR(argument, analysis, analysis.Sizes); fixed {
					return nil
				}
				if _, fixed := copySliceLayoutOfIR(argument, analysis, analysis.Sizes); fixed && mir.CanWriteProvenance(prov, 0) {
					return nil
				}
				if PacketDynptrClearAllowedIR(instruction, analysis) {
					return nil
				}
			}
			return semanticError(fset, instruction.Position, rejectProof, "built-in clear requires a pointer-free value with fixed local backing and proven bounds")
		case "copy":
			if _, _, ok := copySliceLayoutsOfIR(instruction, analysis); ok || semanticCopyFromBoundedStringIR(instruction, analysis) || PacketDynptrCopyAllowedIR(instruction, analysis) {
				return nil
			}
			return semanticError(fset, instruction.Position, rejectProof, "built-in copy requires pointer-free slices with fixed local backing, proven bounds, and identical element types")
		case "min", "max":
			if instruction.Type == nil || !isInteger(instruction.Type) && !isStringType(instruction.Type) && !isFloat(instruction.Type) {
				return semanticError(fset, instruction.Position, rejectImplementation, fmt.Sprintf("built-in %s supports integer, bounded string, and float32/float64 values", call.Builtin))
			}
			for _, id := range call.Args {
				argument := function.Value(id)
				if argument == nil || !types.AssignableTo(argument.Type, instruction.Type) {
					return semanticError(fset, instruction.Position, rejectImplementation, fmt.Sprintf("built-in %s arguments must be assignable to the result type", call.Builtin))
				}
				if isStringType(instruction.Type) {
					if _, bounded := boundedStringLengthIR(argument, analysis, make(map[*ValueIR]bool)); !bounded {
						return semanticError(fset, instruction.Position, rejectProof, fmt.Sprintf("built-in %s requires bounded string arguments", call.Builtin))
					}
				}
			}
			return nil
		}
		return semanticError(fset, instruction.Position, rejectImplementation, fmt.Sprintf("built-in %s is outside the supported IR subset", call.Builtin))
	}
	if external := call.StaticExt; external != nil {
		callee := objectCalleeForCall(module, function, instruction)
		if isUnsafeNoEscapeFunctionIR(external) {
			if len(call.Args) != 1 {
				return semanticError(fset, instruction.Position, rejectProof, "internal/abi.NoEscape requires one argument")
			}
			return nil
		}
		if isUnsafeStringFunctionIR(external) {
			if err := validateUnsafeStringCallIR(instruction, analysis); err != nil {
				return wrapSemanticError(fset, instruction.Position, rejectProof, err)
			}
			return nil
		}
		if isUnsafeStringDataFunctionIR(external) {
			if err := validateUnsafeStringDataCallIR(instruction, analysis); err != nil {
				return wrapSemanticError(fset, instruction.Position, rejectProof, err)
			}
			return nil
		}
		if _, ok := isUnsafeSizeAlignOffsetCallIR(call); ok {
			if _, valid := evalUnsafeSizeAlignOffsetIR(instruction, analysis.Sizes); valid {
				return nil
			}
			return semanticError(fset, instruction.Position, rejectProof, fmt.Sprintf("unsafe.%s requires a statically known Go type layout", external.Name))
		}
		if isUnsafeSliceDataFunctionIR(external) {
			if err := validateUnsafeSliceDataCallIR(instruction, analysis); err != nil {
				return wrapSemanticError(fset, instruction.Position, rejectProof, err)
			}
			return nil
		}
		if isUnsafeSliceFunctionIR(external) {
			if err := validateUnsafeSliceCallIR(instruction, analysis); err != nil {
				return wrapSemanticError(fset, instruction.Position, rejectProof, err)
			}
			return nil
		}
		if isUnsafeFunctionIR(external) && external.Name == "Add" {
			copy := *instruction
			callCopy := *call
			callCopy.Builtin = "Add"
			copy.Call = &callCopy
			if _, err := validateUnsafeAddCallIR(&copy, analysis); err != nil {
				return wrapSemanticError(fset, instruction.Position, rejectProof, err)
			}
			return nil
		}
		if syncName, ok := syncMutexOperationIR(call); ok && syncName != "" {
			return nil
		}
		if FNVWidth(external) != 0 {
			if err := ValidateHasher(instruction, analysis); err != nil {
				return wrapSemanticError(fset, instruction.Position, rejectProof, err)
			}
			return nil
		}
		if _, supported := resolveRuntimeLeafOpIR(external); supported {
			return nil
		}
		if _, supported := resolveSlogOperationIR(external); supported || IsSlogAttrConstructorIR(external) {
			return nil
		}
		if _, supported := syncAtomicOperationObject(functionObject(external)); supported {
			return nil
		}
		if isCompilerIntrinsic(external, packagePath) {
			return nil
		}
		if IsWriteString(external) {
			if len(call.Args) != 2 {
				return semanticError(fset, instruction.Position, rejectProof, "io.WriteString requires a writer and a string")
			}
			text := function.Value(call.Args[1])
			if text == nil || !isStringType(text.Type) || !boundedStringValueIR(text, analysis) {
				return semanticError(fset, instruction.Position, rejectProof, "io.WriteString requires a statically bounded string")
			}
			return nil
		}
		if _, supported := resolveMapOperationIR(external, packagePath); supported ||
			contractContextReadKnown(contract, external, packagePath) ||
			func() bool { _, ok := resolveKernelSocketOpIR(callee, packagePath); return ok }() ||
			func() bool { _, _, ok := resolveKptrMethodIR(callee, packagePath); return ok }() ||
			func() bool { _, ok := effectKernelCallIR(external, packagePath); return ok }() {
			return nil
		}
		if call.StaticResolution.Kind == callResolveUnavailableExternal && call.StaticResolution.Reason != "" {
			return semanticError(fset, instruction.Position, rejectRuntime, call.StaticResolution.Reason)
		}
		return semanticError(fset, instruction.Position, rejectImplementation, fmt.Sprintf("%s.%s has no IR semantic validator", external.PkgPath, external.Name))
	}
	if call.IsInvoke {
		seen := make(map[*FunctionIR]bool)
		for _, edge := range module.CallEdges {
			if edge == nil || edge.CallSite != instruction || edge.Kind != CallInterface || edge.Callee == nil || seen[edge.Callee] {
				continue
			}
			seen[edge.Callee] = true
			if _, reachable := functions[edge.Callee]; !reachable {
				return semanticError(fset, instruction.Position, rejectProof, fmt.Sprintf("callee %s is not in the reachable compilation graph", qualifiedFunctionIR(edge.Callee)))
			}
			if edge.Callee.PkgPath == "iter" && (edge.Callee.Name == "Pull" || edge.Callee.Name == "Pull2" ||
				strings.HasPrefix(edge.Callee.Name, "Pull[") || strings.HasPrefix(edge.Callee.Name, "Pull2[")) {
				return semanticError(fset, instruction.Position, rejectRuntime, "pull iterators require Go runtime stack-switching coroutines (use for-range over iter.Seq)")
			}
			if isUnsupportedGenericCallIR(edge.Callee) {
				return semanticError(fset, instruction.Position, rejectImplementation, fmt.Sprintf("generic function calls such as %s are not supported", qualifiedFunctionIR(edge.Callee)))
			}
			if err := validateIRCallArguments(module, function, instruction, edge.Callee, edge.Arguments, analysis); err != nil {
				return wrapSemanticError(fset, instruction.Position, rejectProof, err)
			}
		}
		if len(seen) == 0 {
			if ownership := moduleOwnership(module); ownership != nil {
				if plan := ownership.FunctionIRs[function]; plan != nil {
					if _, handled := plan.Call(instruction); handled {
						return nil
					}
				}
			}
			return semanticError(fset, instruction.Position, rejectProof, "interface call has no statically resolved IR target")
		}
		return nil
	}
	if len(call.StaticTargets) > 1 {
		return validateFiniteStaticCallTargetsIR(module, function, instruction, call, functions, fset, analysis)
	}
	target := call.StaticCallee
	if target == nil {
		target = staticFunctionTargetForCallIR(module, function, function.Value(call.Value), analysis, make(map[ValueID]bool))
	}
	if target == nil {
		if isKernelSeqInvocationIR(function, call.Value, module.SourcePackagePath) {
			return nil
		}
		return semanticError(fset, instruction.Position, rejectProof, "call target is not statically resolvable: callee has no statically proven FunctionIR target")
	}
	if _, reachable := functions[target]; !reachable {
		return semanticError(fset, instruction.Position, rejectProof, fmt.Sprintf("callee %s is not in the reachable compilation graph", qualifiedFunctionIR(target)))
	}
	if target.PkgPath == "iter" && (target.Name == "Pull" || target.Name == "Pull2" ||
		strings.HasPrefix(target.Name, "Pull[") || strings.HasPrefix(target.Name, "Pull2[")) {
		return semanticError(fset, instruction.Position, rejectRuntime, "pull iterators require Go runtime stack-switching coroutines (use for-range over iter.Seq)")
	}
	if isUnsupportedGenericCallIR(target) {
		return semanticError(fset, instruction.Position, rejectImplementation, fmt.Sprintf("generic function calls such as %s are not supported", qualifiedFunctionIR(target)))
	}
	if err := validateIRCallArguments(module, function, instruction, target, call.Args, analysis); err != nil {
		return wrapSemanticError(fset, instruction.Position, rejectProof, err)
	}
	return nil
}

var ksockOpSymbols = map[kernelSocketOpKind][]string{
	ksockOpDialUDP: {"bpf_ksock_create", "bpf_ksock_connect"},
	ksockOpWrite:   {"bpf_ksock_send"},
	ksockOpSendTo:  {"bpf_ksock_sendto"},
	ksockOpRelease: {"bpf_ksock_release"},
}

func ksockSymbolsForOp(op kernelSocketOpKind) []string { return ksockOpSymbols[op] }

func validateSemanticKernelSocketExecutionIR(callee objectCallee, packagePath string, contract programContract, module *ModuleIR, inWQ bool, target *isa.Target) error {
	var symbols []string
	if operation, ok := resolveKernelSocketOpIR(callee, packagePath); ok {
		symbols = ksockSymbolsForOp(operation)
	} else if method, elementType, ok := resolveKptrMethodIR(callee, packagePath); ok &&
		method == kptrMethodAcquire && isKernelSocketPointerType(types.NewPointer(elementType), packagePath) {
		symbols = []string{"bpf_ksock_acquire"}
	}
	if len(symbols) == 0 {
		return nil
	}
	entryName := "<entry>"
	if module != nil && module.Entry != nil {
		entryName = qualifiedFunctionIR(module.Entry)
	}
	for _, symbol := range symbols {
		operation, ok := lookupKernelOperationContract(symbol)
		if !ok {
			return FormatError("no execution contract is registered for %s", symbol)
		}
		if err := ValidateKfuncExecutionForTarget(operation, contract, entryName, inWQ, target); err != nil {
			return err
		}
	}
	return nil
}

func functionHasKernelSeqInvocationIR(function *FunctionIR, packagePath string) bool {
	if function == nil {
		return false
	}
	for _, block := range function.Blocks {
		for _, inst := range block.Instructions {
			if inst.Operation == IROpCall && inst.Call != nil && isKernelSeqInvocationIR(function, inst.Call.Value, packagePath) {
				return true
			}
		}
	}
	return false
}

func isKernelSeqInvocationIR(function *FunctionIR, valueID ValueID, packagePath string) bool {
	if function == nil || valueID == NoValue {
		return false
	}
	v := function.Value(valueID)
	if v == nil || v.Def == nil || v.Def.Operation != IROpCall || v.Def.Call == nil || v.Def.Call.StaticExt == nil {
		return false
	}
	ext := v.Def.Call.StaticExt
	if ext.PkgPath != packagePath {
		return false
	}
	switch ext.Name {
	case "Tasks", "Threads", "VMAs", "Descendants", "KmemCaches", "DMABufs":
		return true
	}
	return false
}

func validateFiniteStaticCallTargetsIR(module *ModuleIR, function *FunctionIR, instruction *InstructionIR, call *CallCommonIR, functions map[*FunctionIR]struct{}, fset *token.FileSet, analysis *functionAnalysis) error {
	if module == nil || function == nil || instruction == nil || call == nil || len(call.StaticTargets) < 2 {
		return semanticError(fset, instruction.Position, rejectProof, "call target is not statically resolvable: callee has no statically proven FunctionIR target")
	}
	if len(call.ExternalTargets) != 0 {
		return semanticError(fset, instruction.Position, rejectProof, "call target set includes an external function without a supported static representation")
	}
	edges := make(map[*FunctionIR]*CallEdgeIR, len(call.StaticTargets))
	for _, edge := range module.CallEdges {
		if edge == nil || edge.CallSite != instruction || edge.Kind != CallDirect || edge.External || edge.Callee == nil {
			continue
		}
		if _, duplicate := edges[edge.Callee]; duplicate {
			return semanticError(fset, instruction.Position, rejectProof, "finite call target set contains a duplicate call edge")
		}
		edges[edge.Callee] = edge
	}
	if len(edges) != len(call.StaticTargets) {
		return semanticError(fset, instruction.Position, rejectProof, "finite call target set has incomplete FunctionIR call edges")
	}
	seen := make(map[*FunctionIR]bool, len(call.StaticTargets))
	for _, target := range call.StaticTargets {
		if target == nil || seen[target] {
			return semanticError(fset, instruction.Position, rejectProof, "finite call target set is incomplete or duplicated")
		}
		seen[target] = true
		edge := edges[target]
		if edge == nil {
			return semanticError(fset, instruction.Position, rejectProof, fmt.Sprintf("callee %s has no matching static call edge", qualifiedFunctionIR(target)))
		}
		if _, reachable := functions[target]; !reachable {
			return semanticError(fset, instruction.Position, rejectProof, fmt.Sprintf("callee %s is not in the reachable compilation graph", qualifiedFunctionIR(target)))
		}
		if target.PkgPath == "iter" && (target.Name == "Pull" || target.Name == "Pull2" ||
			strings.HasPrefix(target.Name, "Pull[") || strings.HasPrefix(target.Name, "Pull2[")) {
			return semanticError(fset, instruction.Position, rejectRuntime, "pull iterators require Go runtime stack-switching coroutines (use for-range over iter.Seq)")
		}
		if isUnsupportedGenericCallIR(target) {
			return semanticError(fset, instruction.Position, rejectImplementation, fmt.Sprintf("generic function calls such as %s are not supported", qualifiedFunctionIR(target)))
		}
		if err := validateIRCallArguments(module, function, instruction, target, edge.Arguments, analysis); err != nil {
			return wrapSemanticError(fset, instruction.Position, rejectProof, err)
		}
	}
	return nil
}

func staticFunctionTargetForCallIR(module *ModuleIR, function *FunctionIR, value *ValueIR, analysis *functionAnalysis, seen map[ValueID]bool) *FunctionIR {
	if function == nil || value == nil || seen[value.ID] {
		return nil
	}
	seen[value.ID] = true
	if value.Kind == ValFunc && value.Callee != nil {
		return value.Callee
	}
	if module != nil {
		if plan, ok := module.FunctionParameterIR[value]; ok && plan.Target != nil {
			return plan.Target
		}
	}
	if analysis != nil {
		if plan, ok := analysis.FunctionParameterIR[value]; ok && plan.Target != nil {
			return plan.Target
		}
	}
	if value.Def == nil || len(value.Def.Args) == 0 {
		return nil
	}
	switch value.Def.Operation {
	case IROpMakeClosure:
		return staticFunctionTargetForCallIR(module, function, function.Value(value.Def.Args[0]), analysis, seen)
	case IROpChangeType, IROpConvert:
		source := function.Value(value.Def.Args[0])
		if isStaticFunctionValueConversionIR(source, value.Type) {
			return staticFunctionTargetForCallIR(module, function, source, analysis, seen)
		}
	}
	return nil
}

func validateIRCallArguments(module *ModuleIR, function *FunctionIR, instruction *InstructionIR, target *FunctionIR, arguments []ValueID, analysis *functionAnalysis) error {
	if function == nil || instruction == nil || target == nil || target.Signature == nil || analysis == nil {
		return FormatError("call has incomplete IR signature or analysis")
	}
	for index, id := range arguments {
		argument := function.Value(id)
		parameterType := mir.SignatureArgumentType(target.Signature, index)
		if argument == nil || parameterType == nil {
			return FormatError("call arguments do not match the statically resolved function signature")
		}
		validationArguments := []*ValueIR{argument}
		if index == 0 && instruction.Call != nil && instruction.Call.IsInvoke && instruction.Call.Value != NoValue {
			if concreteValues, ok := semanticStaticInterfaceConcreteValuesIR(function, instruction.Call.Value, make(map[ValueID]bool)); ok {
				var matching []*ValueIR
				for _, concrete := range concreteValues {
					if types.AssignableTo(concrete.Type, parameterType) {
						matching = append(matching, concrete)
					}
				}
				if len(matching) != 0 {
					validationArguments = matching
				}
			}
		}
		assignable := types.AssignableTo(argument.Type, parameterType) || mir.SameHydratedType(argument.Type, parameterType, make(map[[2]types.Type]bool))
		if !assignable && index == 0 && instruction.Call != nil && instruction.Call.IsInvoke && instruction.Call.Value != NoValue {
			concreteTypes, resolved := semanticStaticInterfaceConcreteTypesIR(module, function, instruction.Call.Value, make(map[ValueID]bool))
			if resolved {
				for _, concreteType := range concreteTypes {
					if types.AssignableTo(concreteType, parameterType) {
						assignable = true
						break
					}
				}
			}
		}
		if !assignable {
			return FormatError("call arguments do not match the statically resolved function signature")
		}
		for _, validatedArgument := range validationArguments {
			if isStringType(parameterType) && !boundedStringValueIR(validatedArgument, analysis) {
				return FormatError("string argument has no statically proven byte-length bound")
			}
			if semanticIsTaskProjectionPointer(parameterType) {
				pointer, proven := analysis.PointerAtIR(validatedArgument, instruction)
				state := analysis.StateBeforeIR[instruction]
				if !proven || pointer.Kind != pointerKernel || pointer.Kernel == nil || !pointer.Trusted ||
					!pointer.Kernel.Identifies(parameterType, "ruraq.dev") ||
					!isNonNilValueIR(validatedArgument, pointer, state) {
					return FormatError("task projection argument requires a trusted, non-nil borrowed reference")
				}
				continue
			}
			if mir.SupportedStackPointerParameter(parameterType) {
				pointer, ok := types.Unalias(parameterType).Underlying().(*types.Pointer)
				if !ok {
					return FormatError("stack pointer parameter has non-pointer type %s", parameterType)
				}
				if validatedArgument.Def != nil {
					if _, kernelField := analysis.KernelFieldsIR[validatedArgument.Def]; kernelField {
						return FormatError("kernel fields are read-only and their addresses cannot escape")
					}
				}
				elemSize := typeSizeof(pointer.Elem(), analysis.Sizes)
				prov := provenanceForValueIR(validatedArgument, instruction, analysis)
				nonNilRodataOrScratch := (prov.Region == regionRodata || prov.Region == regionScratch) &&
					prov.MinOff >= 0 && (elemSize <= 0 || prov.MaxOff+elemSize <= prov.MaxExtent)
				if !analysis.HasStackPointerIR(validatedArgument, instruction, elemSize) && !nonNilRodataOrScratch {
					if target.Signature.Recv() != nil && index == 0 {
						return FormatError("pointer receiver must reference proven non-nil local stack storage")
					}
					return FormatError("pointer argument must reference proven non-nil local stack storage")
				}
			}
			if mir.SupportedSliceParameterType(parameterType) {
				_, packet := packetViewForIR(analysis, validatedArgument.ID)
				_, parameter := analysis.ParameterSliceProofsIR[validatedArgument]
				_, bounded := boundedSliceLengthIR(validatedArgument, analysis, make(map[*ValueIR]bool))
				if !packet && !parameter && !bounded {
					return FormatError("slice argument has no proven fixed local backing")
				}
			}
		}
	}
	return nil
}

func semanticIsTaskProjectionPointer(typ types.Type) bool {
	return taskProjection.Identifies(typ, "ruraq.dev")
}

type slicePhiProofResult struct {
	proof dynamicSliceProofIR
	ok    bool
}

func semanticStaticSlicePhiProofIR(function *FunctionIR, phi *InstructionIR, analysis *functionAnalysis, visiting map[*InstructionIR]bool) (dynamicSliceProofIR, bool) {
	if visiting == nil {
		visiting = make(map[*InstructionIR]bool)
	}
	return semanticStaticSlicePhiProofMemoIR(function, phi, analysis, visiting, make(map[*InstructionIR]slicePhiProofResult))
}

func semanticStaticSlicePhiProofMemoIR(function *FunctionIR, phi *InstructionIR, analysis *functionAnalysis, visiting map[*InstructionIR]bool, memo map[*InstructionIR]slicePhiProofResult) (dynamicSliceProofIR, bool) {
	if function == nil || phi == nil || phi.Operation != IROpPhi || analysis == nil || len(phi.PhiEdges) == 0 {
		return dynamicSliceProofIR{}, false
	}
	if cached, ok := memo[phi]; ok {
		return cached.proof, cached.ok
	}
	if visiting[phi] {
		return dynamicSliceProofIR{}, false
	}
	visiting[phi] = true
	proof, ok := computeSemanticStaticSlicePhiProofIR(function, phi, analysis, visiting, memo)
	delete(visiting, phi)
	memo[phi] = slicePhiProofResult{proof: proof, ok: ok}
	return proof, ok
}

func computeSemanticStaticSlicePhiProofIR(function *FunctionIR, phi *InstructionIR, analysis *functionAnalysis, visiting map[*InstructionIR]bool, memo map[*InstructionIR]slicePhiProofResult) (dynamicSliceProofIR, bool) {
	phiVal := function.Value(phi.ID)
	var result dynamicSliceProofIR
	hasBase := false
	hasSelfShrink := false
	for _, edge := range phi.PhiEdges {
		value := function.Value(edge.Value)
		if isSelfShrinkingSubsequenceIR(value, phiVal, make(map[*ValueIR]bool)) {
			hasSelfShrink = true
			continue
		}
		proof, ok := semanticStaticSliceValueProofIR(function, value, analysis, visiting, memo)
		if !ok || proof.Backing == NoValue || proof.Element == nil || !proof.Length.IsInt64() ||
			!proof.Capacity.IsInt64() || !proof.StartOffset.IsInt64() || !proof.BackingEnd.IsInt64() {
			return dynamicSliceProofIR{}, false
		}
		if !hasBase {
			result = proof
			hasBase = true
			continue
		}
		if result.Backing != proof.Backing || !types.Identical(types.Unalias(result.Element), types.Unalias(proof.Element)) ||
			!result.BackingEnd.Equal(proof.BackingEnd) {
			return dynamicSliceProofIR{}, false
		}
		result.Length = mir.IntRange(min(result.Length.Min, proof.Length.Min), max(result.Length.Max, proof.Length.Max))
		result.Capacity = mir.IntRange(min(result.Capacity.Min, proof.Capacity.Min), max(result.Capacity.Max, proof.Capacity.Max))
		result.CapacityUpper = max(result.CapacityUpper, proof.CapacityUpper)
		result.StartOffset = mir.IntRange(min(result.StartOffset.Min, proof.StartOffset.Min), max(result.StartOffset.Max, proof.StartOffset.Max))
	}
	if !hasBase {
		return dynamicSliceProofIR{}, false
	}
	if hasSelfShrink {
		result.Length.Min = 0
		result.Capacity.Min = 0
		result.StartOffset.Max = result.BackingEnd.Max
	}
	return result, true
}

func semanticStaticSliceValueProofIR(function *FunctionIR, value *ValueIR, analysis *functionAnalysis, visiting map[*InstructionIR]bool, memo map[*InstructionIR]slicePhiProofResult) (dynamicSliceProofIR, bool) {
	if function == nil || value == nil || analysis == nil {
		return dynamicSliceProofIR{}, false
	}
	if layout, ok := staticSliceLayoutOfIR(function, value, make(map[ValueID]bool)); ok && layout.Backing != NoValue {
		return dynamicSliceProofIR{
			Backing: layout.Backing, Element: layout.Element,
			Low: mir.ExactIntRange(0), Length: mir.ExactIntRange(layout.Length), Capacity: mir.ExactIntRange(layout.Capacity),
			CapacityUpper: layout.Capacity, StartOffset: mir.ExactIntRange(layout.Offset),
			BackingEnd: mir.ExactIntRange(layout.Offset + layout.Capacity),
		}, true
	}
	if value.Kind == ValParam {
		if proof, ok := analysis.ParameterSliceProofsIR[value]; ok && proof.Backing != NoValue {
			return proof, true
		}
	}
	if value.Def == nil {
		return dynamicSliceProofIR{}, false
	}
	if value.Def.Operation == IROpChangeType && len(value.Def.Args) == 1 && isSliceType(value.Type) {
		if src := function.Value(value.Def.Args[0]); src != nil && isSliceType(src.Type) &&
			types.Identical(types.Unalias(src.Type).Underlying(), types.Unalias(value.Type).Underlying()) {
			return semanticStaticSliceValueProofIR(function, src, analysis, visiting, memo)
		}
	}
	if proof, ok := analysis.DynamicSliceBoundsIR[value.Def]; ok {
		return proof, true
	}
	if proof, ok := analysis.DynamicPhiSlicesIR[value.Def]; ok {
		return proof, true
	}
	if value.Def.Operation == IROpSlice && len(value.Def.Args) > 0 {
		low := function.Value(NoValue)
		if len(value.Def.Args) > 1 {
			low = function.Value(value.Def.Args[1])
		}
		lowZero := low == nil
		if !lowZero {
			if c, ok := constantInt64ValueIR(low); ok && c == 0 {
				lowZero = true
			}
		}
		if lowZero {
			if base, ok := semanticStaticSliceValueProofIR(function, function.Value(value.Def.Args[0]), analysis, visiting, memo); ok &&
				base.Backing != NoValue && base.Length.IsInt64() {
				base.Length.Min = 0
				if analysis.DynamicSliceBoundsIR == nil {
					analysis.DynamicSliceBoundsIR = make(map[*InstructionIR]dynamicSliceProofIR)
				}
				analysis.DynamicSliceBoundsIR[value.Def] = base
				return base, true
			}
		}
	}
	if value.Def.Operation == IROpPhi {
		proof, ok := semanticStaticSlicePhiProofMemoIR(function, value.Def, analysis, visiting, memo)
		if ok {
			analysis.DynamicPhiSlicesIR[value.Def] = proof
		}
		return proof, ok
	}
	if proof, ok := analysis.DynamicAppendBoundsIR[value.Def]; ok {
		return proof.Result, true
	}
	return dynamicSliceProofIR{}, false
}

func semanticInterfaceValueHasResolvedCallTargetsIR(module *ModuleIR, fn *FunctionIR, boxed *InstructionIR) bool {
	if module == nil || fn == nil || boxed == nil || boxed.Operation != IROpMakeInterface || boxed.ID == NoValue || len(boxed.Args) != 1 {
		return false
	}
	c := fn.Value(boxed.Args[0])
	if c == nil || !supportedInterfaceConcreteValue(c.Type) {
		return false
	}
	return mir.EvalValue(fn, boxed.ID, false, func(v *ValueIR, rec func(ValueID) bool) bool {
		if len(v.Users) == 0 {
			return false
		}
		for _, u := range v.Users {
			if u == nil {
				return false
			}
			switch u.Operation {
			case IROpPhi:
				found := false
				for _, e := range u.PhiEdges {
					found = found || e.Value == v.ID
				}
				if !found || !mir.IsInterfaceType(u.Type) || !rec(u.ID) {
					return false
				}
			case IROpChangeInterface:
				if !rec(u.ID) {
					return false
				}
			case IROpCall:
				call := u.Call
				if call == nil || !call.IsInvoke || call.Value != v.ID || len(call.StaticTargets) == 0 || len(call.ExternalTargets) != 0 {
					return false
				}
				seen := make(map[*FunctionIR]bool, len(call.StaticTargets))
				for _, edge := range module.CallEdges {
					if edge == nil || edge.CallSite != u || edge.Kind != CallInterface {
						continue
					}
					if edge.External || edge.Callee == nil || seen[edge.Callee] || !slices.Contains(call.StaticTargets, edge.Callee) {
						return false
					}
					seen[edge.Callee] = true
				}
				if len(seen) != len(call.StaticTargets) {
					return false
				}
			default:
				return false
			}
		}
		return true
	})
}

func attachSpecificMethodViolationIR(callee objectCallee, contract programContract, packagePath string) string {
	if callee.Signature == nil || callee.Signature.Recv() == nil || callee.PkgPath != packagePath {
		return ""
	}
	receiver := callee.Signature.Recv().Type()
	switch {
	case contract.Context == "SockAddr" && isContextType(receiver, packagePath, "SockAddr") && callee.Name == "SetAddrPort":
		switch contract.ID {
		case contractCgroupBind4, contractCgroupBind6,
			contractCgroupConnect4, contractCgroupConnect6,
			contractCgroupSendMsg4, contractCgroupSendMsg6,
			contractCgroupRecvMsg4, contractCgroupRecvMsg6:
			return ""
		default:
			return "SetAddrPort is not writable in //ruraq:section " + contract.Section
		}
	case contract.Context == "SockOpt" && isContextType(receiver, packagePath, "SockOpt") && callee.Name == "SetRetVal":
		if contract.ID == contractCgroupGetSockOpt {
			return ""
		}
		return "SetRetVal is only valid in //ruraq:section cgroup/getsockopt"
	default:
		return ""
	}
}

func validateKernelProjectionSignature(signature *types.Signature, packagePath string) error {
	if signature == nil {
		return nil
	}
	if receiver := signature.Recv(); receiver != nil && isKernelProjectionValueType(receiver.Type(), packagePath) {
		return FormatError("KernelType projection receiver %s must be a pointer", receiver.Type())
	}
	for index := range signature.Params().Len() {
		parameter := signature.Params().At(index)
		if isKernelProjectionValueType(parameter.Type(), packagePath) {
			return FormatError("KernelType projection parameter %s must be a pointer", parameter.Type())
		}
	}
	for index := range signature.Results().Len() {
		result := signature.Results().At(index)
		if isKernelProjectionValueType(result.Type(), packagePath) {
			return FormatError("KernelType projection result %s cannot be returned by value", result.Type())
		}
	}
	return nil
}

func isKernelProjectionValueType(typ types.Type, packagePath string) bool {
	if typ == nil {
		return false
	}
	if _, ok := types.Unalias(typ).Underlying().(*types.Pointer); ok {
		return false
	}
	return isKernelTypeProjectionType(typ, packagePath)
}

// errnoResult accepts only errors whose concrete type is known on every path.
// In particular, the compiler's other error tags have no kernel return ABI.
func semanticFunctionIRIdentity(function *FunctionIR) (string, string, *types.Signature) {
	for current := function; current != nil; current = current.Origin {
		if current.Object != nil {
			object := current.Object
			if object.Pkg() != nil {
				return object.Pkg().Path(), object.Name(), current.Signature
			}
		}
		if current.OriginExt != nil {
			return current.OriginExt.PkgPath, current.OriginExt.Name, current.OriginExt.Signature
		}
		if current.PkgPath != "" || current.Name != "" {
			return current.PkgPath, current.Name, current.Signature
		}
	}
	return "", "", nil
}

func semanticCallIRIdentity(call *CallCommonIR) (string, string, *types.Signature) {
	if call == nil {
		return "", "", nil
	}
	if external := call.StaticExt; external != nil {
		for current := external; current != nil; current = current.Origin {
			if current.PkgPath != "" || current.Name != "" {
				return current.PkgPath, current.Name, current.Signature
			}
		}
	}
	return semanticFunctionIRIdentity(call.StaticCallee)
}

func semanticCallIsIR(call *CallCommonIR, packagePath, name string) bool {
	pkgPath, functionName, _ := semanticCallIRIdentity(call)
	return pkgPath == packagePath && functionName == name
}

func semanticTCContextRedirectIR(call *CallCommonIR, packagePath string) bool {
	pkgPath, name, signature := semanticCallIRIdentity(call)
	if name != "Redirect" || pkgPath != packagePath || signature == nil || signature.Recv() == nil {
		return false
	}
	receiver := signature.Recv().Type()
	for _, spec := range mir.ContractSpecs() {
		if (spec.ProgType == ebpf.SchedCLS || spec.ProgType == ebpf.SchedACT) &&
			spec.ContextName != "" && isContextType(receiver, packagePath, spec.ContextName) {
			return true
		}
	}
	return false
}

func preservesDecisionIR(function *FunctionIR, result, previous ValueID) bool {
	boxed := function.Value(result)
	if boxed == nil || boxed.Def == nil || boxed.Def.Operation != IROpMakeInterface || len(boxed.Def.Args) != 1 {
		return false
	}
	converted := function.Value(boxed.Def.Args[0])
	if converted == nil || !isSyscallErrnoType(converted.Type) || converted.Def == nil ||
		converted.Def.Operation != IROpConvert || len(converted.Def.Args) != 1 {
		return false
	}
	negated := function.Value(converted.Def.Args[0])
	return negated != nil && negated.Def != nil && negated.Def.Operation == IROpUnOp &&
		negated.Def.Token == token.SUB && len(negated.Def.Args) == 1 && negated.Def.Args[0] == previous
}

func semanticErrnoResultIR(function *FunctionIR, id ValueID, seen map[ValueID]bool) bool {
	if function == nil || id == NoValue {
		return false
	}
	if seen[id] {
		return true
	}
	seen[id] = true
	value := function.Value(id)
	if value == nil {
		return false
	}
	if value.Kind == ValConst {
		return value.Const == nil
	}
	if value.Def == nil {
		return false
	}
	switch value.Def.Operation {
	case IROpMakeInterface:
		if len(value.Def.Args) != 1 {
			return false
		}
		concrete := function.Value(value.Def.Args[0])
		if concrete == nil || !isSyscallErrnoType(concrete.Type) {
			return false
		}
		if concrete.Kind == ValConst {
			number, ok := constant.Uint64Val(concrete.Const)
			return ok && number <= 4095
		}
		return true
	case IROpUnOp:
		if value.Def.Token != token.MUL || len(value.Def.Args) != 1 {
			return false
		}
		slot := function.Value(value.Def.Args[0])
		if slot == nil || slot.Def == nil || slot.Def.Operation != IROpAlloc || slot.Def.Heap {
			return false
		}
		for _, use := range slot.Users {
			switch use.Operation {
			case IROpStore:
				if len(use.Args) != 2 || use.Args[0] != slot.ID || !semanticErrnoResultIR(function, use.Args[1], seen) {
					return false
				}
			case IROpUnOp:
				if use.Token != token.MUL {
					return false
				}
			default:
				return false
			}
		}
		return true
	case IROpPhi:
		if len(value.Def.PhiEdges) == 0 {
			return false
		}
		for _, edge := range value.Def.PhiEdges {
			if !semanticErrnoResultIR(function, edge.Value, seen) {
				return false
			}
		}
		return true
	}
	return false
}

func validateEntryReturnPolicyIR(function *FunctionIR, returned *InstructionIR, blocks []*BlockIR, packagePath string, fset *token.FileSet, contract programContract, analysis *functionAnalysis) error {
	if function == nil || returned == nil || returned.Operation != IROpReturn {
		return nil
	}
	position := returned.Position
	if contract.Observes {
		if len(returned.Args) == 1 && function.Signature != nil && function.Signature.Results().Len() == 1 &&
			IsSessionRetProbeFuncType(function.Signature.Results().At(0).Type(), packagePath) {
			return nil
		}
		if len(returned.Args) != 0 {
			return semanticError(fset, position, rejectTarget, "observation entry must have no return value")
		}
		return nil
	}
	if len(returned.Args) == 0 {
		return semanticError(fset, position, rejectTarget, fmt.Sprintf("%s entry must return a value", contract.Section))
	}
	result := function.Value(returned.Args[0])
	if result == nil {
		return semanticError(fset, position, rejectProof, "entry return value is missing from semantic IR")
	}
	if contract.ReturnsErrno && !semanticErrnoResultIR(function, returned.Args[0], make(map[ValueID]bool)) {
		return semanticError(fset, position, rejectTarget, "entry error must be nil or syscall.Errno in the Linux errno range")
	}
	if len(returned.Args) == 1 && isBool(result.Type) {
		return nil
	}
	rangeAtReturn := func(id ValueID) integerRange {
		if analysis == nil {
			return integerRange{}
		}
		return analysis.RangeBeforeIR(returned, id)
	}
	if isRURAQType(result.Type, packagePath, "Verdict") {
		abiMap := contract.VerdictABIMap
		if len(abiMap) == 0 {
			return semanticError(fset, position, rejectTarget, fmt.Sprintf("%s does not return ruraq.Verdict", contract.Section))
		}
		values, ok := reachingVerdictsIR(function, returned.Args[0], rangeAtReturn, packagePath, make(map[ValueID]bool))
		if !ok || len(values) == 0 {
			return semanticError(fset, position, rejectTarget, fmt.Sprintf("%s verdict is not statically proven to be a valid ruraq.Verdict for this hook", contract.Section))
		}
		for v := range values {
			if _, allowed := abiMap[v]; !allowed {
				return semanticError(fset, position, rejectTarget, fmt.Sprintf("%s does not support ruraq.Verdict value %d", contract.Section, v))
			}
		}
		return nil
	}
	switch contract.Returns {
	case returnLSMMac:
		priorIndex := len(function.Params) - 1
		if contract.PriorVerdict >= 0 {
			priorIndex = contract.PriorVerdict
		}
		if priorIndex < 0 || priorIndex >= len(function.Params) {
			return semanticError(fset, position, rejectProof, "LSM entry is missing the previous decision parameter")
		}
		previous := function.Params[priorIndex]
		if preservesDecisionIR(function, returned.Args[0], previous) {
			return nil
		}
		if !isZeroRange(rangeAtReturn(previous)) {
			return semanticError(fset, position, rejectProof, "LSM entry must preserve a nonzero previous decision")
		}
	case returnFlowDissector:
		if result.Kind != ValConst || result.Const == nil || result.Const.Kind() != constant.Bool {
			return semanticError(fset, position, rejectTarget, "flow dissector result must be a constant bool (true or false)")
		}
		if constant.BoolVal(result.Const) && !flowKeysSetBeforeIR(returned, blocks, packagePath) {
			return semanticError(fset, position, rejectProof, "successful flow dissection requires a proven SetFlow call")
		}
	case returnSocketFilter:
		bounds := rangeAtReturn(returned.Args[0])
		if !bounds.IsNonNeg() {
			return semanticError(fset, position, rejectTarget, fmt.Sprintf("%s result must be proven non-negative", contract.Section))
		}
	case returnLSMCgroup, returnCgroupAllowDeny, returnSocketVerdict, returnCgroupEgress, returnCgroupBind:
		bounds := rangeAtReturn(returned.Args[0])
		if !bounds.IsNonNeg() || !bounds.IsInt64() || bounds.Max > 1 {
			return semanticError(fset, position, rejectTarget, fmt.Sprintf("%s result is not proven within [0, 1]", contract.Section))
		}
	case returnStreamParser, returnFmodret, returnAny:
		// Any scalar value of the entry result type is permitted.
	}
	return nil
}

type reachingVerdictsResult struct {
	verdicts map[int64]bool
	ok       bool
}

func reachingVerdictsIR(fn *FunctionIR, id ValueID, rangeAtReturn func(ValueID) integerRange, pkgPath string, _ map[ValueID]bool) (map[int64]bool, bool) {
	if fn == nil || id == NoValue {
		return nil, true
	}
	r := mir.EvalValue(fn, id, reachingVerdictsResult{ok: true}, func(val *ValueIR, rec func(ValueID) reachingVerdictsResult) reachingVerdictsResult {
		if val.Kind == ValConst && val.Const != nil {
			if v, ok := constant.Int64Val(val.Const); ok {
				return reachingVerdictsResult{map[int64]bool{v: true}, true}
			}
			return reachingVerdictsResult{}
		}
		if val.Def == nil {
			return reachingVerdictsResult{}
		}
		switch val.Def.Operation {
		case IROpPhi:
			out := make(map[int64]bool)
			for _, e := range val.Def.PhiEdges {
				sub := rec(e.Value)
				if !sub.ok {
					return reachingVerdictsResult{}
				}
				maps.Copy(out, sub.verdicts)
			}
			return reachingVerdictsResult{out, len(out) > 0}
		case IROpCall:
			if call := val.Def.Call; call != nil {
				ext := call.ExternalFunction()
				if semanticTCContextRedirectIR(call, pkgPath) || isXDPContextRedirect(ext, pkgPath) {
					return reachingVerdictsResult{map[int64]bool{verdictRedirect: true, verdictDrop: true}, true}
				}
				if isSKContextRedirect(ext, pkgPath) {
					return reachingVerdictsResult{map[int64]bool{verdictPass: true, verdictDrop: true}, true}
				}
				if op, ok := resolveMapOperationIR(ext, pkgPath); ok && op.Op == mapOpRedirect {
					out := map[int64]bool{verdictRedirect: true}
					if len(call.Args) >= 3 {
						sub := rec(call.Args[2])
						if !sub.ok {
							return reachingVerdictsResult{}
						}
						maps.Copy(out, sub.verdicts)
					}
					return reachingVerdictsResult{out, true}
				}
				if callee := call.StaticCallee; callee != nil {
					out := make(map[int64]bool)
					for _, blk := range callee.Blocks {
						for _, inst := range blk.Instructions {
							if inst.Operation == IROpReturn && len(inst.Args) == 1 {
								sub, ok := reachingVerdictsIR(callee, inst.Args[0], nil, pkgPath, nil)
								if !ok {
									return reachingVerdictsResult{}
								}
								maps.Copy(out, sub)
							}
						}
					}
					if len(out) > 0 {
						return reachingVerdictsResult{out, true}
					}
				}
			}
		}
		if rangeAtReturn != nil {
			b := rangeAtReturn(val.ID)
			if b.IsInt64() {
				if lo, hi := b.Min, b.Max; lo >= 0 && hi <= verdictAborted {
					out := make(map[int64]bool, hi-lo+1)
					for v := lo; v <= hi; v++ {
						out[v] = true
					}
					return reachingVerdictsResult{out, true}
				}
			}
		}
		return reachingVerdictsResult{}
	})
	return r.verdicts, r.ok
}

func flowKeysSetBeforeIR(returned *InstructionIR, blocks []*BlockIR, packagePath string) bool {
	if returned == nil || returned.Block == nil {
		return false
	}
	for _, block := range blocks {
		if block == nil || !block.Dominates(returned.Block) {
			continue
		}
		for _, instruction := range block.Instructions {
			if instruction == returned {
				break
			}
			if instruction.Operation == IROpCall && semanticCallIsIR(instruction.Call, packagePath, "SetFlow") {
				signature := instruction.Call.StaticCallee
				if signature != nil && signature.Signature != nil && signature.Signature.Recv() != nil &&
					isContextType(signature.Signature.Recv().Type(), packagePath, "FlowDissector") {
					return true
				}
				if instruction.Call.StaticExt != nil && instruction.Call.StaticExt.Signature != nil &&
					instruction.Call.StaticExt.Signature.Recv() != nil &&
					isContextType(instruction.Call.StaticExt.Signature.Recv().Type(), packagePath, "FlowDissector") {
					return true
				}
			}
		}
	}
	return false
}

func validateSemanticStdlibCallIR(instruction *InstructionIR, analysis *functionAnalysis) (bool, rejectionReason, error) {
	if instruction == nil || (instruction.Operation != IROpCall && instruction.Operation != IROpDefer) || instruction.Call == nil ||
		instruction.Block == nil || instruction.Block.Function == nil {
		return false, 0, nil
	}
	call := instruction.Call
	if call.StaticCallee != nil {
		return false, 0, nil
	}
	external := call.ExternalFunction()
	if external == nil {
		return false, 0, nil
	}
	function := instruction.Block.Function
	argument := func(index int) *ValueIR {
		if index < 0 || index >= len(call.Args) {
			return nil
		}
		return function.Value(call.Args[index])
	}

	switch call.StaticResolution.Contract {
	case exactContractSlog:
		if IsSlogAttrConstructorIR(external) {
			return true, rejectProof, nil
		}
		if operation, supported := resolveSlogOperationIR(external); supported {
			_, err := planSlogCallIR(instruction, operation, analysis)
			return true, rejectProof, err
		}
		return true, rejectImplementation, FormatError("log/slog.%s is outside the supported logging subset", external.Name)
	case exactContractContextBackground, exactContractNetUDPAddr, exactContractPtraceRegsPC:
		return true, rejectProof, nil
	case exactContractRuntimeCallers:
		if len(call.Args) != 2 {
			return true, rejectProof, FormatError("runtime.Callers requires (skip, pcs) arguments")
		}
		if skip, ok := constantInt64IR(function, call.Args[0]); !ok || skip != 0 {
			return true, rejectProof, FormatError("runtime.Callers skip must be compile-time constant 0 in eBPF")
		}
		pcsVal := function.Value(call.Args[1])
		layout, hasLayout := staticSliceLayoutOfIR(function, pcsVal, make(map[ValueID]bool))
		if !hasLayout || layout.Backing == NoValue || layout.Length <= 0 {
			return true, rejectProof, FormatError("runtime.Callers requires a fixed-size local stack-backed []uintptr slice")
		}
		return true, rejectProof, nil
	case exactContractNetip:
		if op, ok := ResolveNetipOperationIR(external); ok && op == netipOpParse {
			if len(call.Args) == 1 {
				if arg := argument(0); arg != nil && arg.IsConst() {
					return true, rejectProof, ValidateNetipCall(instruction)
				}
			}
			return true, rejectProof, nil
		}
		return true, rejectProof, ValidateNetipCall(instruction)
	case exactContractErrorsIs:
		left, right := argument(0), argument(1)
		if len(call.Args) != 2 || left == nil || right == nil || !isErrorType(left.Type) || !isErrorType(right.Type) {
			return true, rejectProof, FormatError("errors.Is requires two error arguments")
		}
		return true, rejectProof, nil
	case exactContractBoolToUint8:
		if len(call.Args) != 1 {
			return true, rejectProof, FormatError("boolToUint8 intrinsic requires one bool argument")
		}
		if arg := argument(0); arg == nil || !isBool(arg.Type) {
			return true, rejectProof, FormatError("boolToUint8 intrinsic requires a bool operand")
		}
		return true, rejectProof, nil
	case exactContractEnvTelemetry:
		if !mir.IsEnvTelemetrySignature(external.PkgPath, external.Signature) {
			return true, rejectImplementation, FormatError("%s.%s has an unsupported environment telemetry signature", external.PkgPath, external.Name)
		}
		return true, rejectProof, nil
	case exactContractMathFloatBits:
		argumentTypes := make([]types.Type, len(call.Args))
		for index, id := range call.Args {
			value := function.Value(id)
			if value == nil {
				return true, rejectProof, FormatError("math floating-point bit conversion has an invalid IR operand")
			}
			argumentTypes[index] = value.Type
		}
		return true, rejectProof, ValidateFloatBitsCall(external.Object, argumentTypes, instruction.Type)
	case exactContractMathRandV2:
		if operation, supported := resolveMathRandV2OperationIR(external); supported {
			want := 0
			if operation.bounded {
				want = 1
			}
			if len(call.Args) != want || instruction.Type == nil ||
				!types.Identical(types.Unalias(instruction.Type), types.Unalias(external.Signature.Results().At(0).Type())) {
				return true, rejectProof, FormatError("math/rand/v2.%s has an invalid signature", operation.name)
			}
			return true, rejectProof, nil
		}
	case exactContractTimeStdlib:
		if operation, supported := resolveTimeStdlibOperationIR(external); supported {
			signature := call.Signature()
			if signature == nil {
				return true, rejectImplementation, FormatError("time.%s has no checked signature", external.Name)
			}
			want := signature.Params().Len()
			if signature.Recv() != nil {
				want++
			}
			if len(call.Args) != want {
				return true, rejectImplementation, FormatError("time.%s has %d arguments; want %d", external.Name, len(call.Args), want)
			}
			resultType := instruction.Type
			if operation == timeStdlibNow && !isTimeTimeType(resultType) ||
				(operation == timeStdlibSince || operation == timeStdlibSub) && !isTimeDurationType(resultType) ||
				(operation == timeStdlibNanoseconds || operation == timeStdlibMicroseconds || operation == timeStdlibMilliseconds) && !isTimeDurationType(resultType) && !isInteger(resultType) ||
				operation == timeStdlibAdd && !isTimeTimeType(resultType) ||
				(operation == timeStdlibBefore || operation == timeStdlibAfter || operation == timeStdlibEqual) && !types.Identical(types.Unalias(resultType), types.Typ[types.Bool]) {
				return true, rejectImplementation, FormatError("time.%s has an unsupported result type", external.Name)
			}
			return true, rejectImplementation, nil
		}
	case exactContractByteAlgLeaf:
		if (external.PkgPath == "crypto/subtle" || external.PkgPath == "crypto/internal/fips140/subtle") && external.Name == "XORBytes" {
			if len(call.Args) != 3 {
				return true, rejectProof, FormatError("subtle.XORBytes has %d arguments; want 3", len(call.Args))
			}
			for index, id := range call.Args {
				arg := function.Value(id)
				if arg == nil || !isByteSliceType(arg.Type) {
					return true, rejectProof, FormatError("subtle.XORBytes argument %d must be []byte", index+1)
				}
				if _, bounded := boundedByteSliceLengthIR(arg, analysis, make(map[*ValueIR]bool)); !bounded {
					return true, rejectProof, FormatError("subtle.XORBytes argument %d has no statically bounded length", index+1)
				}
				prov := provenanceForValueIR(arg, instruction, analysis)
				if index == 0 {
					if !mir.CanWriteProvenance(prov, 0) && !byteSliceBackingIsProven(arg, analysis) {
						return true, rejectProof, FormatError("subtle.XORBytes destination has no writable backing proof")
					}
					if prov.ReadOnly {
						return true, rejectProof, FormatError("subtle.XORBytes destination is read-only")
					}
				} else if !mir.CanReadProvenance(prov, 0) && !byteSliceBackingIsProven(arg, analysis) {
					return true, rejectProof, FormatError("subtle.XORBytes argument %d has no readable backing proof", index+1)
				}
			}
			if !types.Identical(types.Unalias(instruction.Type), types.Typ[types.Int]) {
				return true, rejectProof, FormatError("subtle.XORBytes result is not int")
			}
			return true, rejectProof, nil
		}
		return true, rejectProof, ValidateByteAlgLeafCallIR(instruction, analysis)
	case exactContractFNV:
		return true, rejectProof, ValidateHasher(instruction, analysis)
	}
	if external.PkgPath == "log/slog" && external.Name == "SetDefault" {
		return true, rejectRuntime, FormatError("log/slog.SetDefault mutates process-wide runtime state; use a local logger from slog.New")
	}
	if (external.PkgPath == "fmt" || external.PkgPath == "log") &&
		(external.Name == "Print" || external.Name == "Println" || external.Name == "Printf") {
		return true, rejectRuntime, FormatError("%s.%s requires Go runtime semantics; use log/slog or println", external.PkgPath, external.Name)
	}
	if external.PkgPath == "context" && external.Name == "TODO" {
		return true, rejectProof, FormatError("slog.LogAttrs context must be nil or context.Background() in eBPF")
	}
	return false, 0, nil
}

func validateComplexBuiltinIR(instruction *InstructionIR) error {
	if instruction == nil || instruction.Operation != IROpCall || instruction.Call == nil || instruction.Block == nil || instruction.Block.Function == nil {
		return FormatError("complex builtin has no complete MIR call")
	}
	function := instruction.Block.Function
	args := instruction.Call.Args
	switch instruction.Call.Builtin {
	case "complex":
		if len(args) != 2 {
			return FormatError("complex requires two matching float32 or float64 arguments")
		}
		left, right := function.Value(args[0]), function.Value(args[1])
		if left == nil || right == nil || !isFloat(left.Type) || !isFloat(right.Type) ||
			!types.Identical(types.Unalias(left.Type), types.Unalias(right.Type)) || !isComplex(instruction.Type) ||
			complexComponentWidth(instruction.Type) != scalarWidth(left.Type) {
			return FormatError("complex requires two matching float32 or float64 arguments")
		}
	case "real", "imag":
		if len(args) != 1 {
			return FormatError("%s requires one complex argument", instruction.Call.Builtin)
		}
		value := function.Value(args[0])
		if value == nil || !isComplex(value.Type) || !isFloat(instruction.Type) ||
			complexComponentWidth(value.Type) != scalarWidth(instruction.Type) {
			return FormatError("%s requires a complex argument and matching float result", instruction.Call.Builtin)
		}
	default:
		return FormatError("unsupported complex builtin %q", instruction.Call.Builtin)
	}
	return nil
}

// CheckDisallowedStdlibCallsIR scans reachable module functions after
// specialization and reports clear diagnostics for still-reachable stdlib
// runtime calls (e.g. time.Time.AppendFormat or encoding/json.Encoder.Encode)
// before lower-level global/pointer layout passes run.
func CheckDisallowedStdlibCallsIR(module *mir.Module) error {
	if module == nil {
		return nil
	}
	for _, fn := range module.Functions {
		if fn == nil || fn.Source == nil {
			continue
		}
		for _, blk := range fn.Blocks {
			if blk == nil {
				continue
			}
			for _, inst := range blk.Instructions {
				if inst == nil || inst.Operation != IROpCall || inst.Call == nil || inst.Call.StaticExt == nil {
					continue
				}
				ext := inst.Call.StaticExt
				if ext.PkgPath == "time" && (ext.Name == "AppendFormat" || ext.Name == "Format" || ext.Name == "AppendText" || ext.Name == "MarshalText" || ext.Name == "MarshalJSON") {
					return sourceError(fn.Source.Fset, inst.Position, "time.Time formatting requires userspace timezone tables; omit slog.TimeKey via slog.HandlerOptions.ReplaceAttr or pass zero time.Time{} in slog.NewRecord (requires Go runtime semantics)")
				}
				if (ext.PkgPath == "encoding/json" || ext.PkgPath == "encoding/json/v2") && (ext.Name == "Encode" || ext.Name == "Marshal" || ext.Name == "MarshalIndent") {
					return sourceError(fn.Source.Fset, inst.Position, "encoding/json serialization requires Go runtime reflection (requires Go runtime semantics)")
				}
			}
		}
	}
	return nil
}

func resolveSemanticOperationIR(function *ExternalFunc) (semanticOperation, bool) {
	if operation, ok := syncAtomicOperationObject(functionObject(function)); ok {
		name := "sync/atomic." + operation
		return semanticOperation{
			reason: name + " requires sequentially consistent ordering, which the selected BPF target does not guarantee",
		}, true
	}
	if operation, ok := resolveTimeOperationExternal(function); ok {
		return semanticOperation{reason: operation}, true
	}
	if function == nil {
		return semanticOperation{}, false
	}
	switch function.PkgPath {
	case "reflect":
		if function.Name == "ValueOf" || function.Name == "TypeOf" {
			return semanticOperation{reason: "reflect." + function.Name + " requires Go runtime reflection"}, true
		}
	case "encoding/json", "encoding/json/v2":
		if function.Name == "Encode" || function.Name == "Marshal" || function.Name == "MarshalIndent" {
			return semanticOperation{reason: "encoding/json serialization requires Go runtime reflection"}, true
		}
	case "sync":
		if function.Signature != nil && function.Signature.Recv() != nil && mir.IsNamedPointerType(function.Signature.Recv().Type(), "sync", "Pool") && (function.Name == "Get" || function.Name == "Put") {
			return semanticOperation{reason: "sync.Pool requires an immutable static New factory and non-escaping values"}, true
		}
	case "time":
		if function.Name == "AppendFormat" || function.Name == "Format" || function.Name == "AppendText" || function.Name == "MarshalText" || function.Name == "MarshalJSON" {
			return semanticOperation{reason: "time.Time formatting requires userspace timezone tables; omit slog.TimeKey via slog.HandlerOptions.ReplaceAttr or pass zero time.Time{} in slog.NewRecord"}, true
		}
	case "runtime":
		if function.Name == "CallersFrames" || function.Name == "Next" && function.Signature != nil && function.Signature.Recv() != nil && mir.IsNamedPointerType(function.Signature.Recv().Type(), "runtime", "Frames") {
			return semanticOperation{reason: "runtime stack frames require userspace stack metadata"}, true
		}
	case "context":
		if function.Name == "TODO" {
			return semanticOperation{reason: "slog.LogAttrs context must be nil or context.Background() in eBPF"}, true
		}
	case "log/slog":
		if function.Name == "SetDefault" {
			return semanticOperation{reason: "log/slog.SetDefault mutates process-wide runtime state; use a local logger from slog.New"}, true
		}
	case "fmt":
		return semanticOperation{reason: "fmt." + function.Name + " requires Go runtime formatting semantics"}, true
	case "log":
		if function.Name == "Print" || function.Name == "Println" || function.Name == "Printf" {
			return semanticOperation{reason: function.PkgPath + "." + function.Name + " requires Go runtime semantics; use log/slog or println"}, true
		}
	}
	return semanticOperation{}, false
}

func functionObject(function *ExternalFunc) *types.Func {
	if function == nil {
		return nil
	}
	return function.Object
}

func isSupportedClosureIR(function *FunctionIR) bool {
	if function == nil || function.Signature == nil || function.Signature.Variadic() {
		return false
	}
	if mir.IsBoundMethodThunk(function) {
		return true
	}
	if _, ok := function.Syntax.(*ast.FuncLit); !ok {
		return false
	}
	for _, freevarID := range function.FreeVars {
		freevar := function.Value(freevarID)
		if freevar == nil {
			return false
		}
		pointer, ok := types.Unalias(freevar.Type).Underlying().(*types.Pointer)
		if !ok || !isMemoryType(pointer.Elem()) {
			return false
		}
		for _, user := range freevar.Users {
			if user == nil {
				return false
			}
			switch user.Operation {
			case IROpUnOp:
				if user.Token != token.MUL || len(user.Args) == 0 || user.Args[0] != freevar.ID || !isMemoryType(user.Type) ||
					!types.Identical(types.Unalias(user.Type), types.Unalias(pointer.Elem())) {
					return false
				}
			case IROpStore:
				if len(user.Args) < 2 || user.Args[0] != freevar.ID {
					return false
				}
				stored := function.Value(user.Args[1])
				if stored == nil || !isMemoryType(stored.Type) || !types.AssignableTo(stored.Type, pointer.Elem()) {
					return false
				}
			case IROpFieldAddr:
				structure, ok := types.Unalias(pointer.Elem()).Underlying().(*types.Struct)
				if len(user.Args) == 0 || user.Args[0] != freevar.ID || !ok || user.FieldIdx < 0 || user.FieldIdx >= structure.NumFields() ||
					!isMemoryType(structure.Field(user.FieldIdx).Type()) {
					return false
				}
			case IROpIndexAddr:
				array, ok := types.Unalias(pointer.Elem()).Underlying().(*types.Array)
				if len(user.Args) == 0 || user.Args[0] != freevar.ID || !ok || !isMemoryType(array.Elem()) {
					return false
				}
			default:
				return false
			}
		}
	}
	return true
}

func isSupportedClosureFreeVarIR(function *FunctionIR, freevar *ValueIR) bool {
	if function == nil || freevar == nil || !isSupportedClosureIR(function) {
		return false
	}
	for _, candidate := range function.FreeVars {
		if candidate == freevar.ID {
			return true
		}
	}
	return false
}

func isUnsupportedGenericCallIR(function *FunctionIR) bool {
	if function == nil || function.Signature == nil {
		return true
	}
	if len(function.TypeArgs) == 0 {
		return function.TypeParams != nil && function.TypeParams.Len() != 0 || typeContainsTypeParam(function.Signature, make(map[types.Type]bool))
	}
	origin := function.Origin
	if origin == nil || origin.Signature == nil || origin.TypeParams == nil || origin.TypeParams.Len() != len(function.TypeArgs) {
		return true
	}
	for _, typeArgument := range function.TypeArgs {
		if typeContainsTypeParam(typeArgument, make(map[types.Type]bool)) {
			return true
		}
	}
	return typeContainsTypeParam(function.Signature, make(map[types.Type]bool))
}

func typeContainsTypeParam(typ types.Type, seen map[types.Type]bool) bool {
	if typ == nil || seen[typ] {
		return false
	}
	seen[typ] = true
	switch typ := types.Unalias(typ).(type) {
	case *types.TypeParam:
		return true
	case *types.Named:
		for index := range typ.TypeArgs().Len() {
			if typeContainsTypeParam(typ.TypeArgs().At(index), seen) {
				return true
			}
		}
		return typeContainsTypeParam(typ.Underlying(), seen)
	case *types.Pointer:
		return typeContainsTypeParam(typ.Elem(), seen)
	case *types.Array:
		return typeContainsTypeParam(typ.Elem(), seen)
	case *types.Slice:
		return typeContainsTypeParam(typ.Elem(), seen)
	case *types.Map:
		return typeContainsTypeParam(typ.Key(), seen) || typeContainsTypeParam(typ.Elem(), seen)
	case *types.Chan:
		return typeContainsTypeParam(typ.Elem(), seen)
	case *types.Struct:
		for index := range typ.NumFields() {
			if typeContainsTypeParam(typ.Field(index).Type(), seen) {
				return true
			}
		}
	case *types.Tuple:
		for index := range typ.Len() {
			if typeContainsTypeParam(typ.At(index).Type(), seen) {
				return true
			}
		}
	case *types.Signature:
		return typ.Recv() != nil && typeContainsTypeParam(typ.Recv().Type(), seen) ||
			typeContainsTypeParam(typ.Params(), seen) || typeContainsTypeParam(typ.Results(), seen)
	case *types.Interface:
		for index := range typ.NumMethods() {
			if typeContainsTypeParam(typ.Method(index).Type(), seen) {
				return true
			}
		}
	case *types.Union:
		for index := range typ.Len() {
			if typeContainsTypeParam(typ.Term(index).Type(), seen) {
				return true
			}
		}
	}
	return false
}

func sourceFileContextError(path, message string) error {
	fset := token.NewFileSet()
	file := fset.AddFile(path, -1, 1)
	return sourceError(fset, file.Pos(0), message)
}

func rejectMutableGlobalIR(instruction *InstructionIR, fset *token.FileSet, ruraqPackagePath string, channels *channelCompilation, globalLayouts ...*globalLayout) error {
	if instruction == nil || instruction.Block == nil || instruction.Block.Function == nil {
		return nil
	}
	function := instruction.Block.Function
	var global *GlobalIR
	switch instruction.Operation {
	case IROpUnOp:
		if instruction.Token != token.MUL || len(instruction.Args) != 1 {
			break
		}
		global, _, _ = loader.GlobalOrParameterRootIR(function, instruction.Args[0], make(map[ValueID]bool))
		if isMapDescriptorIR(global, ruraqPackagePath) {
			return nil
		}
		if _, isSentinel := SentinelErrorCodeIR(global, ruraqPackagePath); isSentinel {
			return nil
		}
		if channels != nil && ChannelResolveIR(channels, function, instruction.ID).Ok {
			return nil
		}
	case IROpStore:
		if len(instruction.Args) < 2 {
			break
		}
		global, _, _ = loader.GlobalOrParameterRootIR(function, instruction.Args[0], make(map[ValueID]bool))
		stored := function.Value(instruction.Args[1])
		if global != nil && stored != nil && isNetipType(stored.Type) {
			return semanticError(fset, instruction.Position, rejectProof, "cannot reassign a static netip initializer")
		}
	}
	if global == nil {
		return nil
	}
	if isMapDescriptorIR(global, ruraqPackagePath) {
		return nil
	}
	if len(globalLayouts) != 0 && globalLayouts[0] != nil {
		if _, supported := globalLayouts[0].Address(global); supported {
			return nil
		}
		if img := globalLayouts[0].Image; img != nil {
			if _, ok := img.LookupFrozen(global); ok {
				return nil
			}
		}
	}
	return semanticError(fset, instruction.Position, rejectRuntime, fmt.Sprintf("ordinary package variable %s depends on package initialization and is not supported; use a constant", global.Name))
}

func validateLocalFunctionIR(module *ModuleIR, function *FunctionIR, fset *token.FileSet) error {
	if function == nil || function.Signature == nil {
		return semanticError(fset, token.NoPos, rejectProof, "called FunctionIR has no signature")
	}
	allowed := syntacticallyCalledFunctionParametersIR(function)
	if module != nil {
		for index, parameterID := range function.Params {
			parameter := function.Value(parameterID)
			if parameter == nil {
				continue
			}
			_, callbackParameter := module.FunctionParameterIR[parameter]
			if module.InterfaceParamIR[parameter] != nil || callbackParameter {
				if allowed == nil {
					allowed = make(map[int]bool)
				}
				allowed[index] = true
			}
		}
	}
	if !semanticXDPFragmentReadAtIntrinsicIR(module, function) {
		if err := mir.ValidateSubprogramSignature(currentBPF.Subprogram, function.Signature, allowed); err != nil {
			return wrapSemanticError(fset, function.Pos, rejectImplementation, err)
		}
	}
	if function.Syntax == nil && !isStaticMethodExpressionThunkIR(function) && !mir.IsBoundMethodThunk(function) {
		return sourceError(fset, function.Pos, "called function source is unavailable")
	}
	return nil
}

func semanticXDPFragmentReadAtIntrinsicIR(module *ModuleIR, function *FunctionIR) bool {
	if module == nil || function == nil || function.Signature == nil || function.Signature.Recv() == nil || function.Object == nil {
		return false
	}
	callee := objectCallee{
		PkgPath:   function.PkgPath,
		Name:      function.Name,
		Signature: function.Signature,
		Object:    function.Object,
	}
	if !isObjectReaderAt(callee, function.PkgPath) || !isContextType(function.Signature.Recv().Type(), function.PkgPath, "XDP") {
		return false
	}
	found := false
	for _, edge := range module.CallEdges {
		if edge == nil || edge.Callee != function {
			continue
		}
		if edge.Caller == nil || edge.CallSite == nil || !xdpFragmentReadAtCallIR(edge.Caller, edge.CallSite) {
			return false
		}
		found = true
	}
	return found
}

func syntacticallyCalledFunctionParametersIR(function *FunctionIR) map[int]bool {
	parameters := make(map[int]bool)
	if function == nil {
		return parameters
	}
	for index, parameterID := range function.Params {
		parameter := function.Value(parameterID)
		if parameter == nil {
			continue
		}
		if _, ok := types.Unalias(parameter.Type).Underlying().(*types.Signature); !ok {
			continue
		}
		called, valid := false, true
		for _, user := range parameter.Users {
			if user == nil || user.Operation != IROpCall || user.Call == nil {
				valid = false
				break
			}
			if user.Call.Value != parameterID {
				valid = false
				break
			}
			called = true
		}
		if valid && called {
			parameters[index] = true
		}
	}
	return parameters
}

func isStaticMethodExpressionThunkIR(function *FunctionIR) bool {
	if function == nil || function.Signature == nil ||
		!strings.HasPrefix(function.Synthetic, "thunk for func ") || function.Signature.Recv() != nil ||
		len(function.TypeArgs) != 0 || len(function.FreeVars) != 0 || len(function.Blocks) != 1 {
		return false
	}
	block := function.Blocks[0]
	if block == nil || len(block.Instructions) != 2 {
		return false
	}
	call, returned := block.Instructions[0], block.Instructions[1]
	if call == nil || call.Operation != IROpCall || call.Call == nil || call.Call.IsInvoke ||
		len(call.Call.Args) != len(function.Params) {
		return false
	}
	callee := call.Call.StaticCallee
	if callee == nil || callee.Signature == nil || callee.Signature.Recv() == nil ||
		callee.Signature.TypeParams() != nil && callee.Signature.TypeParams().Len() != 0 || len(callee.TypeArgs) != 0 ||
		len(callee.FreeVars) != 0 || len(function.Params) != callee.Signature.Params().Len()+1 ||
		function.Signature.Results().Len() != callee.Signature.Results().Len() {
		return false
	}
	for index, argumentID := range call.Call.Args {
		if argumentID != function.Params[index] {
			return false
		}
		argument := function.Value(argumentID)
		if argument == nil {
			return false
		}
		var parameterType types.Type
		if index == 0 {
			parameterType = callee.Signature.Recv().Type()
		} else {
			parameterType = callee.Signature.Params().At(index - 1).Type()
		}
		if !types.AssignableTo(argument.Type, parameterType) && !mir.SameHydratedType(argument.Type, parameterType, make(map[[2]types.Type]bool)) {
			return false
		}
	}
	for index := 0; index < function.Signature.Results().Len(); index++ {
		if !mir.SameHydratedType(function.Signature.Results().At(index).Type(), callee.Signature.Results().At(index).Type(), make(map[[2]types.Type]bool)) {
			return false
		}
	}
	if returned == nil || returned.Operation != IROpReturn {
		return false
	}
	if len(returned.Args) == 0 {
		return function.Signature.Results().Len() == 0
	}
	return len(returned.Args) == 1 && returned.Args[0] == call.ID
}

func typeContainsNativeInt(typ types.Type, seen map[types.Type]bool) bool {
	if typ == nil || seen[typ] {
		return false
	}
	seen[typ] = true
	switch typ := types.Unalias(typ).(type) {
	case *types.Basic:
		return typ.Kind() == types.Int || typ.Kind() == types.Uint || typ.Kind() == types.Uintptr
	case *types.Named:
		return typeContainsNativeInt(typ.Underlying(), seen)
	case *types.Pointer:
		return typeContainsNativeInt(typ.Elem(), seen)
	case *types.Array:
		return typeContainsNativeInt(typ.Elem(), seen)
	case *types.Slice:
		return typeContainsNativeInt(typ.Elem(), seen)
	case *types.Map:
		return typeContainsNativeInt(typ.Key(), seen) || typeContainsNativeInt(typ.Elem(), seen)
	case *types.Chan:
		return typeContainsNativeInt(typ.Elem(), seen)
	case *types.Struct:
		for index := range typ.NumFields() {
			if typeContainsNativeInt(typ.Field(index).Type(), seen) {
				return true
			}
		}
	case *types.Tuple:
		for index := range typ.Len() {
			if typeContainsNativeInt(typ.At(index).Type(), seen) {
				return true
			}
		}
	case *types.Signature:
		return typ.Recv() != nil && typeContainsNativeInt(typ.Recv().Type(), seen) ||
			typeContainsNativeInt(typ.Params(), seen) || typeContainsNativeInt(typ.Results(), seen)
	case *types.Interface:
		for index := range typ.NumMethods() {
			if typeContainsNativeInt(typ.Method(index).Type(), seen) {
				return true
			}
		}
	case *types.TypeParam:
		return typeContainsNativeInt(typ.Constraint(), seen)
	case *types.Union:
		for index := range typ.Len() {
			if typeContainsNativeInt(typ.Term(index).Type(), seen) {
				return true
			}
		}
	}
	return false
}

func sourceContainsExplicitPanic(syntax ast.Node, message string) bool {
	if syntax == nil || message == "" {
		return false
	}
	found := false
	ast.Inspect(syntax, func(node ast.Node) bool {
		call, ok := node.(*ast.CallExpr)
		if !ok {
			return true
		}
		identifier, ok := call.Fun.(*ast.Ident)
		if !ok || identifier.Name != "panic" || len(call.Args) != 1 {
			return true
		}
		literal, ok := call.Args[0].(*ast.BasicLit)
		if !ok || literal.Kind != token.STRING {
			return true
		}
		value, err := strconv.Unquote(literal.Value)
		found = found || err == nil && value == message
		return true
	})
	return found
}

func sourceError(fset *token.FileSet, pos token.Pos, message string) *diagnosticError {
	err := &diagnosticError{Pos: pos, Operation: "ruraq", Message: message}
	if strings.Contains(message, "directive") || strings.Contains(message, "//ruraq:") {
		err.Phase = PhaseLoad
		err.Code = "invalid-directive"
	}
	if pos != token.NoPos && fset != nil {
		position := fset.Position(pos)
		err.Position = position
	}
	return err
}

func wrapSourceError(fset *token.FileSet, pos token.Pos, err error) error {
	diagnostic := sourceError(fset, pos, fmt.Sprint(err))
	var cause *diagnosticError
	if errors.As(err, &cause) && cause != nil {
		if diagnostic.Phase == "" {
			diagnostic.Phase = cause.Phase
		}
		if diagnostic.Code == "" {
			diagnostic.Code = cause.Code
		}
	}
	diagnostic.Cause = err
	return diagnostic
}

// RejectionReason classifies why semantic validation rejected an operation.
type RejectionReason = rejectionReason

const (
	RejectProof          = rejectProof
	RejectImplementation = rejectImplementation
	RejectTarget         = rejectTarget
	RejectRuntime        = rejectRuntime
)

func SourceError(fset *token.FileSet, pos token.Pos, message string) *diagnosticError {
	return sourceError(fset, pos, message)
}

func WrapSourceError(fset *token.FileSet, pos token.Pos, err error) error {
	return wrapSourceError(fset, pos, err)
}

func SemanticError(fset *token.FileSet, pos token.Pos, reason rejectionReason, message string) error {
	return semanticError(fset, pos, reason, message)
}

func SourceFileContextError(path, message string) error {
	return sourceFileContextError(path, message)
}

func ValidateFunctionSemanticsIR(module *ModuleIR, function *FunctionIR, resources map[string]mapResource, packagePath string, functions map[*FunctionIR]struct{}, fset *token.FileSet, contract programContract, coreEnabled, localTypeIDEnabled bool, analysis *functionAnalysis, async *asyncCompilation, channels *channelCompilation, goMaps goMapCompilation, functionPlan *FunctionPlan, globalLayouts ...*globalLayout) error {
	return validateFunctionSemanticsIR(module, function, resources, packagePath, functions, fset, contract, coreEnabled, localTypeIDEnabled, analysis, async, channels, goMaps, functionPlan, nil, globalLayouts...)
}

// ValidateFunctionSemanticsForTargetIR validates function semantics under an explicit ISA target.
func ValidateFunctionSemanticsForTargetIR(module *ModuleIR, function *FunctionIR, resources map[string]mapResource, packagePath string, functions map[*FunctionIR]struct{}, fset *token.FileSet, contract programContract, coreEnabled, localTypeIDEnabled bool, analysis *functionAnalysis, async *asyncCompilation, channels *channelCompilation, goMaps goMapCompilation, functionPlan *FunctionPlan, target *isa.Target, globalLayouts ...*globalLayout) error {
	return validateFunctionSemanticsIR(module, function, resources, packagePath, functions, fset, contract, coreEnabled, localTypeIDEnabled, analysis, async, channels, goMaps, functionPlan, target, globalLayouts...)
}

// ValidateSourceBodyIR validates reachable natural loops in irFunction.
func ValidateSourceBodyIR(fset *token.FileSet, _ *ast.FuncDecl, _ *types.Info, irFunction *FunctionIR) error {
	return ValidateFunctionLoopsIR(fset, irFunction, nil)
}

func FunctionAnalysisProofsIR(function *FunctionIR, analysis *functionAnalysis, channels *channelCompilation) []ProofWitness {
	return functionAnalysisProofsIR(function, analysis, channels)
}

func ResolveSemanticOperationIR(function *ExternalFunc) (semanticOperation, bool) {
	return resolveSemanticOperationIR(function)
}

func SyncMutexOperationIR(call *CallCommonIR) (string, bool) { return syncMutexOperationIR(call) }

// IsSyncMutexType reports whether typ is sync.Mutex.
func IsSyncMutexType(typ types.Type) bool { return isSyncMutexType(typ) }

// HasSemanticReferrersIR reports whether value has any non-metadata IR users.
func HasSemanticReferrersIR(value *ValueIR) bool { return hasSemanticReferrersIR(value) }

func IsContextAllocationIR(instruction *InstructionIR, packagePath string) bool {
	return isContextAllocationIR(instruction, packagePath)
}

func IsSupportedClosureFreeVarIR(function *FunctionIR, freevar *ValueIR) bool {
	return isSupportedClosureFreeVarIR(function, freevar)
}

func IsEmptyRangeLoopIR(function *FunctionIR, block *BlockIR) bool {
	return isEmptyRangeLoopIR(function, block)
}

func IsSentinelErrorPanicIR(function *FunctionIR, panicInstr *InstructionIR, packagePath string) bool {
	return isSentinelErrorPanicIR(function, panicInstr, packagePath)
}

func IsSentinelErrorPanicArgValueIR(function *FunctionIR, arg *ValueIR, packagePath string) bool {
	return isSentinelErrorPanicArgValueIR(function, arg, packagePath)
}

func IsUnreachablePanicArgumentIR(fn *FunctionIR, value *ValueIR, analysis *functionAnalysis) bool {
	return isUnreachablePanicArgumentIR(fn, value, analysis)
}

func PanicIsStaticallyUnreachableIR(fn *FunctionIR, inst *InstructionIR, analysis *functionAnalysis) bool {
	return panicIsStaticallyUnreachableIR(fn, inst, analysis)
}

func SemanticUnsafePointerConversionIR(source, destination types.Type) bool {
	return semanticUnsafePointerConversionIR(source, destination)
}

func SupportedStaticInterfaceValueIR(function *FunctionIR, instruction *InstructionIR) bool {
	return supportedStaticInterfaceValueIR(function, instruction)
}

func ValidateKernelProjectionDeclarations(pkg *types.Package, fset *token.FileSet, packagePath string) error {
	return validateKernelProjectionDeclarations(pkg, fset, packagePath)
}

func ValidKernelBTFPath(path string, allowEmpty bool) bool {
	return validKernelBTFPath(path, allowEmpty)
}

func WrapSemanticError(fset *token.FileSet, pos token.Pos, reason rejectionReason, err error) error {
	return wrapSemanticError(fset, pos, reason, err)
}

func ReachableBlocksIR(function *FunctionIR) []*BlockIR { return reachableBlocksIR(function) }

// semanticOperation is a Go operation whose implementation needs a target
// contract that ordinary SSA lowering cannot provide.
type semanticOperation struct {
	reason string
}

// Interprocedural memory and control-flow effect analysis (folded from effects.go).

// EffectKind identifies a single side-effect category tracked by static analysis.
type EffectKind uint32

// EffectNone represents the absence of any tracked side effect.
const EffectNone EffectKind = 0

const (
	EffectRead EffectKind = 1 << iota
	EffectWrite
	EffectMayPanic
	EffectAtomic
	EffectHelperCall
	EffectKfuncCall
	EffectMapOp
	EffectChannelOp
	EffectLockOp
	EffectMayBlock
	EffectMayGo
	EffectEscapesValues
	EffectUnknown
)

// EffectMask is a bitmask of EffectKind flags.
type EffectMask uint32

// Has reports whether kind is present in the mask.
func (m EffectMask) Has(kind EffectKind) bool {
	return kind != EffectNone && m&EffectMask(kind) == EffectMask(kind)
}

// Add sets kind in the mask and reports whether the mask changed.
func (m *EffectMask) Add(kind EffectKind) bool {
	next := *m | EffectMask(kind)
	if next == *m {
		return false
	}
	*m = next
	return true
}

// Union returns the bitwise union of two effect masks.
func (m EffectMask) Union(other EffectMask) EffectMask { return m | other }

// Summary is a conservative, MIR-backed summary of memory and control effects for one function.
type Summary struct {
	Reads         map[mir.MemoryRegion]struct{}
	Writes        map[mir.MemoryRegion]struct{}
	ReadAccesses  map[mir.MemoryAccess]struct{}
	WriteAccesses map[mir.MemoryAccess]struct{}
	MayPanic      bool
	HasAtomic     bool
	HasHelperCall bool
	HasKfuncCall  bool
	HasMapOp      bool
	HasChannelOp  bool
	HasLockOp     bool
	EscapesValues bool
	MayBlock      bool
	MayGo         bool
	Unknown       bool
}

// NewSummary returns a Summary with initialized memory effect sets.
func NewSummary() Summary {
	return Summary{
		Reads:         make(map[mir.MemoryRegion]struct{}),
		Writes:        make(map[mir.MemoryRegion]struct{}),
		ReadAccesses:  make(map[mir.MemoryAccess]struct{}),
		WriteAccesses: make(map[mir.MemoryAccess]struct{}),
	}
}

// Clone returns a deep copy of s.
func (s Summary) Clone() Summary {
	cp := s
	cp.Reads, cp.Writes = maps.Clone(s.Reads), maps.Clone(s.Writes)
	cp.ReadAccesses, cp.WriteAccesses = maps.Clone(s.ReadAccesses), maps.Clone(s.WriteAccesses)
	return cp
}

// Mask returns the compact EffectMask representation of s.
func (s Summary) Mask() EffectMask {
	var m EffectMask
	for _, f := range []struct {
		on   bool
		kind EffectKind
	}{
		{len(s.Reads) > 0 || len(s.ReadAccesses) > 0, EffectRead},
		{len(s.Writes) > 0 || len(s.WriteAccesses) > 0, EffectWrite},
		{s.MayPanic, EffectMayPanic},
		{s.HasAtomic, EffectAtomic},
		{s.HasHelperCall, EffectHelperCall},
		{s.HasKfuncCall, EffectKfuncCall},
		{s.HasMapOp, EffectMapOp},
		{s.HasChannelOp, EffectChannelOp},
		{s.HasLockOp, EffectLockOp},
		{s.MayBlock, EffectMayBlock},
		{s.MayGo, EffectMayGo},
		{s.EscapesValues, EffectEscapesValues},
		{s.Unknown, EffectUnknown},
	} {
		if f.on {
			m.Add(f.kind)
		}
	}
	return m
}

func addEffectSet[T comparable](dst *map[T]struct{}, v T) bool {
	if _, ok := (*dst)[v]; ok {
		return false
	}
	if *dst == nil {
		*dst = make(map[T]struct{})
	}
	(*dst)[v] = struct{}{}
	return true
}

func mergeEffectSet[T comparable](dst *map[T]struct{}, src map[T]struct{}) bool {
	changed := false
	for k := range src {
		if addEffectSet(dst, k) {
			changed = true
		}
	}
	return changed
}

// AddRead records a read of region and reports whether s changed.
func (s *Summary) AddRead(r mir.MemoryRegion) bool { return addEffectSet(&s.Reads, r) }

// AddWrite records a write to region and reports whether s changed.
func (s *Summary) AddWrite(r mir.MemoryRegion) bool { return addEffectSet(&s.Writes, r) }

// AddReadAccess records a ranged read access and reports whether s changed.
func (s *Summary) AddReadAccess(a mir.MemoryAccess) bool { return addEffectSet(&s.ReadAccesses, a) }

// AddWriteAccess records a ranged write access and reports whether s changed.
func (s *Summary) AddWriteAccess(a mir.MemoryAccess) bool { return addEffectSet(&s.WriteAccesses, a) }

// Merge joins other into s monotonically and reports whether s changed.
func (s *Summary) Merge(other Summary) bool {
	changed := mergeEffectSet(&s.Reads, other.Reads)
	changed = mergeEffectSet(&s.Writes, other.Writes) || changed
	changed = mergeEffectSet(&s.ReadAccesses, other.ReadAccesses) || changed
	changed = mergeEffectSet(&s.WriteAccesses, other.WriteAccesses) || changed
	for _, b := range []struct {
		dst *bool
		src bool
	}{
		{&s.MayPanic, other.MayPanic},
		{&s.HasAtomic, other.HasAtomic},
		{&s.HasHelperCall, other.HasHelperCall},
		{&s.HasKfuncCall, other.HasKfuncCall},
		{&s.HasMapOp, other.HasMapOp},
		{&s.HasChannelOp, other.HasChannelOp},
		{&s.HasLockOp, other.HasLockOp},
		{&s.EscapesValues, other.EscapesValues},
		{&s.MayBlock, other.MayBlock},
		{&s.MayGo, other.MayGo},
		{&s.Unknown, other.Unknown},
	} {
		if b.src && !*b.dst {
			*b.dst = true
			changed = true
		}
	}
	return changed
}

// EffectHooks supplies package-specific external call classifiers used by interprocedural effect analysis.
type EffectHooks struct {
	AtomicEffect        func(obj *types.Func) (reads, writes, ok bool)
	MapEffect           func(callee *mir.ExternalFunc, packagePath string) (reads, writes, ok bool)
	KernelCallEffect    func(callee *mir.ExternalFunc, packagePath string) (writesPacket, ok bool)
	IsKnownExternalPure func(callee *mir.ExternalFunc) bool
}

type effectBuilder struct {
	module   *mir.Module
	function *mir.Func
	resolver mir.RegionResolver
	hooks    EffectHooks
}

// ComputeEffectSummaries computes direct memory effects and closes them over the statically known call graph.
func ComputeEffectSummaries(module *mir.Module, hooks EffectHooks) (map[*mir.Func]mir.EffectSummary, error) {
	if module == nil {
		return nil, diag.Errorf("ruraq: cannot compute effects for a nil IR module")
	}
	direct := make(map[*mir.Func]mir.EffectSummary, len(module.Functions))
	for _, fn := range module.Functions {
		b := effectBuilder{module: module, function: fn, resolver: mir.RegionResolver{Module: module}, hooks: hooks}
		if fn.Source != nil {
			b.resolver.Sizes = fn.Source.TypesSizes
		}
		summary := NewEffectSummary()
		for _, blk := range fn.Blocks {
			for _, inst := range blk.Instructions {
				if err := b.addInstructionEffects(&summary, inst); err != nil {
					return nil, err
				}
			}
		}
		direct[fn] = summary
	}
	summaries := make(map[*mir.Func]mir.EffectSummary, len(module.Functions))
	for fn, s := range direct {
		summaries[fn] = CloneEffectSummary(s)
	}
	for pass := 0; pass <= len(module.Functions); pass++ {
		changed := false
		for _, fn := range module.Functions {
			next := CloneEffectSummary(direct[fn])
			b := effectBuilder{module: module, function: fn, resolver: mir.RegionResolver{Module: module}, hooks: hooks}
			if fn.Source != nil {
				b.resolver.Sizes = fn.Source.TypesSizes
			}
			for _, edge := range fn.Calls {
				if edge.Callee == nil {
					if !knownCallEdgeEffect(module, edge, hooks) {
						next.Unknown = true
					}
					continue
				}
				if err := b.substituteCallEffects(&next, edge, summaries[edge.Callee]); err != nil {
					return nil, err
				}
			}
			if !EqualEffectSummary(summaries[fn], next) {
				summaries[fn] = next
				changed = true
			}
		}
		if !changed {
			result := make(map[*mir.Func]mir.EffectSummary, len(summaries))
			for fn, s := range summaries {
				fn.Effects = CloneEffectSummary(s)
				appendEffectSummaryProofs(module, fn, s)
				result[fn] = CloneEffectSummary(s)
			}
			return result, nil
		}
	}
	return nil, diag.Errorf("ruraq: interprocedural effect analysis did not converge")
}

func appendEffectSummaryProofs(module *mir.Module, fn *mir.Func, summary mir.EffectSummary) {
	for _, ef := range []struct {
		mode     mir.MemoryAccessMode
		accesses map[mir.MemoryAccess]struct{}
	}{
		{mir.MemoryRead, summary.ReadAccesses},
		{mir.MemoryWrite, summary.WriteAccesses},
	} {
		mn := accessModeName(ef.mode)
		for _, access := range sortedMemoryAccesses(ef.accesses) {
			origin := mir.MemoryRegionOwnerValue(access.Region)
			base := mir.ProofWitness{
				Function: fn.QualifiedName(), Position: fn.Pos, Origin: origin,
				AccessMode: ef.mode, MemoryAccess: access, HasMemoryAccess: true, Target: "BPF verifier memory model",
			}
			p1 := base
			p1.Rule = mir.ProofMemoryRegion
			p1.Subject = fmt.Sprintf("interprocedural %v through region %d", mn, access.Region.Kind)
			p1.Reason = fmt.Sprintf("closed effect summary preserves region identity owned by %s", mir.MemoryRegionOwnerName(access.Region))
			mir.AppendUniqueMemoryProof(module, p1)
			p2 := base
			p2.Rule = mir.ProofMemoryRange
			p2.Subject = fmt.Sprintf("interprocedural %v interval", mn)
			p2.Reason = mir.MemoryRangeWitnessReason(access.Range)
			mir.AppendUniqueMemoryProof(module, p2)
		}
	}
	if summary.Unknown {
		mir.AppendUniqueMemoryProof(module, mir.ProofWitness{
			Rule: mir.ProofMemoryUnknown, Function: fn.QualifiedName(), Position: fn.Pos,
			Subject: "unknown interprocedural memory effect",
			Reason:  "an unresolved call or alias remains conservative and invalidates potentially affected facts",
			Target:  "BPF verifier memory model",
		})
	}
}

func accessModeName(mode mir.MemoryAccessMode) string {
	if mode == mir.MemoryWrite {
		return "write"
	}
	return "read"
}

// NewEffectSummary returns an initialized mir.EffectSummary.
func NewEffectSummary() mir.EffectSummary {
	return mir.EffectSummary{
		ReadRegions: make(map[mir.MemoryRegion]struct{}), WriteRegions: make(map[mir.MemoryRegion]struct{}),
		ReadParameters: make(map[int]struct{}), WriteParameters: make(map[int]struct{}),
		ReadCaptures: make(map[int]struct{}), WriteCaptures: make(map[int]struct{}),
		ReadAccesses: make(map[mir.MemoryAccess]struct{}), WriteAccesses: make(map[mir.MemoryAccess]struct{}),
	}
}

// AddCallEffects records the direct effects of call into summary.
func AddCallEffects(module *mir.Module, fn *mir.Func, resolver mir.RegionResolver, summary *mir.EffectSummary, call *mir.CallCommon, hooks EffectHooks) error {
	return (effectBuilder{module: module, function: fn, resolver: resolver, hooks: hooks}).addCallEffects(summary, call)
}

// CloneEffectSummary returns a deep copy of summary.
func CloneEffectSummary(s mir.EffectSummary) mir.EffectSummary {
	c := NewEffectSummary()
	maps.Copy(c.ReadRegions, s.ReadRegions)
	maps.Copy(c.WriteRegions, s.WriteRegions)
	maps.Copy(c.ReadParameters, s.ReadParameters)
	maps.Copy(c.WriteParameters, s.WriteParameters)
	maps.Copy(c.ReadCaptures, s.ReadCaptures)
	maps.Copy(c.WriteCaptures, s.WriteCaptures)
	maps.Copy(c.ReadAccesses, s.ReadAccesses)
	maps.Copy(c.WriteAccesses, s.WriteAccesses)
	c.EscapesValues, c.MayBlock, c.MayGo, c.MayPanic, c.Unknown = s.EscapesValues, s.MayBlock, s.MayGo, s.MayPanic, s.Unknown
	return c
}

func (b effectBuilder) addInstructionEffects(s *mir.EffectSummary, inst *mir.Inst) error {
	for _, ref := range inst.Reads {
		addMemoryEffect(s, ref, false)
	}
	for _, ref := range inst.Writes {
		addMemoryEffect(s, ref, true)
	}
	switch inst.Operation {
	case mir.OpCall:
		if plan, ok := b.module.BoundedRecursionIR[inst]; ok && len(plan.Results) != 0 {
			return nil
		}
		return b.addCallEffects(s, inst.Call)
	case mir.OpGo:
		s.MayGo = true
	case mir.OpSend:
		s.MayBlock = true
	case mir.OpSelect:
		if inst.Select != nil && inst.Select.Blocking {
			s.MayBlock = true
		}
	case mir.OpPanic:
		s.MayPanic = true
	case mir.OpUnOp:
		if inst.Token == token.ARROW {
			s.MayBlock = true
		}
	case mir.OpBinOp:
		if inst.Token == token.QUO || inst.Token == token.REM {
			s.MayPanic = true
		}
	case mir.OpIndex, mir.OpIndexAddr, mir.OpField, mir.OpFieldAddr:
		s.MayPanic = true
	case mir.OpTypeAssert:
		if !inst.CommaOk {
			s.MayPanic = true
		}
	case mir.OpReturn:
		for _, id := range inst.Args {
			if r := b.function.Value(id); r != nil && valueMayCarryReference(r.Type) && b.referenceEscapes(r) {
				s.EscapesValues = true
			}
		}
	case mir.OpStore:
		if len(inst.Args) >= 2 {
			val, addr := b.function.Value(inst.Args[1]), b.function.Value(inst.Args[0])
			if val != nil && addr != nil && valueMayCarryReference(val.Type) && b.valueMayEscapeThrough(addr) {
				s.EscapesValues = true
			}
		}
	}
	return nil
}

func (b effectBuilder) addCallEffects(s *mir.EffectSummary, call *mir.CallCommon) error {
	if call == nil {
		return nil
	}
	if call.Builtin != "" {
		switch call.Builtin {
		case "copy":
			if len(call.Args) == 2 {
				addMemoryEffect(s, b.resolver.Reference(b.function, call.Args[0]), true)
				addMemoryEffect(s, b.resolver.Reference(b.function, call.Args[1]), false)
			}
		case "clear", "delete", "close":
			if len(call.Args) != 0 {
				addMemoryEffect(s, b.resolver.Reference(b.function, call.Args[0]), true)
			}
		case "append":
			for i, arg := range call.Args {
				addMemoryEffect(s, b.resolver.Reference(b.function, arg), i == 0)
			}
		case "panic":
			s.MayPanic = true
		}
		return nil
	}
	if call.StaticExt == nil {
		for i, ext := range call.ExternalTargets {
			var res mir.CallResolution
			if i < len(call.TargetResolutions) {
				res = call.TargetResolutions[i]
			}
			b.addExternalCallEffects(s, call, ext, res)
		}
		return nil
	}
	b.addExternalCallEffects(s, call, call.StaticExt, call.StaticResolution)
	return nil
}

func (b effectBuilder) addExternalCallEffects(s *mir.EffectSummary, call *mir.CallCommon, callee *mir.ExternalFunc, res mir.CallResolution) {
	if callee == nil || res.Contract == mir.ExactContractEnvTelemetry ||
		(res.Contract == mir.ExactContractUnsafe && isUnsafeSliceDataExternal(callee)) {
		return
	}
	if res.Contract == mir.ExactContractSemanticOp && b.hooks.AtomicEffect != nil {
		if reads, writes, ok := b.hooks.AtomicEffect(callee.Object); ok && len(call.Args) != 0 {
			ref := b.resolver.Reference(b.function, call.Args[0])
			if reads {
				addMemoryEffect(s, ref, false)
			}
			if writes {
				addMemoryEffect(s, ref, true)
			}
			return
		}
	}
	if res.Contract == mir.ExactContractCompilerIntrinsic {
		if b.hooks.MapEffect != nil {
			if reads, writes, ok := b.hooks.MapEffect(callee, b.module.SourcePackagePath); ok {
				if len(call.Args) != 0 {
					ref := b.resolver.Reference(b.function, call.Args[0])
					if writes {
						addMemoryEffect(s, ref, true)
					}
					if reads {
						addMemoryEffect(s, ref, false)
					}
				}
				return
			}
		}
		if b.hooks.KernelCallEffect != nil {
			if writesPkt, reg := b.hooks.KernelCallEffect(callee, b.module.SourcePackagePath); reg && writesPkt {
				s.WriteRegions[mir.MemoryRegion{Kind: mir.RegionPacket}] = struct{}{}
				return
			}
		}
		if spec, ok := mir.LookupOpSpec(callee.PkgPath + "." + callee.Name); ok && spec.Flags&mir.InvalidatesPkt != 0 {
			s.WriteRegions[mir.MemoryRegion{Kind: mir.RegionPacket}] = struct{}{}
		}
	}
}

func (b effectBuilder) substituteCallEffects(dst *mir.EffectSummary, edge *mir.CallEdge, src mir.EffectSummary) error {
	mergeRegionEffects(dst, src)
	addCallAccessEffects(dst, edge, src, b.resolver)
	for _, group := range []struct {
		indices  map[int]struct{}
		accesses map[mir.MemoryAccess]struct{}
		kind     mir.RegionKind
		vals     []mir.ValueID
		write    bool
	}{
		{src.ReadParameters, src.ReadAccesses, mir.RegionBorrowed, edge.Arguments, false},
		{src.WriteParameters, src.WriteAccesses, mir.RegionBorrowed, edge.Arguments, true},
		{src.ReadCaptures, src.ReadAccesses, mir.RegionCaptured, edge.Captures, false},
		{src.WriteCaptures, src.WriteAccesses, mir.RegionCaptured, edge.Captures, true},
	} {
		for idx := range group.indices {
			if hasParameterAccess(group.accesses, group.kind, idx) {
				continue
			}
			if idx >= len(group.vals) {
				dst.Unknown = true
				continue
			}
			addMemoryEffect(dst, b.resolver.Reference(b.function, group.vals[idx]), group.write)
		}
	}
	return nil
}

func hasParameterAccess(accesses map[mir.MemoryAccess]struct{}, kind mir.RegionKind, index int) bool {
	for a := range accesses {
		if a.Region.Kind == kind && ((kind == mir.RegionBorrowed && a.Region.ParameterIndex == index) || (kind == mir.RegionCaptured && a.Region.CaptureIndex == index)) {
			return true
		}
	}
	return false
}

func addMemoryEffect(s *mir.EffectSummary, ref mir.MemoryRef, write bool) {
	if ref.Unknown || len(ref.Regions) == 0 {
		s.Unknown = true
		return
	}
	for _, region := range ref.Regions {
		access := mir.MemoryAccess{Region: region, Range: ref.Range}
		if write {
			s.WriteAccesses[access] = struct{}{}
		} else {
			s.ReadAccesses[access] = struct{}{}
		}
		switch region.Kind {
		case mir.RegionBorrowed:
			if write {
				s.WriteParameters[region.ParameterIndex] = struct{}{}
			} else {
				s.ReadParameters[region.ParameterIndex] = struct{}{}
			}
		case mir.RegionCaptured:
			if write {
				s.WriteCaptures[region.CaptureIndex] = struct{}{}
			} else {
				s.ReadCaptures[region.CaptureIndex] = struct{}{}
			}
		case mir.RegionUnknown:
			s.Unknown = true
		default:
			if write {
				s.WriteRegions[region] = struct{}{}
			} else {
				s.ReadRegions[region] = struct{}{}
			}
		}
	}
}

func mergeRegionEffects(dst *mir.EffectSummary, src mir.EffectSummary) {
	maps.Copy(dst.ReadRegions, src.ReadRegions)
	maps.Copy(dst.WriteRegions, src.WriteRegions)
	maps.Copy(dst.ReadParameters, src.ReadParameters)
	maps.Copy(dst.WriteParameters, src.WriteParameters)
	maps.Copy(dst.ReadCaptures, src.ReadCaptures)
	maps.Copy(dst.WriteCaptures, src.WriteCaptures)
	dst.EscapesValues = dst.EscapesValues || src.EscapesValues
	dst.MayBlock = dst.MayBlock || src.MayBlock
	dst.MayGo = dst.MayGo || src.MayGo
	dst.MayPanic = dst.MayPanic || src.MayPanic
	dst.Unknown = dst.Unknown || src.Unknown
}

func addCallAccessEffects(dst *mir.EffectSummary, edge *mir.CallEdge, src mir.EffectSummary, resolver mir.RegionResolver) {
	for _, a := range sortedMemoryAccesses(src.ReadAccesses) {
		addCallAccessEffect(dst, edge, a, false, resolver)
	}
	for _, a := range sortedMemoryAccesses(src.WriteAccesses) {
		addCallAccessEffect(dst, edge, a, true, resolver)
	}
}

func addCallAccessEffect(dst *mir.EffectSummary, edge *mir.CallEdge, access mir.MemoryAccess, write bool, resolver mir.RegionResolver) {
	var val *mir.Value
	switch access.Region.Kind {
	case mir.RegionBorrowed:
		if access.Region.ParameterIndex < 0 || access.Region.ParameterIndex >= len(edge.Arguments) {
			dst.Unknown = true
			return
		}
		val = edge.Caller.Value(edge.Arguments[access.Region.ParameterIndex])
	case mir.RegionCaptured:
		if access.Region.CaptureIndex < 0 || access.Region.CaptureIndex >= len(edge.Captures) {
			dst.Unknown = true
			return
		}
		val = edge.Caller.Value(edge.Captures[access.Region.CaptureIndex])
	case mir.RegionStack, mir.RegionScratchpad, mir.RegionSliceBacking, mir.RegionLocalMap:
		return
	default:
		if write {
			dst.WriteAccesses[access] = struct{}{}
		} else {
			dst.ReadAccesses[access] = struct{}{}
		}
		appendCallAccessProofs(resolver.Module, edge, mir.MemoryRegionOwnerValue(access.Region), access, write)
		return
	}
	if val == nil {
		dst.Unknown = true
		return
	}
	ref := resolver.Reference(edge.Caller, val.ID)
	if ref.Unknown || len(ref.Regions) == 0 {
		dst.Unknown = true
		mode := memoryAccessMode(write)
		mir.AppendUniqueMemoryProof(resolver.Module, mir.ProofWitness{
			Rule: mir.ProofMemoryUnknown, Function: edge.Caller.QualifiedName(), Position: edge.Position,
			Subject: fmt.Sprintf("call to %s has unknown %s effect", edge.TargetName, accessModeName(mode)),
			Reason:  "argument region substitution failed; consumers must invalidate potentially aliased memory",
			Origin:  val, AccessMode: mode, Target: "BPF verifier memory model",
		})
		return
	}
	rng := composeMemoryRanges(ref.Range, access.Range)
	for _, region := range ref.Regions {
		mapped := mir.MemoryAccess{Region: region, Range: rng}
		if write {
			dst.WriteAccesses[mapped] = struct{}{}
		} else {
			dst.ReadAccesses[mapped] = struct{}{}
		}
		appendCallAccessProofs(resolver.Module, edge, val, mapped, write)
	}
}

func appendCallAccessProofs(module *mir.Module, edge *mir.CallEdge, origin *mir.Value, access mir.MemoryAccess, write bool) {
	if module == nil || edge == nil || edge.Caller == nil {
		return
	}
	mode := memoryAccessMode(write)
	mn := accessModeName(mode)
	target := edge.TargetName
	if target == "" && edge.Callee != nil {
		target = edge.Callee.QualifiedName()
	}
	base := mir.ProofWitness{
		Function: edge.Caller.QualifiedName(), Position: edge.Position, Origin: origin,
		AccessMode: mode, MemoryAccess: access, HasMemoryAccess: true, Target: "BPF verifier memory model",
	}
	p1 := base
	p1.Rule = mir.ProofMemoryRegion
	p1.Subject = fmt.Sprintf("call to %s substitutes %s region %d", target, mn, access.Region.Kind)
	p1.Reason = fmt.Sprintf("callee effect is mapped to region owned by %s at this call site", mir.MemoryRegionOwnerName(access.Region))
	mir.AppendUniqueMemoryProof(module, p1)
	p2 := base
	p2.Rule = mir.ProofMemoryRange
	p2.Subject = fmt.Sprintf("call to %s substitutes %s byte range", target, mn)
	p2.Reason = mir.MemoryRangeWitnessReason(access.Range)
	mir.AppendUniqueMemoryProof(module, p2)
}

func memoryAccessMode(write bool) mir.MemoryAccessMode {
	if write {
		return mir.MemoryWrite
	}
	return mir.MemoryRead
}

func sortedMemoryAccesses(accesses map[mir.MemoryAccess]struct{}) []mir.MemoryAccess {
	out := make([]mir.MemoryAccess, 0, len(accesses))
	for a := range accesses {
		out = append(out, a)
	}
	sort.Slice(out, func(i, j int) bool { return memoryAccessLess(out[i], out[j]) })
	return out
}

func memoryAccessLess(l, r mir.MemoryAccess) bool {
	lr, rr := l.Region, r.Region
	if lr.Kind != rr.Kind {
		return lr.Kind < rr.Kind
	}
	lf, rf := "", ""
	if lr.Function != nil {
		lf = lr.Function.QualifiedName()
	}
	if rr.Function != nil {
		rf = rr.Function.QualifiedName()
	}
	if lf != rf {
		return lf < rf
	}
	if lr.ParameterIndex != rr.ParameterIndex {
		return lr.ParameterIndex < rr.ParameterIndex
	}
	if lr.CaptureIndex != rr.CaptureIndex {
		return lr.CaptureIndex < rr.CaptureIndex
	}
	if lp, rp := memoryRegionOwnerPosition(lr), memoryRegionOwnerPosition(rr); lp != rp {
		return lp < rp
	}
	if ln, rn := mir.MemoryRegionOwnerName(lr), mir.MemoryRegionOwnerName(rr); ln != rn {
		return ln < rn
	}
	if lv, rv := memoryRegionOwnerString(lr), memoryRegionOwnerString(rr); lv != rv {
		return lv < rv
	}
	la, ra := l.Range, r.Range
	if la.OffsetKnown != ra.OffsetKnown {
		return la.OffsetKnown
	}
	if la.Offset != ra.Offset {
		return la.Offset < ra.Offset
	}
	if la.SizeKnown != ra.SizeKnown {
		return la.SizeKnown
	}
	if la.Size != ra.Size {
		return la.Size < ra.Size
	}
	return !la.ToEnd && ra.ToEnd
}

func memoryRegionOwnerPosition(region mir.MemoryRegion) token.Pos {
	if region.FunctionIR != nil && region.OwnerID != mir.NoValue {
		if v := region.FunctionIR.Value(region.OwnerID); v != nil {
			return v.Pos
		}
	}
	if owner, ok := region.Owner.(interface{ Pos() token.Pos }); ok {
		return owner.Pos()
	}
	return token.NoPos
}

func memoryRegionOwnerString(region mir.MemoryRegion) string {
	if region.FunctionIR != nil && region.OwnerID != mir.NoValue {
		if v := region.FunctionIR.Value(region.OwnerID); v != nil {
			return v.String()
		}
	}
	if owner, ok := region.Owner.(interface{ String() string }); ok {
		return owner.String()
	}
	if region.Owner == nil {
		return ""
	}
	return fmt.Sprintf("%T", region.Owner)
}

func composeMemoryRanges(base, nested mir.MemoryAccessRange) mir.MemoryAccessRange {
	const maxInt64 = int64(^uint64(0) >> 1)
	if !base.OffsetKnown || !nested.OffsetKnown || nested.Offset < 0 || base.Offset < 0 || nested.Offset > maxInt64-base.Offset {
		return mir.MemoryAccessRange{}
	}
	if base.SizeKnown {
		if base.Size < 0 || nested.Offset > base.Size {
			return mir.MemoryAccessRange{}
		}
		if rem := base.Size - nested.Offset; nested.SizeKnown && (nested.Size < 0 || nested.Size > rem) {
			return mir.MemoryAccessRange{}
		}
	}
	c := nested
	c.Offset += base.Offset
	if base.SizeKnown && (nested.ToEnd || !nested.SizeKnown) {
		if rem := base.Size - nested.Offset; rem < 0 {
			return mir.MemoryAccessRange{}
		} else {
			c.Size, c.SizeKnown, c.ToEnd = rem, true, false
		}
	}
	return c
}

// EqualEffectSummary reports whether two interprocedural effect summaries are identical.
func EqualEffectSummary(l, r mir.EffectSummary) bool {
	return l.EscapesValues == r.EscapesValues && l.MayBlock == r.MayBlock && l.MayGo == r.MayGo &&
		l.MayPanic == r.MayPanic && l.Unknown == r.Unknown &&
		maps.Equal(l.ReadRegions, r.ReadRegions) && maps.Equal(l.WriteRegions, r.WriteRegions) &&
		maps.Equal(l.ReadParameters, r.ReadParameters) && maps.Equal(l.WriteParameters, r.WriteParameters) &&
		maps.Equal(l.ReadCaptures, r.ReadCaptures) && maps.Equal(l.WriteCaptures, r.WriteCaptures) &&
		maps.Equal(l.ReadAccesses, r.ReadAccesses) && maps.Equal(l.WriteAccesses, r.WriteAccesses)
}

func knownCallEdgeEffect(module *mir.Module, edge *mir.CallEdge, hooks EffectHooks) bool {
	if edge == nil || edge.TargetName == "" || edge.CallSite == nil || edge.CallSite.Call == nil {
		return true
	}
	common := edge.CallSite.Call
	if common.Builtin != "" || common.StaticResolution.Contract == mir.ExactContractEnvTelemetry {
		return true
	}
	fn := common.StaticExt
	if fn == nil {
		return false
	}
	if mir.IsEnvTelemetrySignature(fn.PkgPath, fn.Signature) || isSupportedTimeCallIR(fn) {
		return true
	}
	if hooks.IsKnownExternalPure != nil && hooks.IsKnownExternalPure(fn) {
		return true
	}
	if hooks.MapEffect != nil {
		if _, _, ok := hooks.MapEffect(fn, module.SourcePackagePath); ok {
			return true
		}
	}
	if hooks.KernelCallEffect != nil {
		if _, ok := hooks.KernelCallEffect(fn, module.SourcePackagePath); ok {
			return true
		}
	}
	if spec, ok := mir.LookupOpSpec(fn.PkgPath + "." + fn.Name); ok && spec.Flags&mir.Pure != 0 {
		return true
	}
	return fn.PkgPath == module.SourcePackagePath && fn.Object != nil && fn.Object.Pkg() != nil && fn.Object.Pkg().Path() == module.SourcePackagePath
}

func isUnsafeSliceDataExternal(fn *mir.ExternalFunc) bool {
	return fn != nil && fn.PkgPath == "unsafe" && fn.Name == "SliceData" && fn.Signature != nil &&
		fn.Signature.Recv() == nil && fn.Signature.Params().Len() == 1 && fn.Signature.Results().Len() == 1
}

func isSupportedTimeCallIR(fn *mir.ExternalFunc) bool {
	if fn == nil || fn.PkgPath != "time" || fn.Object == nil || fn.Object.Pkg() == nil || fn.Object.Pkg().Path() != "time" {
		return false
	}
	switch fn.Object.Name() {
	case "Now", "Since", "Sub", "Add", "Before", "After", "Equal", "Nanoseconds", "Microseconds", "Milliseconds", "Seconds":
		return true
	}
	return false
}

func (b effectBuilder) referenceEscapes(val *mir.Value) bool {
	if val == nil {
		return false
	}
	ref := b.resolver.Reference(b.function, val.ID)
	for _, r := range ref.Regions {
		if r.Kind == mir.RegionStack || r.Kind == mir.RegionScratchpad || r.Kind == mir.RegionSliceBacking || r.Kind == mir.RegionLocalMap || r.Kind == mir.RegionChannel {
			return true
		}
	}
	return ref.Unknown && valueMayCarryReference(val.Type)
}

func (b effectBuilder) valueMayEscapeThrough(addr *mir.Value) bool {
	if addr == nil {
		return false
	}
	ref := b.resolver.Reference(b.function, addr.ID)
	for _, r := range ref.Regions {
		if r.Kind == mir.RegionGlobal || r.Kind == mir.RegionMapValue || r.Kind == mir.RegionBorrowed {
			return true
		}
	}
	return ref.Unknown
}

func isErrorType(typ types.Type) bool {
	if typ == nil {
		return false
	}
	errObj := types.Universe.Lookup("error")
	return errObj != nil && types.Identical(types.Unalias(typ), errObj.Type())
}

func valueMayCarryReference(typ types.Type) bool {
	if typ == nil || isErrorType(typ) {
		return false
	}
	switch u := types.Unalias(typ).Underlying().(type) {
	case *types.Pointer, *types.Slice, *types.Map, *types.Chan, *types.Interface, *types.Signature:
		return true
	case *types.Array:
		return valueMayCarryReference(u.Elem())
	case *types.Struct:
		for i := range u.NumFields() {
			if valueMayCarryReference(u.Field(i).Type()) {
				return true
			}
		}
	}
	return false
}

func isExternalPackageFunction(function *ExternalFunc, packagePath string) bool {
	return function != nil && function.Object != nil && function.Object.Pkg() != nil &&
		function.PkgPath == packagePath && function.Object.Pkg().Path() == packagePath
}

func callArgumentValue(call *InstructionIR, index int) *ValueIR {
	if call == nil || call.Call == nil || call.Block == nil || call.Block.Function == nil || index < 0 || index >= len(call.Call.Args) {
		return nil
	}
	return call.Block.Function.Value(call.Call.Args[index])
}

type ByteSliceOperation uint8

const (
	ByteSliceEqual ByteSliceOperation = iota + 1
	ByteSliceCompare
	ByteSliceIndexByte
	ByteSliceLastIndexByte
	ByteSliceCount
	ByteSlicePrefix
	ByteSliceSuffix
	ByteSliceContains
	ByteSliceIndex
	ByteSliceTrim
	ByteSliceCutPrefix
	ByteSliceCutSuffix
	ByteSliceXORBytes
	ByteSliceEqualFold
)

var (
	stringSeqBoolOps = map[string]ByteSliceOperation{
		"HasPrefix": ByteSlicePrefix, "HasSuffix": ByteSliceSuffix, "Contains": ByteSliceContains,
	}
	bytesSingleResultOps = map[string]ByteSliceOperation{
		"HasPrefix": ByteSlicePrefix, "HasSuffix": ByteSliceSuffix, "Contains": ByteSliceContains,
		"TrimRight": ByteSliceTrim, "IndexByte": ByteSliceIndexByte, "LastIndexByte": ByteSliceLastIndexByte,
	}
	byteAlgLeafOps = map[string]ByteAlgLeaf{
		"Equal":                    {Op: ByteSliceEqual},
		"Compare":                  {Op: ByteSliceCompare},
		"IndexByte":                {Op: ByteSliceIndexByte},
		"IndexByteString":          {Op: ByteSliceIndexByte, IsString: true},
		"LastIndexByte":            {Op: ByteSliceLastIndexByte},
		"Index":                    {Op: ByteSliceIndex},
		"IndexString":              {Op: ByteSliceIndex, IsString: true},
		"Count":                    {Op: ByteSliceCount},
		"CountString":              {Op: ByteSliceCount, IsString: true},
		"abigen_runtime_cmpstring": {Op: ByteSliceCompare, IsString: true},
		"MakeNoZero":               {},
	}
)

// ResolveStringSequenceOperationIR resolves supported strings package operations.
func ResolveStringSequenceOperationIR(function *ExternalFunc) (ByteSliceOperation, bool) {
	if !isExternalPackageFunction(function, "strings") || function.Object == nil {
		return 0, false
	}
	signature, ok := function.Object.Type().(*types.Signature)
	if !ok || signature.Recv() != nil || signature.Params().Len() != 2 ||
		!isStringType(signature.Params().At(0).Type()) {
		return 0, false
	}
	name := function.Object.Name()
	if name == "CutPrefix" || name == "CutSuffix" {
		if signature.Results().Len() != 2 || !isStringType(signature.Params().At(1).Type()) ||
			!isStringType(signature.Results().At(0).Type()) || !isBool(signature.Results().At(1).Type()) {
			return 0, false
		}
		if name == "CutPrefix" {
			return ByteSliceCutPrefix, true
		}
		return ByteSliceCutSuffix, true
	}
	if signature.Results().Len() != 1 {
		return 0, false
	}
	if op, ok := stringSeqBoolOps[name]; ok {
		return op, isStringType(signature.Params().At(1).Type()) && isBool(signature.Results().At(0).Type())
	}
	if name == "IndexByte" {
		return ByteSliceIndexByte, isByteType(signature.Params().At(1).Type()) && isInteger(signature.Results().At(0).Type())
	}
	return 0, false
}

func ValidateStringSequenceCallIR(call *InstructionIR, analysis *functionAnalysis) error {
	if call == nil || call.Operation != IROpCall || call.Call == nil || call.Block == nil || call.Block.Function == nil {
		return FormatError("strings call is missing from module IR")
	}
	operation, ok := ResolveStringSequenceOperationIR(call.Call.ExternalFunction())
	if !ok {
		return FormatError("strings call has no supported static declaration")
	}
	return ValidateStringSequenceCallOp(call, operation, analysis)
}

func ValidateStringSequenceCallOp(call *InstructionIR, operation ByteSliceOperation, analysis *functionAnalysis) error {
	if call == nil || call.Operation != IROpCall || call.Call == nil || call.Block == nil || call.Block.Function == nil {
		return FormatError("strings call is missing from module IR")
	}
	function := call.Call.ExternalFunction()
	if function == nil {
		return FormatError("strings call has no supported static declaration")
	}
	if len(call.Call.Args) != 2 {
		return FormatError("strings.%s has %d arguments; want 2", function.Name, len(call.Call.Args))
	}
	for index, id := range call.Call.Args {
		argument := call.Block.Function.Value(id)
		if argument == nil {
			return FormatError("strings call has an invalid IR operand")
		}
		if index == 1 && (operation == ByteSliceIndexByte || operation == ByteSliceCount) {
			if !isByteType(argument.Type) {
				return FormatError("strings.IndexByte character has type %s; want byte", argument.Type)
			}
			continue
		}
		if !isStringType(argument.Type) {
			return FormatError("strings.%s argument %d has type %s; want string", function.Name, index+1, argument.Type)
		}
		maximum, bounded := boundedStringLengthIR(argument, analysis, make(map[*ValueIR]bool))
		if !bounded || maximum < 0 || maximum > maxStackBytes {
			return FormatError("strings.%s argument %d has no fixed, live string bound", function.Name, index+1)
		}
	}
	signature := call.Call.Signature()
	if signature == nil {
		return FormatError("strings call has no checked signature")
	}
	if operation == ByteSliceCutPrefix || operation == ByteSliceCutSuffix {
		results := signature.Results()
		if results.Len() != 2 || !isStringType(results.At(0).Type()) || !isBool(results.At(1).Type()) {
			return FormatError("strings.%s must return (string, bool)", function.Name)
		}
	} else if operation == ByteSliceIndexByte || operation == ByteSliceIndex || operation == ByteSliceCount || operation == ByteSliceCompare {
		if !isInteger(call.Type) {
			return FormatError("strings.%s result has type %s; want int", function.Name, call.Type)
		}
	} else if !isBool(call.Type) {
		return FormatError("strings.%s result has type %s; want bool", function.Name, call.Type)
	}
	return nil
}

func ResolveByteSliceOperationIR(function *ExternalFunc) (ByteSliceOperation, bool) {
	if !isExternalPackageFunction(function, "bytes") {
		return 0, false
	}
	object := function.Object
	if object == nil {
		return 0, false
	}
	signature, ok := object.Type().(*types.Signature)
	if !ok || signature.Recv() != nil || signature.Params().Len() != 2 {
		return 0, false
	}
	if object.Name() == "CutPrefix" || object.Name() == "CutSuffix" {
		if signature.Results().Len() != 2 || !isByteSliceType(signature.Params().At(0).Type()) ||
			!isByteSliceType(signature.Params().At(1).Type()) || !isByteSliceType(signature.Results().At(0).Type()) ||
			!isBool(signature.Results().At(1).Type()) {
			return 0, false
		}
		if object.Name() == "CutPrefix" {
			return ByteSliceCutPrefix, true
		}
		return ByteSliceCutSuffix, true
	}
	if signature.Results().Len() != 1 {
		return 0, false
	}
	if op, ok := bytesSingleResultOps[object.Name()]; ok {
		return op, true
	}
	if !isByteSliceType(signature.Params().At(0).Type()) || !isByteSliceType(signature.Params().At(1).Type()) {
		return 0, false
	}
	res := types.Unalias(signature.Results().At(0).Type())
	if object.Name() == "Equal" && types.Identical(res, types.Typ[types.Bool]) {
		return ByteSliceEqual, true
	}
	if object.Name() == "Compare" && types.Identical(res, types.Typ[types.Int]) {
		return ByteSliceCompare, true
	}
	return 0, false
}

func ValidateByteSliceCallOp(call *InstructionIR, operation ByteSliceOperation, analysis *functionAnalysis) error {
	if call == nil || call.Operation != IROpCall || call.Call == nil {
		return FormatError("bytes call has no static declaration")
	}
	function := call.Call.ExternalFunction()
	if function == nil {
		return FormatError("bytes call has no static declaration")
	}
	if operation == ByteSliceXORBytes {
		if len(call.Call.Args) != 3 {
			return FormatError("subtle.XORBytes has %d arguments; want 3", len(call.Call.Args))
		}
		if call.Block == nil || call.Block.Function == nil {
			return FormatError("subtle.XORBytes has no owning function in module IR")
		}
		for index, id := range call.Call.Args {
			argument := call.Block.Function.Value(id)
			if argument == nil || !isByteSliceType(argument.Type) {
				return FormatError("subtle.XORBytes argument %d must be []byte", index+1)
			}
			if _, bounded := boundedByteSliceLengthIR(argument, analysis, make(map[*ValueIR]bool)); !bounded {
				return FormatError("subtle.XORBytes argument %d has no statically bounded length", index+1)
			}
			if !byteSliceBackingIsProven(argument, analysis) {
				return FormatError("subtle.XORBytes argument %d has no fixed, live backing proof", index+1)
			}
		}
		if !types.Identical(types.Unalias(call.Type), types.Typ[types.Int]) {
			return FormatError("subtle.XORBytes result is not int")
		}
		return nil
	}
	if len(call.Call.Args) != 2 {
		return FormatError("bytes.%s has %d arguments; want 2", function.Name, len(call.Call.Args))
	}
	if call.Block == nil || call.Block.Function == nil {
		return FormatError("bytes call has no owning function in module IR")
	}
	for index, id := range call.Call.Args {
		argument := call.Block.Function.Value(id)
		if argument == nil {
			return FormatError("bytes call has an invalid IR operand")
		}
		if index == 1 && (operation == ByteSliceIndexByte || operation == ByteSliceLastIndexByte || operation == ByteSliceCount) {
			continue
		}
		parameter := function.Signature.Params().At(index).Type()
		if !isByteSliceType(argument.Type) || !types.AssignableTo(argument.Type, parameter) {
			return FormatError("bytes.%s argument %d is not assignable to []byte", function.Name, index+1)
		}
		if _, bounded := boundedByteSliceLengthIR(argument, analysis, make(map[*ValueIR]bool)); !bounded {
			return FormatError("bytes.%s argument %d has no statically bounded length", function.Name, index+1)
		}
		if !byteSliceBackingIsProven(argument, analysis) {
			return FormatError("bytes.%s argument %d has no fixed, live backing proof", function.Name, index+1)
		}
	}
	if operation == ByteSliceEqual && !types.Identical(types.Unalias(call.Type), types.Typ[types.Bool]) {
		return FormatError("bytes.Equal result is not bool")
	}
	if operation == ByteSliceCompare && !types.Identical(types.Unalias(call.Type), types.Typ[types.Int]) {
		return FormatError("bytes.Compare result is not int")
	}
	return nil
}

type MathRandV2Operation struct {
	Name    string
	Width   int
	Bounded bool
	Signed  bool
}

var mathRandV2Specs = map[string]struct {
	op   MathRandV2Operation
	kind types.BasicKind
}{
	"Uint32":  {MathRandV2Operation{Name: "Uint32", Width: 32}, types.Uint32},
	"Uint64":  {MathRandV2Operation{Name: "Uint64", Width: 64}, types.Uint64},
	"Uint":    {MathRandV2Operation{Name: "Uint", Width: 64}, types.Uint},
	"Int32":   {MathRandV2Operation{Name: "Int32", Width: 32, Signed: true}, types.Int32},
	"Int64":   {MathRandV2Operation{Name: "Int64", Width: 64, Signed: true}, types.Int64},
	"Int":     {MathRandV2Operation{Name: "Int", Width: 64, Signed: true}, types.Int},
	"IntN":    {MathRandV2Operation{Name: "IntN", Width: 64, Bounded: true, Signed: true}, types.Int},
	"UintN":   {MathRandV2Operation{Name: "UintN", Width: 64, Bounded: true}, types.Uint},
	"Int32N":  {MathRandV2Operation{Name: "Int32N", Width: 32, Bounded: true, Signed: true}, types.Int32},
	"Uint32N": {MathRandV2Operation{Name: "Uint32N", Width: 32, Bounded: true}, types.Uint32},
	"Int64N":  {MathRandV2Operation{Name: "Int64N", Width: 64, Bounded: true, Signed: true}, types.Int64},
	"Uint64N": {MathRandV2Operation{Name: "Uint64N", Width: 64, Bounded: true}, types.Uint64},
}

func ResolveMathRandV2OperationIR(function *ExternalFunc) (MathRandV2Operation, bool) {
	if function == nil || function.Signature == nil || function.Signature.Recv() != nil ||
		function.Object == nil || function.Object.Pkg() == nil ||
		function.Object.Pkg().Path() != "math/rand/v2" || function.PkgPath != "math/rand/v2" {
		return MathRandV2Operation{}, false
	}
	spec, ok := mathRandV2Specs[function.Object.Name()]
	if !ok {
		return MathRandV2Operation{}, false
	}
	wantParams := 0
	if spec.op.Bounded {
		wantParams = 1
	}
	if function.Signature.Params().Len() != wantParams || function.Signature.Results().Len() != 1 {
		return MathRandV2Operation{}, false
	}
	want := types.Typ[spec.kind]
	if !types.Identical(types.Unalias(function.Signature.Results().At(0).Type()), want) ||
		(spec.op.Bounded && !types.Identical(types.Unalias(function.Signature.Params().At(0).Type()), want)) {
		return MathRandV2Operation{}, false
	}
	return spec.op, true
}

func resolveMathRandV2OperationIR(function *ExternalFunc) (struct {
	name    string
	bounded bool
}, bool,
) {
	op, ok := ResolveMathRandV2OperationIR(function)
	return struct {
		name    string
		bounded bool
	}{name: op.Name, bounded: op.Bounded}, ok
}

type TimeStdlibOperation uint8

const (
	TimeStdlibNow TimeStdlibOperation = iota + 1
	TimeStdlibSince
	TimeStdlibSub
	TimeStdlibAdd
	TimeStdlibBefore
	TimeStdlibAfter
	TimeStdlibEqual
	TimeStdlibNanoseconds
	TimeStdlibMicroseconds
	TimeStdlibMilliseconds
	TimeStdlibSeconds
)

var (
	timeCmpOps = map[string]TimeStdlibOperation{
		"Before": TimeStdlibBefore, "After": TimeStdlibAfter, "Equal": TimeStdlibEqual,
	}
	durationInt64Ops = map[string]TimeStdlibOperation{
		"Nanoseconds": TimeStdlibNanoseconds, "Microseconds": TimeStdlibMicroseconds, "Milliseconds": TimeStdlibMilliseconds,
	}
)

func ResolveTimeStdlibOperationIR(function *ExternalFunc) (TimeStdlibOperation, bool) {
	if !isExternalPackageFunction(function, "time") || function.Signature == nil || function.Object == nil {
		return 0, false
	}
	name, sig := function.Object.Name(), function.Signature
	np, nr := sig.Params().Len(), sig.Results().Len()
	if sig.Recv() == nil {
		if nr != 1 {
			return 0, false
		}
		res := sig.Results().At(0).Type()
		if name == "Now" && np == 0 && isTimeTimeType(res) {
			return TimeStdlibNow, true
		}
		if name == "Since" && np == 1 && isTimeTimeType(sig.Params().At(0).Type()) && isTimeDurationType(res) {
			return TimeStdlibSince, true
		}
		return 0, false
	}
	recv := sig.Recv().Type()
	if isTimeTimeType(recv) && np == 1 && nr == 1 {
		param, res := sig.Params().At(0).Type(), sig.Results().At(0).Type()
		if name == "Sub" && isTimeTimeType(param) && isTimeDurationType(res) {
			return TimeStdlibSub, true
		}
		if name == "Add" && isTimeDurationType(param) && isTimeTimeType(res) {
			return TimeStdlibAdd, true
		}
		if op, ok := timeCmpOps[name]; ok && isTimeTimeType(param) && types.Identical(types.Unalias(res), types.Typ[types.Bool]) {
			return op, true
		}
		return 0, false
	}
	if isTimeDurationType(recv) && np == 0 && nr == 1 {
		basic, ok := types.Unalias(sig.Results().At(0).Type()).Underlying().(*types.Basic)
		if !ok {
			return 0, false
		}
		if name == "Seconds" && basic.Kind() == types.Float64 {
			return TimeStdlibSeconds, true
		}
		if basic.Kind() == types.Int64 {
			op, ok := durationInt64Ops[name]
			return op, ok
		}
	}
	return 0, false
}

func resolveTimeStdlibOperationIR(function *ExternalFunc) (TimeStdlibOperation, bool) {
	return ResolveTimeStdlibOperationIR(function)
}

func SentinelErrorCodeIR(global *GlobalIR, ruraqPackagePath string) (uint64, bool) {
	if global == nil || global.Object == nil {
		return 0, false
	}
	return loader.SentinelErrorCodeObject(global.Object, ruraqPackagePath)
}

type NetipOp uint8

const (
	NetipOpAddrFrom4 NetipOp = iota + 1
	NetipOpAddrFrom16
	NetipOpAddrPortFrom
	NetipOpAddrIsValid
	NetipOpAddrIs4
	NetipOpAddrIs6
	NetipOpAddrIs4In6
	NetipOpAddrUnmap
	NetipOpAddrAs4
	NetipOpAddrAs16
	NetipOpAddrBitLen
	NetipOpAddrPrefix
	NetipOpAddrPortAddr
	NetipOpAddrPortPort
	NetipOpAddrPortIsValid
	NetipOpParse
	NetipOpPrefixFrom
	NetipOpContains
	NetipOpMasked
	NetipOpBits
	NetipOpPrefixValid
)

var (
	netipPrefixOps = map[string]NetipOp{
		"Addr": NetipOpAddrPortAddr, "Bits": NetipOpBits, "IsValid": NetipOpPrefixValid,
		"Contains": NetipOpContains, "Masked": NetipOpMasked,
	}
	netipAddrUnaryOps = map[string]NetipOp{
		"IsValid": NetipOpAddrIsValid, "Is4": NetipOpAddrIs4, "Is6": NetipOpAddrIs6,
		"Is4In6": NetipOpAddrIs4In6, "Unmap": NetipOpAddrUnmap, "As4": NetipOpAddrAs4,
		"As16": NetipOpAddrAs16, "BitLen": NetipOpAddrBitLen,
	}
	netipAddrPortUnaryOps = map[string]NetipOp{
		"Addr": NetipOpAddrPortAddr, "Port": NetipOpAddrPortPort, "IsValid": NetipOpAddrPortIsValid,
	}
)

// ResolveNetipOperationIR resolves supported net/netip operations.
func ResolveNetipOperationIR(function *ExternalFunc) (NetipOp, bool) {
	if !isExternalPackageFunction(function, "net/netip") || function.Object == nil || function.Signature == nil {
		return 0, false
	}
	name, sig := function.Object.Name(), function.Signature
	np, nr := sig.Params().Len(), sig.Results().Len()
	recv := sig.Recv()
	if recv == nil {
		switch name {
		case "MustParseAddr", "MustParseAddrPort", "MustParsePrefix":
			return NetipOpParse, true
		case "PrefixFrom":
			return NetipOpPrefixFrom, true
		case "AddrFrom4":
			return NetipOpAddrFrom4, np == 1 && nr == 1
		case "AddrFrom16":
			return NetipOpAddrFrom16, np == 1 && nr == 1
		case "AddrPortFrom":
			return NetipOpAddrPortFrom, np == 2 && nr == 1
		}
		return 0, false
	}
	if isNetipPrefixType(recv.Type()) {
		op, ok := netipPrefixOps[name]
		return op, ok
	}
	if isNetipAddrType(recv.Type()) {
		if name == "Prefix" {
			return NetipOpAddrPrefix, np == 1 && nr == 2
		}
		op, ok := netipAddrUnaryOps[name]
		return op, ok && np == 0 && nr == 1
	}
	if isNetipAddrPortType(recv.Type()) {
		op, ok := netipAddrPortUnaryOps[name]
		return op, ok && np == 0 && nr == 1
	}
	return 0, false
}

func resolveNetipOperationIR(function *ExternalFunc) (NetipOp, bool) {
	return ResolveNetipOperationIR(function)
}

func ParseNetipConstantIR(instruction *InstructionIR) (any, error) {
	if instruction == nil || instruction.Operation != IROpCall || instruction.Call == nil ||
		instruction.Block == nil || instruction.Block.Function == nil {
		return nil, FormatError("netip parse call is missing from module IR")
	}
	call := instruction.Call
	operation, ok := ResolveNetipOperationIR(call.ExternalFunction())
	if !ok || operation != NetipOpParse {
		return nil, FormatError("netip call is not a supported constant parser")
	}
	if len(call.Args) != 1 {
		return nil, FormatError("netip.%s requires one constant string", call.ExternalFunction().Name)
	}
	literal, ok := SlogConstantStringIR(instruction.Block.Function.Value(call.Args[0]))
	if !ok {
		return nil, FormatError("netip.%s requires a constant string", call.ExternalFunction().Name)
	}
	switch call.ExternalFunction().Name {
	case "MustParseAddr":
		return netip.ParseAddr(literal)
	case "MustParseAddrPort":
		return netip.ParseAddrPort(literal)
	case "MustParsePrefix":
		return netip.ParsePrefix(literal)
	default:
		return nil, FormatError("unsupported netip.%s", call.ExternalFunction().Name)
	}
}

func parseNetipConstantIR(instruction *InstructionIR) (any, error) {
	return ParseNetipConstantIR(instruction)
}

func ValidateNetipCall(call *InstructionIR) error {
	if call == nil || call.Operation != IROpCall || call.Call == nil {
		return FormatError("net/netip call has no static declaration")
	}
	function := call.Call.ExternalFunction()
	op, ok := ResolveNetipOperationIR(function)
	if !ok {
		return FormatError("net/netip.%s is outside the supported address subset", function.Name)
	}
	if op == NetipOpParse {
		_, err := ParseNetipConstantIR(call)
		return err
	}
	if op == NetipOpAddrAs4 {
		if len(call.Call.Args) == 0 || !netipValueProvenIPv4(callArgumentValue(call, 0)) {
			return FormatError("netip.Addr.As4 requires a statically proven IPv4 address")
		}
	}
	return nil
}

func netipValueProvenIPv4(value *ValueIR) bool {
	if value == nil || value.Kind != ValInstr || value.Def == nil || value.Def.Operation != IROpCall || value.Def.Call == nil {
		return false
	}
	call := value.Def
	op, ok := ResolveNetipOperationIR(call.Call.ExternalFunction())
	if !ok {
		return false
	}
	if op == NetipOpParse {
		parsed, err := ParseNetipConstantIR(call)
		if err != nil {
			return false
		}
		switch address := parsed.(type) {
		case netip.Addr:
			return address.Is4()
		case netip.AddrPort:
			return address.Addr().Is4()
		case netip.Prefix:
			return address.Addr().Is4()
		}
		return false
	}
	if op == NetipOpAddrPortAddr || op == NetipOpAddrPortFrom || op == NetipOpPrefixFrom {
		return len(call.Call.Args) != 0 && netipValueProvenIPv4(value.Function.Value(call.Call.Args[0]))
	}
	return op == NetipOpAddrFrom4 || (op == NetipOpAddrUnmap && len(call.Call.Args) == 1 && netipValueProvenIPv4(value.Function.Value(call.Call.Args[0])))
}

func FNVWidth(fn *ExternalFunc) int {
	if !isExternalPackageFunction(fn, "hash/fnv") {
		return 0
	}
	switch fn.Name {
	case "New32a":
		return 32
	case "New64a":
		return 64
	}
	return 0
}

func FNVReceiver(call *InstructionIR) *InstructionIR {
	if call == nil || call.Call == nil || !call.Call.IsInvoke || call.Block == nil || call.Block.Function == nil {
		return nil
	}
	receiver := call.Block.Function.Value(call.Call.Value)
	if receiver == nil || receiver.Def == nil || receiver.Def.Operation != IROpCall || receiver.Def.Call == nil {
		return nil
	}
	if FNVWidth(receiver.Def.Call.ExternalFunction()) == 0 {
		return nil
	}
	return receiver.Def
}

func ValidateHasher(ctor *InstructionIR, a *functionAnalysis) error {
	if ctor == nil || ctor.Call == nil || ctor.Block == nil || ctor.Block.Function == nil {
		return FormatError("FNV constructor is missing from module IR")
	}
	width := FNVWidth(ctor.Call.ExternalFunction())
	result := ctor.Block.Function.Value(ctor.ID)
	if result == nil {
		return FormatError("FNV constructor has no result value")
	}
	for _, use := range result.Users {
		if use == nil || use.Operation != IROpCall || use.Call == nil || FNVReceiver(use) != ctor {
			return FormatError("FNV hasher cannot escape its creating function")
		}
		switch {
		case use.Call.Method != nil && use.Call.Method.Name() == "Write":
			if len(use.Call.Args) != 1 {
				return FormatError("FNV Write has invalid arguments")
			}
			arg := use.Block.Function.Value(use.Call.Args[0])
			n, ok := boundedByteSliceLengthIR(arg, a, make(map[*ValueIR]bool))
			if !ok || n > maxStackBytes || !byteSliceBackingIsProven(arg, a) {
				return FormatError("FNV Write requires a bounded live byte slice")
			}
		case use.Call.Method != nil && use.Call.Method.Name() == fmt.Sprintf("Sum%d", width):
		default:
			return FormatError("FNV supports only Write and the matching integer sum")
		}
	}
	return nil
}

func IsWriteString(fn *ExternalFunc) bool {
	return isExternalPackageFunction(fn, "io") && fn.Name == "WriteString" && fn.Signature != nil && fn.Signature.Recv() == nil
}

type ByteAlgLeaf struct {
	Op       ByteSliceOperation
	IsString bool
}

func ResolveByteAlgLeafIR(function *ExternalFunc) (ByteAlgLeaf, bool) {
	if function == nil || function.Signature == nil || function.Signature.Recv() != nil {
		return ByteAlgLeaf{}, false
	}
	if isExternalPackageFunction(function, "strings") && function.Name == "EqualFold" {
		return ByteAlgLeaf{Op: ByteSliceEqualFold, IsString: true}, true
	}
	if isExternalPackageFunction(function, "internal/stringslite") && function.Name == "Index" {
		return ByteAlgLeaf{Op: ByteSliceIndex, IsString: true}, true
	}
	if isExternalPackageFunction(function, "bytes") && function.Name == "Index" {
		return ByteAlgLeaf{Op: ByteSliceIndex}, true
	}
	if (isExternalPackageFunction(function, "crypto/subtle") || isExternalPackageFunction(function, "crypto/internal/fips140/subtle")) && function.Name == "XORBytes" {
		return ByteAlgLeaf{Op: ByteSliceXORBytes}, true
	}
	if !isExternalPackageFunction(function, "internal/bytealg") {
		return ByteAlgLeaf{}, false
	}
	leaf, ok := byteAlgLeafOps[function.Name]
	return leaf, ok
}

func IsSequenceIndexCallIR(call *CallCommonIR) bool {
	if call == nil {
		return false
	}
	ext := call.ExternalFunction()
	if ext == nil {
		return false
	}
	if op, ok := ResolveByteSliceOperationIR(ext); ok && op == ByteSliceIndex {
		return true
	}
	if op, ok := ResolveStringSequenceOperationIR(ext); ok && op == ByteSliceIndex {
		return true
	}
	return false
}

func isSequenceIndexCallIR(call *CallCommonIR) bool { return IsSequenceIndexCallIR(call) }

func IsByteIndexSearchCallIR(call *CallCommonIR) bool {
	if call == nil {
		return false
	}
	if leaf, ok := ResolveByteAlgLeafIR(call.StaticExt); ok {
		return leaf.Op == ByteSliceIndexByte || leaf.Op == ByteSliceLastIndexByte
	}
	if callee := call.StaticCallee; callee != nil && len(callee.Blocks) == 1 && len(callee.Params) >= 1 {
		block := callee.Blocks[0]
		if len(block.Instructions) >= 1 {
			ret := block.Instructions[len(block.Instructions)-1]
			if ret != nil && ret.Operation == IROpReturn && len(ret.Args) == 1 {
				if val := callee.Value(ret.Args[0]); val != nil && val.Def != nil && val.Def.Operation == IROpCall && val.Def.Call != nil {
					if leaf, ok := ResolveByteAlgLeafIR(val.Def.Call.StaticExt); ok &&
						(leaf.Op == ByteSliceIndexByte || leaf.Op == ByteSliceLastIndexByte) &&
						len(val.Def.Call.Args) >= 1 && val.Def.Call.Args[0] == callee.Params[0] {
						return true
					}
				}
			}
		}
	}
	return false
}

func isByteIndexSearchCallIR(call *CallCommonIR) bool { return IsByteIndexSearchCallIR(call) }

func ValidateByteAlgLeafCallIR(instruction *InstructionIR, analysis *functionAnalysis) error {
	if instruction == nil || instruction.Call == nil {
		return FormatError("internal/bytealg leaf call has no call metadata")
	}
	leaf, ok := ResolveByteAlgLeafIR(instruction.Call.StaticExt)
	if !ok {
		return FormatError("internal/bytealg leaf is unsupported")
	}
	if leaf.IsString {
		return ValidateStringSequenceCallOp(instruction, leaf.Op, analysis)
	}
	return ValidateByteSliceCallOp(instruction, leaf.Op, analysis)
}

type RuntimeLeafKind uint8

const (
	RuntimeLeafNone RuntimeLeafKind = iota
	RuntimeLeafAbiEscape
	RuntimeLeafKeepAlive
	RuntimeLeafWeakRegister
	RuntimeLeafWeakMakeStrong
	RuntimeLeafMaphashRand
	RuntimeLeafMaphashMemhash
	RuntimeLeafMaphashComparable
	RuntimeLeafMaphashWriteComparable
	RuntimeLeafUniqueMake
	RuntimeLeafMapsSeq
	RuntimeLeafSecretEnabled
	RuntimeLeafSecretDo
)

func matchGenericBaseName(name, base string) bool {
	return name == base || strings.HasPrefix(name, base+"[")
}

func ResolveRuntimeLeafOpIR(ext *ExternalFunc) (RuntimeLeafKind, bool) {
	if ext == nil || ext.Signature == nil || ext.Signature.Recv() != nil {
		return RuntimeLeafNone, false
	}
	switch ext.PkgPath {
	case "internal/abi":
		if matchGenericBaseName(ext.Name, "Escape") || matchGenericBaseName(ext.Name, "NoEscape") {
			return RuntimeLeafAbiEscape, true
		}
	case "runtime":
		if ext.Name == "KeepAlive" {
			return RuntimeLeafKeepAlive, true
		}
	case "weak":
		switch ext.Name {
		case "runtime_registerWeakPointer":
			return RuntimeLeafWeakRegister, true
		case "runtime_makeStrongFromWeak":
			return RuntimeLeafWeakMakeStrong, true
		}
	case "hash/maphash":
		switch {
		case ext.Name == "runtime_rand":
			return RuntimeLeafMaphashRand, true
		case ext.Name == "runtime_memhash":
			return RuntimeLeafMaphashMemhash, true
		case matchGenericBaseName(ext.Name, "Comparable"):
			return RuntimeLeafMaphashComparable, true
		case matchGenericBaseName(ext.Name, "WriteComparable"):
			return RuntimeLeafMaphashWriteComparable, true
		}
	case "unique":
		if matchGenericBaseName(ext.Name, "Make") {
			return RuntimeLeafUniqueMake, true
		}
	case "maps":
		if matchGenericBaseName(ext.Name, "All") ||
			matchGenericBaseName(ext.Name, "Keys") ||
			matchGenericBaseName(ext.Name, "Values") {
			return RuntimeLeafMapsSeq, true
		}
	case "runtime/secret":
		switch ext.Name {
		case "Enabled":
			return RuntimeLeafSecretEnabled, true
		case "Do":
			return RuntimeLeafSecretDo, true
		}
	}
	return RuntimeLeafNone, false
}

func resolveRuntimeLeafOpIR(ext *ExternalFunc) (bool, bool) {
	_, ok := ResolveRuntimeLeafOpIR(ext)
	return ok, ok
}

type SlogOperation struct {
	Level      int32
	LogAttrs   bool
	HasContext bool
	HasLevel   bool
}

type SlogFieldValue struct {
	Field    SlogField
	ValueID  ValueID
	Function *FunctionIR
	Width    int
}

type SlogCallSite struct {
	Site       SlogSite
	Fields     []SlogFieldValue
	ConsumedIR map[*InstructionIR]bool
}

var slogOperations = map[string]SlogOperation{
	"Debug":        {Level: -4},
	"Info":         {Level: 0},
	"Warn":         {Level: 4},
	"Error":        {Level: 8},
	"DebugContext": {Level: -4, HasContext: true},
	"InfoContext":  {Level: 0, HasContext: true},
	"WarnContext":  {Level: 4, HasContext: true},
	"ErrorContext": {Level: 8, HasContext: true},
	"Log":          {HasContext: true, HasLevel: true},
	"LogAttrs":     {LogAttrs: true, HasContext: true, HasLevel: true},
}

func ResolveSlogOperationIR(function *ExternalFunc) (SlogOperation, bool) {
	if !isExternalPackageFunction(function, "log/slog") || function.Signature == nil || function.Signature.Recv() != nil {
		return SlogOperation{}, false
	}
	op, ok := slogOperations[function.Name]
	return op, ok
}

func resolveSlogOperationIR(function *ExternalFunc) (SlogOperation, bool) {
	return ResolveSlogOperationIR(function)
}

func IsSlogAttrConstructorIR(function *ExternalFunc) bool {
	if !isExternalPackageFunction(function, "log/slog") || function.Signature == nil || function.Signature.Recv() != nil {
		return false
	}
	switch function.Name {
	case "Bool", "Int", "Int64", "Uint64", "Float64", "String", "Duration", "Any", "Group", "GroupAttrs":
		return true
	default:
		return false
	}
}

func PlanSlogCallIR(instruction *InstructionIR, operation SlogOperation, analysis *functionAnalysis) (*SlogCallSite, error) {
	if instruction == nil || instruction.Operation != IROpCall || instruction.Call == nil ||
		instruction.Block == nil || instruction.Block.Function == nil {
		return nil, FormatError("log/slog call is missing from module IR")
	}
	function := instruction.Block.Function
	args := instruction.Call.Args
	consumed := make(map[*InstructionIR]bool)
	messageIndex, attrsIndex := 0, 1
	level := operation.Level
	if operation.HasContext {
		minArgs := 2
		if operation.HasLevel {
			minArgs = 3
		}
		if len(args) < minArgs {
			return nil, FormatError("slog call requires context and message arguments")
		}
		if !SlogContextIsBackgroundIR(function.Value(args[0])) {
			return nil, FormatError("slog.LogAttrs context must be nil or context.Background() in eBPF")
		}
		if value := function.Value(args[0]); value != nil && value.Def != nil && value.Def.Operation == IROpCall {
			consumed[value.Def] = true
		}
		if operation.HasLevel {
			constantLevel, ok := SlogConstantIntIR(function.Value(args[1]))
			if !ok || constantLevel < -2147483648 || constantLevel > 2147483647 {
				return nil, FormatError("slog.LogAttrs level must be a compile-time int32 constant")
			}
			level = int32(constantLevel)
			messageIndex, attrsIndex = 2, 3
		} else {
			messageIndex, attrsIndex = 1, 2
		}
	}
	if len(args) <= messageIndex {
		return nil, FormatError("slog call has no message argument")
	}
	message, ok := SlogConstantStringIR(function.Value(args[messageIndex]))
	if !ok {
		return nil, FormatError("log/slog message must be a compile-time string constant")
	}
	var elements []ValueID
	if attrsIndex < len(args) {
		var valid bool
		elements, valid = staticSlogVariadicIR(function.Value(args[attrsIndex]), function, consumed)
		if !valid {
			return nil, FormatError("log/slog attributes must be a static variadic call-site literal")
		}
	}
	fields, err := parseSlogAttributesIR(elements, nil, function, analysis, consumed)
	if err != nil {
		return nil, err
	}
	site := &SlogCallSite{Site: SlogSite{Level: level, Message: message}, ConsumedIR: consumed}
	var offset int
	for _, field := range fields {
		alignment := min(max(field.Width, 1), 8)
		offset = alignTo(offset, alignment)
		field.Field.Offset = uint16(16 + offset)
		site.Site.Fields = append(site.Site.Fields, field.Field)
		site.Fields = append(site.Fields, field)
		offset += field.Width
	}
	recordSize := alignTo(16+offset, 8)
	if recordSize > 4096 {
		return nil, FormatError("slog record is %d bytes; maximum is 4096 bytes", recordSize)
	}
	site.Site.RecordSize = uint16(recordSize)
	return site, nil
}

func planSlogCallIR(instruction *InstructionIR, operation SlogOperation, analysis *functionAnalysis) (*SlogCallSite, error) {
	return PlanSlogCallIR(instruction, operation, analysis)
}

func SlogContextIsBackgroundIR(value *ValueIR) bool {
	value = slogUnboxIR(value, nil)
	if value == nil {
		return false
	}
	if value.IsNil() {
		return true
	}
	if value.Def == nil || value.Def.Operation != IROpCall || value.Def.Call == nil {
		return false
	}
	callee := value.Def.Call.ExternalFunction()
	return isExternalPackageFunction(callee, "context") && callee.Name == "Background" && len(value.Def.Call.Args) == 0
}

func SlogConstantStringIR(value *ValueIR) (string, bool) {
	value = slogUnboxIR(value, nil)
	if value == nil || value.Kind != ValConst || value.Const == nil || value.Const.Kind() != constant.String {
		return "", false
	}
	return constant.StringVal(value.Const), true
}

func SlogConstantIntIR(value *ValueIR) (int64, bool) {
	for value != nil && value.Def != nil && len(value.Def.Args) == 1 &&
		(value.Def.Operation == IROpConvert || value.Def.Operation == IROpChangeType) {
		value = value.Function.Value(value.Def.Args[0])
	}
	return constantInt64ValueIR(value)
}

func slogUnboxIR(value *ValueIR, consumed map[*InstructionIR]bool) *ValueIR {
	for value != nil && value.Def != nil && len(value.Def.Args) == 1 {
		switch value.Def.Operation {
		case IROpMakeInterface:
			if consumed != nil {
				consumed[value.Def] = true
			}
			value = value.Function.Value(value.Def.Args[0])
		case IROpChangeInterface, IROpChangeType:
			value = value.Function.Value(value.Def.Args[0])
		case IROpConvert:
			if isStringType(value.Type) {
				return value
			}
			value = value.Function.Value(value.Def.Args[0])
		default:
			return value
		}
	}
	return value
}

func staticSlogVariadicIR(value *ValueIR, function *FunctionIR, consumed map[*InstructionIR]bool) ([]ValueID, bool) {
	if function == nil {
		return nil, false
	}
	value = slogUnboxIR(value, consumed)
	if value == nil {
		return nil, false
	}
	if value.IsNil() {
		return nil, true
	}
	if value.Def == nil || value.Def.Operation != IROpSlice || len(value.Def.Args) != 4 {
		return nil, false
	}
	slice := value.Def
	base := slogSliceBackingIR(function.Value(slice.Args[0]))
	if base == nil || base.Def == nil || base.Def.Operation != IROpAlloc {
		return nil, false
	}
	pointer, ok := types.Unalias(base.Type).Underlying().(*types.Pointer)
	if !ok {
		return nil, false
	}
	array, ok := types.Unalias(pointer.Elem()).Underlying().(*types.Array)
	if !ok {
		return nil, false
	}
	low, high := int64(0), array.Len()
	if slice.Args[1] != NoValue {
		var valid bool
		low, valid = SlogConstantIntIR(function.Value(slice.Args[1]))
		if !valid {
			return nil, false
		}
	}
	if slice.Args[2] != NoValue {
		var valid bool
		high, valid = SlogConstantIntIR(function.Value(slice.Args[2]))
		if !valid {
			return nil, false
		}
	}
	length := high - low
	if low < 0 || length < 0 || length > 256 || high > array.Len() {
		return nil, false
	}
	values := make([]ValueID, length)
	seen := make([]bool, length)
	for _, block := range function.Blocks {
		for _, instruction := range block.Instructions {
			if instruction.Operation != IROpStore || len(instruction.Args) != 2 {
				continue
			}
			address := function.Value(instruction.Args[0])
			if address == nil || address.Def == nil || address.Def.Operation != IROpIndexAddr || len(address.Def.Args) != 2 {
				continue
			}
			if slogSliceBackingIR(function.Value(address.Def.Args[0])) != base {
				continue
			}
			position, valid := SlogConstantIntIR(function.Value(address.Def.Args[1]))
			if !valid || position < low || position >= high {
				return nil, false
			}
			index := int(position - low)
			if seen[index] {
				return nil, false
			}
			stored := slogUnboxIR(function.Value(instruction.Args[1]), consumed)
			if stored == nil {
				return nil, false
			}
			values[index] = stored.ID
			seen[index] = true
			consumed[address.Def] = true
			consumed[instruction] = true
		}
	}
	for _, initialized := range seen {
		if !initialized {
			return nil, false
		}
	}
	consumed[slice] = true
	consumed[base.Def] = true
	return values, true
}

func slogSliceBackingIR(value *ValueIR) *ValueIR {
	for value != nil && value.Def != nil {
		switch value.Def.Operation {
		case IROpSlice:
			if len(value.Def.Args) != 4 {
				return value
			}
			value = value.Function.Value(value.Def.Args[0])
		case IROpChangeType, IROpConvert:
			if len(value.Def.Args) != 1 {
				return value
			}
			value = value.Function.Value(value.Def.Args[0])
		default:
			return value
		}
	}
	return value
}

func parseSlogAttributesIR(elements []ValueID, groups []string, function *FunctionIR, analysis *functionAnalysis, consumed map[*InstructionIR]bool) ([]SlogFieldValue, error) {
	var fields []SlogFieldValue
	for index := 0; index < len(elements); {
		value := slogUnboxIR(function.Value(elements[index]), consumed)
		if value != nil && value.Def != nil && value.Def.Operation == IROpCall && value.Def.Call != nil &&
			IsSlogAttrConstructorIR(value.Def.Call.ExternalFunction()) {
			attribute, err := parseSlogConstructorIR(value.Def, groups, function, analysis, consumed)
			if err != nil {
				return nil, err
			}
			fields = append(fields, attribute...)
			index++
			continue
		}
		if index+1 >= len(elements) {
			return nil, FormatError("log/slog key-value arguments must be balanced")
		}
		key, ok := SlogConstantStringIR(function.Value(elements[index]))
		if !ok {
			return nil, FormatError("log/slog attribute keys must be compile-time string constants")
		}
		field, err := makeSlogFieldIR(key, groups, slogUnboxIR(function.Value(elements[index+1]), consumed), analysis)
		if err != nil {
			return nil, err
		}
		fields = append(fields, field)
		index += 2
	}
	return fields, nil
}

func parseSlogConstructorIR(instruction *InstructionIR, groups []string, function *FunctionIR, analysis *functionAnalysis, consumed map[*InstructionIR]bool) ([]SlogFieldValue, error) {
	if instruction == nil || instruction.Operation != IROpCall || instruction.Call == nil {
		return nil, FormatError("log/slog attribute constructor is missing from module IR")
	}
	callee := instruction.Call.ExternalFunction()
	args := instruction.Call.Args
	if !IsSlogAttrConstructorIR(callee) || len(args) < 2 {
		return nil, FormatError("log/slog attribute constructor has invalid arguments")
	}
	key, ok := SlogConstantStringIR(function.Value(args[0]))
	if !ok {
		return nil, FormatError("log/slog attribute keys must be compile-time string constants")
	}
	consumed[instruction] = true
	if callee.Name == "Group" {
		children, valid := staticSlogVariadicIR(function.Value(args[len(args)-1]), function, consumed)
		if !valid {
			return nil, FormatError("slog.Group attributes must be a static variadic call-site literal")
		}
		path := append(append([]string(nil), groups...), key)
		return parseSlogAttributesIR(children, path, function, analysis, consumed)
	}
	if len(args) != 2 {
		return nil, FormatError("log/slog.%s requires a key and value", callee.Name)
	}
	field, err := makeSlogFieldIR(key, groups, slogUnboxIR(function.Value(args[1]), consumed), analysis)
	if err != nil {
		return nil, err
	}
	return []SlogFieldValue{field}, nil
}

func makeSlogFieldIR(key string, groups []string, value *ValueIR, analysis *functionAnalysis) (SlogFieldValue, error) {
	if value == nil {
		return SlogFieldValue{}, FormatError("log/slog attribute %q has no concrete value", key)
	}
	typ := types.Unalias(value.Type)
	field := SlogField{Key: key, GroupPath: append([]string(nil), groups...)}
	width := 0
	switch {
	case isBool(typ):
		field.Kind, width = "bool", 1
	case isTimeDurationType(typ):
		field.Kind, width = "duration", 8
	case isSyscallErrnoType(typ):
		field.Kind, width = "errno", 4
	case isCommType(typ):
		field.Kind, width = "comm", 16
	case isNetipAddrType(typ):
		field.Kind, width = "addr", 17
	case isNetipAddrPortType(typ):
		field.Kind, width = "addrport", 20
	case isStringType(typ):
		maximum, bounded := boundedStringLengthIR(value, analysis, make(map[*ValueIR]bool))
		if !bounded || maximum < 0 || maximum > 2048 {
			return SlogFieldValue{}, FormatError("log/slog string attribute %q has no fixed bound of at most 2048 bytes", key)
		}
		field.Kind, field.Size, width = "string", uint16(maximum), 2+int(maximum)
	case isInteger(typ):
		size := scalarWidth(typ) / 8
		if size != 1 && size != 2 && size != 4 && size != 8 {
			return SlogFieldValue{}, FormatError("log/slog integer attribute %q has unsupported width %d", key, size*8)
		}
		if isSigned(typ) {
			field.Kind = "int64"
		} else {
			field.Kind = "uint64"
		}
		width = size
	default:
		return SlogFieldValue{}, FormatError("log/slog attribute %q has unsupported type %s", key, typ)
	}
	if field.Size == 0 {
		field.Size = uint16(width)
	}
	return SlogFieldValue{Field: field, ValueID: value.ID, Function: value.Function, Width: width}, nil
}

func ValidateFloatBitsCall(callee types.Object, arguments []types.Type, result types.Type) error {
	fn, ok := callee.(*types.Func)
	if !ok || fn == nil || fn.Pkg() == nil || fn.Pkg().Path() != "math" {
		return FormatError("unsupported math float bits call")
	}
	if len(arguments) != 1 || result == nil {
		return FormatError("math.%s requires one argument and one result", fn.Name())
	}
	argBasic, aok := types.Unalias(arguments[0]).Underlying().(*types.Basic)
	resBasic, rok := types.Unalias(result).Underlying().(*types.Basic)
	if !aok || !rok {
		return FormatError("math.%s requires scalar float/integer types", fn.Name())
	}
	switch fn.Name() {
	case "Float32bits":
		if argBasic.Kind() != types.Float32 || resBasic.Kind() != types.Uint32 {
			return FormatError("math.Float32bits requires float32 -> uint32")
		}
	case "Float32frombits":
		if argBasic.Kind() != types.Uint32 || resBasic.Kind() != types.Float32 {
			return FormatError("math.Float32frombits requires uint32 -> float32")
		}
	case "Float64bits":
		if argBasic.Kind() != types.Float64 || resBasic.Kind() != types.Uint64 {
			return FormatError("math.Float64bits requires float64 -> uint64")
		}
	case "Float64frombits":
		if argBasic.Kind() != types.Uint64 || resBasic.Kind() != types.Float64 {
			return FormatError("math.Float64frombits requires uint64 -> float64")
		}
	default:
		return FormatError("unsupported math float bits call")
	}
	return nil
}

type binaryEndianOperation struct {
	width int
	big   bool
	write bool
}

func resolveBinaryEndianOperationIR(function *ExternalFunc) (binaryEndianOperation, bool) {
	if !isExternalPackageFunction(function, "encoding/binary") {
		return binaryEndianOperation{}, false
	}
	object := function.Object
	if object == nil {
		return binaryEndianOperation{}, false
	}
	signature, ok := object.Type().(*types.Signature)
	if !ok || signature.Recv() == nil {
		return binaryEndianOperation{}, false
	}
	receiver, ok := types.Unalias(signature.Recv().Type()).(*types.Named)
	if !ok || receiver.Obj().Pkg() == nil || receiver.Obj().Pkg().Path() != "encoding/binary" {
		return binaryEndianOperation{}, false
	}
	underlying, ok := receiver.Underlying().(*types.Struct)
	if !ok || underlying.NumFields() != 0 {
		return binaryEndianOperation{}, false
	}
	operation := binaryEndianOperation{big: receiver.Obj().Name() == "bigEndian"}
	if receiver.Obj().Name() != "littleEndian" && receiver.Obj().Name() != "bigEndian" {
		return binaryEndianOperation{}, false
	}
	name := object.Name()
	if len(name) > 3 && name[:3] == "Put" {
		operation.write = true
		name = name[3:]
	}
	switch name {
	case "Uint16":
		operation.width = 2
	case "Uint32":
		operation.width = 4
	case "Uint64":
		operation.width = 8
	default:
		return binaryEndianOperation{}, false
	}
	wantParams, wantResults := 1, 1
	if operation.write {
		wantParams, wantResults = 2, 0
	}
	if signature.Params().Len() != wantParams || signature.Results().Len() != wantResults || !isByteSliceType(signature.Params().At(0).Type()) {
		return binaryEndianOperation{}, false
	}
	valueType := types.Typ[types.Uint16]
	resultType := valueType
	switch operation.width {
	case 4:
		valueType, resultType = types.Typ[types.Uint32], types.Typ[types.Uint32]
	case 8:
		valueType, resultType = types.Typ[types.Uint64], types.Typ[types.Uint64]
	}
	if operation.write {
		if !types.Identical(types.Unalias(signature.Params().At(1).Type()), valueType) {
			return binaryEndianOperation{}, false
		}
	} else if !types.Identical(types.Unalias(signature.Results().At(0).Type()), resultType) {
		return binaryEndianOperation{}, false
	}
	return operation, true
}

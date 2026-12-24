// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

// # Concurrency model
//
// eBPF invocations cannot suspend or run a Go scheduler. [sync.WaitGroup.Wait],
// blocking channel operations, [time.Sleep], and general goroutine lifecycles are
// rejected. Bounded asynchronous calls and timer callbacks lower to persistent kernel
// workqueue or timer resources with fixed-size captured arguments.
//
// # Bounded go statements
//
// In XDP and TC entries, go lowers a restricted subset of Go statements to persistent
// bpf_wq work items. Each static launch site owns 16 reusable work items coordinated
// by an internal CMPXCHG state machine. Targets must be statically known direct calls
// or function literals with no receiver, no type parameters, no variadic parameters, no
// results, and at most five argument registers. Arguments and read-only captures must be
// boolean or integer scalars.
//
// Implementation restriction: if all 16 items are occupied or workqueue submission
// fails, the entry returns XDP_DROP or TC_ACT_SHOT without canceling earlier accepted
// work. Callbacks may start before the entry returns, and the entry never waits for
// completion.
//
// # Timers
//
// [time.AfterFunc] lowers to kernel bpf_timer helpers in XDP and TC entries when given
// a constant duration, a statically known capture-free zero-argument callback, and a
// discarded *time.Timer result.
//
// Implementation restriction: each [time.AfterFunc] call site allocates a 16-slot
// timer map; exhaustion or helper failure returns XDP_DROP or TC_ACT_SHOT.
// [time.Timer.Stop], [time.Timer.Reset], channel-based timers, and [time.Sleep] are
// rejected.
package internal

import (
	"errors"
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/asm"
	"github.com/cilium/ebpf/btf"
)

const (
	// MaxWorkqueueItems is the maximum workqueue item slots in one callback map.
	MaxWorkqueueItems  = 16
	asyncWorkItemCount = MaxWorkqueueItems
	asyncStateOffset   = 16
	asyncPayloadOffset = 24

	asyncStateUninitialized = 0
	asyncStateInitializing  = 1
	asyncStateIdle          = 2
	asyncStateBusy          = 3
	asyncStateDead          = 4
)

const (
	bpfWQInitKfunc          = "bpf_wq_init"
	bpfWQSetCallbackKfunc   = "bpf_wq_set_callback"
	bpfWQSetCallbackImpl    = "bpf_wq_set_callback_impl"
	bpfWQStartKfunc         = "bpf_wq_start"
	bpfWQCallbackTypeName   = "ruraq_bpf_wq_callback"
	bpfWQCallbackMapArg     = "map"
	bpfWQCallbackKeyArg     = "key"
	bpfWQCallbackValueArg   = "value"
	bpfWQCallbackReturn     = "int"
	bpfWQCallbackStruct     = "bpf_wq"
	asyncMapValuePrefix     = "ruraq_async_value_"
	asyncMapNamePrefix      = "ruraqw_"
	asyncCallbackNamePrefix = "ruraq_async_cb_"
)

type asyncArgument struct {
	valueID ValueID
	typ     types.Type
	offset  int16
	capture bool
}

type asyncSiteKind uint8

const (
	asyncWorkqueueSite asyncSiteKind = iota
	asyncTimerSite
)

type asyncLaunchScratch struct {
	key       int16
	value     int16
	arguments []int16
}

type asyncSite struct {
	kind                  asyncSiteKind
	launchIR              *InstructionIR
	timerCallIR           *InstructionIR
	parentIR              *FunctionIR
	targetIR              *FunctionIR
	callbackArgumentCount int
	delayNanos            int64
	mapName               string
	callbackSymbol        string
	arguments             []asyncArgument
	mapResource           mapResource
	mapSpec               *ebpf.MapSpec
	valueType             *btf.Struct
	valueSize             int
}

func (site *asyncSite) position() token.Pos {
	if site == nil {
		return token.NoPos
	}
	if site.launchIR != nil {
		return site.launchIR.Position
	}
	if site.timerCallIR != nil {
		return site.timerCallIR.Position
	}
	return token.NoPos
}

type asyncCompilation struct {
	sites              []*asyncSite
	byLaunchIR         map[*InstructionIR]*asyncSite
	byTimerCallIR      map[*InstructionIR]*asyncSite
	capturedValues     map[*ValueIR]struct{}
	failureFunctionsIR map[*FunctionIR]bool
}

// compileAsyncSitesIR plans asynchronous launches from the canonical module IR.
func compileAsyncSitesIR(module *ModuleIR, packageSources sourcePackageMap, ruraqPackagePath string, programType ebpf.ProgramType, resources map[string]mapResource, mapSpecs map[string]*ebpf.MapSpec) (*asyncCompilation, error) {
	if module == nil || module.Entry == nil {
		return nil, FormatError("ruraq: asynchronous planning requires a non-empty module IR")
	}
	result := &asyncCompilation{
		byLaunchIR:         make(map[*InstructionIR]*asyncSite),
		byTimerCallIR:      make(map[*InstructionIR]*asyncSite),
		capturedValues:     make(map[*ValueIR]struct{}),
		failureFunctionsIR: make(map[*FunctionIR]bool, len(module.Functions)),
	}
	if programType != ebpf.XDP && programType != ebpf.SchedCLS {
		for _, function := range module.Functions {
			for _, block := range function.Blocks {
				for _, instruction := range block.Instructions {
					if instruction.Operation == IROpGo {
						pkg := asyncSourcePackage(function, packageSources)
						if pkg == nil {
							return nil, FormatError("ruraq: source package for %s is unavailable", asyncQualifiedFunction(function))
						}
						return nil, semanticError(pkg.Fset, instruction.Position, rejectTarget, "asynchronous work requires an XDP or TC entry so resource exhaustion can be returned as a packet drop")
					}
				}
			}
		}
	}

	usedCaptures := make(map[*ValueIR]token.Pos)
	for _, function := range module.Functions {
		for _, block := range function.Blocks {
			for _, instruction := range block.Instructions {
				if instruction.Operation != IROpGo || instruction.Call == nil {
					continue
				}
				pkg := asyncSourcePackage(function, packageSources)
				if pkg == nil {
					return nil, FormatError("ruraq: source package for %s is unavailable", asyncQualifiedFunction(function))
				}
				target, closure, err := asyncLaunchTargetIR(function, instruction.Call)
				if err != nil {
					return nil, wrapSemanticError(pkg.Fset, instruction.Position, rejectProof, err)
				}
				if target.PkgPath == ruraqPackagePath {
					return nil, semanticError(pkg.Fset, instruction.Position, rejectImplementation, "go target must be a Go function with a BPF-compatible body")
				}
				if target.Signature == nil || target.Signature.Recv() != nil || target.Signature.Variadic() || typeContainsTypeParam(target.Signature, make(map[types.Type]bool)) {
					return nil, semanticError(pkg.Fset, instruction.Position, rejectImplementation, "asynchronous targets must be non-generic functions without receivers or variadic parameters")
				}
				if target.Signature.Results().Len() != 0 {
					return nil, semanticError(pkg.Fset, instruction.Position, rejectImplementation, "asynchronous targets must not return values")
				}
				if target.Syntax == nil || len(target.Blocks) == 0 {
					return nil, semanticError(pkg.Fset, instruction.Position, rejectImplementation, fmt.Sprintf("source body for asynchronous target %s is unavailable", asyncQualifiedFunction(target)))
				}
				if len(instruction.Call.Args) != target.Signature.Params().Len() {
					return nil, semanticError(pkg.Fset, instruction.Position, rejectProof, "asynchronous call arguments do not match the statically resolved function")
				}
				if closure != nil && !supportedAsyncClosureIR(function, closure, target) {
					return nil, semanticError(pkg.Fset, instruction.Position, rejectProof, "asynchronous closure must have one statically known launch and scalar local captures")
				}
				if closure == nil && len(target.FreeVars) != 0 {
					return nil, semanticError(pkg.Fset, instruction.Position, rejectProof, "asynchronous function has free variables but no statically known closure")
				}
				registerCount := len(instruction.Call.Args) + len(target.FreeVars)
				if registerCount > len(currentBPF.Subprogram.ArgumentRegisters) {
					return nil, semanticError(pkg.Fset, instruction.Position, rejectImplementation, fmt.Sprintf("asynchronous target needs %d BPF argument registers; the limit is %d", registerCount, len(currentBPF.Subprogram.ArgumentRegisters)))
				}
				for index, argumentID := range instruction.Call.Args {
					argument := function.Value(argumentID)
					parameter := target.Signature.Params().At(index).Type()
					if argument == nil || !types.AssignableTo(argument.Type, parameter) || !isScalar(parameter) {
						return nil, semanticError(pkg.Fset, instruction.Position, rejectImplementation, fmt.Sprintf("asynchronous argument %d must be assignable to a boolean or integer scalar parameter", index+1))
					}
				}

				site := &asyncSite{
					kind:                  asyncWorkqueueSite,
					launchIR:              instruction,
					parentIR:              function,
					targetIR:              target,
					callbackArgumentCount: len(instruction.Call.Args),
					callbackSymbol:        fmt.Sprintf("ruraq_async_cb_%04x", len(result.sites)),
					arguments:             make([]asyncArgument, 0, registerCount),
				}
				valueOffset := asyncPayloadOffset
				for index, argumentID := range instruction.Call.Args {
					parameterType := target.Signature.Params().At(index).Type()
					valueOffset = alignTo(valueOffset, min(8, scalarWidth(parameterType)/8))
					site.arguments = append(site.arguments, asyncArgument{
						valueID: argumentID,
						typ:     parameterType,
						offset:  int16(valueOffset),
					})
					valueOffset += max(1, scalarWidth(parameterType)/8)
				}
				if closure != nil {
					if asyncHasControlFlowCycle(function.Blocks) {
						return nil, semanticError(pkg.Fset, instruction.Position, rejectProof, "captured asynchronous closures inside loops cannot prove per-launch variable lifetime")
					}
					for index, bindingID := range asyncClosureBindings(closure) {
						binding := function.Value(bindingID)
						freevar := target.Value(target.FreeVars[index])
						freevarPointer, ok := types.Unalias(freevar.Type).Underlying().(*types.Pointer)
						allocOK := binding != nil && binding.Def != nil && binding.Def.Operation == IROpAlloc
						bindingPointer, bindingOK := types.Unalias(binding.Type).Underlying().(*types.Pointer)
						if !ok || !allocOK || !bindingOK || !isScalar(freevarPointer.Elem()) ||
							!types.Identical(types.Unalias(freevarPointer.Elem()), types.Unalias(bindingPointer.Elem())) {
							return nil, semanticError(pkg.Fset, instruction.Position, rejectProof, "asynchronous closures may capture only scalar values in local variables")
						}
						if err := validateAsyncCaptureIR(binding, instruction); err != nil {
							return nil, wrapSemanticError(pkg.Fset, instruction.Position, rejectProof, err)
						}
						if previous, exists := usedCaptures[binding]; exists && previous != instruction.Position {
							return nil, semanticError(pkg.Fset, instruction.Position, rejectProof, "one local variable cannot back multiple asynchronous closures")
						}
						usedCaptures[binding] = instruction.Position
						result.capturedValues[binding] = struct{}{}
						valueOffset = alignTo(valueOffset, min(8, scalarWidth(freevarPointer.Elem())/8))
						site.arguments = append(site.arguments, asyncArgument{
							valueID: bindingID,
							typ:     freevarPointer.Elem(),
							offset:  int16(valueOffset),
							capture: true,
						})
						valueOffset += max(1, scalarWidth(freevarPointer.Elem())/8)
					}
					if err := validateAsyncClosureReadOnlyIR(target); err != nil {
						return nil, wrapSemanticError(pkg.Fset, instruction.Position, rejectProof, err)
					}
				}
				if valueOffset > int(^uint16(0)>>1) {
					return nil, semanticError(pkg.Fset, instruction.Position, rejectImplementation, "asynchronous capture record is too large")
				}
				site.valueSize = alignTo(valueOffset, 8)
				if site.valueSize > maxStackBytes*4 {
					return nil, semanticError(pkg.Fset, instruction.Position, rejectImplementation, "asynchronous capture record exceeds the supported BPF map value size")
				}
				if err := addAsyncMap(site, resources, mapSpecs, packageSources, ruraqPackagePath); err != nil {
					return nil, wrapSemanticError(pkg.Fset, instruction.Position, rejectImplementation, err)
				}
				result.sites = append(result.sites, site)
				result.byLaunchIR[instruction] = site
			}
		}
	}
	for _, function := range module.Functions {
		for _, block := range function.Blocks {
			for _, instruction := range block.Instructions {
				if instruction.Operation != IROpCall || instruction.Call == nil || !isTimeAfterFuncCallIR(function, instruction.Call) {
					continue
				}
				pkg := asyncSourcePackage(function, packageSources)
				if pkg == nil {
					return nil, FormatError("ruraq: source package for %s is unavailable", asyncQualifiedFunction(function))
				}
				if programType != ebpf.XDP && programType != ebpf.SchedCLS {
					return nil, semanticError(pkg.Fset, instruction.Position, rejectTarget, "time.AfterFunc requires an XDP or TC entry so timer admission failure can be returned as a packet drop")
				}
				site, err := compileAfterFuncSiteIR(instruction, function, len(result.sites), resources, mapSpecs, packageSources, ruraqPackagePath)
				if err != nil {
					return nil, wrapSemanticError(pkg.Fset, instruction.Position, rejectProof, err)
				}
				result.sites = append(result.sites, site)
				result.byTimerCallIR[instruction] = site
			}
		}
	}
	if len(result.sites) == 0 {
		return result, nil
	}

	for _, function := range module.Functions {
		for _, block := range function.Blocks {
			for _, instruction := range block.Instructions {
				if result.byLaunchIR[instruction] != nil || result.byTimerCallIR[instruction] != nil {
					result.failureFunctionsIR[function] = true
				}
			}
		}
	}
	for changed := true; changed; {
		changed = false
		for _, function := range module.Functions {
			if result.failureFunctionsIR[function] {
				continue
			}
			for _, block := range function.Blocks {
				for _, instruction := range block.Instructions {
					if instruction.Operation != IROpCall && instruction.Operation != IROpDefer {
						continue
					}
					callee := instruction.Call
					if callee != nil && callee.StaticCallee != nil && result.failureFunctionsIR[callee.StaticCallee] {
						result.failureFunctionsIR[function] = true
						changed = true
						break
					}
				}
				if result.failureFunctionsIR[function] {
					break
				}
			}
		}
	}
	for _, site := range result.sites {
		if result.failureFunctionsIR[site.targetIR] {
			pkg := asyncSourcePackage(site.parentIR, packageSources)
			return nil, semanticError(pkg.Fset, site.position(), rejectTarget, "an asynchronous callback cannot launch further asynchronous work because it has no packet entry to report admission failure")
		}
	}
	entry := module.Entry
	for function := range result.failureFunctionsIR {
		if function == entry {
			continue
		}
		registers := signatureArgumentRegisterCount(function.Signature) + len(function.FreeVars) + 1
		if registers > len(currentBPF.Subprogram.ArgumentRegisters) {
			pkg := asyncSourcePackage(function, packageSources)
			return nil, semanticError(pkg.Fset, function.Pos, rejectImplementation, fmt.Sprintf("asynchronous admission reporting needs one hidden BPF argument; %s uses %d of %d argument registers", asyncQualifiedFunction(function), registers, len(currentBPF.Subprogram.ArgumentRegisters)))
		}
	}
	return result, nil
}

func asyncSourcePackage(function *FunctionIR, packageSources sourcePackageMap) *SourcePackage {
	if function == nil {
		return nil
	}
	if function.Source != nil {
		return function.Source
	}
	if function.Object != nil && function.Object.Pkg() != nil {
		return packageSources[function.Object.Pkg()].MIRSource()
	}
	return nil
}

func asyncQualifiedFunction(function *FunctionIR) string {
	if function == nil {
		return "<nil>"
	}
	if function.RelName != "" {
		return function.RelName
	}
	return function.Name
}

func asyncLaunchTargetIR(parent *FunctionIR, call *CallCommonIR) (*FunctionIR, *InstructionIR, error) {
	if parent == nil || call == nil || call.IsInvoke {
		return nil, nil, FormatError("go target must be a statically resolved direct function or function literal")
	}
	value := parent.Value(call.Value)
	if value != nil && value.Def != nil && value.Def.Operation == IROpMakeClosure {
		closure := value.Def
		if len(closure.Args) == 0 {
			return nil, nil, FormatError("go closure target is not statically resolved")
		}
		functionValue := parent.Value(closure.Args[0])
		if functionValue == nil || functionValue.Kind != ValFunc || functionValue.Callee == nil {
			return nil, nil, FormatError("go closure target is not statically resolved")
		}
		return functionValue.Callee, closure, nil
	}
	if call.StaticCallee != nil {
		return call.StaticCallee, nil, nil
	}
	if value != nil && value.Kind == ValFunc && value.Callee != nil {
		return value.Callee, nil, nil
	}
	return nil, nil, FormatError("go target must be a statically resolved direct function or function literal")
}

func asyncClosureBindings(closure *InstructionIR) []ValueID {
	if closure == nil || closure.Operation != IROpMakeClosure || len(closure.Args) < 2 {
		return nil
	}
	return closure.Args[1:]
}

func supportedAsyncClosureIR(parent *FunctionIR, closure *InstructionIR, target *FunctionIR) bool {
	if parent == nil || closure == nil || target == nil || closure.Operation != IROpMakeClosure || len(closure.Args) == 0 {
		return false
	}
	if _, ok := target.Syntax.(*ast.FuncLit); !ok || len(asyncClosureBindings(closure)) != len(target.FreeVars) {
		return false
	}
	functionValue := parent.Value(closure.Args[0])
	if functionValue == nil || functionValue.Kind != ValFunc || functionValue.Callee != target {
		return false
	}
	for _, freeVarID := range target.FreeVars {
		freeVar := target.Value(freeVarID)
		if freeVar == nil {
			return false
		}
		pointer, ok := types.Unalias(freeVar.Type).Underlying().(*types.Pointer)
		if !ok || !isScalar(pointer.Elem()) {
			return false
		}
	}
	closureValue := parent.Value(closure.ID)
	if closureValue == nil {
		return false
	}
	for _, user := range closureValue.Users {
		if user.Call == nil || user.Call.Value != closure.ID || user.Call.StaticCallee != target {
			return false
		}
		if user.Operation != IROpCall && user.Operation != IROpGo && user.Operation != IROpDefer {
			return false
		}
	}
	return true
}

func asyncHasControlFlowCycle(blocks []*BlockIR) bool {
	state := make(map[*BlockIR]uint8, len(blocks))
	var visit func(*BlockIR) bool
	visit = func(block *BlockIR) bool {
		if state[block] == 1 {
			return true
		}
		if state[block] == 2 {
			return false
		}
		state[block] = 1
		for _, successor := range block.Successors {
			if visit(successor) {
				return true
			}
		}
		state[block] = 2
		return false
	}
	for _, block := range blocks {
		if state[block] == 0 && visit(block) {
			return true
		}
	}
	return false
}

func compileAfterFuncSiteIR(call *InstructionIR, parent *FunctionIR, index int, resources map[string]mapResource, mapSpecs map[string]*ebpf.MapSpec, packageSources sourcePackageMap, ruraqPackagePath string) (*asyncSite, error) {
	if call == nil || call.Call == nil || parent == nil || len(call.Call.Args) != 2 {
		return nil, FormatError("time.AfterFunc requires a duration and one callback")
	}
	if err := validateAfterFuncResultDiscardedIR(parent, call); err != nil {
		return nil, err
	}
	delay := parent.Value(call.Call.Args[0])
	if delay == nil || !delay.IsConst() || delay.Const == nil {
		return nil, FormatError("time.AfterFunc duration must be a constant nanosecond value")
	}
	delayNanos, representable := constant.Int64Val(delay.Const)
	if !representable {
		return nil, FormatError("time.AfterFunc duration must fit in int64 nanoseconds")
	}
	if delayNanos < 0 {
		delayNanos = 0
	}
	target, closure, ok := asyncStaticFunctionArgument(parent, call.Call.Args[1])
	if !ok || closure != nil && len(asyncClosureBindings(closure)) != 0 || target == nil || target.Signature == nil {
		return nil, FormatError("time.AfterFunc callback must be one statically known function with no captures")
	}
	if target.PkgPath == ruraqPackagePath || target.Signature.Recv() != nil || target.Signature.Variadic() ||
		typeContainsTypeParam(target.Signature, make(map[types.Type]bool)) ||
		target.Signature.Params().Len() != 0 || target.Signature.Results().Len() != 0 {
		return nil, FormatError("time.AfterFunc callback must be a non-generic Go function with no arguments or results")
	}
	if len(target.FreeVars) != 0 || target.Syntax == nil || len(target.Blocks) == 0 {
		return nil, FormatError("time.AfterFunc callback must have a source body and no closure captures")
	}
	if asyncFunctionHasNestedLaunchIR(target) {
		return nil, FormatError("an asynchronous callback cannot schedule nested asynchronous work")
	}
	site := &asyncSite{
		kind:           asyncTimerSite,
		timerCallIR:    call,
		parentIR:       parent,
		targetIR:       target,
		delayNanos:     delayNanos,
		callbackSymbol: fmt.Sprintf("ruraq_async_cb_%04x", index),
		valueSize:      alignTo(asyncPayloadOffset, 8),
	}
	if err := addAsyncMap(site, resources, mapSpecs, packageSources, ruraqPackagePath); err != nil {
		return nil, err
	}
	return site, nil
}

func asyncStaticFunctionArgument(parent *FunctionIR, id ValueID) (*FunctionIR, *InstructionIR, bool) {
	value := parent.Value(id)
	if value == nil {
		return nil, nil, false
	}
	if value.Def != nil && value.Def.Operation == IROpMakeClosure {
		target, closure, err := asyncLaunchTargetIR(parent, &CallCommonIR{Value: id})
		return target, closure, err == nil
	}
	if value.Kind == ValFunc && value.Callee != nil {
		return value.Callee, nil, true
	}
	return nil, nil, false
}

func validateAfterFuncResultDiscardedIR(function *FunctionIR, call *InstructionIR) error {
	if function == nil || call == nil {
		return FormatError("time.AfterFunc call is unavailable")
	}
	if call.ID == NoValue {
		return nil
	}
	value := function.Value(call.ID)
	if value == nil {
		return FormatError("time.AfterFunc result has no IR value")
	}
	if len(value.Users) != 0 {
		return FormatError("time.AfterFunc timer result must be discarded until timer lifecycle operations are supported")
	}
	return nil
}

func asyncFunctionHasNestedLaunchIR(function *FunctionIR) bool {
	if function == nil {
		return false
	}
	for _, block := range function.Blocks {
		for _, instruction := range block.Instructions {
			if instruction.Operation == IROpGo || instruction.Operation == IROpCall && instruction.Call != nil && isTimeAfterFuncCallIR(function, instruction.Call) {
				return true
			}
		}
	}
	return false
}

func isTimeAfterFuncCallIR(function *FunctionIR, call *CallCommonIR) bool {
	if call == nil {
		return false
	}
	external := call.StaticExt
	if external == nil && function != nil {
		if value := function.Value(call.Value); value != nil {
			external = value.ExtFunc
		}
	}
	return isTimeAfterFuncExternal(external)
}

func validateAsyncBTFABIIR(module *ModuleIR, entry *FunctionIR, packageSources sourcePackageMap, sourcePackagePath string) error {
	if module == nil {
		return FormatError("ruraq: asynchronous work requires BTF-compatible source function signatures")
	}
	for _, function := range module.Functions {
		if function == nil || function.Signature == nil {
			return FormatError("ruraq: asynchronous work requires BTF-compatible source function signatures")
		}
		pkg := asyncSourcePackage(function, packageSources)
		if pkg == nil {
			return FormatError("ruraq: source package for %s is unavailable", asyncQualifiedFunction(function))
		}
		signature := function.Signature
		if signature.Recv() != nil && !asyncBTFValueType(signature.Recv().Type()) {
			return sourceError(pkg.Fset, function.Pos, "asynchronous entries require BTF-compatible scalar method receivers")
		}
		for index, parameterID := range function.Params {
			parameter := function.Value(parameterID)
			if function == entry && parameter != nil && isContextPointerType(parameter.Type, sourcePackagePath) {
				continue
			}
			if parameter == nil || !asyncBTFValueType(parameter.Type) {
				return FormatError("ruraq: asynchronous work cannot preserve BPF function metadata for %s parameter %d of type %s", asyncQualifiedFunction(function), index+1, signature.Params().At(index).Type())
			}
		}
		if signature.Results().Len() > 1 || signature.Results().Len() == 1 && !isScalar(signature.Results().At(0).Type()) {
			return FormatError("ruraq: asynchronous work cannot preserve BPF function metadata for the result of %s", asyncQualifiedFunction(function))
		}
		for _, freeVarID := range function.FreeVars {
			freevar := function.Value(freeVarID)
			if freevar == nil || !asyncBTFValueType(freevar.Type) {
				return sourceError(pkg.Fset, function.Pos, "asynchronous closure requires BTF-compatible scalar captures")
			}
		}
	}
	return nil
}

func asyncBTFValueType(typ types.Type) bool {
	if isScalar(typ) {
		return true
	}
	pointer, ok := types.Unalias(typ).Underlying().(*types.Pointer)
	return ok && isScalar(pointer.Elem())
}

func validateAsyncCaptureIR(allocation *ValueIR, launch *InstructionIR) error {
	if allocation == nil || allocation.Def == nil || allocation.Def.Operation != IROpAlloc || launch == nil {
		return FormatError("asynchronous closure capture has no provable local storage")
	}
	launchIndex := instructionIndexIR(launch)
	if launchIndex < 0 {
		return FormatError("asynchronous closure launch has no source block")
	}
	for _, user := range allocation.Users {
		switch user.Operation {
		case IROpMakeClosure:
			continue
		case IROpUnOp:
			if user.Token != token.MUL || len(user.Args) == 0 || user.Args[0] != allocation.ID || !isScalar(user.Type) {
				return FormatError("asynchronous closure capture must be read as one scalar value")
			}
		case IROpStore:
			if len(user.Args) < 2 || user.Args[0] != allocation.ID || !isScalar(valueType(allocation.Function, user.Args[1])) {
				return FormatError("asynchronous closure capture cannot be used as mutable or aggregate storage")
			}
			if user.Block != launch.Block || instructionIndexIR(user) >= launchIndex {
				return FormatError("asynchronous closure capture is written outside the launch's straight-line block")
			}
		default:
			return FormatError("asynchronous closure capture escapes its launch or has an unsupported use")
		}
	}
	return nil
}

func validateAsyncClosureReadOnlyIR(function *FunctionIR) error {
	if function == nil {
		return nil
	}
	freeVars := make(map[ValueID]bool, len(function.FreeVars))
	for _, id := range function.FreeVars {
		freeVars[id] = true
	}
	for _, block := range function.Blocks {
		for _, instruction := range block.Instructions {
			if instruction.Operation == IROpStore && len(instruction.Args) > 0 && freeVars[instruction.Args[0]] {
				return FormatError("asynchronous closure captures must be read-only")
			}
		}
	}
	return nil
}

func instructionIndexIR(instruction *InstructionIR) int {
	if instruction == nil || instruction.Block == nil {
		return -1
	}
	for index, candidate := range instruction.Block.Instructions {
		if candidate == instruction {
			return index
		}
	}
	return -1
}

func valueType(function *FunctionIR, id ValueID) types.Type {
	if function != nil {
		if value := function.Value(id); value != nil {
			return value.Type
		}
	}
	return nil
}

func addAsyncMap(site *asyncSite, resources map[string]mapResource, mapSpecs map[string]*ebpf.MapSpec, packageSources sourcePackageMap, sourcePackagePath string) error {
	index := len(resources) + len(site.callbackSymbol)
	for {
		name := fmt.Sprintf("%s%08x", asyncMapNamePrefix, index)
		if _, exists := resources[name]; !exists {
			site.mapName = name
			break
		}
		index++
	}
	if len(site.mapName) > 15 {
		return FormatError("generated asynchronous map name exceeds the kernel's 15-byte limit")
	}
	keyType := &btf.Int{Name: "uint32", Size: 4, Encoding: btf.Unsigned}
	valueType, err := asyncMapValueBTF(site, packageSources, sourcePackagePath)
	if err != nil {
		return err
	}
	resource := mapResource{
		name:       site.mapName,
		kind:       ebpf.Array,
		keyType:    types.Typ[types.Uint32],
		valueType:  nil,
		keySize:    4,
		valueSize:  site.valueSize,
		maxEntries: asyncWorkItemCount,
		keyBTF:     keyType,
		valueBTF:   valueType,
	}
	site.mapResource = resource
	site.valueType = valueType
	site.mapSpec = &ebpf.MapSpec{
		Name:       site.mapName,
		Type:       ebpf.Array,
		KeySize:    4,
		ValueSize:  uint32(site.valueSize),
		MaxEntries: asyncWorkItemCount,
		Key:        keyType,
		Value:      valueType,
	}
	resources[site.mapName] = resource
	mapSpecs[site.mapName] = site.mapSpec
	return nil
}

func asyncMapValueBTF(site *asyncSite, packageSources sourcePackageMap, sourcePackagePath string) (*btf.Struct, error) {
	uint64Type := &btf.Int{Name: "uint64", Size: 8, Encoding: btf.Unsigned}
	intType := &btf.Int{Name: "int", Size: 4, Encoding: btf.Signed}
	stateType := &btf.Int{Name: "uint32", Size: 4, Encoding: btf.Unsigned}
	specialTypeName := bpfWQCallbackStruct
	specialFieldName := "work"
	if site.kind == asyncTimerSite {
		specialTypeName = "bpf_timer"
		specialFieldName = "timer"
	}
	specialType := &btf.Struct{
		Name: specialTypeName,
		Size: 16,
		Members: []btf.Member{{
			Name:   "__opaque",
			Type:   &btf.Array{Index: intType, Type: uint64Type, Nelems: 2},
			Offset: 0,
		}},
	}
	members := []btf.Member{
		{Name: specialFieldName, Type: specialType, Offset: 0},
		{Name: "state", Type: stateType, Offset: btf.Bits(asyncStateOffset * 8)},
		{Name: "_reserved", Type: stateType, Offset: btf.Bits((asyncStateOffset + 4) * 8)},
	}
	for index, argument := range site.arguments {
		pkg := asyncSourcePackage(site.parentIR, packageSources)
		argumentType, err := btfTypeForGo(argument.typ, sourcePackagePath, pkg.TypesSizes)
		if err != nil {
			return nil, WrapError("asynchronous argument type", err)
		}
		members = append(members, btf.Member{
			Name:   fmt.Sprintf("arg_%d", index),
			Type:   argumentType,
			Offset: btf.Bits(uint32(argument.offset) * 8),
		})
	}
	return &btf.Struct{Name: fmt.Sprintf("%s%s", asyncMapValuePrefix, site.mapName), Size: uint32(site.valueSize), Members: members}, nil
}

func asyncCallbackMetadata(site *asyncSite) *btf.Func {
	intType := &btf.Int{Name: "int", Size: 4, Encoding: btf.Signed}
	keyType := intType
	valueType := &btf.Pointer{Target: &btf.Void{}}
	if site.kind == asyncTimerSite {
		keyType = &btf.Int{Name: "uint32", Size: 4, Encoding: btf.Unsigned}
		valueType = &btf.Pointer{Target: site.valueType}
	}
	voidPointer := &btf.Pointer{Target: &btf.Void{}}
	return &btf.Func{
		Name:    site.callbackSymbol,
		Linkage: btf.StaticFunc,
		Type: &btf.FuncProto{
			Return: intType,
			Params: []btf.FuncParam{
				{Name: bpfWQCallbackMapArg, Type: voidPointer},
				{Name: bpfWQCallbackKeyArg, Type: &btf.Pointer{Target: keyType}},
				{Name: bpfWQCallbackValueArg, Type: valueType},
			},
		},
	}
}

func lowerAsyncCallback(site *asyncSite, targetSymbol string) (asm.Instructions, error) {
	if site == nil || targetSymbol == "" {
		return nil, FormatError("asynchronous callback has no target symbol")
	}
	registerCount := len(site.arguments)
	if registerCount > len(currentBPF.Subprogram.ArgumentRegisters) {
		return nil, FormatError("asynchronous callback requires %d arguments but BPF subprograms support at most %d", registerCount, len(currentBPF.Subprogram.ArgumentRegisters))
	}
	code := asm.Instructions{
		asm.Mov.Imm(asm.R6, 0).WithSymbol(site.callbackSymbol),
		asm.Mov.Imm(asm.R7, 0),
		asm.Mov.Imm(asm.R8, 0),
		asm.Mov.Imm(asm.R9, 0),
		asm.StoreMem(asm.R10, -8, asm.R3, asm.DWord),
		asm.Mov.Reg(asm.R6, asm.R3),
	}
	parameterCount := site.callbackArgumentCount
	for index := 0; index < parameterCount; index++ {
		argument := site.arguments[index]
		register := currentBPF.Subprogram.ArgumentRegisters[index]
		size := scalarASMSize(argument.typ)
		code = append(code, asm.LoadMem(register, asm.R6, argument.offset, size))
		code = append(code, scalarNormalizationInstructions(register, argument.typ)...)
	}
	for index := parameterCount; index < len(site.arguments); index++ {
		argument := site.arguments[index]
		register := currentBPF.Subprogram.ArgumentRegisters[index]
		code = append(code,
			asm.Mov.Reg(register, asm.R6),
			asm.Add.Imm(register, int32(argument.offset)),
		)
	}
	code = append(code,
		asm.Call.Label(targetSymbol),
		asm.LoadMem(asm.R6, asm.R10, -8, asm.DWord),
		asm.StoreImm(asm.R6, asyncStateOffset, asyncStateIdle, asm.Word),
		asm.Mov.Imm(asm.R0, 0),
		asm.Return(),
	)
	return code, nil
}

func asyncCompareAndSwapInstruction(dst, src asm.Register, size asm.Size, offset int16) asm.Instruction {
	// cilium/ebpf represents an atomic operation in OpCode, but its Marshal
	// path snapshots Constant before extracting that operation. Preserve the
	// BPF_CMPXCHG immediate here instead of emitting the zero-value BPF_ADD.
	instruction := asm.CmpXchg.Mem(dst, src, size, offset)
	instruction.Constant = int64(asm.CmpXchg >> 8)
	return instruction
}

func scalarASMSize(typ types.Type) asm.Size {
	switch scalarWidth(typ) {
	case 8:
		return asm.Byte
	case 16:
		return asm.Half
	case 32:
		return asm.Word
	default:
		return asm.DWord
	}
}

func scalarNormalizationInstructions(register asm.Register, typ types.Type) asm.Instructions {
	width := scalarWidth(typ)
	if width == 64 {
		return nil
	}
	instructions := asm.Instructions{asm.Mov.Reg32(register, register)}
	if isSigned(typ) {
		shift := int32(64 - width)
		instructions = append(instructions, asm.LSh.Imm(register, shift), asm.ArSh.Imm(register, shift))
	} else if width < 32 {
		instructions = append(instructions, asm.And.Imm32(register, int32((uint64(1)<<width)-1)))
	}
	return instructions
}

func asyncKfuncBTFTypes(async *asyncCompilation) []btf.Type {
	if async == nil || len(async.sites) == 0 {
		return nil
	}
	usesWorkqueues := false
	for _, site := range async.sites {
		if site.kind == asyncWorkqueueSite {
			usesWorkqueues = true
			break
		}
	}
	if !usesWorkqueues {
		return nil
	}
	var types []btf.Type
	for _, function := range workqueueKfuncMetadata() {
		types = append(types, function)
	}
	return types
}

func workqueueKfuncMetadata() []*btf.Func {
	intType := &btf.Int{Name: "int", Size: 4, Encoding: btf.Signed}
	uintType := &btf.Int{Name: "unsigned int", Size: 4, Encoding: btf.Unsigned}
	uint64Type := &btf.Int{Name: "unsigned long long", Size: 8, Encoding: btf.Unsigned}
	wqType := &btf.Struct{Name: bpfWQCallbackStruct, Size: 16, Members: []btf.Member{{
		Name: "__opaque", Type: &btf.Array{Index: intType, Type: uint64Type, Nelems: 2}, Offset: 0,
	}}}
	voidPointer := &btf.Pointer{Target: &btf.Void{}}
	callbackProto := &btf.FuncProto{
		Return: intType,
		Params: []btf.FuncParam{
			{Name: "map", Type: voidPointer},
			{Name: "key", Type: &btf.Pointer{Target: intType}},
			{Name: "value", Type: voidPointer},
		},
	}
	return []*btf.Func{
		{Name: bpfWQInitKfunc, Linkage: btf.ExternFunc, Type: &btf.FuncProto{Return: intType, Params: []btf.FuncParam{
			{Name: "wq", Type: &btf.Pointer{Target: wqType}},
			{Name: "p__const_map", Type: voidPointer},
			{Name: "flags", Type: uintType},
		}}},
		{Name: bpfWQSetCallbackKfunc, Linkage: btf.ExternFunc, Type: &btf.FuncProto{Return: intType, Params: []btf.FuncParam{
			{Name: "wq", Type: &btf.Pointer{Target: wqType}},
			{Name: "callback_fn", Type: &btf.Pointer{Target: callbackProto}},
			{Name: "flags", Type: uintType},
		}}},
		{Name: bpfWQStartKfunc, Linkage: btf.ExternFunc, Type: &btf.FuncProto{Return: intType, Params: []btf.FuncParam{
			{Name: "wq", Type: &btf.Pointer{Target: wqType}},
			{Name: "flags", Type: uintType},
		}}},
		// The older implementation symbol exposes the injected argument in
		// BTF. Linux 7.3 strips it from the public callback prototype.
		{Name: bpfWQSetCallbackImpl, Linkage: btf.ExternFunc, Type: &btf.FuncProto{Return: intType, Params: []btf.FuncParam{
			{Name: "wq", Type: &btf.Pointer{Target: wqType}},
			{Name: "callback_fn", Type: &btf.Pointer{Target: callbackProto}},
			{Name: "flags", Type: uintType},
			{Name: "aux", Type: voidPointer},
		}}},
	}
}

type asyncKfuncIDs struct {
	init            btf.TypeID
	setCallback     btf.TypeID
	setCallbackName string
	start           btf.TypeID
}

func resolveAsyncKfuncIDs(kernelTypes *btf.Spec) (asyncKfuncIDs, error) {
	lookup := func(name string) (btf.TypeID, error) {
		var function *btf.Func
		if err := kernelTypes.TypeByName(name, &function); err != nil {
			return 0, WrapError(fmt.Sprintf("look up %s", name), err)
		}
		return kernelTypes.TypeID(function)
	}
	initID, err := lookup(bpfWQInitKfunc)
	if err != nil {
		return asyncKfuncIDs{}, err
	}
	setCallbackName := bpfWQSetCallbackKfunc
	setCallbackID, err := lookup(setCallbackName)
	if errors.Is(err, btf.ErrNotFound) {
		setCallbackName = bpfWQSetCallbackImpl
		setCallbackID, err = lookup(setCallbackName)
	}
	if err != nil {
		return asyncKfuncIDs{}, err
	}
	startID, err := lookup(bpfWQStartKfunc)
	if err != nil {
		return asyncKfuncIDs{}, err
	}
	return asyncKfuncIDs{init: initID, setCallback: setCallbackID, setCallbackName: setCallbackName, start: startID}, nil
}

func resolveAsyncKfuncObjectReferences(program *ebpf.ProgramSpec, kernelTypes *btf.Spec) error {
	if program == nil {
		return nil
	}
	var name string
	for index, instruction := range program.Instructions {
		if !instruction.IsKfuncCall() || instruction.Reference() != bpfWQSetCallbackKfunc {
			continue
		}
		if name == "" {
			var err error
			name, err = workqueueCallbackObjectName(kernelTypes)
			if err != nil {
				return err
			}
		}
		program.Instructions[index] = instruction.WithReference(name)
	}
	return nil
}

func workqueueCallbackObjectName(kernelTypes *btf.Spec) (string, error) {
	if kernelTypes == nil {
		return bpfWQSetCallbackKfunc, nil
	}

	for _, local := range workqueueKfuncMetadata() {
		if local.Name != bpfWQSetCallbackKfunc && local.Name != bpfWQSetCallbackImpl {
			continue
		}
		var target *btf.Func
		err := kernelTypes.TypeByName(local.Name, &target)
		if errors.Is(err, btf.ErrNotFound) {
			continue
		}
		if err != nil {
			return "", WrapError(fmt.Sprintf("ruraq: resolve workqueue callback %s in reference BTF", local.Name), err)
		}
		if err := btf.CheckTypeCompatibility(local.Type, target.Type); err != nil {
			return "", WrapError(fmt.Sprintf("ruraq: incompatible workqueue callback %s in reference BTF", local.Name), err)
		}
		return local.Name, nil
	}
	return "", FormatError("ruraq: reference BTF contains neither supported workqueue callback ABI")
}

func resolveAsyncKfuncCalls(program *ebpf.ProgramSpec) error {
	var hasCalls bool
	for _, instruction := range program.Instructions {
		if instruction.Src == asm.PseudoKfuncCall && isCompilerKfuncName(instruction.Reference()) {
			hasCalls = true
			break
		}
	}
	if !hasCalls {
		return nil
	}
	kernelTypes, err := btf.LoadKernelSpec()
	if err != nil {
		return WrapError("ruraq: load kernel BTF for asynchronous workqueue kfuncs", err)
	}
	var ids asyncKfuncIDs
	hasAsyncCalls := false
	for _, instruction := range program.Instructions {
		if instruction.Src == asm.PseudoKfuncCall && isAsyncKfuncName(instruction.Reference()) {
			hasAsyncCalls = true
			break
		}
	}
	if hasAsyncCalls {
		ids, err = resolveAsyncKfuncIDs(kernelTypes)
		if err != nil {
			return WrapError("ruraq: kernel does not provide the required BPF workqueue kfuncs", err)
		}
	}
	for index := range program.Instructions {
		instruction := &program.Instructions[index]
		if instruction.Src != asm.PseudoKfuncCall || !isCompilerKfuncName(instruction.Reference()) {
			continue
		}
		name := instruction.Reference()
		switch name {
		case bpfWQInitKfunc:
			instruction.Constant = int64(ids.init)
		case bpfWQSetCallbackKfunc, bpfWQSetCallbackImpl:
			instruction.Constant = int64(ids.setCallback)
		case bpfWQStartKfunc:
			instruction.Constant = int64(ids.start)
		case bpfResLockKfunc, bpfResUnlockKfunc:
			var function *btf.Func
			if err := kernelTypes.TypeByName(name, &function); err != nil {
				return WrapError(fmt.Sprintf("ruraq: kernel does not provide required channel kfunc %s", name), err)
			}
			id, err := kernelTypes.TypeID(function)
			if err != nil {
				return WrapError(fmt.Sprintf("ruraq: resolve kernel BTF ID for %s", name), err)
			}
			instruction.Constant = int64(id)
		default:
			return FormatError("ruraq: unknown asynchronous kfunc reference %q", name)
		}
		program.Instructions[index] = program.Instructions[index].WithReference("")
	}
	return nil
}

func isAsyncKfuncName(name string) bool {
	call, ok := lookupKernelCallByBTF(name)
	return ok && call.Resource == "workqueue"
}

func isCompilerKfuncName(name string) bool {
	call, ok := lookupKernelCallByBTF(name)
	return ok && (call.Resource == "workqueue" || call.Resource == "resource_spin_lock")
}

func kfuncCall(name string) asm.Instruction {
	call, ok := lookupKernelCallByBTF(name)
	if !ok {
		panic(FormatError("BPF kfunc %q is missing from the kernel-call registry", name))
	}
	return asm.Instruction{
		OpCode:   asm.OpCode(asm.JumpClass).SetJumpOp(asm.Call),
		Src:      asm.PseudoKfuncCall,
		Constant: -1,
	}.WithReference(call.BTFSymbol)
}

func resolveTimeOperationExternal(function *ExternalFunc) (string, bool) {
	if function == nil || function.PkgPath != "time" {
		return "", false
	}
	name := function.Name
	if function.Object != nil {
		name = function.Object.Name()
	}
	signature := function.Signature
	if signature == nil {
		return "", false
	}
	if receiver := signature.Recv(); receiver != nil {
		typ := types.Unalias(receiver.Type())
		if pointer, ok := typ.(*types.Pointer); ok {
			typ = types.Unalias(pointer.Elem())
		}
		named, ok := typ.(*types.Named)
		if !ok || named.Obj().Pkg() == nil || named.Obj().Pkg().Path() != "time" {
			return "", false
		}
		switch named.Obj().Name() {
		case "Time":
			switch name {
			case "Unix", "UnixNano", "UnixMicro", "Year", "Month", "Day", "Hour", "Minute", "Second", "Format", "UTC", "Local", "In":
				return "time.Time." + name + " requires wall-clock calendar semantics; eBPF provides monotonic uptime only", true
			}
		case "Timer":
			switch name {
			case "Stop", "Reset":
				return "time.Timer." + name + " requires Go timer lifecycle and in-flight callback semantics", true
			}
		case "Ticker":
			if name == "Stop" {
				return "time.Ticker.Stop requires Go timer lifecycle semantics", true
			}
		}
		return "", false
	}

	switch name {
	case "AfterFunc":
		return "time.AfterFunc requires independent persistent timer storage and Go timer lifecycle semantics", true
	case "After", "Tick", "NewTimer", "NewTicker":
		return "time." + name + " requires Go runtime timer and channel semantics", true
	case "Sleep":
		return "time.Sleep requires goroutine suspension", true
	default:
		return "", false
	}
}

func isTimeAfterFuncExternal(function *ExternalFunc) bool {
	return function != nil && function.PkgPath == "time" && function.Name == "AfterFunc"
}

type asyncLowerer struct {
	compilation *asyncCompilation
}

func (l *asyncLowerer) reservedRegs(_ *FunctionIR) []asm.Register { return nil }

func (l *asyncLowerer) reserveStack(_ *backend) error { return nil }

func (l *asyncLowerer) lower(_ *backend, _ *BlockIR, _ *InstructionIR) (bool, error) {
	return false, nil
}

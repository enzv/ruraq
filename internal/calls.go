// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

// # Calls and dispatch
//
// Call planning resolves reachable functions, static function values,
// interfaces, methods, and generic instantiations before BPF code generation.
// Finite target sets become direct calls with compiler-owned dispatch tags.
// Dynamic dispatch and unsupported closure captures are rejected.
package internal

import (
	"go/ast"
	"go/types"
)

// isIOReaderAtType reports whether typ is the standard io.ReaderAt interface.
func isIOReaderAtType(typ types.Type) bool {
	if typ == nil {
		return false
	}
	named, ok := types.Unalias(typ).(*types.Named)
	return ok && named.Obj() != nil && named.Obj().Pkg() != nil &&
		named.Obj().Pkg().Path() == "io" && named.Obj().Name() == "ReaderAt"
}

// isSpecializableIOInterfaceType reports whether typ is a single-method
// interface structurally matching io.ReaderAt (ReadAt([]byte, int64) (int, error))
// or io.Writer (Write([]byte) (int, error)), regardless of package origin.
func isSpecializableIOInterfaceType(typ types.Type) bool {
	if typ == nil {
		return false
	}
	iface, ok := types.Unalias(typ).Underlying().(*types.Interface)
	if !ok || iface.NumMethods() != 1 {
		return false
	}
	m := iface.Method(0)
	sig, ok := m.Type().(*types.Signature)
	if !ok || sig.Variadic() || sig.Results().Len() != 2 {
		return false
	}
	if !types.Identical(types.Unalias(sig.Results().At(0).Type()), types.Typ[types.Int]) ||
		!isErrorType(sig.Results().At(1).Type()) {
		return false
	}
	switch m.Name() {
	case "Write":
		if sig.Params().Len() != 1 {
			return false
		}
		sl, ok := types.Unalias(sig.Params().At(0).Type()).Underlying().(*types.Slice)
		return ok && types.Identical(types.Unalias(sl.Elem()), types.Typ[types.Byte])
	case "ReadAt":
		if sig.Params().Len() != 2 {
			return false
		}
		sl, ok := types.Unalias(sig.Params().At(0).Type()).Underlying().(*types.Slice)
		return ok && types.Identical(types.Unalias(sl.Elem()), types.Typ[types.Byte]) &&
			types.Identical(types.Unalias(sig.Params().At(1).Type()), types.Typ[types.Int64])
	default:
		return false
	}
}

func supportedInterfaceConcreteValue(typ types.Type) bool {
	if isScalar(typ) {
		return true
	}
	pointer, ok := types.Unalias(typ).Underlying().(*types.Pointer)
	return ok && (isMemoryType(pointer.Elem()) || isKernelSocketPointerType(typ, ""))
}

func identicalMethodSignature(actual, interfaceMethod *types.Signature) bool {
	if actual == nil || interfaceMethod == nil || actual.Variadic() != interfaceMethod.Variadic() ||
		actual.Params().Len() != interfaceMethod.Params().Len() || actual.Results().Len() != interfaceMethod.Results().Len() {
		return false
	}
	for index := range actual.Params().Len() {
		if !types.Identical(types.Unalias(actual.Params().At(index).Type()), types.Unalias(interfaceMethod.Params().At(index).Type())) {
			return false
		}
	}
	for index := range actual.Results().Len() {
		if !types.Identical(types.Unalias(actual.Results().At(index).Type()), types.Unalias(interfaceMethod.Results().At(index).Type())) {
			return false
		}
	}
	return true
}

func containsIdenticalType(typesSeen []types.Type, typ types.Type) bool {
	for _, seen := range typesSeen {
		if types.Identical(types.Unalias(seen), types.Unalias(typ)) {
			return true
		}
	}
	return false
}

func identicalFunctionTypes(left, right types.Type) bool {
	if left == nil || right == nil {
		return false
	}
	leftSignature, leftOK := types.Unalias(left).Underlying().(*types.Signature)
	rightSignature, rightOK := types.Unalias(right).Underlying().(*types.Signature)
	return leftOK && rightOK && types.Identical(leftSignature, rightSignature)
}

// planFunctionValueParametersIR identifies synchronous function parameters
// whose callers provide one statically known, module-local callback target.
func planFunctionValueParametersIR(module *ModuleIR) (map[*ValueIR]FunctionParameterPlanIR, error) {
	plans := make(map[*ValueIR]FunctionParameterPlanIR)
	if module == nil {
		return plans, nil
	}
	if err := normalizeEmptyVariadicCallsIR(module); err != nil {
		return nil, err
	}
	reachable := callbackPlanningReachableFunctions(module)

	for _, function := range module.Functions {
		if function == nil || !reachable[function] {
			continue
		}
		for index, parameterID := range function.Params {
			parameter := function.Value(parameterID)
			if parameter == nil {
				continue
			}
			if _, ok := types.Unalias(parameter.Type).Underlying().(*types.Signature); !ok {
				continue
			}

			var target *FunctionIR
			var externalTarget *ExternalFunc
			var incoming bool
			for _, edge := range module.CallEdges {
				if edge == nil || edge.Callee != function || edge.Kind != CallDirect || index >= len(edge.Arguments) || edge.Caller == nil || !reachable[edge.Caller] {
					continue
				}
				incoming = true
				argument := edge.Caller.Value(edge.Arguments[index])
				candidate, external, captures, ok := resolveForwardedCallbackArgumentIR(module, reachable, argument, make(map[*ValueIR]bool))
				var signature *types.Signature
				if candidate != nil {
					signature = candidate.Signature
				} else if external != nil {
					signature = external.Signature
				}
				if !ok || signature == nil || !identicalFunctionTypes(parameter.Type, signature) {
					return nil, FormatError("ruraq: function parameter %s in %s must receive one statically known synchronous callback with supported captures", parameter.Name, function.RelName)
				}
				if external != nil {
					if target != nil || (externalTarget != nil && !sameExternalFunctionIR(externalTarget, external)) {
						return nil, FormatError("ruraq: function parameter %s in %s must receive one statically known synchronous callback with supported captures", parameter.Name, function.RelName)
					}
					externalTarget = external
					continue
				}
				if externalTarget != nil || candidate == nil || !callbackCaptureLayoutIR(candidate, captures) {
					return nil, FormatError("ruraq: function parameter %s in %s must receive one statically known synchronous callback with supported captures", parameter.Name, function.RelName)
				}
				if target != nil && target != candidate {
					return nil, FormatError("ruraq: function parameter %s in %s must receive one statically known synchronous callback with supported captures", parameter.Name, function.RelName)
				}
				target = candidate
			}
			if externalTarget != nil {
				// Package callbacks without an in-module body remain the responsibility
				// of the frontend's SSA call-site fallback.
				continue
			}
			if !incoming || target == nil {
				return nil, FormatError("ruraq: function parameter %s in %s has no statically known callback argument", parameter.Name, function.RelName)
			}

			calls := make([]*InstructionIR, 0, len(parameter.Users))
			forwarded := false
			for _, user := range parameter.Users {
				if user != nil && user.Operation == IROpCall && user.Call != nil && !user.Call.IsInvoke {
					if user.Call.Value == parameter.ID {
						calls = append(calls, user)
						continue
					}
					if user.Call.StaticCallee != nil {
						isArg := false
						for _, a := range user.Call.Args {
							if a == parameter.ID {
								isArg = true
								break
							}
						}
						if isArg {
							forwarded = true
							continue
						}
					}
				}
				return nil, FormatError("ruraq: callback parameter %s in %s is used outside a direct synchronous call", parameter.Name, function.RelName)
			}
			if len(calls) == 0 && !forwarded {
				return nil, FormatError("ruraq: callback parameter %s in %s is never called", parameter.Name, function.RelName)
			}

			plan := FunctionParameterPlanIR{Parameter: parameter, Index: index, Target: target, Calls: calls}
			for _, freeVarID := range target.FreeVars {
				freeVar := target.Value(freeVarID)
				if freeVar == nil {
					return nil, FormatError("ruraq: callback %s has an unmapped closure capture", target.RelName)
				}
				plan.FreeVars = append(plan.FreeVars, freeVar)
			}
			if target.Synthetic == "range-over-func yield" && !rangeFuncIteratorStopsOnFalseIR(plan) {
				message := "range iterator " + function.RelName + " must branch on every yield result and return without yielding again when it is false"
				if function.Source != nil {
					return nil, semanticError(function.Source.Fset, calls[0].Position, rejectProof, message)
				}
				return nil, FormatError("ruraq: %s (%s)", message, rejectProof)
			}
			plans[parameter] = plan
		}
	}
	return plans, nil
}

// normalizeEmptyVariadicCallsIR gives a call with no variadic tail its Go
// semantics explicitly: the callee receives a nil slice. SSA represents that
// call with no final argument, while the sealed IR and frame ABI use the
// declared variadic slice parameter as the call boundary.
func normalizeEmptyVariadicCallsIR(module *ModuleIR) error {
	if module == nil {
		return nil
	}
	nilSlices := make(map[*InstructionIR]ValueID)
	for _, edge := range module.CallEdges {
		if edge == nil || edge.Caller == nil || edge.Callee == nil || edge.CallSite == nil ||
			edge.CallSite.Call == nil || edge.Callee.Signature == nil || !edge.Callee.Signature.Variadic() {
			continue
		}
		parameterCount := len(edge.Callee.Params)
		if len(edge.Arguments) == parameterCount {
			continue
		}
		if parameterCount == 0 || len(edge.Arguments) != parameterCount-1 {
			continue
		}
		parameter := edge.Callee.Value(edge.Callee.Params[parameterCount-1])
		if parameter == nil || parameter.Type == nil {
			return FormatError("variadic call to %s has no slice parameter type", edge.Callee.RelName)
		}
		if _, ok := types.Unalias(parameter.Type).Underlying().(*types.Slice); !ok {
			return FormatError("variadic call to %s has a non-slice final parameter", edge.Callee.RelName)
		}
		nilSlice, exists := nilSlices[edge.CallSite]
		if !exists {
			if len(edge.CallSite.Call.Args) != len(edge.Arguments) {
				return FormatError("empty variadic call to %s has inconsistent IR arguments", edge.Callee.RelName)
			}
			nilSlice = edge.Caller.NewConst(nil, parameter.Type)
			if nilSlice == NoValue {
				return FormatError("empty variadic call to %s cannot allocate a nil slice value", edge.Callee.RelName)
			}
			edge.CallSite.Call.Args = append(edge.CallSite.Call.Args, nilSlice)
			edge.CallSite.Args = append(edge.CallSite.Args, nilSlice)
			edge.Caller.Value(nilSlice).Users = append(edge.Caller.Value(nilSlice).Users, edge.CallSite)
			nilSlices[edge.CallSite] = nilSlice
		}
		edge.Arguments = append(edge.Arguments, nilSlice)
	}
	return nil
}

// callbackPlanningReachableFunctions returns the functions whose callback
// contracts belong to the selected entry. Global-data planning may build an
// IR containing every package entry, so scanning every incoming call edge
// would merge unrelated callback targets for shared helpers.
func callbackPlanningReachableFunctions(module *ModuleIR) map[*FunctionIR]bool {
	reachable := make(map[*FunctionIR]bool)
	if module == nil {
		return reachable
	}
	if module.Entry == nil {
		for _, function := range module.Functions {
			if function != nil {
				reachable[function] = true
			}
		}
		return reachable
	}
	queue := []*FunctionIR{module.Entry}
	for len(queue) != 0 {
		function := queue[0]
		queue = queue[1:]
		if function == nil || reachable[function] {
			continue
		}
		reachable[function] = true
		for _, edge := range module.CallEdges {
			if edge == nil || edge.Caller != function {
				continue
			}
			if edge.Callee != nil {
				queue = append(queue, edge.Callee)
			}
			if edge.Kind != CallDirect || edge.Callee == nil {
				continue
			}
			for index, argumentID := range edge.Arguments {
				if index >= len(edge.Callee.Params) {
					break
				}
				parameter := edge.Callee.Value(edge.Callee.Params[index])
				if parameter == nil {
					continue
				}
				if _, ok := types.Unalias(parameter.Type).Underlying().(*types.Signature); !ok {
					continue
				}
				callback, _, _, ok := resolveCallbackArgumentIR(function.Value(argumentID))
				if ok && callback != nil {
					queue = append(queue, callback)
				}
			}
		}
	}
	return reachable
}

func resolveForwardedCallbackArgumentIR(module *ModuleIR, reachable map[*FunctionIR]bool, value *ValueIR, seen map[*ValueIR]bool) (*FunctionIR, *ExternalFunc, []*ValueIR, bool) {
	if value == nil || seen[value] {
		return nil, nil, nil, false
	}
	if value.Kind != ValParam || value.Function == nil {
		return resolveCallbackArgumentIR(value)
	}
	seen[value] = true
	paramIdx := -1
	for i, pid := range value.Function.Params {
		if pid == value.ID {
			paramIdx = i
			break
		}
	}
	if paramIdx < 0 {
		return nil, nil, nil, false
	}
	var target *FunctionIR
	var extTarget *ExternalFunc
	var captures []*ValueIR
	incoming := false
	for _, edge := range module.CallEdges {
		if edge == nil || edge.Callee != value.Function || edge.Kind != CallDirect || paramIdx >= len(edge.Arguments) || edge.Caller == nil || !reachable[edge.Caller] {
			continue
		}
		incoming = true
		c, e, caps, ok := resolveForwardedCallbackArgumentIR(module, reachable, edge.Caller.Value(edge.Arguments[paramIdx]), seen)
		if !ok {
			return nil, nil, nil, false
		}
		if e != nil {
			if target != nil || (extTarget != nil && !sameExternalFunctionIR(extTarget, e)) {
				return nil, nil, nil, false
			}
			extTarget = e
			continue
		}
		if extTarget != nil || c == nil || (target != nil && target != c) {
			return nil, nil, nil, false
		}
		target = c
		captures = caps
	}
	if !incoming || (target == nil && extTarget == nil) {
		return nil, nil, nil, false
	}
	return target, extTarget, captures, true
}

func resolveCallbackArgumentIR(value *ValueIR) (*FunctionIR, *ExternalFunc, []*ValueIR, bool) {
	if value == nil {
		return nil, nil, nil, false
	}
	if value.Kind == ValFunc {
		if value.Callee != nil {
			return value.Callee, nil, nil, true
		}
		if value.ExtFunc != nil {
			return nil, value.ExtFunc, nil, value.ExtFunc.Signature != nil
		}
		return nil, nil, nil, false
	}
	if value.Kind != ValInstr || value.Def == nil {
		return nil, nil, nil, false
	}
	switch value.Def.Operation {
	case IROpChangeType:
		if len(value.Def.Args) != 1 {
			return nil, nil, nil, false
		}
		return resolveCallbackArgumentIR(value.Function.Value(value.Def.Args[0]))
	case IROpMakeClosure:
		if len(value.Def.Args) == 0 {
			return nil, nil, nil, false
		}
		functionValue := value.Function.Value(value.Def.Args[0])
		if functionValue == nil || functionValue.Kind != ValFunc {
			return nil, nil, nil, false
		}
		if functionValue.Callee == nil {
			if functionValue.ExtFunc != nil && functionValue.ExtFunc.Signature != nil {
				return nil, functionValue.ExtFunc, nil, true
			}
			return nil, nil, nil, false
		}
		captures := make([]*ValueIR, 0, len(value.Def.Args)-1)
		for _, captureID := range value.Def.Args[1:] {
			capture := value.Function.Value(captureID)
			if capture == nil {
				return nil, nil, nil, false
			}
			captures = append(captures, capture)
		}
		return functionValue.Callee, nil, captures, true
	default:
		return nil, nil, nil, false
	}
}

func sameExternalFunctionIR(left, right *ExternalFunc) bool {
	if left == right {
		return true
	}
	if left == nil || right == nil || left.PkgPath != right.PkgPath || left.RelName != right.RelName ||
		len(left.TypeArgs) != len(right.TypeArgs) || !types.Identical(left.Signature, right.Signature) {
		return false
	}
	for index := range left.TypeArgs {
		if !types.Identical(types.Unalias(left.TypeArgs[index]), types.Unalias(right.TypeArgs[index])) {
			return false
		}
	}
	return true
}

func callbackCaptureLayoutIR(function *FunctionIR, captures []*ValueIR) bool {
	if function == nil || function.Signature == nil || function.Signature.Variadic() || len(captures) != len(function.FreeVars) {
		return false
	}
	if len(captures) == 0 {
		return true
	}
	if function.Synthetic != "range-over-func yield" {
		if _, ok := function.Syntax.(*ast.FuncLit); !ok {
			return false
		}
	}
	for index, capture := range captures {
		freeVar := function.Value(function.FreeVars[index])
		if freeVar == nil || capture == nil || !types.Identical(types.Unalias(freeVar.Type), types.Unalias(capture.Type)) {
			return false
		}
		pointer, ok := types.Unalias(freeVar.Type).Underlying().(*types.Pointer)
		if !ok || !isMemoryType(pointer.Elem()) {
			return false
		}
	}
	return true
}

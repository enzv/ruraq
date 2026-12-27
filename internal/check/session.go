// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package check

import (
	"go/token"
	"go/types"

	"ruraq.dev/internal/diag"
	"ruraq.dev/internal/mir"
)

// IsSessionRetProbeFuncType reports whether typ is func(*ruraq.RetProbe).
func IsSessionRetProbeFuncType(typ types.Type, pkgPath string) bool {
	if typ == nil {
		return false
	}
	sig, ok := types.Unalias(typ).(*types.Signature)
	if !ok || sig.Recv() != nil || sig.Variadic() || sig.TypeParams().Len() != 0 {
		return false
	}
	if sig.Params().Len() != 1 || sig.Results().Len() != 0 {
		return false
	}
	return isContextType(sig.Params().At(0).Type(), pkgPath, "RetProbe")
}

// PlanSessionProbeIR validates a session probe entry function returning
// func(*ruraq.RetProbe) and computes the 8-byte session cookie capture layout.
func PlanSessionProbeIR(module *ModuleIR, pkgPath string, sizes types.Sizes) (*mir.SessionProbePlan, error) {
	if module == nil || module.Entry == nil || module.Entry.Signature == nil {
		return nil, nil
	}
	entry := module.Entry
	if entry.Signature.Results().Len() != 1 || !IsSessionRetProbeFuncType(entry.Signature.Results().At(0).Type(), pkgPath) {
		return nil, nil
	}
	if sizes == nil {
		return nil, FormatError("session probe analysis requires target Go type sizes")
	}

	plan := &mir.SessionProbePlan{
		ReturnTargets:  make(map[*InstructionIR]*mir.SessionClosureTarget),
		ReturnClosures: make(map[*InstructionIR]*InstructionIR),
		TargetByFunc:   make(map[*FunctionIR]*mir.SessionClosureTarget),
	}

	type rawReturn struct {
		retInst *InstructionIR
		callee  *FunctionIR
		mc      *InstructionIR
	}
	var returns []rawReturn
	calleeOrder := make([]*FunctionIR, 0, 2)
	calleeSeen := make(map[*FunctionIR]bool)

	for _, blk := range entry.Blocks {
		for _, inst := range blk.Instructions {
			if inst.Operation != IROpReturn {
				continue
			}
			if len(inst.Args) != 1 {
				return nil, sessionSourceError(entry, inst.Position, "session probe must return a single func(*ruraq.RetProbe) or nil")
			}
			retVal := resolveSessionReturnValueIR(entry, entry.Value(inst.Args[0]))
			if retVal == nil {
				return nil, sessionSourceError(entry, inst.Position, "session probe return value is missing")
			}
			if retVal.IsNil() {
				plan.ReturnTargets[inst] = nil
				continue
			}
			if retVal.Callee != nil {
				returns = append(returns, rawReturn{retInst: inst, callee: retVal.Callee})
				if !calleeSeen[retVal.Callee] {
					calleeSeen[retVal.Callee] = true
					calleeOrder = append(calleeOrder, retVal.Callee)
				}
				continue
			}
			if retVal.Def != nil && retVal.Def.Operation == IROpMakeClosure && len(retVal.Def.Args) > 0 {
				fnVal := entry.Value(retVal.Def.Args[0])
				if fnVal == nil || fnVal.Callee == nil {
					return nil, sessionSourceError(entry, inst.Position, "session probe closure has no statically known target")
				}
				returns = append(returns, rawReturn{retInst: inst, callee: fnVal.Callee, mc: retVal.Def})
				if !calleeSeen[fnVal.Callee] {
					calleeSeen[fnVal.Callee] = true
					calleeOrder = append(calleeOrder, fnVal.Callee)
				}
				continue
			}
			return nil, sessionSourceError(entry, inst.Position, "session probe return value must be nil or a statically known closure")
		}
	}

	plan.HasDiscriminator = len(calleeOrder) > 1
	baseOffset := 0
	if plan.HasDiscriminator {
		baseOffset = 1
	}

	targets := make([]mir.SessionClosureTarget, len(calleeOrder))
	for i, callee := range calleeOrder {
		tag := uint8(0)
		if plan.HasDiscriminator {
			tag = uint8(i + 1)
		}
		captures, used, err := packSessionCaptures(entry, callee, baseOffset, sizes)
		if err != nil {
			return nil, err
		}
		targets[i] = mir.SessionClosureTarget{
			Tag:       tag,
			Callee:    callee,
			Captures:  captures,
			UsedBytes: used,
		}
	}
	plan.Targets = targets
	for i := range plan.Targets {
		t := &plan.Targets[i]
		plan.TargetByFunc[t.Callee] = t
	}
	for _, r := range returns {
		t := plan.TargetByFunc[r.callee]
		if r.mc != nil && len(r.mc.Args)-1 != len(r.callee.FreeVars) {
			return nil, sessionSourceError(entry, r.retInst.Position, "session probe closure capture count does not match its target")
		}
		plan.ReturnTargets[r.retInst] = t
		if r.mc != nil {
			plan.ReturnClosures[r.retInst] = r.mc
		}
	}
	return plan, nil
}

func resolveSessionReturnValueIR(fn *FunctionIR, v *ValueIR) *ValueIR {
	if fn == nil || v == nil {
		return v
	}
	if v.Def != nil && v.Def.Operation == IROpUnOp && v.Def.Token == token.MUL && len(v.Def.Args) == 1 {
		allocVal := fn.Value(v.Def.Args[0])
		if allocVal != nil && allocVal.Def != nil && allocVal.Def.Operation == IROpAlloc {
			for _, u := range allocVal.Users {
				if u != nil && u.Operation == IROpStore && len(u.Args) == 2 && u.Args[0] == allocVal.ID {
					return fn.Value(u.Args[1])
				}
			}
		}
	}
	return v
}

func packSessionCaptures(entry, callee *FunctionIR, baseOffset int, sizes types.Sizes) ([]mir.SessionCaptureField, int, error) {
	offset := baseOffset
	captures := make([]mir.SessionCaptureField, 0, len(callee.FreeVars))
	for i, fvID := range callee.FreeVars {
		fv := callee.Value(fvID)
		if fv == nil {
			return nil, 0, sessionSourceError(entry, callee.Pos, "session probe closure free variable is missing")
		}
		// In Go SSA, every closure FreeVar is a *T pointer to the captured
		// variable's cell. Unwrap one pointer level and require that T is a
		// fixed-layout value type and never mutated inside the closure.
		elemType := fv.Type
		isCellPtr := false
		if ptr, ok := types.Unalias(fv.Type).Underlying().(*types.Pointer); ok {
			elemType = ptr.Elem()
			isCellPtr = true
		}
		if !isSessionCapturableType(elemType) || (isCellPtr && sessionFreeVarMutated(callee, fv)) {
			return nil, 0, sessionSourceError(entry, callee.Pos,
				"session probe closure cannot capture pointers, slices, strings, kernel references, or mutable variables")
		}
		size := int(sizes.Sizeof(elemType))
		if size < 0 || offset+size > 8 {
			return nil, 0, sessionSourceError(entry, callee.Pos,
				"session probe closure captures exceed the 8-byte session cookie capacity")
		}
		captures = append(captures, mir.SessionCaptureField{
			FreeVarIndex: i,
			Offset:       offset,
			Size:         size,
			Type:         elemType,
		})
		offset += size
	}
	return captures, offset, nil
}

func sessionFreeVarMutated(callee *FunctionIR, fv *ValueIR) bool {
	if callee == nil || fv == nil {
		return false
	}
	derived := map[ValueID]bool{fv.ID: true}
	for changed := true; changed; {
		changed = false
		for _, blk := range callee.Blocks {
			for _, inst := range blk.Instructions {
				if (inst.Operation == IROpFieldAddr || inst.Operation == IROpIndexAddr) && len(inst.Args) > 0 && derived[inst.Args[0]] && !derived[inst.ID] {
					derived[inst.ID] = true
					changed = true
				}
			}
		}
	}
	for _, blk := range callee.Blocks {
		for _, inst := range blk.Instructions {
			if inst.Operation == IROpStore && len(inst.Args) == 2 && derived[inst.Args[0]] {
				return true
			}
		}
	}
	return false
}

func isSessionCapturableType(typ types.Type) bool {
	if typ == nil {
		return false
	}
	switch t := types.Unalias(typ).Underlying().(type) {
	case *types.Basic:
		switch t.Kind() {
		case types.Bool,
			types.Int, types.Int8, types.Int16, types.Int32, types.Int64,
			types.Uint, types.Uint8, types.Uint16, types.Uint32, types.Uint64, types.Uintptr,
			types.Float32, types.Float64:
			return true
		default:
			return false
		}
	case *types.Array:
		return isSessionCapturableType(t.Elem())
	case *types.Struct:
		for i := range t.NumFields() {
			if !isSessionCapturableType(t.Field(i).Type()) {
				return false
			}
		}
		return true
	default:
		return false
	}
}

func sessionSourceError(fn *FunctionIR, pos token.Pos, msg string) error {
	formatted := diag.WrapCode(diag.CodeUnsupported, FormatError("%s", msg))
	if fn != nil && fn.Source != nil && fn.Source.Fset != nil {
		return wrapSourceError(fn.Source.Fset, pos, formatted)
	}
	return formatted
}

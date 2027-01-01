// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package bpf

import (
	"encoding/binary"
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"math"
	"sort"
	"strconv"
	"strings"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/asm"

	"ruraq.dev/internal/check"
	"ruraq.dev/internal/mir"
)

type localStorage struct {
	offset         int16
	size           int
	scratchMap     string
	scratchOffset  int
	scratchPointer int16
}

type sliceDescriptorScratch struct {
	length   int16
	capacity int16
}

// kernelFieldAccess retains the local BTF field address without materializing
// a derived kernel pointer in a register or verifier stack slot.
func (b *backend) lowerKernelFieldReadIR(load, field *InstructionIR, access kernelFieldAccess) {
	if load == nil || field == nil || len(field.Args) == 0 || b.loadIR(field.Args[0], asm.R1) != nil {
		return
	}
	if !b.coreEnabled && len(access.Steps) == 1 && access.Steps[0].Root == registersProjection.Root {
		if idx, err := strconv.Atoi(strings.TrimPrefix(access.Steps[0].Accessor, "0:")); err == nil &&
			idx >= 0 && idx < len(registersProjection.Root.Members) {
			memberName := registersProjection.Root.Members[idx].Name
			for _, cf := range b.contract.ContextFields {
				if cf.Member == memberName {
					b.emit(asm.LoadMem(asm.R0, asm.R1, cf.Offset, access.Size))
					b.normalize(asm.R0, load.Type)
					_ = b.storeIR(load.ID, asm.R0)
					return
				}
			}
		}
	}
	var nilLabel, doneLabel string
	for index, step := range access.Steps {
		label := b.newLabel("core_field_offset")
		b.mark(label)
		b.emit(asm.Add.Imm(asm.R1, int32(step.Offset)))
		b.coreRelocations = append(b.coreRelocations, coreRelocation{
			Symbol: label, Accessor: step.Accessor, Kind: coreFieldByteOffset, TargetType: step.Root,
			ValidateTarget: access.ValidateTarget,
		})
		if !step.Pointer {
			continue
		}
		if nilLabel == "" {
			nilLabel = b.newLabel("core_field_nil")
			doneLabel = b.newLabel("core_field_done")
		}
		b.emit(asm.LoadMem(asm.R1, asm.R1, 0, asm.DWord), asm.JEq.Imm(asm.R1, 0, nilLabel))
		if index == len(access.Steps)-1 {
			return
		}
	}
	b.emit(asm.LoadMem(asm.R0, asm.R1, 0, access.Size))
	if nilLabel != "" {
		b.emit(asm.Ja.Label(doneLabel))
		b.mark(nilLabel)
		b.emit(asm.Mov.Imm(asm.R0, 0))
		b.mark(doneLabel)
	}
	b.normalize(asm.R0, load.Type)
	_ = b.storeIR(load.ID, asm.R0)
}

func (b *backend) allocate(size int) (int16, error) {
	return b.allocateClass(FrameClassOther, size, 8)
}

func (b *backend) allocateAligned(size, alignment int) (int16, error) {
	return b.allocateClass(FrameClassOther, size, alignment)
}

func (b *backend) allocateClass(class FrameSlotClass, size, alignment int) (int16, error) {
	if b.frame.limit == 0 && b.functionPlan.Budget.StackLimit > 0 {
		b.frame.limit = b.functionPlan.Budget.StackLimit
	}
	if b.frame.fnName == "" && b.functionPlan.Function != nil {
		b.frame.fnName = qualifiedFunctionIR(b.functionPlan.Function)
	}
	return b.frame.allocClass(class, size, alignment)
}

func (b *backend) lowerFieldAddrIR(address *InstructionIR) error {
	if address == nil || len(address.Args) == 0 {
		return FormatError("field address is missing from module IR")
	}
	// A planned kernel projection is not a Go pointer that can be materialized
	// as ordinary addressable storage. Its address is symbolic: the matching
	// dereference lowering consumes the BTF access plan and emits the CO-RE
	// pointer walk/load directly. The plan is installed only after flow analysis
	// proves a non-nil pointerKernel provenance and validates the projected field,
	// so this does not relax the local/global storage proof below.
	if b.analysis != nil {
		if _, planned := b.analysis.KernelFieldsIR[address]; planned {
			return nil
		}
	}
	if address.FieldIdx == 0 && isKernelSocketPointerType(address.Type, b.packagePath) {
		if err := b.loadIR(address.Args[0], asm.R0); err != nil {
			return err
		}
		return b.storeIR(address.ID, asm.R0)
	}
	base := b.irValue(address.Args[0])
	isFoldedOncePtr := false
	if base != nil && b.globals != nil {
		_, _, isFoldedOncePtr = foldedOnceValuePtrAddressForValueIR(b.irFunction, base, b.globals)
	}
	if base == nil || (!isFoldedOncePtr && (b.analysis == nil || !b.analysis.HasAddressPointerIR(base, address, 1))) {
		return FormatError("field access requires proven local or global storage")
	}
	pointer, ok := types.Unalias(base.Type).Underlying().(*types.Pointer)
	if !ok {
		return FormatError("field access requires a pointer to a local struct")
	}
	structure, ok := types.Unalias(pointer.Elem()).Underlying().(*types.Struct)
	if !ok || address.FieldIdx < 0 || address.FieldIdx >= structure.NumFields() {
		return FormatError("field access requires a supported struct field")
	}
	offsets := structOffsets(structure, b.sizes)
	fieldOffset := offsets[address.FieldIdx]
	if fieldOffset < 0 || fieldOffset > math.MaxInt16 {
		return FormatError("struct field offset exceeds the stack addressing range")
	}
	if err := b.loadIR(base.ID, asm.R0); err != nil {
		return err
	}
	b.castArenaAllocationResultIR(base.ID, asm.R0)
	if fieldOffset != 0 {
		b.emit(asm.Add.Imm(asm.R0, int32(fieldOffset)))
	}
	return b.storeIR(address.ID, asm.R0)
}

func (b *backend) lowerFieldIR(field *InstructionIR) error {
	if field == nil || len(field.Args) == 0 {
		return FormatError("field value is missing from module IR")
	}
	base := b.irValue(field.Args[0])
	if base == nil {
		return FormatError("field value has no base in module IR")
	}
	structure, ok := types.Unalias(base.Type).Underlying().(*types.Struct)
	if !ok || field.FieldIdx < 0 || field.FieldIdx >= structure.NumFields() {
		return FormatError("field value requires a supported struct")
	}
	fieldType := structure.Field(field.FieldIdx).Type()
	offset := structOffsets(structure, b.sizes)[field.FieldIdx]
	if offset < 0 || offset > math.MaxInt16 {
		return FormatError("struct field offset exceeds the stack addressing range")
	}
	if err := b.loadIR(base.ID, asm.R1); err != nil {
		return err
	}
	if offset != 0 {
		b.emit(asm.Add.Imm(asm.R1, int32(offset)))
	}
	if isAggregateType(fieldType) {
		if err := b.loadIR(field.ID, asm.R2); err != nil {
			return err
		}
		return b.copyMemory(fieldType, asm.R1, asm.R2)
	}
	if !isScalar(fieldType) {
		return FormatError("struct field has no supported value representation")
	}
	b.emit(asm.LoadMem(asm.R0, asm.R1, 0, b.scalarSize(fieldType)))
	b.normalize(asm.R0, fieldType)
	return b.storeIR(field.ID, asm.R0)
}

func (b *backend) lowerIndexAddrIR(address *InstructionIR) error {
	if address == nil || len(address.Args) < 2 {
		return FormatError("index address is missing from module IR")
	}
	base, index := b.irValue(address.Args[0]), b.irValue(address.Args[1])
	if base == nil || index == nil {
		return FormatError("index address operands are missing from module IR")
	}
	if check.IsProgramArrayType(base.Type, b.packagePath) {
		// ProgramArray entries are verifier-side targets, never runtime map
		// values. Semantic validation restricts their uses to nil guards and
		// direct tail calls.
		return nil
	}
	var elementType types.Type
	switch sourceType := types.Unalias(base.Type).Underlying().(type) {
	case *types.Pointer:
		array, ok := types.Unalias(sourceType.Elem()).Underlying().(*types.Array)
		if !ok {
			return FormatError("array access requires a pointer to a fixed array")
		}
		elementType = array.Elem()
	case *types.Slice:
		if b.globals != nil {
			if _, _, isROStructPtrSlice := mir.RodataStructPtrSliceGlobalForValue(b.irFunction, base, b.globals); isROStructPtrSlice {
				return nil
			}
		}
		if _, ok := staticSliceLayoutOfIR(b.irFunction, base, make(map[ValueID]bool)); !ok {
			if _, hasDescriptor := b.sliceLengthSlotsIR[base.ID]; !hasDescriptor {
				return FormatError("slice access requires fixed or proven bounded local backing storage")
			}
		}
		elementType = sourceType.Elem()
	default:
		return FormatError("index address requires a local array or fixed-backed slice")
	}
	if !isMemoryType(elementType) {
		return FormatError("index address uses an unsupported element type")
	}
	if !b.analysis.IndexProofsIR[address] {
		return FormatError("array or slice index has no safety proof")
	}
	stride := b.sizes.Sizeof(elementType)
	if err := b.loadIR(base.ID, asm.R0); err != nil {
		return err
	}
	b.castArenaAllocationResultIR(base.ID, asm.R0)
	var invalidLabel, doneLabel string
	if indexOffset, constant := constantInt64IR(b.irFunction, index.ID); constant {
		fieldOffset := indexOffset * stride
		if fieldOffset < 0 || fieldOffset > math.MaxInt16 {
			return FormatError("array element offset exceeds the stack addressing range")
		}
		if fieldOffset != 0 {
			b.emit(asm.Add.Imm(asm.R0, int32(fieldOffset)))
		}
	} else {
		if stride <= 0 || stride > math.MaxInt32 {
			return FormatError("array element stride exceeds the supported offset range")
		}
		if err := b.loadIR(index.ID, asm.R1); err != nil {
			return err
		}
		length, dynamicLength, err := b.indexAddressLengthIR(address, base)
		if err != nil {
			return err
		}
		invalidLabel = b.valueLabelIR(address.ID, "index_out_of_bounds")
		doneLabel = b.valueLabelIR(address.ID, "index_checked")
		if isSigned(index.Type) {
			b.emit(asm.JSLT.Imm(asm.R1, 0, invalidLabel))
		}
		if dynamicLength {
			if err := b.loadSliceDescriptorIR(base.ID, "len", asm.R2); err != nil {
				return err
			}
			jump := asm.JGE
			if isSigned(index.Type) {
				jump = asm.JSGE
			}
			b.emit(jump.Reg(asm.R1, asm.R2, invalidLabel))
			if maxLen, ok := b.sliceMaxLengthForLowerIR(base); ok && maxLen > 0 && maxLen <= math.MaxInt32 {
				b.emit(asm.JGE.Imm(asm.R1, int32(maxLen), invalidLabel))
			}
		} else {
			jump := asm.JGE
			if isSigned(index.Type) {
				jump = asm.JSGE
			}
			if length < 0 || length > math.MaxInt32 {
				return FormatError("array or slice length exceeds the supported index bound")
			}
			b.emit(jump.Imm(asm.R1, int32(length), invalidLabel))
		}
		if stride != 1 {
			b.emit(asm.Mul.Imm(asm.R1, int32(stride)))
		}
		b.emit(asm.Add.Reg(asm.R0, asm.R1))
	}
	if err := b.storeIR(address.ID, asm.R0); err != nil {
		return err
	}
	if _, constant := constantInt64IR(b.irFunction, index.ID); !constant {
		// The semantic analysis has already proved the source index is valid.
		// Repeat that proven condition on the exact register used in pointer
		// arithmetic so the kernel verifier can bound the stack offset too.
		b.emit(asm.Ja.Label(doneLabel))
		b.mark(invalidLabel)
		b.emit(asm.Mov.Imm(asm.R1, 0))
		if err := b.loadIR(base.ID, asm.R0); err != nil {
			return err
		}
		b.emit(asm.Add.Reg(asm.R0, asm.R1))
		if err := b.storeIR(address.ID, asm.R0); err != nil {
			return err
		}
		b.mark(doneLabel)
	}
	return nil
}

func (b *backend) sliceMaxLengthForLowerIR(base *ValueIR) (int64, bool) {
	if b == nil || base == nil || b.analysis == nil {
		return 0, false
	}
	if layout, ok := staticSliceLayoutOfIR(b.irFunction, base, make(map[ValueID]bool)); ok && layout.length > 0 {
		return layout.length, true
	}
	if _, info, ok := rodataSliceGlobalForValueIR(b.irFunction, base, b.globals); ok && info.Length > 0 {
		return info.Length, true
	}
	if proof, ok := check.SliceProofForValueIR(base, b.analysis.ParameterSliceProofsIR, b.analysis); ok &&
		proof.Length.IsInt64() && proof.Length.Max > 0 {
		return proof.Length.Max, true
	}
	return 0, false
}

func (b *backend) indexAddressLengthIR(address *InstructionIR, base *ValueIR) (int64, bool, error) {
	if address == nil || base == nil {
		return 0, false, FormatError("index address has no module IR operands")
	}
	switch sourceType := types.Unalias(base.Type).Underlying().(type) {
	case *types.Pointer:
		array, ok := types.Unalias(sourceType.Elem()).Underlying().(*types.Array)
		if !ok {
			return 0, false, FormatError("array index has no fixed length")
		}
		return array.Len(), false, nil
	case *types.Slice:
		if layout, ok := staticSliceLayoutOfIR(b.irFunction, base, make(map[ValueID]bool)); ok {
			return layout.length, false, nil
		}
		if _, ok := b.sliceLengthSlotsIR[base.ID]; ok {
			return 0, true, nil
		}
		return 0, false, FormatError("slice index has no fixed or verifier-known length")
	default:
		return 0, false, FormatError("index address requires an array or slice")
	}
}

func (b *backend) lowerSliceIR(slice *InstructionIR) error {
	if slice == nil || len(slice.Args) < 4 {
		return FormatError("slice operation is missing from module IR")
	}
	base := b.irValue(slice.Args[0])
	if base == nil {
		return FormatError("slice operation has no source bounds metadata")
	}
	if layout, ok := staticSliceLayoutOfIR(b.irFunction, b.irValue(slice.ID), make(map[ValueID]bool)); ok {
		stride := b.sizes.Sizeof(layout.element)
		offset := layout.offset * stride
		if stride < 0 || offset < 0 || offset > math.MaxInt16 {
			return FormatError("slice offset exceeds the local stack addressing range")
		}
		backing := b.irFunction.Value(layout.backing)
		if backing == nil {
			return FormatError("slice backing is missing from module IR")
		}
		if err := b.loadIR(backing.ID, asm.R0); err != nil {
			return err
		}
		if offset != 0 {
			b.emit(asm.Add.Imm(asm.R0, int32(offset)))
		}
		if err := b.storeIR(slice.ID, asm.R0); err != nil {
			return err
		}
		if check.SliceFeedsStringConversionIR(b.irFunction.Value(slice.ID)) {
			lengthSlot, hasLength := b.sliceLengthSlotsIR[slice.ID]
			capacitySlot, hasCapacity := b.sliceCapacitySlotsIR[slice.ID]
			if !hasLength || !hasCapacity {
				var err error
				lengthSlot, capacitySlot, err = b.allocateSliceDescSlots(slice.ID)
				if err != nil {
					return err
				}
				b.sliceLengthSlotsIR[slice.ID] = lengthSlot
				b.sliceCapacitySlotsIR[slice.ID] = capacitySlot
			}
			b.emit(
				asm.StoreImm(asm.R10, lengthSlot, layout.length, asm.DWord),
				asm.StoreImm(asm.R10, capacitySlot, layout.capacity, asm.DWord),
			)
		}
		return nil
	}
	proof, ok := b.analysis.DynamicSliceBoundsIR[slice]
	if !ok {
		return FormatError("slice requires proven dynamic bounds and fixed local backing storage")
	}
	lengthSlot, hasLength := b.sliceLengthSlotsIR[slice.ID]
	capacitySlot, hasCapacity := b.sliceCapacitySlotsIR[slice.ID]
	if !hasLength || !hasCapacity {
		return FormatError("dynamic slice descriptor has no stack slots")
	}
	stride := b.sizes.Sizeof(proof.Element)
	if stride < 0 || !proof.Low.IsNonNeg() || !proof.Low.IsInt64() || stride > 0 && proof.Low.Max > math.MaxInt32/stride {
		return FormatError("dynamic slice offset exceeds the local stack addressing range")
	}
	if startSlot, copyDispatch := b.sliceStartSlotsIR[slice.ID]; copyDispatch {
		if proof.Backing == NoValue {
			return FormatError("copy slice has no fixed backing identity")
		}
		backing := b.irFunction.Value(proof.Backing)
		if backing == nil {
			return FormatError("copy slice backing is missing from module IR")
		}
		if err := b.loadIR(backing.ID, asm.R0); err != nil {
			return err
		}
		if err := b.storeIR(slice.ID, asm.R0); err != nil {
			return err
		}

		parentStart, hasParentStart := b.sliceStartSlotsForValueIR(base)
		if hasParentStart {
			b.emit(asm.LoadMem(asm.R0, asm.R10, parentStart, asm.DWord))
		} else {
			parentStart, ok := b.fixedSliceStartIR(base)
			if !ok {
				return FormatError("copy slice start has no statically identified parent offset")
			}
			b.emit(asm.LoadImm(asm.R0, parentStart, asm.DWord))
		}
		if slice.Args[1] != NoValue {
			low := b.irValue(slice.Args[1])
			if low == nil {
				return FormatError("copy slice low bound is missing from module IR")
			}
			if err := b.loadIR(low.ID, asm.R1); err != nil {
				return err
			}
			b.normalize(asm.R1, low.Type)
			b.emit(asm.Add.Reg(asm.R0, asm.R1))
		}
		b.emit(asm.StoreMem(asm.R10, startSlot, asm.R0, asm.DWord))

		if err := b.lowerSliceDescriptorBoundsIR(slice, lengthSlot, capacitySlot); err != nil {
			return err
		}
		return nil
	}
	if err := b.loadIR(base.ID, asm.R0); err != nil {
		return err
	}
	if slice.Args[1] != NoValue && !proof.Low.IsExact() {
		low := b.irValue(slice.Args[1])
		if low == nil {
			return FormatError("dynamic slice low bound is missing from module IR")
		}
		if err := b.loadIR(low.ID, asm.R1); err != nil {
			return err
		}
		b.normalize(asm.R1, low.Type)
		oob := b.valueLabelIR(slice.ID, "slice_low_oob")
		done := b.valueLabelIR(slice.ID, "slice_low_ok")
		if isSigned(low.Type) {
			b.emit(asm.JSLT.Imm(asm.R1, 0, oob))
		}
		b.emit(asm.JGT.Imm(asm.R1, int32(proof.CapacityUpper), oob))
		if stride != 1 {
			b.emit(asm.Mul.Imm(asm.R1, int32(stride)))
		}
		b.emit(asm.Add.Reg(asm.R0, asm.R1), asm.Ja.Label(done))
		b.mark(oob)
		b.emit(asm.Mov.Imm(asm.R1, 0))
		b.mark(done)
	} else {
		offset := proof.Low.Min * stride
		if offset != 0 {
			b.emit(asm.Add.Imm(asm.R0, int32(offset)))
		}
	}
	if err := b.storeIR(slice.ID, asm.R0); err != nil {
		return err
	}

	return b.lowerSliceDescriptorBoundsIR(slice, lengthSlot, capacitySlot)
}

func (b *backend) fixedSliceStartIR(value *ValueIR) (int64, bool) {
	if value == nil {
		return 0, false
	}
	if layout, ok := staticSliceLayoutOfIR(b.irFunction, value, make(map[ValueID]bool)); ok {
		return layout.offset, true
	}
	if value.Def != nil {
		if proof, found := b.analysis.DynamicSliceBoundsIR[value.Def]; found {
			if off, ok := proof.StartOffset.ExactInt64(); ok {
				return off, true
			}
		}
	}
	if proof, found := b.analysis.ParameterSliceProofsIR[value]; found {
		if off, ok := proof.StartOffset.ExactInt64(); ok {
			return off, true
		}
	}
	if value.Def != nil && value.Def.Operation == IROpMakeSlice {
		return 0, true
	}
	return 0, false
}

func (b *backend) sliceStartSlotsForValueIR(value *ValueIR) (int16, bool) {
	if value == nil {
		return 0, false
	}
	start, ok := b.sliceStartSlotsIR[value.ID]
	return start, ok
}

func (b *backend) lowerSliceDescriptorBoundsIR(slice *InstructionIR, lengthSlot, capacitySlot int16) error {
	if slice == nil || len(slice.Args) < 4 {
		return FormatError("slice descriptor bounds are missing from module IR")
	}
	base := b.irValue(slice.Args[0])
	if base == nil {
		return FormatError("slice descriptor base has no runtime identity")
	}
	if slice.Args[2] == NoValue {
		if err := b.loadSliceDescriptorIR(base.ID, "len", asm.R0); err != nil {
			return err
		}
	} else {
		high := b.irValue(slice.Args[2])
		if high == nil {
			return FormatError("slice high bound is missing from module IR")
		}
		if err := b.loadIR(high.ID, asm.R0); err != nil {
			return err
		}
		b.normalize(asm.R0, high.Type)
	}
	if err := b.loadSliceBoundIR(slice.Args[1], asm.R1); err != nil {
		return err
	}
	b.emit(asm.Sub.Reg(asm.R0, asm.R1), asm.StoreMem(asm.R10, lengthSlot, asm.R0, asm.DWord))

	if slice.Args[3] == NoValue {
		if err := b.loadSliceDescriptorIR(base.ID, "cap", asm.R0); err != nil {
			return err
		}
	} else {
		maximum := b.irValue(slice.Args[3])
		if maximum == nil {
			return FormatError("slice max bound is missing from module IR")
		}
		if err := b.loadIR(maximum.ID, asm.R0); err != nil {
			return err
		}
		b.normalize(asm.R0, maximum.Type)
	}
	if err := b.loadSliceBoundIR(slice.Args[1], asm.R1); err != nil {
		return err
	}
	b.emit(asm.Sub.Reg(asm.R0, asm.R1), asm.StoreMem(asm.R10, capacitySlot, asm.R0, asm.DWord))
	return nil
}

func (b *backend) loadSliceBoundIR(id ValueID, register asm.Register) error {
	if id == NoValue {
		b.emit(asm.Mov.Imm(register, 0))
		return nil
	}
	value := b.irValue(id)
	if value == nil {
		return FormatError("slice bound is missing from module IR")
	}
	if err := b.loadIR(id, register); err != nil {
		return err
	}
	b.normalize(register, value.Type)
	return nil
}

func (b *backend) loadSliceDescriptorIR(id ValueID, builtin string, register asm.Register) error {
	if builtin != "len" && builtin != "cap" {
		return FormatError("unknown slice descriptor %q", builtin)
	}
	value := b.irValue(id)
	if value == nil {
		return FormatError("slice descriptor value is missing from module IR")
	}
	if _, info, isROSlice := rodataSliceGlobalForValueIR(b.irFunction, value, b.globals); isROSlice {
		b.emit(asm.LoadImm(register, info.Length, asm.DWord))
		return nil
	}
	if _, ssInfo, isROStrSlice := rodataStringSliceGlobalForValueIR(b.irFunction, value, b.globals); isROStrSlice {
		b.emit(asm.LoadImm(register, int64(len(ssInfo.Elems)), asm.DWord))
		return nil
	}
	if _, spInfo, isROStructPtrSlice := mir.RodataStructPtrSliceGlobalForValue(b.irFunction, value, b.globals); isROStructPtrSlice {
		b.emit(asm.LoadImm(register, int64(len(spInfo.Elems)), asm.DWord))
		return nil
	}
	if view, ok := b.analysis.PacketsIR[id]; ok {
		if view.Root == NoValue {
			return FormatError("packet view has no translated root")
		}
		b.loadPacketEndIR(view.Root, register)
		if builtin == "len" {
			if err := b.loadIR(id, asm.R0); err != nil {
				return err
			}
			b.emit(asm.Sub.Reg(register, asm.R0))
		}
		return nil
	}
	if b.goMaps != nil && b.goMaps.persistent != nil {
		if global := check.PersistentGlobalForValueIR(b.goMaps.persistent, b.irFunction, id); global != nil {
			if resource, ok := b.mapResources[global.Name]; ok {
				b.emit(asm.LoadImm(register, int64(resource.MaxEntries), asm.DWord))
				return nil
			}
		}
	}
	if length, ok := check.StaticSequenceLengthIR(b.irFunction, value, builtin); ok {
		b.emit(asm.LoadImm(register, length, asm.DWord))
		return nil
	}
	slot, ok := b.sliceLengthSlotsIR[id]
	if builtin == "cap" {
		slot, ok = b.sliceCapacitySlotsIR[id]
	}
	if ok {
		b.emit(asm.LoadMem(register, asm.R10, slot, asm.DWord))
		return nil
	}
	return FormatError("slice %s has no runtime descriptor", builtin)
}

func (b *backend) lowerMakeSliceIR(makeSlice *InstructionIR) error {
	if makeSlice == nil || len(makeSlice.Args) < 2 {
		return FormatError("slice allocation is missing from module IR")
	}
	if makeSlice.Operation != IROpMakeSlice || makeSlice.Args[0] == NoValue || makeSlice.Args[1] == NoValue {
		return FormatError("slice allocation has no length or capacity")
	}
	backing, ok := b.makeSliceStorageIR[makeSlice.ID]
	if !ok {
		return FormatError("slice allocation has no fixed bounded stack backing")
	}
	lengthOffset, hasLength := b.sliceLengthSlotsIR[makeSlice.ID]
	capacityOffset, hasCapacity := b.sliceCapacitySlotsIR[makeSlice.ID]
	if !hasLength || !hasCapacity {
		return FormatError("slice allocation descriptor has no stack slots")
	}
	if backing.scratchMap != "" {
		b.emit(asm.LoadMem(asm.R0, asm.R10, backing.scratchPointer, asm.DWord))
		if backing.scratchOffset != 0 {
			b.emit(asm.Add.Imm(asm.R0, int32(backing.scratchOffset)))
		}
		if err := b.zeroMemoryAt(asm.R0, 0, backing.size, 1); err != nil {
			return err
		}
		b.emit(asm.LoadMem(asm.R0, asm.R10, backing.scratchPointer, asm.DWord))
		if backing.scratchOffset != 0 {
			b.emit(asm.Add.Imm(asm.R0, int32(backing.scratchOffset)))
		}
	} else {
		// A make expression inside a loop denotes fresh zero-valued storage on each
		// execution. The backing is statically reserved, so clear it at the make
		// site before publishing its pointer to subsequent SSA operations.
		b.zeroMemory(backing.offset, backing.size)
		b.emit(asm.Mov.Reg(asm.R0, asm.R10))
		if backing.offset != 0 {
			b.emit(asm.Add.Imm(asm.R0, int32(backing.offset)))
		}
	}
	if err := b.storeIR(makeSlice.ID, asm.R0); err != nil {
		return err
	}
	length := b.irValue(makeSlice.Args[0])
	capacity := b.irValue(makeSlice.Args[1])
	if length == nil || capacity == nil {
		return FormatError("slice allocation bounds are missing from module IR")
	}
	if err := b.loadIR(length.ID, asm.R0); err != nil {
		return err
	}
	b.normalize(asm.R0, length.Type)
	b.emit(asm.StoreMem(asm.R10, lengthOffset, asm.R0, asm.DWord))
	if err := b.loadIR(capacity.ID, asm.R0); err != nil {
		return err
	}
	b.normalize(asm.R0, capacity.Type)
	b.emit(asm.StoreMem(asm.R10, capacityOffset, asm.R0, asm.DWord))
	return nil
}

func (b *backend) lowerIndexIR(index *InstructionIR) error {
	if index == nil || len(index.Args) < 2 {
		return FormatError("array value index is missing from module IR")
	}
	base, indexValue := b.irValue(index.Args[0]), b.irValue(index.Args[1])
	if base == nil || indexValue == nil {
		return FormatError("array value index operands are missing from module IR")
	}
	if check.IsProgramArrayType(base.Type, b.packagePath) {
		return nil
	}
	if !b.analysis.IndexValueProofsIR[index] {
		return FormatError("array value index has no bounds proof")
	}
	var elementType types.Type
	switch sourceType := types.Unalias(base.Type).Underlying().(type) {
	case *types.Array:
		if _, ok := b.aggregateStorageForIR(base.ID); !ok {
			return FormatError("array value has no compiler-owned stack storage")
		}
		elementType = sourceType.Elem()
	case *types.Slice:
		if b.globals != nil {
			if _, _, isROStructPtrSlice := mir.RodataStructPtrSliceGlobalForValue(b.irFunction, base, b.globals); isROStructPtrSlice {
				return nil
			}
		}
		if _, ok := staticSliceLayoutOfIR(b.irFunction, base, make(map[ValueID]bool)); !ok {
			if _, ok := b.sliceLengthSlotsIR[base.ID]; !ok {
				return FormatError("slice value has no fixed or bounded compiler-owned backing storage")
			}
		}
		elementType = sourceType.Elem()
	default:
		return FormatError("value indexing requires a fixed array or fixed-backed slice")
	}
	if err := b.loadIR(base.ID, asm.R1); err != nil {
		return err
	}
	stride := b.sizes.Sizeof(elementType)
	if elementIndex, constant := constantInt64IR(b.irFunction, indexValue.ID); constant {
		offset := elementIndex * stride
		if offset < 0 || offset > math.MaxInt16 {
			return FormatError("array value element offset exceeds the stack addressing range")
		}
		if isAggregateType(elementType) {
			if offset != 0 {
				b.emit(asm.Add.Imm(asm.R1, int32(offset)))
			}
		} else {
			b.emit(asm.LoadMem(asm.R0, asm.R1, int16(offset), b.scalarSize(elementType)))
		}
	} else {
		if stride <= 0 || stride > math.MaxInt32 {
			return FormatError("array value element stride exceeds the supported offset range")
		}
		if err := b.loadIR(indexValue.ID, asm.R2); err != nil {
			return err
		}
		b.normalize(asm.R2, indexValue.Type)
		if stride != 1 {
			b.emit(asm.Mul.Imm(asm.R2, int32(stride)))
		}
		b.emit(asm.Add.Reg(asm.R1, asm.R2))
		if !isAggregateType(elementType) {
			b.emit(asm.LoadMem(asm.R0, asm.R1, 0, b.scalarSize(elementType)))
		}
	}
	if isAggregateType(elementType) {
		if err := b.loadIR(index.ID, asm.R2); err != nil {
			return err
		}
		return b.copyMemory(elementType, asm.R1, asm.R2)
	}
	if !isScalar(elementType) {
		return FormatError("value indexing requires a supported scalar or fixed aggregate element")
	}
	b.normalize(asm.R0, index.Type)
	return b.storeIR(index.ID, asm.R0)
}

func (b *backend) copyMemory(typ types.Type, source, destination asm.Register) error {
	size := int(typeSizeof(typ, b.sizes))
	alignment := int(b.sizes.Alignof(typ))
	if size == 0 {
		return nil
	}
	if size < 0 || alignment <= 0 || alignment > 8 {
		return FormatError("aggregate copy has an unsupported size or alignment")
	}
	if source == destination {
		return nil
	}
	value, ok := memoryCopyValueRegister(source, destination)
	if !ok {
		return FormatError("aggregate copy has no scratch register for its value")
	}
	for offset := 0; offset < size; {
		remaining := size - offset
		var width asm.Size
		switch {
		case alignment >= 8 && offset%8 == 0 && remaining >= 8:
			width = asm.DWord
		case alignment >= 4 && offset%4 == 0 && remaining >= 4:
			width = asm.Word
		case alignment >= 2 && offset%2 == 0 && remaining >= 2:
			width = asm.Half
		default:
			width = asm.Byte
		}
		b.emit(asm.LoadMem(value, source, int16(offset), width), asm.StoreMem(destination, int16(offset), value, width))
		offset += asmSizeBytes(width)
	}
	return nil
}

func memoryCopyValueRegister(source, destination asm.Register) (asm.Register, bool) {
	for _, candidate := range [...]asm.Register{asm.R0, asm.R1, asm.R2, asm.R3, asm.R4, asm.R5} {
		if candidate == source || candidate == destination {
			continue
		}
		return candidate, true
	}
	return 0, false
}

func (b *backend) lowerIndirectResultsIR(results []ValueID) error {
	if b == nil || b.irFunction == nil || b.irFunction.Signature == nil {
		return FormatError("subprogram result layout is missing from module IR")
	}
	signature := b.irFunction.Signature
	layout, err := layoutSubprogramResults(signature, b.sizes)
	if err != nil {
		return err
	}
	if len(results) != len(layout.Offsets) {
		return FormatError("subprogram returned %d values for an ABI with %d result fields", len(results), len(layout.Offsets))
	}
	for index, id := range results {
		value := b.irValue(id)
		resultType := signature.Results().At(index).Type()
		if value == nil || !types.AssignableTo(value.Type, resultType) {
			return FormatError("subprogram result %d is not assignable to %s", index+1, resultType)
		}
		if !isScalar(resultType) && !isAggregateType(resultType) && !isErrorType(resultType) {
			return FormatError("subprogram result %d has no supported memory representation", index+1)
		}
		if layout.Offsets[index] < 0 || layout.Offsets[index] > math.MaxInt16 {
			return FormatError("subprogram result %d exceeds the stack addressing range", index+1)
		}
		b.emit(asm.LoadMem(asm.R2, asm.R10, b.resultPointer, asm.DWord))
		if layout.Offsets[index] != 0 {
			b.emit(asm.Add.Imm(asm.R2, int32(layout.Offsets[index])))
		}
		if isAggregateType(resultType) {
			if value.IsNil() {
				if err := b.zeroMemoryAt(asm.R2, 0, int(b.sizes.Sizeof(resultType)), int(b.sizes.Alignof(resultType))); err != nil {
					return WrapError(fmt.Sprintf("zero subprogram result %d", index+1), err)
				}
				continue
			}
			if err := b.loadIR(id, asm.R1); err != nil {
				return err
			}
			if err := b.copyMemory(resultType, asm.R1, asm.R2); err != nil {
				return WrapError(fmt.Sprintf("copy subprogram result %d", index+1), err)
			}
			continue
		}
		if isErrorType(resultType) {
			if err := b.loadIR(id, asm.R1); err != nil {
				return err
			}
			b.emit(asm.StoreMem(asm.R2, 0, asm.R1, asm.DWord))
			continue
		}
		if err := b.loadIR(id, asm.R1); err != nil {
			return err
		}
		b.normalize(asm.R1, resultType)
		b.emit(asm.StoreMem(asm.R2, 0, asm.R1, b.scalarSize(resultType)))
	}
	return nil
}

func (b *backend) lowerSubprogramResultExtractIR(extract, call *InstructionIR) error {
	signature := callSignatureIR(b.irFunction, call)
	if extract == nil || call == nil || signature == nil || extract.Operation != IROpExtract ||
		(!subprogramUsesIndirectResult(signature) && !b.hasFrameCallIR(call)) ||
		extract.FieldIdx < 0 || extract.FieldIdx >= signature.Results().Len() {
		return FormatError("tuple extraction is not a result of an indirect subprogram call")
	}
	layout, err := layoutSubprogramResults(signature, b.sizes)
	if err != nil {
		return err
	}
	resultType := signature.Results().At(extract.FieldIdx).Type()
	if isStringType(resultType) {
		frame, framed := b.callFrameForResultsIR(call)
		if !framed || extract.FieldIdx >= len(frame.layout.Results.Fields) {
			return FormatError("string result is missing its planned result frame")
		}
		field := frame.layout.Results.Fields[extract.FieldIdx]
		if field.String == nil {
			return FormatError("string result field has no descriptor layout")
		}
		if err := b.emitFrameAddress(asm.R1, frame.results, field.Offset+field.String.DataOffset); err != nil {
			return err
		}
		b.emit(asm.LoadMem(asm.R0, asm.R1, 0, asm.DWord))
		if err := b.storeIR(extract.ID, asm.R0); err != nil {
			return err
		}
		if err := b.emitFrameAddress(asm.R1, frame.results, field.Offset+field.String.LenOffset); err != nil {
			return err
		}
		b.emit(asm.LoadMem(asm.R0, asm.R1, 0, asm.DWord))
		lengthOffset, ok := b.stringLengthSlotsIR[extract.ID]
		if !ok {
			return FormatError("string result extract has no local length descriptor")
		}
		b.emit(asm.StoreMem(asm.R10, lengthOffset, asm.R0, asm.DWord))
		return nil
	}
	fieldOffset := layout.Offsets[extract.FieldIdx]
	if fieldOffset < 0 || fieldOffset > math.MaxInt16 {
		return FormatError("subprogram result field exceeds the stack addressing range")
	}
	if err := b.loadIR(call.ID, asm.R1); err != nil {
		return err
	}
	if fieldOffset != 0 {
		b.emit(asm.Add.Imm(asm.R1, int32(fieldOffset)))
	}
	if isAggregateType(resultType) {
		if err := b.loadIR(extract.ID, asm.R2); err != nil {
			return err
		}
		return b.copyMemory(resultType, asm.R1, asm.R2)
	}
	if isErrorType(resultType) {
		b.emit(asm.LoadMem(asm.R0, asm.R1, 0, asm.DWord))
		return b.storeIR(extract.ID, asm.R0)
	}
	if !isScalar(resultType) {
		return FormatError("subprogram result field has no supported value representation")
	}
	b.emit(asm.LoadMem(asm.R0, asm.R1, 0, b.scalarSize(resultType)))
	b.normalize(asm.R0, resultType)
	return b.storeIR(extract.ID, asm.R0)
}

func callSignatureIR(function *FunctionIR, call *InstructionIR) *types.Signature {
	if function == nil || call == nil || call.Call == nil {
		return nil
	}
	if call.Call.StaticCallee != nil {
		return call.Call.StaticCallee.Signature
	}
	if call.Call.StaticExt != nil {
		return call.Call.StaticExt.Signature
	}
	value := function.Value(call.Call.Value)
	if value == nil {
		return nil
	}
	signature, _ := types.Unalias(value.Type).Underlying().(*types.Signature)
	return signature
}

// boundedStringValueIR reports whether value has a statically bounded string
// length under the translated function analysis.
func (b *backend) lowerBuiltinCopyIR(call *InstructionIR) error {
	if call == nil || call.Call == nil || len(call.Call.Args) != 2 {
		return FormatError("built-in copy has an invalid argument count")
	}
	destinationValue, sourceValue := b.irValue(call.Call.Args[0]), b.irValue(call.Call.Args[1])
	if destinationValue == nil || sourceValue == nil {
		return FormatError("built-in copy argument is missing from module IR")
	}
	if isStringType(sourceValue.Type) {
		return b.lowerBuiltinCopyStringIR(call)
	}
	if handled, err := b.lowerPacketSliceCopyIR(call); handled || err != nil {
		return err
	}
	destination, source, ok := check.CopySliceLayoutsOfIR(call, b.analysis)
	if !ok {
		return FormatError("built-in copy requires pointer-free slices with fixed local backing and proven bounds")
	}
	elementSize := b.sizes.Sizeof(destination.Element)
	if elementSize < 0 {
		return FormatError("built-in copy has an invalid element size")
	}
	maximum := min(destination.Maximum, source.Maximum)
	if maximum == 0 {
		b.emit(asm.LoadImm(asm.R0, 0, asm.DWord))
		return b.storeIR(call.ID, asm.R0)
	}

	exactCount := destination.Length.IsExact() && source.Length.IsExact()
	if exactCount {
		count := min(destination.Length.Min, source.Length.Min)
		b.emit(asm.LoadImm(asm.R0, count, asm.DWord))
	} else {
		if err := b.loadSliceDescriptorIR(destinationValue.ID, "len", asm.R0); err != nil {
			return err
		}
		if err := b.loadSliceDescriptorIR(sourceValue.ID, "len", asm.R1); err != nil {
			return err
		}
		countReady := b.valueLabelIR(call.ID, "copy_count_ready")
		b.emit(asm.JLE.Reg(asm.R0, asm.R1, countReady), asm.Mov.Reg(asm.R0, asm.R1))
		b.mark(countReady)
	}
	if err := b.storeIR(call.ID, asm.R0); err != nil {
		return err
	}
	if elementSize == 0 {
		return nil
	}
	if destination.DynamicStart || source.DynamicStart {
		if !isScalar(destination.Element) {
			return FormatError("dynamic slice offsets in copy currently require scalar elements")
		}
		if destination.BackingMaximum > 8 || source.BackingMaximum > 8 {
			return FormatError("dynamic slice offsets in copy require fixed backing arrays of at most 8 elements")
		}
		return b.lowerDynamicStartCopyIR(call, destination, source, maximum, elementSize)
	}
	if maximum > math.MaxInt32 {
		return FormatError("built-in copy exceeds the bounded unroll limit")
	}

	destinationBacking := b.irFunction.Value(destination.Backing)
	sourceBacking := b.irFunction.Value(source.Backing)
	if destinationBacking == nil || sourceBacking == nil {
		return FormatError("built-in copy backing is missing from module IR")
	}
	if err := b.loadIR(destinationBacking.ID, asm.R1); err != nil {
		return err
	}
	if err := b.loadIR(sourceBacking.ID, asm.R2); err != nil {
		return err
	}
	if err := b.addSliceStartOffset(asm.R1, destination.StartOffset, elementSize); err != nil {
		return err
	}
	if err := b.addSliceStartOffset(asm.R2, source.StartOffset, elementSize); err != nil {
		return err
	}
	stride := elementSize
	reverse := destinationBacking.ID == sourceBacking.ID && destination.StartOffset > source.StartOffset
	for iteration := int64(0); iteration < maximum; iteration++ {
		index := iteration
		if reverse {
			index = maximum - iteration - 1
		}
		skip := ""
		if !exactCount {
			skip = b.valueLabelIR(call.ID, fmt.Sprintf("copy_skip_%d", iteration))
			if err := b.loadIR(call.ID, asm.R0); err != nil {
				return err
			}
			b.emit(asm.JLE.Imm(asm.R0, int32(index), skip))
		}
		offset := index * stride
		if offset < 0 || offset > math.MaxInt16 {
			return FormatError("built-in copy element exceeds the stack addressing range")
		}
		if isAggregateType(destination.Element) {
			b.emit(asm.Mov.Reg(asm.R3, asm.R1), asm.Mov.Reg(asm.R4, asm.R2))
			if offset != 0 {
				b.emit(asm.Add.Imm(asm.R3, int32(offset)), asm.Add.Imm(asm.R4, int32(offset)))
			}
			if err := b.copyMemory(destination.Element, asm.R4, asm.R3); err != nil {
				return err
			}
		} else {
			b.emit(
				asm.LoadMem(asm.R0, asm.R2, int16(offset), b.scalarSize(destination.Element)),
				asm.StoreMem(asm.R1, int16(offset), asm.R0, b.scalarSize(destination.Element)),
			)
		}
		if skip != "" {
			b.mark(skip)
		}
	}
	return nil
}

func (b *backend) addSliceStartOffset(register asm.Register, start, elementSize int64) error {
	if start < 0 || elementSize < 0 || elementSize > 0 && start > math.MaxInt16/elementSize {
		return FormatError("copy slice start exceeds the local stack addressing range")
	}
	offset := start * elementSize
	if offset != 0 {
		b.emit(asm.Add.Imm(register, int32(offset)))
	}
	return nil
}

func (b *backend) lowerDynamicStartCopyIR(call *InstructionIR, destination, source localSliceMemoryLayoutIR, maximum, elementSize int64) error {
	if maximum < 0 || maximum > 8 || elementSize <= 0 || destination.Backing == NoValue || source.Backing == NoValue {
		return FormatError("dynamic slice copy has no bounded scalar backing layout")
	}
	destinationBacking := b.irFunction.Value(destination.Backing)
	sourceBacking := b.irFunction.Value(source.Backing)
	if destinationBacking == nil || sourceBacking == nil {
		return FormatError("dynamic copy backing is missing from module IR")
	}
	if err := b.loadIR(destinationBacking.ID, asm.R1); err != nil {
		return err
	}
	if err := b.loadIR(sourceBacking.ID, asm.R2); err != nil {
		return err
	}
	if destination.Backing == source.Backing {
		reverse := b.newLabel("copy_dynamic_reverse")
		done := b.newLabel("copy_dynamic_done")
		if err := b.loadCopyStartIR(call.Call.Args[0], destination, asm.R3); err != nil {
			return err
		}
		if err := b.loadCopyStartIR(call.Call.Args[1], source, asm.R4); err != nil {
			return err
		}
		b.emit(asm.JGT.Reg(asm.R3, asm.R4, reverse))
		if err := b.emitDynamicCopyDirectionIR(call, destination, source, maximum, elementSize, false); err != nil {
			return err
		}
		b.emit(asm.Ja.Label(done))
		b.mark(reverse)
		if err := b.emitDynamicCopyDirectionIR(call, destination, source, maximum, elementSize, true); err != nil {
			return err
		}
		b.mark(done)
		return nil
	}
	return b.emitDynamicCopyDirectionIR(call, destination, source, maximum, elementSize, false)
}

func (b *backend) loadCopyStartIR(argument ValueID, layout localSliceMemoryLayoutIR, register asm.Register) error {
	if !layout.DynamicStart {
		if layout.StartOffset < 0 {
			return FormatError("copy slice has a negative backing offset")
		}
		b.emit(asm.LoadImm(register, layout.StartOffset, asm.DWord))
		return nil
	}
	value := b.irValue(argument)
	if value == nil || value.Def == nil || value.Def.Operation != IROpSlice {
		return FormatError("dynamic copy slice start is not materialized by a local slice expression")
	}
	offset, ok := b.sliceStartSlotsIR[value.ID]
	if !ok {
		return FormatError("dynamic copy slice has no planned start descriptor")
	}
	b.emit(asm.LoadMem(register, asm.R10, offset, asm.DWord))
	return nil
}

func (b *backend) emitDynamicCopyDirectionIR(call *InstructionIR, destination, source localSliceMemoryLayoutIR, maximum, elementSize int64, reverse bool) error {
	stride := elementSize
	for iteration := int64(0); iteration < maximum; iteration++ {
		index := iteration
		if reverse {
			index = maximum - iteration - 1
		}
		skip := b.newLabel("copy_dynamic_skip")
		loaded := b.newLabel("copy_dynamic_loaded")
		stored := b.newLabel("copy_dynamic_stored")
		if err := b.loadIR(call.ID, asm.R0); err != nil {
			return err
		}
		b.emit(asm.JLE.Imm(asm.R0, int32(index), skip))
		if err := b.loadCopyStartIR(call.Call.Args[1], source, asm.R5); err != nil {
			return err
		}
		if index != 0 {
			b.emit(asm.Add.Imm(asm.R5, int32(index)))
		}
		b.emit(asm.Mov.Imm(asm.R0, 0))
		for sourceIndex := int64(0); sourceIndex < source.BackingMaximum; sourceIndex++ {
			if sourceIndex < index {
				continue
			}
			next := b.newLabel("copy_dynamic_source_next")
			offset := sourceIndex * stride
			if offset < 0 || offset > math.MaxInt16 {
				return FormatError("dynamic copy source element exceeds the local stack addressing range")
			}
			b.emit(asm.JNE.Imm(asm.R5, int32(sourceIndex), next), asm.LoadMem(asm.R0, asm.R2, int16(offset), b.scalarSize(source.Element)), asm.Ja.Label(loaded))
			b.mark(next)
		}
		b.mark(loaded)
		if err := b.loadCopyStartIR(call.Call.Args[0], destination, asm.R5); err != nil {
			return err
		}
		if index != 0 {
			b.emit(asm.Add.Imm(asm.R5, int32(index)))
		}
		for destinationIndex := int64(0); destinationIndex < destination.BackingMaximum; destinationIndex++ {
			if destinationIndex < index {
				continue
			}
			next := b.newLabel("copy_dynamic_destination_next")
			offset := destinationIndex * stride
			if offset < 0 || offset > math.MaxInt16 {
				return FormatError("dynamic copy destination element exceeds the local stack addressing range")
			}
			b.emit(asm.JNE.Imm(asm.R5, int32(destinationIndex), next), asm.StoreMem(asm.R1, int16(offset), asm.R0, b.scalarSize(destination.Element)), asm.Ja.Label(stored))
			b.mark(next)
		}
		b.mark(stored)
		b.mark(skip)
	}
	return nil
}

func (b *backend) lowerBuiltinCopyStringIR(call *InstructionIR) error {
	if call == nil || call.Call == nil || len(call.Call.Args) != 2 {
		return FormatError("built-in copy has an invalid argument count")
	}
	destinationID, sourceID := call.Call.Args[0], call.Call.Args[1]
	destinationValue, sourceValue := b.irValue(destinationID), b.irValue(sourceID)
	if destinationValue == nil || sourceValue == nil {
		return FormatError("built-in copy argument is missing from module IR")
	}
	destinationType, ok := types.Unalias(destinationValue.Type).Underlying().(*types.Slice)
	if !ok || !isByteType(destinationType.Elem()) {
		return FormatError("copy from string requires a byte-slice destination")
	}
	if destinationValue.Function == nil {
		return FormatError("copy from string destination has no local slice layout identity")
	}
	destination, ok := check.LocalSliceMemoryLayoutOfIR(destinationValue, b.analysis, b.sizes)
	if !ok || !isByteType(destination.Element) {
		return FormatError("copy from string requires a bounded byte-slice destination")
	}
	maximum, ok := boundedStringLengthIR(sourceValue, b.analysis, make(map[*ValueIR]bool))
	if !ok {
		return FormatError("copy from string requires a statically bounded string")
	}
	count := min(destination.Maximum, maximum)
	if count < 0 || count > maxStackBytes {
		return FormatError("copy from string exceeds the bounded copy limit")
	}
	if err := b.loadIR(destinationID, asm.R1); err != nil {
		return err
	}
	if err := b.loadIR(sourceID, asm.R2); err != nil {
		return err
	}
	if err := b.loadSliceDescriptorIR(destinationValue.ID, "len", asm.R3); err != nil {
		return err
	}
	if err := b.loadStringLength(sourceValue, asm.R4); err != nil {
		return err
	}
	useDestinationLength := b.newLabel("copy_string_use_destination_length")
	lengthReady := b.newLabel("copy_string_length_ready")
	b.emit(
		asm.Mov.Reg(asm.R5, asm.R4),
		asm.JGT.Reg(asm.R4, asm.R3, useDestinationLength),
		asm.Ja.Label(lengthReady),
	)
	b.mark(useDestinationLength)
	b.emit(asm.Mov.Reg(asm.R5, asm.R3))
	b.mark(lengthReady)
	for index := int64(0); index < count; index++ {
		skip := b.valueLabelIR(call.ID, fmt.Sprintf("copy_string_skip_%d", index))
		b.emit(asm.JLE.Imm(asm.R5, int32(index), skip))
		b.emit(
			asm.LoadMem(asm.R0, asm.R2, int16(index), asm.Byte),
			asm.StoreMem(asm.R1, int16(index), asm.R0, asm.Byte),
		)
		b.mark(skip)
	}
	b.emit(asm.Mov.Reg(asm.R0, asm.R5))
	return b.storeIR(call.ID, asm.R0)
}

func (b *backend) lowerBuiltinMinMaxIR(call *InstructionIR, name string) error {
	if call == nil || call.Call == nil || len(call.Call.Args) == 0 {
		return FormatError("built-in %s has no arguments", name)
	}
	if isStringType(call.Type) {
		return b.lowerBuiltinMinMaxStringIR(call, name)
	}
	if isFloat(call.Type) {
		return b.lowerBuiltinMinMaxFloat(call, name)
	}
	if !isInteger(call.Type) {
		return FormatError("built-in %s currently supports integer values only", name)
	}
	resultType := call.Type
	first := b.irValue(call.Call.Args[0])
	if first == nil || !isInteger(first.Type) {
		return FormatError("built-in %s currently supports integer values only", name)
	}
	if err := b.loadIR(first.ID, asm.R0); err != nil {
		return err
	}
	b.normalize(asm.R0, resultType)
	for index, argumentID := range call.Call.Args[1:] {
		argument := b.irValue(argumentID)
		if argument == nil || !isInteger(argument.Type) || !types.AssignableTo(argument.Type, resultType) {
			return FormatError("built-in %s currently supports integer values only", name)
		}
		if err := b.loadIR(argument.ID, asm.R1); err != nil {
			return err
		}
		b.normalize(asm.R1, resultType)
		chooseArgument := b.valueLabelIR(call.ID, fmt.Sprintf("%s_choose_%d", name, index))
		done := b.valueLabelIR(call.ID, fmt.Sprintf("%s_done_%d", name, index))
		if isSigned(resultType) {
			if name == "min" {
				b.emit(asm.JSGT.Reg(asm.R0, asm.R1, chooseArgument))
			} else {
				b.emit(asm.JSLT.Reg(asm.R0, asm.R1, chooseArgument))
			}
		} else if name == "min" {
			b.emit(asm.JGT.Reg(asm.R0, asm.R1, chooseArgument))
		} else {
			b.emit(asm.JLT.Reg(asm.R0, asm.R1, chooseArgument))
		}
		b.emit(asm.Ja.Label(done))
		b.mark(chooseArgument)
		b.emit(asm.Mov.Reg(asm.R0, asm.R1))
		b.mark(done)
	}
	b.normalize(asm.R0, resultType)
	return b.storeIR(call.ID, asm.R0)
}

func (b *backend) lowerBuiltinMinMaxStringIR(call *InstructionIR, name string) error {
	if call == nil || call.Call == nil || len(call.Call.Args) == 0 {
		return FormatError("built-in %s has no arguments", name)
	}
	if name != "min" && name != "max" {
		return FormatError("unknown string builtin %q", name)
	}
	lengthSlot, ok := b.stringLengthSlotsIR[call.ID]
	if !ok {
		return FormatError("built-in %s string result has no length descriptor", name)
	}
	first := b.irValue(call.Call.Args[0])
	if first == nil {
		return FormatError("built-in %s argument is missing from module IR", name)
	}
	currentMaximum, ok := boundedStringLengthIR(first, b.analysis, make(map[*ValueIR]bool))
	if !ok {
		return FormatError("built-in %s requires bounded strings", name)
	}
	if err := b.loadIR(first.ID, asm.R0); err != nil {
		return err
	}
	if err := b.loadStringLength(first, asm.R1); err != nil {
		return err
	}
	if err := b.storeIR(call.ID, asm.R0); err != nil {
		return err
	}
	b.emit(asm.StoreMem(asm.R10, lengthSlot, asm.R1, asm.DWord))
	for argumentIndex, argumentID := range call.Call.Args[1:] {
		argument := b.irValue(argumentID)
		if argument == nil {
			return FormatError("built-in %s argument is missing from module IR", name)
		}
		argumentMaximum, bounded := boundedStringLengthIR(argument, b.analysis, make(map[*ValueIR]bool))
		if !bounded {
			return FormatError("built-in %s requires bounded strings", name)
		}
		currentMaximum = max(currentMaximum, argumentMaximum)
		if err := b.loadIR(call.ID, asm.R1); err != nil {
			return err
		}
		b.emit(asm.LoadMem(asm.R2, asm.R10, lengthSlot, asm.DWord))
		if err := b.loadIR(argumentID, asm.R3); err != nil {
			return err
		}
		if err := b.loadStringLength(argument, asm.R4); err != nil {
			return err
		}
		choose := b.valueLabelIR(call.ID, fmt.Sprintf("%s_string_choose_%d", name, argumentIndex))
		done := b.valueLabelIR(call.ID, fmt.Sprintf("%s_string_done_%d", name, argumentIndex))
		for index := int64(0); index < currentMaximum; index++ {
			leftEnded := b.valueLabelIR(call.ID, fmt.Sprintf("%s_string_left_end_%d_%d", name, argumentIndex, index))
			rightEnded := b.valueLabelIR(call.ID, fmt.Sprintf("%s_string_right_end_%d_%d", name, argumentIndex, index))
			next := b.valueLabelIR(call.ID, fmt.Sprintf("%s_string_next_%d_%d", name, argumentIndex, index))
			b.emit(asm.JLE.Imm(asm.R2, int32(index), leftEnded), asm.JLE.Imm(asm.R4, int32(index), rightEnded))
			b.emit(asm.LoadMem(asm.R0, asm.R1, int16(index), asm.Byte), asm.LoadMem(asm.R5, asm.R3, int16(index), asm.Byte))
			if name == "min" {
				b.emit(asm.JGT.Reg(asm.R0, asm.R5, choose), asm.JLT.Reg(asm.R0, asm.R5, done))
			} else {
				b.emit(asm.JLT.Reg(asm.R0, asm.R5, choose), asm.JGT.Reg(asm.R0, asm.R5, done))
			}
			b.emit(asm.Ja.Label(next))
			b.mark(leftEnded)
			if name == "max" {
				b.emit(asm.JGT.Imm(asm.R4, int32(index), choose))
			}
			b.emit(asm.Ja.Label(done))
			b.mark(rightEnded)
			if name == "min" {
				b.emit(asm.JGT.Imm(asm.R2, int32(index), choose))
			}
			b.emit(asm.Ja.Label(done))
			b.mark(next)
		}
		b.emit(asm.Ja.Label(done))
		b.mark(choose)
		if err := b.storeIR(call.ID, asm.R3); err != nil {
			return err
		}
		b.emit(asm.StoreMem(asm.R10, lengthSlot, asm.R4, asm.DWord))
		b.mark(done)
	}
	if err := b.loadIR(call.ID, asm.R0); err != nil {
		return err
	}
	return b.storeIR(call.ID, asm.R0)
}

func (b *backend) lowerBuiltinClearIR(call *InstructionIR) error {
	if call == nil || call.Call == nil || len(call.Call.Args) != 1 {
		return FormatError("built-in clear has an invalid argument count")
	}
	value := b.irValue(call.Call.Args[0])
	if value == nil {
		return FormatError("built-in clear operand has no local slice layout identity")
	}
	if handled, err := b.lowerPacketSliceClearIR(call); handled || err != nil {
		return err
	}
	layout, ok := check.LocalSliceMemoryLayoutOfIR(value, b.analysis, b.sizes)
	if !ok {
		return FormatError("built-in clear requires a pointer-free slice with fixed local backing and proven bounds")
	}
	if layout.Maximum == 0 {
		return nil
	}
	elementSize := int(b.sizes.Sizeof(layout.Element))
	if elementSize == 0 {
		return nil
	}
	if elementSize < 0 {
		return FormatError("built-in clear has an invalid element size")
	}
	if layout.Maximum > math.MaxInt32 {
		return FormatError("built-in clear exceeds the bounded unroll limit")
	}
	exactLength := layout.Length.IsExact()
	if err := b.loadIR(value.ID, asm.R1); err != nil {
		return err
	}
	for index := int64(0); index < layout.Maximum; index++ {
		skip := ""
		if !exactLength {
			skip = b.valueLabelIR(call.ID, fmt.Sprintf("clear_skip_%d", index))
			if err := b.loadSliceDescriptorIR(value.ID, "len", asm.R0); err != nil {
				return err
			}
			b.emit(asm.JLE.Imm(asm.R0, int32(index), skip))
		}
		offset := index * int64(elementSize)
		if offset < 0 || offset > math.MaxInt16 {
			return FormatError("built-in clear element exceeds the stack addressing range")
		}
		if isAggregateType(layout.Element) {
			b.emit(asm.Mov.Reg(asm.R3, asm.R1))
			if offset != 0 {
				b.emit(asm.Add.Imm(asm.R3, int32(offset)))
			}
			if err := b.zeroMemoryAt(asm.R3, 0, elementSize, int(b.sizes.Alignof(layout.Element))); err != nil {
				return err
			}
		} else {
			b.emit(asm.StoreImm(asm.R1, int16(offset), 0, b.scalarSize(layout.Element)))
		}
		if skip != "" {
			b.mark(skip)
		}
	}
	return nil
}

func (b *backend) zeroMemoryAt(base asm.Register, offset, size, alignment int) error {
	for position := 0; position < size; {
		remaining := size - position
		currentOffset := offset + position
		if currentOffset < 0 || currentOffset > math.MaxInt16 {
			return FormatError("zeroed value exceeds the stack addressing range")
		}
		var width asm.Size
		switch {
		case alignment >= 8 && currentOffset%8 == 0 && remaining >= 8:
			width = asm.DWord
		case alignment >= 4 && currentOffset%4 == 0 && remaining >= 4:
			width = asm.Word
		case alignment >= 2 && currentOffset%2 == 0 && remaining >= 2:
			width = asm.Half
		default:
			width = asm.Byte
		}
		b.emit(asm.StoreImm(base, int16(currentOffset), 0, width))
		position += asmSizeBytes(width)
	}
	return nil
}

func (b *backend) zeroMemory(offset int16, size int) {
	b.zeroStack(offset, size)
}

func (b *backend) materializeMapOperandIR(value ValueID, targetType types.Type, dstOffset int16) error {
	irValue := b.irValue(value)
	if irValue == nil {
		return FormatError("map value is missing from the function IR")
	}
	size := int(b.sizes.Sizeof(targetType))
	if size <= 0 || size > maxStackBytes {
		return FormatError("map operand size %d exceeds supported stack bounds", size)
	}
	if isScalar(targetType) {
		if err := b.loadIR(value, asm.R0); err != nil {
			return err
		}
		b.normalize(asm.R0, targetType)
		b.emit(asm.StoreMem(asm.R10, dstOffset, asm.R0, b.scalarSize(targetType)))
		return nil
	}
	// Zero the full scratch slot first so all struct padding bytes are canonical 0.
	b.zeroMemory(dstOffset, size)
	if irValue.IsNil() {
		return nil
	}
	if err := b.loadIR(value, asm.R1); err != nil {
		return err
	}
	return b.copyCanonicalFields(targetType, asm.R1, 0, dstOffset)
}

// copyCanonicalFields copies every scalar leaf of typ from srcReg+srcOffset to
// R10+dstOffset, normalizing booleans and never reading or copying struct padding.
func (b *backend) copyCanonicalFields(typ types.Type, srcReg asm.Register, srcOffset int, dstOffset int16) error {
	typ = types.Unalias(typ)
	if isSyncMutexType(typ) {
		// The kernel owns the bpf_spin_lock state. Map updates initialize its
		// four-byte BTF field to zero and never copy userspace sync.Mutex state.
		return nil
	}
	if isScalar(typ) {
		width := b.scalarSize(typ)
		b.emit(asm.LoadMem(asm.R0, srcReg, int16(srcOffset), width))
		b.normalize(asm.R0, typ)
		b.emit(asm.StoreMem(asm.R10, dstOffset, asm.R0, width))
		return nil
	}
	switch underlying := typ.Underlying().(type) {
	case *types.Array:
		elemSize := int(b.sizes.Sizeof(underlying.Elem()))
		for i := range int(underlying.Len()) {
			off := i * elemSize
			if err := b.copyCanonicalFields(underlying.Elem(), srcReg, srcOffset+off, dstOffset+int16(off)); err != nil {
				return err
			}
		}
		return nil
	case *types.Struct:
		fields := structFields(underlying)
		offsets := b.sizes.Offsetsof(fields)
		for i, field := range fields {
			off := int(offsets[i])
			if err := b.copyCanonicalFields(field.Type(), srcReg, srcOffset+off, dstOffset+int16(off)); err != nil {
				return err
			}
		}
		return nil
	default:
		return FormatError("unsupported map operand type %s", typ)
	}
}

func structFields(structure *types.Struct) []*types.Var {
	fields := make([]*types.Var, structure.NumFields())
	for index := range fields {
		fields[index] = structure.Field(index)
	}
	return fields
}

func canKeepCommOnStackIR(allocation *InstructionIR, function *FunctionIR, packagePath string) bool {
	if allocation == nil || function == nil || allocation.Operation != IROpAlloc {
		return false
	}
	value := function.Value(allocation.ID)
	pointer, ok := types.Unalias(allocation.Type).Underlying().(*types.Pointer)
	if value == nil || !ok || !isMemoryType(pointer.Elem()) {
		return false
	}
	foundOutput := false
	for _, user := range value.Users {
		if user == nil {
			return false
		}
		switch user.Operation {
		case IROpFieldAddr, IROpIndexAddr:
			if len(user.Args) == 0 || user.Args[0] != value.ID {
				return false
			}
		case IROpStore:
			if len(user.Args) < 2 || user.Args[0] != value.ID {
				return false
			}
			stored := function.Value(user.Args[1])
			if stored == nil || !types.Identical(types.Unalias(stored.Type), types.Unalias(pointer.Elem())) {
				return false
			}
		case IROpCall:
			if user.Call == nil || len(user.Call.Args) == 0 || user.Call.Args[0] != value.ID || !check.IsCommMethodCallIR(user.Call, packagePath) {
				return false
			}
			foundOutput = true
		case IROpUnOp:
			if user.Token != token.MUL || len(user.Args) == 0 || user.Args[0] != value.ID {
				return false
			}
		default:
			return false
		}
	}
	return foundOutput
}

func canKeepNonEscapingAllocationOnStackIR(allocation *InstructionIR, _ *functionAnalysis) bool {
	if allocation == nil || allocation.Operation != IROpAlloc || allocation.Block == nil || allocation.Block.Function == nil {
		return false
	}
	function := allocation.Block.Function
	pointer, ok := types.Unalias(allocation.Type).Underlying().(*types.Pointer)
	if !ok || !isMemoryType(pointer.Elem()) {
		return false
	}
	seen := map[*FunctionIR]bool{function: true}
	functions := []*FunctionIR{function}
	for i := 0; i < len(functions); i++ {
		for _, blk := range functions[i].Blocks {
			for _, inst := range blk.Instructions {
				if inst.Operation == IROpCall && inst.Call != nil && inst.Call.StaticCallee != nil && !seen[inst.Call.StaticCallee] {
					seen[inst.Call.StaticCallee] = true
					functions = append(functions, inst.Call.StaticCallee)
				}
			}
		}
	}
	mod := &ModuleIR{Entry: function, Functions: functions}
	summaries, err := check.ComputeEscapeSummaries(mod, check.EscapeHooks{
		IsMemoryType:  isMemoryType,
		IsScalar:      isScalar,
		IsChannelType: isChannelType,
	})
	if err != nil {
		return false
	}
	mod.EscapeSummaries = summaries
	return check.PointerDoesNotEscapeIR(mod, function, allocation)
}

func containsValueID(values []ValueID, target ValueID) bool {
	for _, value := range values {
		if value == target {
			return true
		}
	}
	return false
}

func supportedDirectClosureIR(value *ValueIR) bool {
	if value == nil || value.Def == nil || value.Function == nil || value.Def.Operation != IROpMakeClosure || len(value.Def.Args) == 0 {
		return false
	}
	functionValue := value.Function.Value(value.Def.Args[0])
	if functionValue == nil || functionValue.Callee == nil {
		return false
	}
	closure := functionValue.Callee
	if isBoundMethodThunkIR(closure) {
		return true
	}
	if closure.Signature == nil || closure.Signature.Variadic() {
		return false
	}
	if _, ok := closure.Syntax.(*ast.FuncLit); !ok {
		return false
	}
	for _, freevarID := range closure.FreeVars {
		freevar := closure.Value(freevarID)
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
				stored := closure.Value(user.Args[1])
				if stored == nil || !isMemoryType(stored.Type) || !types.AssignableTo(stored.Type, pointer.Elem()) {
					return false
				}
			case IROpFieldAddr:
				structure, ok := types.Unalias(pointer.Elem()).Underlying().(*types.Struct)
				if len(user.Args) == 0 || user.Args[0] != freevar.ID || !ok || user.FieldIdx < 0 || user.FieldIdx >= structure.NumFields() || !isMemoryType(structure.Field(user.FieldIdx).Type()) {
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
	for _, user := range value.Users {
		if user == nil || user.Operation != IROpCall || user.Call == nil || user.Call.Value != value.ID || user.Call.StaticCallee != closure {
			return false
		}
	}
	return true
}

func isMemoryType(typ types.Type) bool {
	if isScalar(typ) || isComplex(typ) || isErrorType(typ) || isNetipType(typ) {
		return true
	}
	switch typ := types.Unalias(typ).Underlying().(type) {
	case *types.Array:
		if typ.Len() == 0 {
			return true
		}
		return isMemoryType(typ.Elem())
	case *types.Struct:
		for index := 0; index < typ.NumFields(); index++ {
			if !isMemoryType(typ.Field(index).Type()) {
				return false
			}
		}
		return true
	default:
		return false
	}
}

func isScratchpadSliceElementType(typ types.Type) bool {
	if isMemoryType(typ) {
		return true
	}
	if isStringType(typ) || isByteSliceType(typ) {
		return true
	}
	return false
}

func isAggregateType(typ types.Type) bool {
	if isNetipType(typ) {
		return true
	}
	switch underlying := types.Unalias(typ).Underlying().(type) {
	case *types.Array, *types.Struct:
		return isMemoryType(typ)
	case *types.Basic:
		return underlying.Info()&types.IsComplex != 0
	default:
		return false
	}
}

func (b *backend) scalarSize(typ types.Type) asm.Size {
	switch b.sizes.Sizeof(typ) {
	case 1:
		return asm.Byte
	case 2:
		return asm.Half
	case 4:
		return asm.Word
	default:
		return asm.DWord
	}
}

func asmSizeBytes(size asm.Size) int {
	switch size {
	case asm.Byte:
		return 1
	case asm.Half:
		return 2
	case asm.Word:
		return 4
	default:
		return 8
	}
}

func asmSize(size int) asm.Size {
	switch size {
	case 1:
		return asm.Byte
	case 2:
		return asm.Half
	case 4:
		return asm.Word
	default:
		return asm.DWord
	}
}

func (b *backend) irOperandType(instruction *InstructionIR, index int) types.Type {
	if instruction == nil || index < 0 || index >= len(instruction.Args) {
		return nil
	}
	value := b.irValue(instruction.Args[index])
	if value == nil {
		return nil
	}
	return value.Type
}

func (b *backend) loadIR(value ValueID, register asm.Register) error {
	irValue := b.irValue(value)
	if irValue == nil {
		return FormatError("cannot lower missing IR value %d", value)
	}
	if offsets := b.deferOverrides[value]; len(offsets) != 0 {
		index := b.deferOverrideUses[value]
		if index >= len(offsets) {
			index = len(offsets) - 1
		}
		b.deferOverrideUses[value]++
		b.emit(asm.LoadMem(register, asm.R10, offsets[index], asmSize(int(b.sizes.Sizeof(irValue.Type)))))
		return nil
	}
	if b.goMaps != nil && b.goMaps.persistent != nil {
		if global := check.PersistentGlobalForValueIR(b.goMaps.persistent, b.irFunction, value); global != nil {
			isInnerMapResult := irValue.Def != nil && b.mapResources[global.Name].InnerMap != nil
			if !isInnerMapResult {
				if _, isMapVal := check.MapResourceType(irValue.Type, b.packagePath); isMapVal || check.MapParameterType(irValue.Type) || isChannelType(irValue.Type) {
					b.emit(asm.Mov.Imm(register, 0))
					return nil
				}
			}
		}
	}
	if isChannelType(irValue.Type) && b.channels != nil {
		resolution := channelResolveIR(b.channels, b.irFunction, value)
		if resolution.Ok {
			var identity int64
			if resolution.Resource != nil {
				identity = int64(resolution.Resource.Identity)
			} else if resolution.Local != nil {
				identity = int64(resolution.Local.Identity)
			}
			b.emit(asm.LoadImm(register, identity, asm.DWord))
			return nil
		}
	}
	if global := irValue.Global; irValue.Kind == ValGlobal && global != nil && b.globals != nil {
		if address, found := b.globals.Address(global); found {
			b.emit(asm.Instruction{
				OpCode:   asm.LoadImmOp(asm.DWord),
				Dst:      register,
				Src:      asm.PseudoMapValue,
				Constant: address.Offset,
			}.WithReference(address.Section))
			return nil
		}
	}
	if irValue.Kind == ValConst {
		return b.loadIRConstant(irValue, register)
	}
	if irValue.Def != nil && irValue.Def.Operation == IROpAlloc {
		if local, found := b.localsIR[value]; found {
			if local.scratchMap != "" {
				b.emit(asm.LoadMem(register, asm.R10, local.scratchPointer, asm.DWord))
				if local.scratchOffset != 0 {
					b.emit(asm.Add.Imm(register, int32(local.scratchOffset)))
				}
			} else {
				b.emit(asm.Mov.Reg(register, asm.R10), asm.Add.Imm(register, int32(local.offset)))
			}
			return nil
		}
	}
	if aggregate, ok := b.aggregatesIR[value]; ok {
		b.emit(asm.Mov.Reg(register, asm.R10), asm.Add.Imm(register, int32(aggregate.offset)))
		return nil
	}
	if assigned, ok := b.registersIR[value]; ok {
		if assigned != register {
			b.emit(asm.Mov.Reg(register, assigned))
		}
		b.normalize(register, irValue.Type)
		return nil
	}
	if offset, ok := b.slotsIR[value]; ok {
		b.emit(asm.LoadMem(register, asm.R10, offset, asm.DWord))
		b.rememberCanonical(register, irValue.Type)
		b.normalize(register, irValue.Type)
		return nil
	}
	return FormatError("IR value %d has no backend location", value)
}

func (b *backend) loadIRConstant(value *ValueIR, register asm.Register) error {
	if value.Const == nil {
		b.emit(asm.Mov.Imm(register, 0))
		return nil
	}
	if isFloat(value.Type) {
		floating, ok := constant.Float64Val(value.Const)
		if !ok {
			return FormatError("cannot lower floating-point IR constant %s", value.Const)
		}
		if scalarWidth(value.Type) == 32 {
			b.emit(asm.Mov.Imm32(register, int32(math.Float32bits(float32(floating)))))
		} else {
			b.emit(asm.LoadImm(register, int64(math.Float64bits(floating)), asm.DWord))
		}
		return nil
	}
	if value.Const.Kind() == constant.Bool {
		integer := int32(0)
		if constant.BoolVal(value.Const) {
			integer = 1
		}
		b.emit(asm.Mov.Imm(register, integer))
		b.rememberCanonical(register, value.Type)
		return nil
	}
	if value.Const.Kind() == constant.String {
		literal := constant.StringVal(value.Const)
		offset, ok := b.stringLiterals[literal]
		if !ok {
			b.missingStringLiteral = true
			return nil
		}
		b.emitRodataAddr(register, int64(offset))
		return nil
	}
	if value.Const.Kind() != constant.Int {
		return FormatError("cannot lower IR constant %s", value.Const)
	}
	integer, ok := constantInt64(value.Const)
	if !ok {
		return FormatError("cannot lower IR constant %s", value.Const)
	}
	integer = normalizeIntegerConstant(integer, value.Type)
	if int64(int32(integer)) == integer {
		b.emit(asm.Mov.Imm(register, int32(integer)))
	} else if uint64(integer) <= uint64(1<<32-1) {
		b.emit(asm.Mov.Imm32(register, int32(uint32(integer))))
	} else {
		b.emit(asm.LoadImm(register, integer, asm.DWord))
	}
	b.rememberCanonical(register, value.Type)
	return nil
}

func (b *backend) irValue(id ValueID) *ValueIR {
	if b == nil || b.irFunction == nil {
		return nil
	}
	return b.irFunction.Value(id)
}

func (b *backend) aggregateStorageForIR(id ValueID) (localStorage, bool) {
	storage, ok := b.aggregatesIR[id]
	return storage, ok
}

func (b *backend) storeIR(id ValueID, register asm.Register) error {
	value := b.irValue(id)
	if value == nil {
		return FormatError("cannot store missing IR value %d", id)
	}
	if isChannelType(value.Type) {
		if assigned, ok := b.registersIR[id]; ok {
			if assigned != register {
				b.emit(asm.Mov.Reg(assigned, register))
			}
			return nil
		}
		if offset, ok := b.slotsIR[id]; ok {
			b.emit(asm.StoreMem(asm.R10, offset, register, asm.DWord))
			return nil
		}
	}
	if assigned, ok := b.registersIR[id]; ok {
		b.normalize(register, value.Type)
		if assigned != register {
			b.emit(asm.Mov.Reg(assigned, register))
		}
		return nil
	}
	if offset, ok := b.slotsIR[id]; ok {
		b.normalize(register, value.Type)
		b.emit(asm.StoreMem(asm.R10, offset, register, asm.DWord))
		return nil
	}
	if len(value.Users) == 0 && (isScalar(value.Type) || isPointerType(value.Type) || isErrorType(value.Type)) {
		return nil
	}
	return FormatError("IR value %d has no backend register or stack slot", id)
}

func alignTo(value, alignment int) int { return (value + alignment - 1) / alignment * alignment }

func (b *backend) lowerUnsafeStringDataCallIR(call *InstructionIR) error {
	if err := check.ValidateUnsafeStringDataCallIR(call, b.analysis); err != nil {
		return err
	}
	if err := b.loadIR(call.Call.Args[0], asm.R0); err != nil {
		return err
	}
	return b.storeIR(call.ID, asm.R0)
}

func (b *backend) lowerUnsafeStringCallIR(call *InstructionIR) error {
	if err := check.ValidateUnsafeStringCallIR(call, b.analysis); err != nil {
		return err
	}
	lengthSlot, ok := b.stringLengthSlotsIR[call.ID]
	if !ok {
		return FormatError("unsafe.String has no planned string length descriptor")
	}
	if err := b.loadIR(call.Call.Args[0], asm.R0); err != nil {
		return err
	}
	if err := b.storeIR(call.ID, asm.R0); err != nil {
		return err
	}
	lengthVal := b.irValue(call.Call.Args[1])
	if err := b.loadIR(lengthVal.ID, asm.R1); err != nil {
		return err
	}
	b.normalize(asm.R1, lengthVal.Type)
	if isSigned(lengthVal.Type) {
		okLabel := b.valueLabelIR(call.ID, "unsafe_string_len_ok")
		b.emit(asm.JSGE.Imm(asm.R1, 0, okLabel))
		b.emitRuntimeTrap()
		b.mark(okLabel)
	}
	if (b.contract.Kind == ebpf.Syscall || b.contract.Kind == ebpf.LSM) && !lengthVal.IsConst() {
		if callVal := b.irFunction.Value(call.ID); callVal != nil {
			if maxLen, bounded := boundedStringLengthIR(callVal, b.analysis, make(map[*ValueIR]bool)); bounded && maxLen > 0 {
				clampLbl := b.valueLabelIR(call.ID, "unsafe_str_widen_clamp")
				okLbl := b.valueLabelIR(call.ID, "unsafe_str_widen_ok")
				b.usesWidenU64 = true
				b.emit(
					asm.Call.Label(WidenU64Symbol),
					asm.Mov.Reg(asm.R1, asm.R0),
					asm.JGT.Imm(asm.R1, int32(maxLen), clampLbl),
					asm.Ja.Label(okLbl),
				)
				b.mark(clampLbl)
				b.emit(asm.Mov.Imm(asm.R1, int32(maxLen)))
				b.mark(okLbl)
			}
		}
	}
	b.emit(asm.StoreMem(asm.R10, lengthSlot, asm.R1, asm.DWord))
	return nil
}

func (b *backend) lowerUnsafeSliceDataCallIR(call *InstructionIR) error {
	if err := check.ValidateUnsafeSliceDataCallIR(call, b.analysis); err != nil {
		return err
	}
	if err := b.loadIR(call.Call.Args[0], asm.R0); err != nil {
		return err
	}
	return b.storeIR(call.ID, asm.R0)
}

func (b *backend) lowerUnsafeSliceCallIR(call *InstructionIR) error {
	if err := check.ValidateUnsafeSliceCallIR(call, b.analysis); err != nil {
		return err
	}
	lengthSlot, hasLength := b.sliceLengthSlotsIR[call.ID]
	capacitySlot, hasCapacity := b.sliceCapacitySlotsIR[call.ID]
	if !hasLength || !hasCapacity {
		return FormatError("unsafe.Slice has no planned descriptor storage")
	}
	if err := b.loadIR(call.Call.Args[0], asm.R0); err != nil {
		return err
	}
	if err := b.storeIR(call.ID, asm.R0); err != nil {
		return err
	}
	length := b.irValue(call.Call.Args[1])
	if length == nil {
		return FormatError("unsafe.Slice length is missing from module IR")
	}
	if err := b.loadIR(length.ID, asm.R1); err != nil {
		return err
	}
	b.normalize(asm.R1, length.Type)
	b.emit(
		asm.StoreMem(asm.R10, lengthSlot, asm.R1, asm.DWord),
		asm.StoreMem(asm.R10, capacitySlot, asm.R1, asm.DWord),
	)
	return nil
}

func (b *backend) lowerUnsafeAddCallIR(call *InstructionIR) error {
	delta, err := check.ValidateUnsafeAddCallIR(call, b.analysis)
	if err != nil {
		return err
	}
	if err := b.loadIR(call.Call.Args[0], asm.R0); err != nil {
		return err
	}
	if _, isConst := constantInt64IR(b.irFunction, call.Call.Args[1]); isConst {
		if delta != 0 {
			if delta < -1<<31 || delta > 1<<31-1 {
				return FormatError("unsafe.Add offset exceeds the BPF immediate range")
			}
			b.emit(asm.Add.Imm(asm.R0, int32(delta)))
		}
	} else {
		deltaVal := b.irValue(call.Call.Args[1])
		if err := b.loadIR(deltaVal.ID, asm.R1); err != nil {
			return err
		}
		b.normalize(asm.R1, deltaVal.Type)
		prov := check.ProvenanceForValueIR(b.irValue(call.Call.Args[0]), call, b.analysis)
		if prov.MaxExtent > 0 && prov.MaxExtent <= math.MaxInt32 {
			okLabel := b.valueLabelIR(call.ID, "unsafe_add_ok")
			if isSigned(deltaVal.Type) {
				b.emit(asm.JSLT.Imm(asm.R1, 0, okLabel))
			}
			b.emit(asm.JLE.Imm(asm.R1, int32(prov.MaxExtent), okLabel))
			b.emit(asm.Mov.Imm(asm.R1, 0))
			b.mark(okLabel)
		}
		b.emit(asm.Add.Reg(asm.R0, asm.R1))
	}
	return b.storeIR(call.ID, asm.R0)
}

func (b *backend) usesPacketTotalLengthGuard() bool {
	if check.PacketLengthIsTotalForContext(b.contract.Kind) {
		return true
	}
	if b.contract.Kind != ebpf.CGroupSKB {
		return false
	}
	return !check.AnalysisHasDirectPacketAccessIR(b.analysis)
}

// packetProofsIR snapshots the canonical MIR keyed packet caches.
type packetContextLayout struct {
	dataOffset    int16
	dataEndOffset int16
	lengthOffset  int16
	dataSize      asm.Size
	hasDirectData bool
}

func (b *backend) packetLayout() packetContextLayout {
	if b.contract.Kind == ebpf.CGroupSockopt {
		// bpf_sockopt.optval/optval_end are pointers at offsets 8/16; optlen is s32 at 32.
		return packetContextLayout{dataOffset: 8, dataEndOffset: 16, lengthOffset: 32, dataSize: asm.DWord, hasDirectData: true}
	}
	switch b.contract.ContextClass {
	case contextXDP:
		return packetContextLayout{dataOffset: 0, dataEndOffset: 4, dataSize: asm.Word, hasDirectData: true}
	case contextReusePort:
		return packetContextLayout{dataOffset: 0, dataEndOffset: 8, lengthOffset: 16, dataSize: asm.DWord, hasDirectData: true}
	case contextSkMsg:
		// sk_msg_md.size follows the pointer fields, addresses, and ports in
		// include/uapi/linux/bpf.h.
		return packetContextLayout{dataOffset: 0, dataEndOffset: 8, lengthOffset: 68, dataSize: asm.DWord, hasDirectData: true}
	default:
		// __sk_buff.data/data_end are u32 fields at offsets 76/80.
		return packetContextLayout{dataOffset: 76, dataEndOffset: 80, lengthOffset: 0, dataSize: asm.Word, hasDirectData: b.contract.Kind != ebpf.SocketFilter}
	}
}

func (b *backend) loadNetfilterSKB(reg asm.Register) {
	b.emit(asm.LoadMem(reg, asm.R10, b.contextSlot, asm.DWord))
	b.emitCoreFieldLoad(reg, reg, netfilterContextBTF, 0, asm.DWord)
}

func (b *backend) isTCMetadataRootIR(root ValueID) bool {
	if b == nil || b.irFunction == nil {
		return false
	}
	v := b.irValue(root)
	if v == nil || v.Kind != ValInstr || v.Def == nil || v.Def.Operation != IROpCall || v.Def.Call == nil {
		return false
	}
	fn := v.Def.Call.ExternalFunction()
	return fn != nil && fn.PkgPath == b.packagePath && fn.Name == "MetadataBytes" &&
		fn.Signature != nil && fn.Signature.Recv() != nil && isContextType(fn.Signature.Recv().Type(), b.packagePath, "TC")
}

func (b *backend) loadPacketEndIR(root ValueID, reg asm.Register) {
	if value := b.irValue(root); value != nil && value.Kind == ValParam {
		if offset, ok := b.sliceCapacitySlotsIR[root]; ok {
			b.emit(asm.LoadMem(reg, asm.R10, offset, asm.DWord))
			return
		}
	}

	if b.isTCMetadataRootIR(root) {
		b.emit(asm.LoadMem(reg, asm.R10, b.contextSlot, asm.DWord), asm.LoadMem(reg, reg, 76, asm.Word))
		return
	}

	if b.contract.ContextClass == contextNetfilter {
		// Only the head (len - data_len) is contiguous in an sk_buff.
		b.loadNetfilterSKB(reg)
		b.emitCoreFieldLoad(asm.R3, reg, netfilterPacketProjection.Root, 0, asm.Word)
		b.emitCoreFieldLoad(asm.R4, reg, netfilterPacketProjection.Root, 1, asm.Word)
		b.emitCoreFieldLoad(reg, reg, netfilterPacketProjection.Root, 2, asm.DWord)
		b.emit(asm.Sub.Reg(asm.R3, asm.R4), asm.Add.Reg(reg, asm.R3))
		return
	}

	layout := b.packetLayout()
	if !layout.hasDirectData {
		return
	}
	b.emit(asm.LoadMem(reg, asm.R10, b.contextSlot, asm.DWord), asm.LoadMem(reg, reg, layout.dataEndOffset, layout.dataSize))
}

func (b *backend) packetGuardElidableIR(branch *InstructionIR, guard packetGuardIR) bool {
	if b == nil || b.functionPlan.Facts == nil || branch == nil || guard.size <= 0 || b.isTCMetadataRootIR(guard.root) {
		return false
	}
	idx := int(branch.Index)
	if idx < 0 || idx >= len(b.functionPlan.Facts.BeforePkt) {
		return false
	}
	return int32(guard.size) <= b.functionPlan.Facts.BeforePkt[idx]
}

func (b *backend) stringCopyElidableIR(id ValueID) bool {
	if b == nil || b.functionPlan.Facts == nil ||
		int(id) >= len(b.functionPlan.Facts.StringCopyElidable) ||
		!b.functionPlan.Facts.StringCopyElidable[id] {
		return false
	}
	if b.irFunction != nil && b.analysis != nil {
		if val := b.irFunction.Value(id); val != nil && val.Def != nil && len(val.Def.Args) == 1 {
			if src := b.irFunction.Value(val.Def.Args[0]); src != nil && src.Def != nil {
				if proof, isDyn := b.analysis.DynamicSliceBoundsIR[src.Def]; isDyn && !proof.StartOffset.IsExact() {
					return false
				}
			}
		}
	}
	return true
}

func (b *backend) lowerPacketGuardIR(branch *InstructionIR, guard packetGuardIR) {
	if branch == nil || branch.Block == nil || len(branch.Block.Successors) != 2 || guard.success < 0 || guard.success > 1 {
		return
	}
	block := branch.Block
	if b.packetGuardElidableIR(branch, guard) {
		b.emit(asm.Ja.Label(b.edgeTargetIR(block, block.Successors[guard.success])))
		return
	}
	if err := b.loadIR(guard.root, asm.R1); err != nil {
		return
	}
	b.loadPacketEndIR(guard.root, asm.R2)
	b.emit(asm.Add.Imm(asm.R1, int32(guard.size)),
		asm.JGT.Reg(asm.R1, asm.R2, b.edgeTargetIR(block, block.Successors[1-guard.success])),
		asm.Ja.Label(b.edgeTargetIR(block, block.Successors[guard.success])))
}

func (b *backend) lowerPacketInstructionIR(instruction *InstructionIR) error {
	if b == nil || b.analysis == nil || instruction == nil {
		return nil
	}
	a := b.analysis
	switch instruction.Operation {
	case IROpIf:
		if guard, ok := analysisPacketGuardForInstructionIR(a, instruction); ok && !b.usesPacketTotalLengthGuard() {
			b.lowerPacketGuardIR(instruction, guard)
		}
		return nil
	case IROpStore:
		if len(instruction.Args) == 2 && check.IsXDPDataFieldAddrIR(b.irFunction, instruction.Args[0], b.packagePath) {
			return b.lowerXDPDataResizeIR(instruction)
		}
		if len(instruction.Args) < 2 || b.loadIR(instruction.Args[1], asm.R0) != nil || b.loadIR(instruction.Args[0], asm.R1) != nil {
			return nil
		}
		b.emit(asm.StoreMem(asm.R1, 0, asm.R0, asm.Byte))
		return nil
	case IROpUnOp:
		if len(instruction.Args) == 1 && check.IsXDPDataFieldAddrIR(b.irFunction, instruction.Args[0], b.packagePath) {
			layout := b.packetLayout()
			if !layout.hasDirectData {
				return nil
			}
			b.emit(asm.LoadMem(asm.R0, asm.R10, b.contextSlot, asm.DWord), asm.LoadMem(asm.R0, asm.R0, layout.dataOffset, layout.dataSize))
			break
		}
		if len(instruction.Args) == 0 || b.loadIR(instruction.Args[0], asm.R1) != nil {
			return nil
		}
		b.emit(asm.LoadMem(asm.R0, asm.R1, 0, asm.Byte))
	case IROpCall:
		if _, isPacketData := analysisPacketViewForIR(a, instruction.ID); isPacketData && b.contract.Kind == ebpf.SocketFilter {
			// Socket filters may read __sk_buff.len but the verifier rejects
			// direct access to __sk_buff.data/data_end.
			return nil
		} else if _, isPacketData := analysisPacketViewForIR(a, instruction.ID); isPacketData && b.isTCMetadataRootIR(instruction.ID) {
			b.emit(asm.LoadMem(asm.R0, asm.R10, b.contextSlot, asm.DWord), asm.LoadMem(asm.R0, asm.R0, 140, asm.Word))
		} else if _, isPacketData := analysisPacketViewForIR(a, instruction.ID); isPacketData && b.contract.ContextClass == contextNetfilter {
			b.loadNetfilterSKB(asm.R0)
			b.emitCoreFieldLoad(asm.R0, asm.R0, netfilterPacketProjection.Root, 2, asm.DWord)
		} else if _, isPacketData := analysisPacketViewForIR(a, instruction.ID); isPacketData {
			layout := b.packetLayout()
			if !layout.hasDirectData {
				return nil
			}
			b.emit(asm.LoadMem(asm.R0, asm.R10, b.contextSlot, asm.DWord), asm.LoadMem(asm.R0, asm.R0, layout.dataOffset, layout.dataSize))
		} else {
			// A packet length used only by its guard is emitted as part of the
			// guard sequence, keeping the same fused verifier proof.
			if check.AnalysisFusedPacketCheckIR(a, instruction.ID) && !b.usesPacketTotalLengthGuard() {
				return nil
			}
			if instruction.Call == nil || len(instruction.Call.Args) == 0 {
				return nil
			}
			view, ok := analysisPacketViewForIR(a, instruction.Call.Args[0])
			if !ok {
				return nil
			}
			if view.end < 0 {
				switch {
				case b.entry && b.contextSlot != 0 && view.start == 0 && (b.contract.Kind == ebpf.SocketFilter || b.contract.Kind == ebpf.SkSKB || b.contract.Kind == ebpf.SkReuseport || b.contract.Kind == ebpf.SkMsg || b.contract.Kind == ebpf.CGroupSKB):
					layout := b.packetLayout()
					b.emit(asm.LoadMem(asm.R0, asm.R10, b.contextSlot, asm.DWord), asm.LoadMem(asm.R0, asm.R0, layout.lengthOffset, asm.Word))
				default:
					b.loadPacketEndIR(view.root, asm.R0)
					if b.loadIR(instruction.Call.Args[0], asm.R1) != nil {
						return nil
					}
					b.emit(asm.Sub.Reg(asm.R0, asm.R1))
					if view.tailTrim != 0 {
						b.emit(asm.Sub.Imm(asm.R0, int32(view.tailTrim)))
					}
				}
			} else {
				b.emit(asm.Mov.Imm(asm.R0, int32(view.end-view.start)))
			}
		}
	default:
		view, ok := analysisPacketViewForIR(a, instruction.ID)
		if !ok || b.loadIR(view.root, asm.R0) != nil {
			return nil
		}
		if view.start != 0 {
			b.emit(asm.Add.Imm(asm.R0, int32(view.start)))
		}
	}
	return b.storeIR(instruction.ID, asm.R0)
}

// specializePacketParametersIR is the packet-region propagation pass. It is
// keyed entirely by FunctionIR and ValueIR.
func (b *backend) allocateStringBacking(value *ValueIR, maximum int64) error {
	if value == nil {
		return FormatError("string backing has no IR value")
	}
	if maximum < 0 || maximum > maxStackBytes {
		return FormatError("string backing exceeds the bounded stack budget")
	}
	if _, exists := b.stringStorageIR[value.ID]; exists {
		return nil
	}
	storageSize := int(maximum)
	if storageSize == 0 {
		storageSize = 1
	}
	offset, err := b.allocateAligned(storageSize, 1)
	if err != nil {
		return err
	}
	b.stringStorageIR[value.ID] = localStorage{offset: offset, size: storageSize}
	return nil
}

func (b *backend) allocateByteSliceBacking(value *ValueIR, maximum int64) error {
	if value == nil {
		return FormatError("byte slice backing has no IR value")
	}
	if maximum < 0 || maximum > maxStackBytes {
		return FormatError("byte slice backing exceeds the bounded stack budget")
	}
	if _, exists := b.byteSliceStorageIR[value.ID]; exists {
		return nil
	}
	storageSize := int(maximum)
	if storageSize == 0 {
		storageSize = 1
	}
	offset, err := b.allocateAligned(storageSize, 1)
	if err != nil {
		return err
	}
	b.byteSliceStorageIR[value.ID] = localStorage{offset: offset, size: storageSize}
	lengthOffset, capacityOffset, err := b.allocateSliceDescSlots(value.ID)
	if err != nil {
		return err
	}
	b.sliceLengthSlotsIR[value.ID] = lengthOffset
	b.sliceCapacitySlotsIR[value.ID] = capacityOffset
	return nil
}

func (b *backend) allocateStringIterator(value *InstructionIR, maximum int64) error {
	if value == nil || value.Operation != IROpRange {
		return FormatError("string iterator has no range instruction in module IR")
	}
	if maximum < 0 || maximum > maxStackBytes {
		return FormatError("string range exceeds the bounded decoder budget")
	}
	allocate := func() (int16, error) { return b.allocate(8) }
	storage := stringIteratorStorage{maxLen: maximum}
	var err error
	if storage.pointer, err = allocate(); err != nil {
		return err
	}
	if storage.length, err = allocate(); err != nil {
		return err
	}
	if storage.position, err = allocate(); err != nil {
		return err
	}
	if storage.byte0, err = allocate(); err != nil {
		return err
	}
	if storage.byte1, err = allocate(); err != nil {
		return err
	}
	if storage.byte2, err = allocate(); err != nil {
		return err
	}
	if storage.byte3, err = allocate(); err != nil {
		return err
	}
	if storage.rune, err = allocate(); err != nil {
		return err
	}
	if storage.width, err = allocate(); err != nil {
		return err
	}
	b.stringIteratorsIR[value] = storage
	return nil
}

func (b *backend) loadStringLength(value *ValueIR, register asm.Register) error {
	if value == nil || !isStringType(value.Type) {
		return FormatError("string length operand is missing or not a string")
	}
	if value.Kind == ValConst && value.Const != nil && value.Const.Kind() == constant.String {
		b.emit(asm.LoadImm(register, int64(len(constant.StringVal(value.Const))), asm.DWord))
		return nil
	}
	if _, entry, ok := RodataStringGlobalForValueIR(b.irFunction, value, b.globals); ok {
		b.emit(asm.LoadImm(register, entry.Length, asm.DWord))
		return nil
	}
	if offset, ok := b.stringLengthSlotsIR[value.ID]; ok {
		b.emit(asm.LoadMem(register, asm.R10, offset, asm.DWord))
		if b.contract.Kind == ebpf.Syscall || b.contract.Kind == ebpf.LSM {
			// Clear scalar ID on load so branch refinements inside loops do not
			// propagate back into the stack slot via find_equal_scalars and
			// defeat verifier state pruning across variable-step iterations.
			b.emit(asm.And.Imm(register, 0xFFFF))
		}
		return nil
	}
	return FormatError("string value %s has no bounded runtime length descriptor", value.Name)
}

func (b *backend) loadStringByte(value *ValueIR, index int64, register asm.Register) error {
	if index < 0 || index > math.MaxInt16 {
		return FormatError("string byte offset exceeds the stack addressing range")
	}
	// Keep the base pointer separate from the byte destination. In particular,
	// lowering a comparison into R1 must not overwrite the verifier pointer
	// while it is also the addressing register.
	if err := b.loadIR(value.ID, asm.R2); err != nil {
		return err
	}
	b.emit(asm.LoadMem(register, asm.R2, int16(index), asm.Byte))
	return nil
}

func (b *backend) allUsersDebugPrint(id ValueID) bool {
	if b.irFunction == nil {
		return false
	}
	v := b.irFunction.Value(id)
	if v == nil || len(v.Users) == 0 {
		return false
	}
	for _, user := range v.Users {
		if !isDebugPrint(user) {
			return false
		}
	}
	return true
}

func (b *backend) lowerStringConvert(conversion *InstructionIR) error {
	if conversion == nil || conversion.Operation != IROpConvert || len(conversion.Args) != 1 || b.irFunction == nil {
		return FormatError("conversion is missing from module IR")
	}
	sourceValue := b.irFunction.Value(conversion.Args[0])
	if sourceValue == nil {
		return FormatError("conversion has an invalid IR operand")
	}
	if isUnsafePointerConversionIR(sourceValue.Type, conversion.Type) {
		if err := b.loadIR(sourceValue.ID, asm.R0); err != nil {
			return err
		}
		return b.storeIR(conversion.ID, asm.R0)
	}
	sourceType := types.Unalias(sourceValue.Type).Underlying()
	targetType := types.Unalias(conversion.Type).Underlying()
	if isStringType(conversion.Type) {
		if isInteger(sourceValue.Type) && b.allUsersDebugPrint(conversion.ID) {
			return nil
		}
		if source, ok := sourceType.(*types.Slice); ok && isByteType(source.Elem()) && b.stringCopyElidableIR(conversion.ID) {
			if err := b.loadIR(sourceValue.ID, asm.R0); err != nil {
				return err
			}
			if err := b.loadSliceLengthIR(sourceValue, asm.R2); err != nil {
				return err
			}
			if err := b.storeIR(conversion.ID, asm.R0); err != nil {
				return err
			}
			if offset, ok := b.stringLengthSlotsIR[conversion.ID]; ok {
				if b.contract.Kind == ebpf.Syscall || b.contract.Kind == ebpf.LSM {
					if convVal := b.irFunction.Value(conversion.ID); convVal != nil {
						if maxLen, bounded := boundedStringLengthIR(convVal, b.analysis, make(map[*ValueIR]bool)); bounded && maxLen > 0 {
							okLbl := b.valueLabelIR(conversion.ID, "conv_str_widen_ok")
							b.usesWidenU64 = true
							b.emit(
								asm.Mov.Reg(asm.R1, asm.R2),
								asm.Call.Label(WidenU64Symbol),
								asm.Mov.Reg(asm.R2, asm.R0),
								asm.JLE.Imm(asm.R2, int32(maxLen), okLbl),
								asm.Mov.Imm(asm.R2, int32(maxLen)),
							)
							b.mark(okLbl)
						}
					}
				}
				b.emit(asm.StoreMem(asm.R10, offset, asm.R2, asm.DWord))
			}
			return nil
		}
		storage, ok := b.stringStorageIR[conversion.ID]
		if !ok {
			return FormatError("string conversion has no planned backing storage")
		}
		switch source := sourceType.(type) {
		case *types.Slice:
			if !isByteType(source.Elem()) {
				return FormatError("conversion to string currently requires a byte slice")
			}
			maximum, ok := boundedSliceLengthIR(sourceValue, b.analysis, make(map[*ValueIR]bool))
			if !ok || maximum > int64(storage.size) {
				return FormatError("byte slice to string conversion has no bounded source length")
			}
			if err := b.loadIR(sourceValue.ID, asm.R1); err != nil {
				return err
			}
			if err := b.loadSliceLengthIR(sourceValue, asm.R2); err != nil {
				return err
			}
			if err := b.copyBoundedBytes(asm.R1, asm.R2, storage, maximum, 0, conversion.ID); err != nil {
				return err
			}
			if (b.contract.Kind == ebpf.Syscall || b.contract.Kind == ebpf.LSM) && maximum > 0 {
				clampLbl := b.valueLabelIR(conversion.ID, "copy_str_widen_clamp")
				okLbl := b.valueLabelIR(conversion.ID, "copy_str_widen_ok")
				b.usesWidenU64 = true
				b.emit(
					asm.Mov.Reg(asm.R1, asm.R2),
					asm.Call.Label(WidenU64Symbol),
					asm.Mov.Reg(asm.R2, asm.R0),
					asm.JGT.Imm(asm.R2, int32(maximum), clampLbl),
					asm.Ja.Label(okLbl),
				)
				b.mark(clampLbl)
				b.emit(asm.Mov.Imm(asm.R2, int32(maximum)))
				b.mark(okLbl)
			}
			return b.storeStringDescriptor(conversion.ID, storage, asm.R0, asm.R2)
		case *types.Basic:
			if !isInteger(sourceValue.Type) {
				return FormatError("conversion to string has no supported source representation")
			}
			return b.lowerRuneToString(conversion, storage)
		default:
			return FormatError("conversion to string has no supported source representation")
		}
	}
	if sliceType, ok := targetType.(*types.Slice); ok && isByteType(sliceType.Elem()) && isStringType(sourceValue.Type) {
		storage, ok := b.byteSliceStorageIR[conversion.ID]
		if !ok {
			return FormatError("string to byte slice conversion has no planned mutable backing storage")
		}
		maximum, ok := boundedStringLengthIR(sourceValue, b.analysis, make(map[*ValueIR]bool))
		if !ok || maximum > int64(storage.size) {
			return FormatError("string to byte slice conversion has no bounded source length")
		}
		if err := b.loadStringLength(sourceValue, asm.R2); err != nil {
			return err
		}
		if err := b.loadIR(sourceValue.ID, asm.R1); err != nil {
			return err
		}
		if err := b.copyBoundedBytes(asm.R1, asm.R2, storage, maximum, 0, conversion.ID); err != nil {
			return err
		}
		b.emit(asm.Mov.Reg(asm.R0, asm.R10))
		if storage.offset != 0 {
			b.emit(asm.Add.Imm(asm.R0, int32(storage.offset)))
		}
		if err := b.storeIR(conversion.ID, asm.R0); err != nil {
			return err
		}
		if convertedValue := b.irFunction.Value(conversion.ID); convertedValue != nil {
			b.emit(
				asm.StoreMem(asm.R10, b.sliceLengthSlotsIR[convertedValue.ID], asm.R2, asm.DWord),
				asm.StoreMem(asm.R10, b.sliceCapacitySlotsIR[convertedValue.ID], asm.R2, asm.DWord),
			)
		}
		return nil
	}
	return b.lowerIntegerConvert(conversion, sourceValue)
}

func (b *backend) loadSliceLengthIR(value *ValueIR, register asm.Register) error {
	if value == nil {
		return FormatError("slice value has no runtime length descriptor")
	}
	if value.IsNil() {
		b.emit(asm.Mov.Imm(register, 0))
		return nil
	}
	if _, info, isROSlice := rodataSliceGlobalForValueIR(b.irFunction, value, b.globals); isROSlice {
		b.emit(asm.LoadImm(register, info.Length, asm.DWord))
		return nil
	}
	if offset, ok := b.sliceLengthSlotsIR[value.ID]; ok {
		b.emit(asm.LoadMem(register, asm.R10, offset, asm.DWord))
		return nil
	}
	return FormatError("slice value has no runtime length descriptor")
}

func (b *backend) lowerIntegerConvert(conversion *InstructionIR, source *ValueIR) error {
	if isFloat(source.Type) || isFloat(conversion.Type) {
		return b.lowerNumericConversion(conversion.ID, source.ID)
	}
	if !isInteger(source.Type) || !isInteger(conversion.Type) {
		return FormatError("conversion is supported only between fixed-width integers")
	}
	if err := b.loadIR(source.ID, asm.R0); err != nil {
		return err
	}
	b.normalize(asm.R0, conversion.Type)
	return b.storeIR(conversion.ID, asm.R0)
}

func (b *backend) copyBoundedBytes(source, length asm.Register, destination localStorage, maximum, destinationOffset int64, value ValueID) error {
	if maximum < 0 || maximum > maxStackBytes {
		return FormatError("string byte copy exceeds the bounded unroll limit")
	}
	for index := int64(0); index < maximum; index++ {
		offset := int64(destination.offset) + destinationOffset + index
		if offset < math.MinInt16 || offset > math.MaxInt16 {
			return FormatError("string byte copy exceeds the stack addressing range")
		}
		skip := b.valueLabelIR(value, fmt.Sprintf("string_copy_skip_%d_%d", destinationOffset, index))
		b.emit(asm.JLE.Imm(length, int32(index), skip))
		b.emit(
			asm.LoadMem(asm.R0, source, int16(index), asm.Byte),
			asm.StoreMem(asm.R10, int16(offset), asm.R0, asm.Byte),
		)
		b.mark(skip)
	}
	return nil
}

// eBPF immediate stores don't support DWord. Use a register for full-width
// descriptor and iterator state so the emitted instruction is valid.
func (b *backend) storeStringUint64(offset int16, value int32) {
	b.emit(asm.Mov.Imm(asm.R4, value), asm.StoreMem(asm.R10, offset, asm.R4, asm.DWord))
}

func (b *backend) lowerStringIndexIR(instruction *InstructionIR) error {
	if instruction == nil || instruction.Operation != IROpIndex || len(instruction.Args) != 2 || b.irFunction == nil {
		return FormatError("string index is missing from module IR")
	}
	stringValue := b.irFunction.Value(instruction.Args[0])
	indexValue := b.irFunction.Value(instruction.Args[1])
	if stringValue == nil || indexValue == nil {
		return FormatError("string index has an invalid IR operand")
	}
	if stringValue.Kind == ValConst && stringValue.Const != nil && stringValue.Const.Kind() == constant.String {
		literal := constant.StringVal(stringValue.Const)
		if offset, isConst := constantInt64ValueIR(indexValue); isConst {
			if offset < 0 || offset >= int64(len(literal)) {
				return FormatError("constant string byte index exceeds the proven backing bound")
			}
			b.emit(asm.Mov.Imm(asm.R0, int32(literal[offset])))
			b.rememberCanonical(asm.R0, instruction.Type)
			return b.storeIR(instruction.ID, asm.R0)
		}
		if len(literal) >= minRodataTableBytes {
			tableOffset, ok := b.stringLiterals[literal]
			if !ok {
				b.missingStringLiteral = true
				return nil
			}
			return b.lowerRodataTableLoadIR(instruction, tableOffset, int64(len(literal)), types.Typ[types.Uint8], indexValue)
		}
	}
	maximum, ok := boundedStringLengthIR(stringValue, b.analysis, make(map[*ValueIR]bool))
	if !ok || maximum <= 0 {
		return FormatError("string indexing requires a nonempty statically bounded string")
	}
	if err := b.loadIR(stringValue.ID, asm.R1); err != nil {
		return err
	}
	if offset, constant := constantInt64ValueIR(indexValue); constant {
		if offset < 0 || offset > math.MaxInt16 {
			return FormatError("constant string byte index exceeds the proven backing bound")
		}
		if offset >= maximum {
			if (b.analysis != nil && b.analysis.IndexValueProofsIR[instruction]) || func() bool {
				minLen, ok := check.DominatingStringLenLowerBoundIR(b.irFunction, instruction, stringValue.ID)
				return ok && minLen > offset
			}() {
				// Dynamically unreachable branch guarded by len(s) > offset while
				// static backing maxLen <= offset; emit safe zero to satisfy verifier.
				b.emit(asm.Mov.Imm(asm.R0, 0))
				return b.storeIR(instruction.ID, asm.R0)
			}
			return FormatError("constant string byte index exceeds the proven backing bound")
		}
		b.emit(asm.LoadMem(asm.R0, asm.R1, int16(offset), asm.Byte))
		return b.storeIR(instruction.ID, asm.R0)
	}
	if err := b.loadIR(indexValue.ID, asm.R2); err != nil {
		return err
	}
	done := b.valueLabelIR(instruction.ID, "string_index_done")
	if b.contract.Kind == ebpf.LSM || b.contract.Kind == ebpf.Syscall {
		oob := b.valueLabelIR(instruction.ID, "string_index_oob")
		b.emit(
			asm.JGE.Imm(asm.R2, int32(maximum), oob),
			asm.Add.Reg(asm.R1, asm.R2),
			asm.LoadMem(asm.R0, asm.R1, 0, asm.Byte),
			asm.Ja.Label(done),
		)
		b.mark(oob)
		b.emit(asm.Mov.Imm(asm.R0, 0))
		b.mark(done)
		return b.storeIR(instruction.ID, asm.R0)
	}
	for offset := int64(0); offset < maximum; offset++ {
		next := b.valueLabelIR(instruction.ID, fmt.Sprintf("string_index_next_%d", offset))
		b.emit(asm.JNE.Imm(asm.R2, int32(offset), next))
		b.emit(asm.LoadMem(asm.R0, asm.R1, int16(offset), asm.Byte), asm.Ja.Label(done))
		b.mark(next)
	}
	b.emit(asm.Mov.Imm(asm.R0, 0))
	b.mark(done)
	return b.storeIR(instruction.ID, asm.R0)
}

func (b *backend) lowerStringSlice(slice *InstructionIR) error {
	if slice == nil || slice.Operation != IROpSlice || len(slice.Args) < 3 || b.irFunction == nil {
		return FormatError("string slice is missing from module IR")
	}
	base := b.irFunction.Value(slice.Args[0])
	if base == nil || !isStringType(base.Type) {
		return FormatError("string slice has an invalid source")
	}
	lengthSlot, ok := b.stringLengthSlotsIR[slice.ID]
	if !ok {
		return FormatError("string slice has no length descriptor")
	}
	maxLen, bounded := boundedStringLengthIR(base, b.analysis, make(map[*ValueIR]bool))
	if !bounded || maxLen < 0 || maxLen > math.MaxInt16 {
		return FormatError("string slice base has no bounded backing length")
	}

	// Symmetric lowering for constant and dynamic bounds: static proof in
	// stringSliceBoundsWithAnalysis guarantees 0 <= low <= high <= len(base),
	// and the explicit upper-bound guard against both len(base) and maxLen
	// lets portable through extended BPF verifiers prove bounded pointer arithmetic.
	if err := b.loadStringLength(base, asm.R3); err != nil {
		return err
	}
	if slice.Args[1] == NoValue {
		b.emit(asm.Mov.Imm(asm.R2, 0))
	} else {
		lowVal := b.irFunction.Value(slice.Args[1])
		if lowVal == nil {
			return FormatError("string slice has an invalid low bound")
		}
		if lowConst, isConst := constantInt64ValueIR(lowVal); isConst {
			if lowConst < 0 {
				return FormatError("string slice low bound exceeds proven backing length")
			}
			if lowConst > maxLen {
				if minLen, ok := check.DominatingStringLenLowerBoundIR(b.irFunction, slice, base.ID); ok && minLen >= lowConst {
					lowConst = maxLen
				} else {
					return FormatError("string slice low bound exceeds proven backing length")
				}
			}
			b.emit(asm.LoadImm(asm.R2, lowConst, asm.DWord))
		} else {
			if err := b.loadIR(lowVal.ID, asm.R2); err != nil {
				return err
			}
			b.normalize(asm.R2, lowVal.Type)
		}
		lowNonNeg := b.valueLabelIR(slice.ID, "str_low_nonneg")
		lowInLen := b.valueLabelIR(slice.ID, "str_low_inlen")
		lowInCap := b.valueLabelIR(slice.ID, "str_low_incap")
		b.emit(
			asm.JSGE.Imm(asm.R2, 0, lowNonNeg),
			asm.Mov.Imm(asm.R2, 0),
		)
		b.mark(lowNonNeg)
		b.emit(
			asm.JLE.Reg(asm.R2, asm.R3, lowInLen),
			asm.Mov.Reg(asm.R2, asm.R3),
		)
		b.mark(lowInLen)
		b.emit(
			asm.JLE.Imm(asm.R2, int32(maxLen), lowInCap),
			asm.Mov.Imm(asm.R2, int32(maxLen)),
		)
		b.mark(lowInCap)
	}

	if err := b.loadIR(base.ID, asm.R1); err != nil {
		return err
	}
	if slice.Args[1] != NoValue {
		if lowConst, isConst := constantInt64ValueIR(b.irFunction.Value(slice.Args[1])); isConst {
			if lowConst > maxLen {
				lowConst = maxLen
			}
			if lowConst != 0 {
				b.emit(asm.Add.Imm(asm.R1, int32(lowConst)))
			}
		} else if b.contract.Kind == ebpf.LSM || b.contract.Kind == ebpf.Syscall {
			b.emit(asm.Add.Reg(asm.R1, asm.R2))
		} else {
			// Dispatch on constant offsets 0..maxLen so every path produces a
			// constant-offset stack pointer (portable verifiers reject variable-offset
			// PTR_TO_STACK arithmetic).
			offDone := b.valueLabelIR(slice.ID, "str_low_off_done")
			for offset := int64(0); offset <= maxLen; offset++ {
				next := b.valueLabelIR(slice.ID, fmt.Sprintf("str_low_off_%d", offset))
				b.emit(asm.JNE.Imm(asm.R2, int32(offset), next))
				if offset != 0 {
					b.emit(asm.Add.Imm(asm.R1, int32(offset)))
				}
				b.emit(asm.Ja.Label(offDone))
				b.mark(next)
			}
			b.mark(offDone)
		}
	}
	if err := b.storeIR(slice.ID, asm.R1); err != nil {
		return err
	}

	if slice.Args[2] == NoValue {
		b.emit(asm.Mov.Reg(asm.R0, asm.R3))
	} else {
		high := b.irFunction.Value(slice.Args[2])
		if high == nil {
			return FormatError("string slice has an invalid high bound")
		}
		if err := b.loadIR(high.ID, asm.R0); err != nil {
			return err
		}
		b.normalize(asm.R0, high.Type)
		highBelowMax := b.valueLabelIR(slice.ID, "str_high_max")
		highAboveLow := b.valueLabelIR(slice.ID, "str_high_low")
		b.emit(
			asm.JLE.Reg(asm.R0, asm.R3, highBelowMax),
			asm.Mov.Reg(asm.R0, asm.R3),
		)
		b.mark(highBelowMax)
		b.emit(
			asm.JGE.Reg(asm.R0, asm.R2, highAboveLow),
			asm.Mov.Reg(asm.R0, asm.R2),
		)
		b.mark(highAboveLow)
	}
	b.emit(
		asm.Sub.Reg(asm.R0, asm.R2),
		asm.StoreMem(asm.R10, lengthSlot, asm.R0, asm.DWord),
	)
	return nil
}

func (b *backend) lowerStringConcat(operation *InstructionIR) error {
	if operation == nil || operation.Operation != IROpBinOp || len(operation.Args) != 2 || b.irFunction == nil {
		return FormatError("string concatenation is missing from module IR")
	}
	left, right := b.irFunction.Value(operation.Args[0]), b.irFunction.Value(operation.Args[1])
	if left == nil || right == nil {
		return FormatError("string concatenation has invalid IR operands")
	}
	leftMaximum, leftOK := boundedStringLengthIR(left, b.analysis, make(map[*ValueIR]bool))
	rightMaximum, rightOK := boundedStringLengthIR(right, b.analysis, make(map[*ValueIR]bool))
	if !leftOK || !rightOK || leftMaximum > maxStackBytes-rightMaximum {
		return FormatError("string concatenation requires statically bounded operands within the stack budget")
	}
	storage, ok := b.stringStorageIR[operation.ID]
	if !ok {
		return FormatError("string concatenation has no planned backing storage")
	}
	lengthSlot, ok := b.stringLengthSlotsIR[operation.ID]
	if !ok {
		return FormatError("string concatenation has no length descriptor")
	}
	if err := b.loadIR(left.ID, asm.R1); err != nil {
		return err
	}
	if err := b.loadStringLength(left, asm.R2); err != nil {
		return err
	}
	if err := b.copyBoundedBytes(asm.R1, asm.R2, storage, leftMaximum, 0, operation.ID); err != nil {
		return err
	}
	b.emit(asm.StoreMem(asm.R10, lengthSlot, asm.R2, asm.DWord))
	if err := b.loadIR(right.ID, asm.R1); err != nil {
		return err
	}
	if err := b.loadStringLength(right, asm.R3); err != nil {
		return err
	}
	for prefix := int64(0); prefix <= leftMaximum; prefix++ {
		nextPrefix := b.valueLabelIR(operation.ID, fmt.Sprintf("concat_prefix_next_%d", prefix))
		b.emit(
			asm.LoadMem(asm.R4, asm.R10, lengthSlot, asm.DWord),
			asm.JNE.Imm(asm.R4, int32(prefix), nextPrefix),
		)
		for index := int64(0); index < rightMaximum; index++ {
			destinationOffset := int64(storage.offset) + prefix + index
			if destinationOffset < math.MinInt16 || destinationOffset > math.MaxInt16 {
				return FormatError("string concatenation exceeds the stack addressing range")
			}
			skip := b.valueLabelIR(operation.ID, fmt.Sprintf("concat_skip_%d_%d", prefix, index))
			b.emit(asm.JLE.Imm(asm.R3, int32(index), skip))
			b.emit(
				asm.LoadMem(asm.R0, asm.R1, int16(index), asm.Byte),
				asm.StoreMem(asm.R10, int16(destinationOffset), asm.R0, asm.Byte),
			)
			b.mark(skip)
		}
		b.mark(nextPrefix)
	}
	b.emit(
		asm.LoadMem(asm.R0, asm.R10, lengthSlot, asm.DWord),
		asm.Add.Reg(asm.R0, asm.R3),
		asm.StoreMem(asm.R10, lengthSlot, asm.R0, asm.DWord),
		asm.Mov.Reg(asm.R0, asm.R10),
	)
	if storage.offset != 0 {
		b.emit(asm.Add.Imm(asm.R0, int32(storage.offset)))
	}
	return b.storeIR(operation.ID, asm.R0)
}

func (b *backend) lowerStringCompare(operation *InstructionIR) error {
	if operation == nil || operation.Operation != IROpBinOp || len(operation.Args) != 2 || b.irFunction == nil {
		return FormatError("string comparison is missing from module IR")
	}
	left, right := b.irFunction.Value(operation.Args[0]), b.irFunction.Value(operation.Args[1])
	if left == nil || right == nil {
		return FormatError("string comparison has invalid IR operands")
	}
	leftMaximum, leftOK := boundedStringLengthIR(left, b.analysis, make(map[*ValueIR]bool))
	rightMaximum, rightOK := boundedStringLengthIR(right, b.analysis, make(map[*ValueIR]bool))
	if !leftOK || !rightOK {
		return FormatError("string comparison requires statically bounded operands")
	}
	less := b.valueLabelIR(operation.ID, "string_less")
	greater := b.valueLabelIR(operation.ID, "string_greater")
	equal := b.valueLabelIR(operation.ID, "string_equal")
	done := b.valueLabelIR(operation.ID, "string_compare_done")
	for index := int64(0); index < max(leftMaximum, rightMaximum); index++ {
		leftEnded := b.valueLabelIR(operation.ID, fmt.Sprintf("string_left_ended_%d", index))
		rightEnded := b.valueLabelIR(operation.ID, fmt.Sprintf("string_right_ended_%d", index))
		next := b.valueLabelIR(operation.ID, fmt.Sprintf("string_compare_next_%d", index))
		if err := b.loadStringLength(left, asm.R2); err != nil {
			return err
		}
		b.emit(asm.JLE.Imm(asm.R2, int32(index), leftEnded))
		if err := b.loadStringLength(right, asm.R3); err != nil {
			return err
		}
		b.emit(asm.JLE.Imm(asm.R3, int32(index), rightEnded))
		if err := b.loadStringByte(left, index, asm.R0); err != nil {
			return err
		}
		if err := b.loadStringByte(right, index, asm.R1); err != nil {
			return err
		}
		b.emit(asm.JLT.Reg(asm.R0, asm.R1, less), asm.JGT.Reg(asm.R0, asm.R1, greater), asm.Ja.Label(next))
		b.mark(leftEnded)
		if err := b.loadStringLength(right, asm.R3); err != nil {
			return err
		}
		b.emit(asm.JGT.Imm(asm.R3, int32(index), less), asm.Ja.Label(next))
		b.mark(rightEnded)
		b.emit(asm.Ja.Label(greater))
		b.mark(next)
	}
	if err := b.loadStringLength(left, asm.R2); err != nil {
		return err
	}
	if err := b.loadStringLength(right, asm.R3); err != nil {
		return err
	}
	b.emit(asm.JLT.Reg(asm.R2, asm.R3, less), asm.JGT.Reg(asm.R2, asm.R3, greater), asm.Ja.Label(equal))
	for _, result := range []struct {
		label    string
		category int
	}{{less, -1}, {greater, 1}, {equal, 0}} {
		b.mark(result.label)
		truth := stringComparisonResult(operation.Token, result.category)
		if truth {
			b.emit(asm.Mov.Imm(asm.R0, 1))
		} else {
			b.emit(asm.Mov.Imm(asm.R0, 0))
		}
		b.emit(asm.Ja.Label(done))
	}
	b.mark(done)
	return b.storeIR(operation.ID, asm.R0)
}

func stringComparisonResult(operator token.Token, category int) bool {
	switch operator {
	case token.EQL:
		return category == 0
	case token.NEQ:
		return category != 0
	case token.LSS:
		return category < 0
	case token.LEQ:
		return category <= 0
	case token.GTR:
		return category > 0
	case token.GEQ:
		return category >= 0
	default:
		return false
	}
}

func (b *backend) lowerStringRange(value *InstructionIR) error {
	if value == nil || value.Operation != IROpRange || b.irFunction == nil || len(value.Args) != 1 {
		return FormatError("string range is missing from module IR")
	}
	storage, ok := b.stringIteratorsIR[value]
	if !ok {
		return FormatError("string iterator has no planned state")
	}
	stringValue := b.irFunction.Value(value.Args[0])
	if stringValue == nil {
		return FormatError("string range has an invalid source")
	}
	if err := b.loadIR(stringValue.ID, asm.R0); err != nil {
		return err
	}
	b.emit(asm.StoreMem(asm.R10, storage.pointer, asm.R0, asm.DWord))
	if err := b.loadStringLength(stringValue, asm.R0); err != nil {
		return err
	}
	b.emit(asm.StoreMem(asm.R10, storage.length, asm.R0, asm.DWord))
	b.storeStringUint64(storage.position, 0)
	return nil
}

func (b *backend) lowerStringNext(next *InstructionIR) error {
	if next == nil || next.Operation != IROpNext || b.irFunction == nil || len(next.Args) != 1 {
		return FormatError("string iterator does not originate from a range expression")
	}
	iterator := b.irFunction.Value(next.Args[0])
	if iterator == nil || iterator.Def == nil || iterator.Def.Operation != IROpRange {
		return FormatError("string iterator does not originate from a range expression")
	}
	storage, ok := b.stringIteratorsIR[iterator.Def]
	if !ok {
		return FormatError("string iterator has no planned state")
	}
	var extracts [3]ValueID
	for _, candidate := range b.irFunction.Values {
		if candidate == nil || candidate.Def == nil || candidate.Def.Operation != IROpExtract || len(candidate.Def.Args) != 1 || candidate.Def.Args[0] != next.ID {
			continue
		}
		if candidate.Def.FieldIdx >= 0 && candidate.Def.FieldIdx < len(extracts) {
			extracts[candidate.Def.FieldIdx] = candidate.ID
		}
	}
	end := b.valueLabelIR(next.ID, "string_range_end")
	decoded := b.valueLabelIR(next.ID, "string_range_decoded")
	done := b.valueLabelIR(next.ID, "string_range_done")
	b.emit(
		asm.LoadMem(asm.R2, asm.R10, storage.position, asm.DWord),
		asm.LoadMem(asm.R3, asm.R10, storage.length, asm.DWord),
		asm.JGE.Reg(asm.R2, asm.R3, end),
	)
	if extracts[0] != NoValue {
		b.emit(asm.Mov.Imm(asm.R0, 1))
		if err := b.storeIR(extracts[0], asm.R0); err != nil {
			return err
		}
	}
	if extracts[1] != NoValue {
		b.emit(asm.Mov.Reg(asm.R0, asm.R2))
		if err := b.storeIR(extracts[1], asm.R0); err != nil {
			return err
		}
	}
	if err := b.decodeStringRune(storage, decoded); err != nil {
		return err
	}
	b.mark(decoded)
	if extracts[2] != NoValue {
		b.emit(asm.LoadMem(asm.R0, asm.R10, storage.rune, asm.DWord))
		if err := b.storeIR(extracts[2], asm.R0); err != nil {
			return err
		}
	}
	b.emit(
		asm.LoadMem(asm.R0, asm.R10, storage.position, asm.DWord),
		asm.LoadMem(asm.R1, asm.R10, storage.width, asm.DWord),
		asm.Add.Reg(asm.R0, asm.R1),
		asm.StoreMem(asm.R10, storage.position, asm.R0, asm.DWord),
		asm.Ja.Label(done),
	)
	b.mark(end)
	if extracts[0] != NoValue {
		b.emit(asm.Mov.Imm(asm.R0, 0))
		if err := b.storeIR(extracts[0], asm.R0); err != nil {
			return err
		}
	}
	if extracts[1] != NoValue {
		b.emit(asm.Mov.Imm(asm.R0, 0))
		if err := b.storeIR(extracts[1], asm.R0); err != nil {
			return err
		}
	}
	if extracts[2] != NoValue {
		b.emit(asm.Mov.Imm(asm.R0, 0))
		if err := b.storeIR(extracts[2], asm.R0); err != nil {
			return err
		}
	}
	b.mark(done)
	return nil
}

func (b *backend) decodeStringRune(storage stringIteratorStorage, decoded string) error {
	if storage.maxLen < 0 || storage.maxLen > maxStackBytes {
		return FormatError("UTF-8 string decoder has no verifier-bounded input length")
	}
	ready := b.newLabel("utf8_input_ready")
	for position := int64(0); position < storage.maxLen; position++ {
		next := b.newLabel(fmt.Sprintf("utf8_position_%d_next", position))
		b.emit(asm.LoadMem(asm.R2, asm.R10, storage.position, asm.DWord), asm.JNE.Imm(asm.R2, int32(position), next))
		for _, offset := range []int16{storage.byte0, storage.byte1, storage.byte2, storage.byte3} {
			b.storeStringUint64(offset, 0xff)
		}
		b.emit(
			asm.LoadMem(asm.R4, asm.R10, storage.pointer, asm.DWord),
			asm.Add.Imm(asm.R4, int32(position)),
			asm.LoadMem(asm.R0, asm.R4, 0, asm.Byte),
			asm.StoreMem(asm.R10, storage.byte0, asm.R0, asm.DWord),
		)
		for delta, destination := range []int16{storage.byte1, storage.byte2, storage.byte3} {
			absolute := position + int64(delta) + 1
			skip := b.newLabel(fmt.Sprintf("utf8_position_%d_byte_%d_missing", position, delta+1))
			b.emit(
				asm.LoadMem(asm.R2, asm.R10, storage.length, asm.DWord),
				asm.JLE.Imm(asm.R2, int32(absolute), skip),
				asm.LoadMem(asm.R4, asm.R10, storage.pointer, asm.DWord),
				asm.Add.Imm(asm.R4, int32(absolute)),
				asm.LoadMem(asm.R0, asm.R4, 0, asm.Byte),
				asm.StoreMem(asm.R10, destination, asm.R0, asm.DWord),
			)
			b.mark(skip)
		}
		b.emit(asm.Ja.Label(ready))
		b.mark(next)
	}
	// The caller's position < length check makes this path unreachable for a
	// valid iterator. Keep a defined replacement rune if the proof is violated.
	b.storeStringUint64(storage.rune, 0xfffd)
	b.storeStringUint64(storage.width, 1)
	b.emit(asm.Ja.Label(decoded))
	b.mark(ready)

	invalid := b.newLabel("utf8_invalid")
	decodeDone := b.newLabel("utf8_decode_done")
	decodeASCII := b.newLabel("utf8_ascii")
	decodeTwo := b.newLabel("utf8_two_byte")
	decodeThree := b.newLabel("utf8_three_byte")
	decodeFour := b.newLabel("utf8_four_byte")
	b.storeStringUint64(storage.rune, 0xfffd)
	b.storeStringUint64(storage.width, 1)
	b.emit(
		asm.LoadMem(asm.R0, asm.R10, storage.byte0, asm.DWord),
		asm.JLT.Imm(asm.R0, 0x80, decodeASCII),
		asm.JLT.Imm(asm.R0, 0xc2, invalid),
		asm.JLE.Imm(asm.R0, 0xdf, decodeTwo),
		asm.JLT.Imm(asm.R0, 0xe0, invalid),
		asm.JLE.Imm(asm.R0, 0xef, decodeThree),
		asm.JLT.Imm(asm.R0, 0xf0, invalid),
		asm.JLE.Imm(asm.R0, 0xf4, decodeFour),
		asm.Ja.Label(invalid),
	)

	b.mark(decodeASCII)
	b.emit(
		asm.StoreMem(asm.R10, storage.rune, asm.R0, asm.DWord),
		asm.Ja.Label(decodeDone),
	)

	b.mark(decodeTwo)
	b.emit(asm.LoadMem(asm.R1, asm.R10, storage.byte1, asm.DWord), asm.JLT.Imm(asm.R1, 0x80, invalid), asm.JGT.Imm(asm.R1, 0xbf, invalid))
	b.emit(
		asm.And.Imm(asm.R0, 0x1f),
		asm.LSh.Imm(asm.R0, 6),
		asm.And.Imm(asm.R1, 0x3f),
		asm.Or.Reg(asm.R0, asm.R1),
		asm.StoreMem(asm.R10, storage.rune, asm.R0, asm.DWord),
	)
	b.storeStringUint64(storage.width, 2)
	b.emit(asm.Ja.Label(decodeDone))

	b.mark(decodeThree)
	b.emit(asm.LoadMem(asm.R1, asm.R10, storage.byte1, asm.DWord), asm.JLT.Imm(asm.R1, 0x80, invalid), asm.JGT.Imm(asm.R1, 0xbf, invalid))
	validThreeLead := b.newLabel("utf8_three_lead_valid")
	b.emit(
		asm.JNE.Imm(asm.R0, 0xe0, validThreeLead),
		asm.JLT.Imm(asm.R1, 0xa0, invalid),
		asm.Ja.Label(validThreeLead),
	)
	b.mark(validThreeLead)
	validThreeTail := b.newLabel("utf8_three_tail_valid")
	b.emit(
		asm.JNE.Imm(asm.R0, 0xed, validThreeTail),
		asm.JGE.Imm(asm.R1, 0xa0, invalid),
		asm.Ja.Label(validThreeTail),
	)
	b.mark(validThreeTail)
	b.emit(asm.LoadMem(asm.R2, asm.R10, storage.byte2, asm.DWord), asm.JLT.Imm(asm.R2, 0x80, invalid), asm.JGT.Imm(asm.R2, 0xbf, invalid))
	b.emit(
		asm.And.Imm(asm.R0, 0x0f),
		asm.LSh.Imm(asm.R0, 12),
		asm.And.Imm(asm.R1, 0x3f),
		asm.LSh.Imm(asm.R1, 6),
		asm.Or.Reg(asm.R0, asm.R1),
		asm.And.Imm(asm.R2, 0x3f),
		asm.Or.Reg(asm.R0, asm.R2),
		asm.StoreMem(asm.R10, storage.rune, asm.R0, asm.DWord),
	)
	b.storeStringUint64(storage.width, 3)
	b.emit(asm.Ja.Label(decodeDone))

	b.mark(decodeFour)
	b.emit(asm.LoadMem(asm.R1, asm.R10, storage.byte1, asm.DWord), asm.JLT.Imm(asm.R1, 0x80, invalid), asm.JGT.Imm(asm.R1, 0xbf, invalid))
	validFourLead := b.newLabel("utf8_four_lead_valid")
	b.emit(
		asm.JNE.Imm(asm.R0, 0xf0, validFourLead),
		asm.JLT.Imm(asm.R1, 0x90, invalid),
		asm.Ja.Label(validFourLead),
	)
	b.mark(validFourLead)
	validFourTail := b.newLabel("utf8_four_tail_valid")
	b.emit(
		asm.JNE.Imm(asm.R0, 0xf4, validFourTail),
		asm.JGT.Imm(asm.R1, 0x8f, invalid),
		asm.Ja.Label(validFourTail),
	)
	b.mark(validFourTail)
	b.emit(asm.LoadMem(asm.R2, asm.R10, storage.byte2, asm.DWord), asm.JLT.Imm(asm.R2, 0x80, invalid), asm.JGT.Imm(asm.R2, 0xbf, invalid))
	b.emit(asm.LoadMem(asm.R3, asm.R10, storage.byte3, asm.DWord), asm.JLT.Imm(asm.R3, 0x80, invalid), asm.JGT.Imm(asm.R3, 0xbf, invalid))
	b.emit(
		asm.And.Imm(asm.R0, 0x07),
		asm.LSh.Imm(asm.R0, 18),
		asm.And.Imm(asm.R1, 0x3f),
		asm.LSh.Imm(asm.R1, 12),
		asm.Or.Reg(asm.R0, asm.R1),
		asm.And.Imm(asm.R2, 0x3f),
		asm.LSh.Imm(asm.R2, 6),
		asm.Or.Reg(asm.R0, asm.R2),
		asm.And.Imm(asm.R3, 0x3f),
		asm.Or.Reg(asm.R0, asm.R3),
		asm.StoreMem(asm.R10, storage.rune, asm.R0, asm.DWord),
	)
	b.storeStringUint64(storage.width, 4)
	b.emit(asm.Ja.Label(decodeDone))

	b.mark(invalid)
	b.emit(asm.Ja.Label(decodeDone))
	b.mark(decodeDone)
	b.emit(asm.Ja.Label(decoded))
	return nil
}

func (b *backend) lowerRuneToString(conversion *InstructionIR, storage localStorage) error {
	if conversion == nil || len(conversion.Args) != 1 || b.irFunction == nil {
		return FormatError("rune conversion is missing from module IR")
	}
	source := b.irFunction.Value(conversion.Args[0])
	if source == nil {
		return FormatError("rune conversion has an invalid source")
	}
	if storage.size < 4 {
		return FormatError("rune conversion requires four bytes of planned backing")
	}
	lengthOffset, ok := b.stringLengthSlotsIR[conversion.ID]
	if !ok {
		return FormatError("rune conversion has no runtime string length descriptor")
	}
	if err := b.loadIR(source.ID, asm.R0); err != nil {
		return err
	}
	b.normalize(asm.R0, source.Type)
	invalid := b.newLabel("rune_invalid")
	encodeOne := b.newLabel("rune_utf8_one")
	encodeTwo := b.newLabel("rune_utf8_two")
	encodeThree := b.newLabel("rune_utf8_three")
	encodeFour := b.newLabel("rune_utf8_four")
	done := b.newLabel("rune_utf8_done")
	if isSigned(source.Type) {
		b.emit(asm.JSLT.Imm(asm.R0, 0, invalid))
	}
	b.emit(
		asm.JGT.Imm(asm.R0, 0x10ffff, invalid),
	)
	validScalar := b.newLabel("rune_valid_scalar")
	b.emit(asm.JLT.Imm(asm.R0, 0xd800, validScalar), asm.JLE.Imm(asm.R0, 0xdfff, invalid))
	b.mark(validScalar)
	b.emit(
		asm.JLT.Imm(asm.R0, 0x80, encodeOne),
		asm.JLT.Imm(asm.R0, 0x800, encodeTwo),
		asm.JLT.Imm(asm.R0, 0x10000, encodeThree),
		asm.Ja.Label(encodeFour),
	)
	b.mark(invalid)
	b.emit(asm.Mov.Imm(asm.R0, 0xfffd), asm.Ja.Label(encodeThree))

	base := func() {
		b.emit(asm.Mov.Reg(asm.R1, asm.R10))
		if storage.offset != 0 {
			b.emit(asm.Add.Imm(asm.R1, int32(storage.offset)))
		}
	}
	storeLength := func(length int32) {
		b.storeStringUint64(lengthOffset, length)
		b.emit(asm.Ja.Label(done))
	}
	b.mark(encodeOne)
	base()
	b.emit(asm.StoreMem(asm.R1, 0, asm.R0, asm.Byte))
	storeLength(1)
	b.mark(encodeTwo)
	base()
	b.emit(
		asm.Mov.Reg(asm.R2, asm.R0),
		asm.RSh.Imm(asm.R2, 6),
		asm.Or.Imm(asm.R2, 0xc0),
		asm.StoreMem(asm.R1, 0, asm.R2, asm.Byte),
		asm.And.Imm(asm.R0, 0x3f),
		asm.Or.Imm(asm.R0, 0x80),
		asm.StoreMem(asm.R1, 1, asm.R0, asm.Byte),
	)
	storeLength(2)
	b.mark(encodeThree)
	base()
	b.emit(
		asm.Mov.Reg(asm.R2, asm.R0),
		asm.RSh.Imm(asm.R2, 12),
		asm.Or.Imm(asm.R2, 0xe0),
		asm.StoreMem(asm.R1, 0, asm.R2, asm.Byte),
		asm.Mov.Reg(asm.R2, asm.R0),
		asm.RSh.Imm(asm.R2, 6),
		asm.And.Imm(asm.R2, 0x3f),
		asm.Or.Imm(asm.R2, 0x80),
		asm.StoreMem(asm.R1, 1, asm.R2, asm.Byte),
		asm.And.Imm(asm.R0, 0x3f),
		asm.Or.Imm(asm.R0, 0x80),
		asm.StoreMem(asm.R1, 2, asm.R0, asm.Byte),
	)
	storeLength(3)
	b.mark(encodeFour)
	base()
	b.emit(
		asm.Mov.Reg(asm.R2, asm.R0),
		asm.RSh.Imm(asm.R2, 18),
		asm.Or.Imm(asm.R2, 0xf0),
		asm.StoreMem(asm.R1, 0, asm.R2, asm.Byte),
		asm.Mov.Reg(asm.R2, asm.R0),
		asm.RSh.Imm(asm.R2, 12),
		asm.And.Imm(asm.R2, 0x3f),
		asm.Or.Imm(asm.R2, 0x80),
		asm.StoreMem(asm.R1, 1, asm.R2, asm.Byte),
		asm.Mov.Reg(asm.R2, asm.R0),
		asm.RSh.Imm(asm.R2, 6),
		asm.And.Imm(asm.R2, 0x3f),
		asm.Or.Imm(asm.R2, 0x80),
		asm.StoreMem(asm.R1, 2, asm.R2, asm.Byte),
		asm.And.Imm(asm.R0, 0x3f),
		asm.Or.Imm(asm.R0, 0x80),
		asm.StoreMem(asm.R1, 3, asm.R0, asm.Byte),
	)
	storeLength(4)
	b.mark(done)
	b.emit(asm.Mov.Reg(asm.R0, asm.R10))
	if storage.offset != 0 {
		b.emit(asm.Add.Imm(asm.R0, int32(storage.offset)))
	}
	return b.storeIR(conversion.ID, asm.R0)
}

func (b *backend) storeStringDescriptor(value ValueID, storage localStorage, pointer, length asm.Register) error {
	b.emit(asm.Mov.Reg(pointer, asm.R10))
	if storage.offset != 0 {
		b.emit(asm.Add.Imm(pointer, int32(storage.offset)))
	}
	if err := b.storeIR(value, pointer); err != nil {
		return err
	}
	if offset, ok := b.stringLengthSlotsIR[value]; ok {
		b.emit(asm.StoreMem(asm.R10, offset, length, asm.DWord))
	}
	return nil
}

func isByteType(typ types.Type) bool {
	basic, ok := types.Unalias(typ).Underlying().(*types.Basic)
	return ok && basic.Kind() == types.Uint8
}

// StringValue is the compiler's semantic view of one Go string. Data names
// the backing storage and Length is measured in bytes, as required by Go.
// MaxLen is a compile-time resource bound; it is never substituted for the
// runtime length.
type StringValue struct {
	Data      MemoryRef
	Length    integerRange
	MaxLen    uint32
	Immutable bool
}

func isStringType(typ types.Type) bool {
	basic, ok := types.Unalias(typ).Underlying().(*types.Basic)
	return ok && (basic.Kind() == types.String || basic.Kind() == types.UntypedString)
}

// boundedStringLengthIR derives a fixed byte bound from the canonical value
// boundedStringLengthIR returns the maximum runtime byte length of a string
// value when it can be proved statically from constants, slices, calls, and
// the IR-keyed parameter bounds computed by package analysis.
type stringLowerer struct{}

func (l *stringLowerer) reservedRegs(_ *FunctionIR) []asm.Register { return nil }

func (l *stringLowerer) reserveStack(_ *backend) error { return nil }

func (l *stringLowerer) lower(_ *backend, _ *BlockIR, _ *InstructionIR) (bool, error) {
	return false, nil
}

const (
	minRodataTableBytes = 16
)

type localRodataArray struct {
	offset   uint32
	length   int64
	stride   int64
	elemType types.Type
}

type localRodataPlan struct {
	omitted     map[*InstructionIR]bool
	readAddrs   map[*InstructionIR]localRodataArray
	readIndices map[*InstructionIR]localRodataArray
}

// planLocalRodataArraysIR promotes function-local constant-initialized scalar
// arrays ([N]T with N*sizeof(T) >= 16) that are proven immutable into the
// unified .rodata section, omitting stack allocation and init stores.
func planLocalRodataArraysIR(module *ModuleIR, byteOrder binary.ByteOrder, rodata *rodataBuilder) (*localRodataPlan, error) {
	plan := &localRodataPlan{
		omitted:     make(map[*InstructionIR]bool),
		readAddrs:   make(map[*InstructionIR]localRodataArray),
		readIndices: make(map[*InstructionIR]localRodataArray),
	}
	if module == nil || rodata == nil {
		return plan, nil
	}
	for _, fn := range module.Functions {
		if fn == nil {
			continue
		}
		for _, blk := range fn.Blocks {
			for _, inst := range blk.Instructions {
				if inst == nil || inst.Operation != IROpAlloc {
					continue
				}
				ptrType, ok := types.Unalias(inst.Type).Underlying().(*types.Pointer)
				if !ok {
					continue
				}
				arrType, ok := types.Unalias(ptrType.Elem()).Underlying().(*types.Array)
				if !ok || arrType.Len() <= 0 {
					continue
				}
				elemSize, ok := rodataScalarElementSize(arrType.Elem())
				if !ok {
					continue
				}
				totalBytes := arrType.Len() * int64(elemSize)
				if totalBytes < minRodataTableBytes || totalBytes > maxRodataBlobBytes {
					continue
				}
				allocVal := fn.Value(inst.ID)
				if allocVal == nil || len(allocVal.Users) == 0 {
					continue
				}

				values := make([]int64, arrType.Len())
				written := make([]bool, arrType.Len())
				var initBlock *BlockIR
				var zeroStores []*InstructionIR
				var initInstrs []*InstructionIR
				var readInstrs []*InstructionIR
				var readIndexInstrs []*InstructionIR
				var readPoints []*InstructionIR
				var omittedExtra []*InstructionIR
				eligible := true

				// collectPureArrayReads validates that every user of targetAlloc
				// (other than skipStore) is a pure element read, appending read
				// instructions and read points.
				collectPureArrayReads := func(targetAlloc, skipStore *InstructionIR) bool {
					targetVal := fn.Value(targetAlloc.ID)
					if targetVal == nil {
						return false
					}
					for _, tu := range targetVal.Users {
						if tu == nil {
							return false
						}
						if tu == skipStore {
							continue
						}
						if tu.Operation == IROpUnOp && tu.Token == token.MUL && len(tu.Args) == 1 && tu.Args[0] == targetAlloc.ID {
							lv := fn.Value(tu.ID)
							if lv == nil || len(lv.Users) == 0 {
								return false
							}
							for _, lu := range lv.Users {
								if lu == nil || lu.Operation != IROpIndex || len(lu.Args) != 2 || lu.Args[0] != tu.ID {
									return false
								}
								readIndexInstrs = append(readIndexInstrs, lu)
							}
							readPoints = append(readPoints, tu)
							omittedExtra = append(omittedExtra, tu)
							continue
						}
						if tu.Operation != IROpIndexAddr || len(tu.Args) != 2 || tu.Args[0] != targetAlloc.ID {
							return false
						}
						av := fn.Value(tu.ID)
						if av == nil || len(av.Users) == 0 {
							return false
						}
						for _, au := range av.Users {
							if au == nil || au.Operation != IROpUnOp || au.Token != token.MUL ||
								len(au.Args) != 1 || au.Args[0] != tu.ID {
								return false
							}
							readPoints = append(readPoints, au)
						}
						readPoints = append(readPoints, tu)
						readInstrs = append(readInstrs, tu)
					}
					return true
				}

				for _, user := range allocVal.Users {
					if user == nil {
						eligible = false
						break
					}
					// Pattern 0: zero-initialization store (*alloc = [N]T{}) emitted by
					// go/ssa for composite literals in non-entry blocks.
					if user.Operation == IROpStore && len(user.Args) == 2 && user.Args[0] == inst.ID {
						val := fn.Value(user.Args[1])
						if val == nil || !val.IsConst() || val.Const != nil || user.Block == nil {
							eligible = false
							break
						}
						if initBlock == nil {
							initBlock = user.Block
						} else if initBlock != user.Block {
							eligible = false
							break
						}
						zeroStores = append(zeroStores, user)
						initInstrs = append(initInstrs, user)
						continue
					}
					// Pattern 1: value load (*alloc) used by IROpIndex(val, idx)
					// and/or copied into an immutable local var via IROpStore(destAlloc, val).
					if user.Operation == IROpUnOp && user.Token == token.MUL && len(user.Args) == 1 && user.Args[0] == inst.ID {
						loadVal := fn.Value(user.ID)
						if loadVal == nil || len(loadVal.Users) == 0 {
							eligible = false
							break
						}
						for _, loadUser := range loadVal.Users {
							if loadUser == nil {
								eligible = false
								break
							}
							if loadUser.Operation == IROpIndex && len(loadUser.Args) == 2 && loadUser.Args[0] == user.ID {
								readIndexInstrs = append(readIndexInstrs, loadUser)
								readPoints = append(readPoints, user)
								continue
							}
							if loadUser.Operation == IROpStore && len(loadUser.Args) == 2 && loadUser.Args[1] == user.ID {
								destVal := fn.Value(loadUser.Args[0])
								if destVal == nil || destVal.Def == nil || destVal.Def.Operation != IROpAlloc ||
									destVal.Def == inst || !types.Identical(types.Unalias(destVal.Type), types.Unalias(inst.Type)) {
									eligible = false
									break
								}
								if !collectPureArrayReads(destVal.Def, loadUser) {
									eligible = false
									break
								}
								if initBlock != nil && loadUser.Block != initBlock && !initBlock.Dominates(loadUser.Block) {
									eligible = false
									break
								}
								readPoints = append(readPoints, user)
								omittedExtra = append(omittedExtra, destVal.Def, loadUser)
								continue
							}
							eligible = false
							break
						}
						if !eligible {
							break
						}
						omittedExtra = append(omittedExtra, user)
						continue
					}
					// Pattern 2: IndexAddr(alloc, idx) for init store or pure element load.
					if user.Operation != IROpIndexAddr || len(user.Args) != 2 || user.Args[0] != inst.ID {
						eligible = false
						break
					}
					addrVal := fn.Value(user.ID)
					if addrVal == nil || len(addrVal.Users) == 0 {
						eligible = false
						break
					}
					// Check if this IndexAddr is an init store: single store of
					// a compile-time constant at a constant index in one init block.
					if len(addrVal.Users) == 1 && addrVal.Users[0] != nil &&
						addrVal.Users[0].Operation == IROpStore && len(addrVal.Users[0].Args) == 2 &&
						addrVal.Users[0].Args[0] == user.ID {
						store := addrVal.Users[0]
						if user.Block == nil || store.Block != user.Block {
							eligible = false
							break
						}
						if initBlock == nil {
							initBlock = store.Block
						} else if initBlock != store.Block {
							eligible = false
							break
						}
						idx, idxConst := constantInt64IR(fn, user.Args[1])
						val, valConst := constantInt64IR(fn, store.Args[1])
						if !idxConst || !valConst || idx < 0 || idx >= arrType.Len() || written[idx] {
							eligible = false
							break
						}
						written[idx] = true
						values[idx] = val
						initInstrs = append(initInstrs, user, store)
						continue
					}
					// Otherwise every user of this IndexAddr MUST be a pure load.
					for _, addrUser := range addrVal.Users {
						if addrUser == nil || addrUser.Operation != IROpUnOp || addrUser.Token != token.MUL ||
							len(addrUser.Args) != 1 || addrUser.Args[0] != user.ID {
							eligible = false
							break
						}
						readPoints = append(readPoints, addrUser)
					}
					if !eligible {
						break
					}
					readPoints = append(readPoints, user)
					readInstrs = append(readInstrs, user)
				}
				if !eligible || (len(readInstrs) == 0 && len(readIndexInstrs) == 0) {
					continue
				}
				// Verify every init store strictly precedes every read:
				// initBlock must dominate every read's block, and within
				// initBlock all init stores must precede all reads.
				if initBlock != nil {
					initPos := make(map[*InstructionIR]int, len(initBlock.Instructions))
					for pos, bi := range initBlock.Instructions {
						initPos[bi] = pos
					}
					maxZeroPos := -1
					for _, zs := range zeroStores {
						if p, ok := initPos[zs]; ok && p > maxZeroPos {
							maxZeroPos = p
						}
					}
					maxInitPos := -1
					minElemInitPos := math.MaxInt
					for _, initInst := range initInstrs {
						p, ok := initPos[initInst]
						if !ok {
							continue
						}
						if p > maxInitPos {
							maxInitPos = p
						}
						isZero := false
						for _, zs := range zeroStores {
							if zs == initInst {
								isZero = true
								break
							}
						}
						if !isZero && p < minElemInitPos {
							minElemInitPos = p
						}
					}
					if maxZeroPos >= 0 && minElemInitPos <= maxZeroPos {
						eligible = false
					}
					for _, rp := range readPoints {
						if rp == nil || rp.Block == nil {
							eligible = false
							break
						}
						if rp.Block == initBlock {
							if p, ok := initPos[rp]; !ok || p <= maxInitPos {
								eligible = false
								break
							}
						} else if !initBlock.Dominates(rp.Block) {
							eligible = false
							break
						}
					}
					if !eligible {
						continue
					}
				}
				raw, align, ok := serializeRodataScalarArray(arrType.Elem(), values, byteOrder)
				if !ok {
					continue
				}
				offset, err := rodata.Intern(align, raw)
				if err != nil {
					return nil, err
				}
				plan.omitted[inst] = true
				for _, initInst := range initInstrs {
					plan.omitted[initInst] = true
				}
				for _, extraInst := range omittedExtra {
					plan.omitted[extraInst] = true
				}
				entry := localRodataArray{
					offset:   offset,
					length:   arrType.Len(),
					stride:   int64(elemSize),
					elemType: arrType.Elem(),
				}
				for _, readAddr := range readInstrs {
					plan.readAddrs[readAddr] = entry
				}
				for _, readIdx := range readIndexInstrs {
					plan.readIndices[readIdx] = entry
				}
			}
		}
	}
	return plan, nil
}

// globalRodataArrayForIndexAddr returns the .rodata table metadata if address
// indexes a package-level immutable scalar array stored in .rodata (size >= 16)
// and every user of address is a direct load (IROpUnOp MUL).
func (b *backend) globalRodataArrayForIndexAddr(address *InstructionIR) (localRodataArray, bool) {
	if b == nil || b.globals == nil || b.irFunction == nil || address == nil ||
		address.Operation != IROpIndexAddr || len(address.Args) != 2 {
		return localRodataArray{}, false
	}
	base := b.irFunction.Value(address.Args[0])
	if base == nil || base.Kind != ValGlobal || base.Global == nil {
		return localRodataArray{}, false
	}
	loc, found := b.globals.Address(base.Global)
	if !found || loc.Section != ".rodata" || loc.Offset < 0 || loc.Offset > math.MaxUint32 {
		return localRodataArray{}, false
	}
	ptrType, ok := types.Unalias(base.Type).Underlying().(*types.Pointer)
	if !ok {
		return localRodataArray{}, false
	}
	arrType, ok := types.Unalias(ptrType.Elem()).Underlying().(*types.Array)
	if !ok || arrType.Len() <= 0 {
		return localRodataArray{}, false
	}
	elemSize, ok := rodataScalarElementSize(arrType.Elem())
	if !ok || arrType.Len()*int64(elemSize) < minRodataTableBytes {
		return localRodataArray{}, false
	}
	if !allUsersAreDirectLoad(b.irFunction, address.ID) {
		return localRodataArray{}, false
	}
	return localRodataArray{
		offset:   uint32(loc.Offset),
		length:   arrType.Len(),
		stride:   int64(elemSize),
		elemType: arrType.Elem(),
	}, true
}

func allUsersAreDirectLoad(fn *FunctionIR, id ValueID) bool {
	val := fn.Value(id)
	if val == nil || len(val.Users) == 0 {
		return false
	}
	for _, u := range val.Users {
		if u == nil || u.Operation != IROpUnOp || u.Token != token.MUL || len(u.Args) != 1 || u.Args[0] != id {
			return false
		}
	}
	return true
}

func (b *backend) emitRodataAddr(dst asm.Register, offset int64) {
	b.emit(asm.Instruction{
		OpCode:   asm.LoadImmOp(asm.DWord),
		Dst:      dst,
		Src:      asm.PseudoMapValue,
		Constant: offset,
	}.WithReference(".rodata"))
}

func (b *backend) lowerRodataStringMapLookupIR(lookup *InstructionIR, info rodataStringMapInfo) error {
	if lookup == nil || len(lookup.Args) != 2 || b.irFunction == nil {
		return FormatError("rodata string map lookup has invalid IR operands")
	}
	key := b.irFunction.Value(lookup.Args[1])
	if key == nil {
		return FormatError("rodata string map lookup key is missing")
	}
	maxKeyLen, hasMax := boundedStringLengthIR(key, b.analysis, make(map[*ValueIR]bool))

	valueResult, okResult := goMapLookupResults(lookup)
	b.emit(asm.Mov.Imm(asm.R0, 0))
	if valueResult != NoValue {
		if err := b.storeIR(valueResult, asm.R0); err != nil {
			return err
		}
		if isStringType(info.ValType) {
			if lenSlot, hasLen := b.stringLengthSlotsIR[valueResult]; hasLen {
				b.emit(asm.StoreMem(asm.R10, lenSlot, asm.R0, asm.DWord))
			}
		}
	}
	if okResult != NoValue {
		if err := b.storeIR(okResult, asm.R0); err != nil {
			return err
		}
	}

	byLen := make(map[int][]rodataStringMapEntry)
	var lengths []int
	for _, entry := range info.Entries {
		n := len(entry.Key)
		if hasMax && int64(n) > maxKeyLen {
			continue
		}
		if _, exists := byLen[n]; !exists {
			lengths = append(lengths, n)
		}
		byLen[n] = append(byLen[n], entry)
	}
	if len(lengths) == 0 {
		return nil
	}
	sort.Ints(lengths)

	done := b.valueLabelIR(lookup.ID, "rodata_strmap_done")
	for _, length := range lengths {
		nextLen := b.valueLabelIR(lookup.ID, fmt.Sprintf("rodata_strmap_len_%d", length))
		if err := b.loadStringLength(key, asm.R3); err != nil {
			return err
		}
		b.emit(asm.JNE.Imm(asm.R3, int32(length), nextLen))
		entries := byLen[length]
		for idx, entry := range entries {
			nextEntry := b.valueLabelIR(lookup.ID, fmt.Sprintf("rodata_strmap_l%d_e%d", length, idx))
			for byteIdx := 0; byteIdx < length; byteIdx++ {
				if err := b.loadStringByte(key, int64(byteIdx), asm.R0); err != nil {
					return err
				}
				b.emit(asm.JNE.Imm(asm.R0, int32(entry.Key[byteIdx]), nextEntry))
			}
			if isStringType(info.ValType) {
				b.emitRodataAddr(asm.R0, entry.StrOffset)
				if valueResult != NoValue {
					if err := b.storeIR(valueResult, asm.R0); err != nil {
						return err
					}
					if lenSlot, hasLen := b.stringLengthSlotsIR[valueResult]; hasLen {
						b.emit(asm.LoadImm(asm.R1, int64(len(entry.StrValue)), asm.DWord))
						b.emit(asm.StoreMem(asm.R10, lenSlot, asm.R1, asm.DWord))
					}
				}
			} else {
				raw := int64(entry.Value)
				if raw == int64(int32(raw)) {
					b.emit(asm.Mov.Imm(asm.R0, int32(raw)))
				} else {
					b.emit(asm.LoadImm(asm.R0, raw, asm.DWord))
				}
				b.normalize(asm.R0, info.ValType)
				if valueResult != NoValue {
					if err := b.storeIR(valueResult, asm.R0); err != nil {
						return err
					}
				}
			}
			if okResult != NoValue {
				b.emit(asm.Mov.Imm(asm.R0, 1))
				if err := b.storeIR(okResult, asm.R0); err != nil {
					return err
				}
			}
			b.emit(asm.Ja.Label(done))
			b.mark(nextEntry)
		}
		b.emit(asm.Ja.Label(done))
		b.mark(nextLen)
	}
	b.mark(done)
	return nil
}

// rodataSliceScalarForIndexAddr returns .rodata table metadata when address
// indexes a read-only package-level scalar slice stored in .rodata and every
// user of address is a direct load (IROpUnOp MUL).
func (b *backend) rodataSliceScalarForIndexAddr(address *InstructionIR) (localRodataArray, bool) {
	if b == nil || b.globals == nil || b.irFunction == nil || address == nil ||
		address.Operation != IROpIndexAddr || len(address.Args) != 2 {
		return localRodataArray{}, false
	}
	base := b.irFunction.Value(address.Args[0])
	_, info, ok := rodataSliceGlobalForValueIR(b.irFunction, base, b.globals)
	if !ok || info.Offset < 0 || info.Offset > math.MaxUint32 {
		return localRodataArray{}, false
	}
	elemSize, ok := rodataScalarElementSize(info.ElemType)
	if !ok || !allUsersAreDirectLoad(b.irFunction, address.ID) {
		return localRodataArray{}, false
	}
	return localRodataArray{
		offset:   uint32(info.Offset),
		length:   info.Length,
		stride:   int64(elemSize),
		elemType: info.ElemType,
	}, true
}

// lowerRodataSliceIndexAddrIR computes &tbl[idx] for a read-only .rodata slice
// of aggregate elements (such as []struct), emitting a verifier-safe bounded
// BPF_PSEUDO_MAP_VALUE pointer into address's slot.
func (b *backend) lowerRodataSliceIndexAddrIR(address *InstructionIR, info rodataSliceInfo) error {
	if address == nil || len(address.Args) != 2 || info.Stride <= 0 {
		return FormatError("rodata slice index address has invalid metadata")
	}
	if info.Length <= 0 {
		// Unreachable dead-branch index into an empty .rodata slice.
		b.emit(asm.Mov.Imm(asm.R0, 0))
		return b.storeIR(address.ID, asm.R0)
	}
	idxVal := b.irFunction.Value(address.Args[1])
	if idxVal == nil {
		return FormatError("rodata slice index has no IR operand")
	}
	rIdx, rPtr := asm.R2, asm.R1
	if err := b.loadIR(idxVal.ID, rIdx); err != nil {
		return err
	}
	b.normalize(rIdx, idxVal.Type)
	if info.Length > 0 && (info.Length&(info.Length-1)) == 0 && b.indexProvenInRodataRange(address, idxVal, info.Length) {
		b.emit(asm.And.Imm(rIdx, int32(info.Length-1)))
	} else {
		oobLabel := b.valueLabelIR(address.ID, "rodata_slice_oob")
		doneLabel := b.valueLabelIR(address.ID, "rodata_slice_ok")
		b.emit(asm.JGE.Imm(rIdx, int32(info.Length), oobLabel))
		b.emit(asm.Ja.Label(doneLabel))
		b.emit(asm.Mov.Imm(rIdx, 0).WithSymbol(oobLabel))
		b.emit(asm.Mov.Reg(rIdx, rIdx).WithSymbol(doneLabel))
	}
	if info.Stride > 1 {
		if info.Stride&(info.Stride-1) == 0 {
			shift := int32(0)
			for s := info.Stride; s > 1; s >>= 1 {
				shift++
			}
			b.emit(asm.LSh.Imm(rIdx, shift))
		} else {
			b.emit(asm.Mul.Imm(rIdx, int32(info.Stride)))
		}
	}
	b.emitRodataAddr(rPtr, info.Offset)
	b.emit(asm.Add.Reg(rPtr, rIdx))
	return b.storeIR(address.ID, rPtr)
}

func rodataElementShift(stride int64) int32 {
	switch stride {
	case 2:
		return 1
	case 4:
		return 2
	case 8:
		return 3
	default:
		return 0
	}
}

// indexProvenInRodataRange reports whether indexValue is statically proven to
// satisfy 0 <= idx < length based on its Go type width or range analysis.
func (b *backend) indexProvenInRodataRange(instruction *InstructionIR, indexValue *ValueIR, length int64) bool {
	if indexValue == nil || length <= 0 {
		return false
	}
	if !isSigned(indexValue.Type) {
		width := scalarWidth(indexValue.Type)
		if width > 0 && width < 63 && (int64(1)<<width) <= length {
			return true
		}
	}
	if b.analysis != nil {
		rng := b.analysis.RangeBeforeIR(instruction, indexValue.ID)
		if rng.IsNonNeg() && rng.IsInt64() && rng.Max < length {
			return true
		}
	}
	return false
}

// lowerRodataTableLoadIR lowers a lookup into a frozen .rodata table using
// BPF_PSEUDO_MAP_VALUE with consecutive LD_IMM64 + ADD64_REG + LDX so Linux
// portable verifiers prove bounded map-value dereferences in O(1) instructions.
func (b *backend) lowerRodataTableLoadIR(instruction *InstructionIR, tableOffset uint32, length int64, elemType types.Type, indexValue *ValueIR) error {
	if instruction == nil || indexValue == nil || length <= 0 || length > math.MaxInt32 {
		return FormatError("rodata table load has invalid operands")
	}
	elemSize, ok := rodataScalarElementSize(elemType)
	if !ok {
		return FormatError("rodata table element type %s is not a supported scalar integer", elemType)
	}
	stride := int64(elemSize)
	loadSize := b.scalarSize(elemType)

	// Compile-time constant index: direct offset load with zero arithmetic.
	if constIdx, isConst := constantInt64ValueIR(indexValue); isConst {
		if constIdx < 0 || constIdx >= length {
			return FormatError("constant rodata table index %d exceeds length %d", constIdx, length)
		}
		b.emitRodataAddr(asm.R1, int64(tableOffset)+constIdx*stride)
		b.emit(asm.LoadMem(asm.R0, asm.R1, 0, loadSize))
		b.normalize(asm.R0, elemType)
		return b.storeIR(instruction.ID, asm.R0)
	}

	if err := b.loadIR(indexValue.ID, asm.R2); err != nil {
		return err
	}
	shift := rodataElementShift(stride)

	// Fast path: power-of-two N and statically proven 0 <= idx < N (0 branches).
	if (length&(length-1)) == 0 && b.indexProvenInRodataRange(instruction, indexValue, length) {
		b.emit(asm.And.Imm(asm.R2, int32(length-1)))
		if shift > 0 {
			b.emit(asm.LSh.Imm(asm.R2, shift))
		}
		b.emitRodataAddr(asm.R1, int64(tableOffset))
		b.emit(asm.Add.Reg(asm.R1, asm.R2), asm.LoadMem(asm.R0, asm.R1, 0, loadSize))
		b.normalize(asm.R0, elemType)
		return b.storeIR(instruction.ID, asm.R0)
	}

	// General path: normalize signed/sub-64-bit index to 64-bit so negative
	// values wrap above N under unsigned JGE64_IMM, then emit consecutive
	// LD_IMM64 + ADD64_REG + LDX.
	b.normalize(asm.R2, indexValue.Type)
	oob := b.valueLabelIR(instruction.ID, "rodata_oob")
	done := b.valueLabelIR(instruction.ID, "rodata_done")
	b.emit(asm.JGE.Imm(asm.R2, int32(length), oob))
	if shift > 0 {
		b.emit(asm.LSh.Imm(asm.R2, shift))
	}
	b.emitRodataAddr(asm.R1, int64(tableOffset))
	b.emit(
		asm.Add.Reg(asm.R1, asm.R2),
		asm.LoadMem(asm.R0, asm.R1, 0, loadSize),
		asm.Ja.Label(done),
	)
	b.mark(oob)
	b.emit(asm.Mov.Imm(asm.R0, 0))
	b.mark(done)
	b.normalize(asm.R0, elemType)
	return b.storeIR(instruction.ID, asm.R0)
}

func isConstantFoldedStringIndex(instruction *InstructionIR, function *FunctionIR, argIdx int) bool {
	if instruction == nil || function == nil || instruction.Operation != IROpIndex ||
		len(instruction.Args) != 2 || argIdx != 0 {
		return false
	}
	strVal := function.Value(instruction.Args[0])
	if strVal == nil || strVal.Kind != ValConst || strVal.Const == nil || strVal.Const.Kind() != constant.String {
		return false
	}
	idx, isConst := constantInt64ValueIR(function.Value(instruction.Args[1]))
	if !isConst {
		return false
	}
	literal := constant.StringVal(strVal.Const)
	return idx >= 0 && idx < int64(len(literal))
}

func internStringLiteralsFromIR(module *ModuleIR, omitted map[*InstructionIR]bool, rodata *rodataBuilder) (map[string]uint32, error) {
	literals := make(map[string]struct{})
	if module != nil {
		for _, function := range module.Functions {
			if function == nil {
				continue
			}
			for _, block := range function.Blocks {
				for _, instruction := range block.Instructions {
					if omitted[instruction] {
						continue
					}
					for argIdx, id := range instruction.Args {
						if isConstantFoldedStringIndex(instruction, function, argIdx) {
							continue
						}
						value := function.Value(id)
						if value != nil && value.Kind == ValConst && value.Const != nil && value.Const.Kind() == constant.String {
							literals[constant.StringVal(value.Const)] = struct{}{}
						}
					}
				}
			}
		}
	}
	ordered := make([]string, 0, len(literals))
	for literal := range literals {
		ordered = append(ordered, literal)
	}
	sort.Strings(ordered)
	offsets := make(map[string]uint32, len(ordered))
	for _, literal := range ordered {
		// Append a trailing NUL terminator to NUL-free literals so read-only
		// string kfuncs can safely scan .rodata literals while Go descriptors
		// continue to carry the exact Go byte length. Literals that already
		// contain embedded NUL bytes (such as lookup tables) are never passed
		// to string kfuncs and keep their exact byte size.
		var raw []byte
		if !strings.ContainsRune(literal, 0) {
			raw = make([]byte, len(literal)+1)
			copy(raw, literal)
		} else {
			raw = []byte(literal)
		}
		offset, err := rodata.Intern(1, raw)
		if err != nil {
			return nil, err
		}
		offsets[literal] = offset
	}
	return offsets, nil
}

type (
	kernelFieldAccess = check.KernelFieldAccess
	packetViewIR      struct {
		root                 ValueID
		region               RegionKind
		start, end, tailTrim int64
	}
)

type packetGuardIR struct {
	root    ValueID
	size    int64
	success int
}

func unwrapEmbeddedContextArgIR(function *FunctionIR, value *ValueIR, packagePath string) *ValueIR {
	return check.UnwrapEmbeddedContextArgIR(function, value, packagePath)
}

func analysisPacketViewForIR(a *functionAnalysis, id ValueID) (packetViewIR, bool) {
	v, ok := check.AnalysisPacketViewForIR(a, id)
	return packetViewIR{root: v.Root, region: v.Region, start: v.Start, end: v.End, tailTrim: v.TailTrim}, ok
}

func analysisPacketGuardForInstructionIR(a *functionAnalysis, branch *InstructionIR) (packetGuardIR, bool) {
	g, ok := check.AnalysisPacketGuardForInstructionIR(a, branch)
	return packetGuardIR{root: g.Root, size: g.Size, success: g.Success}, ok
}

type staticSliceLayoutIR struct {
	backing  ValueID
	element  types.Type
	offset   int64
	length   int64
	capacity int64
}

type localSliceMemoryLayoutIR = check.LocalSliceMemoryLayoutIR

func staticSliceLayoutOfIR(function *FunctionIR, value *ValueIR, visiting map[ValueID]bool) (staticSliceLayoutIR, bool) {
	l, ok := check.StaticSliceLayoutOfIR(function, value, visiting)
	return staticSliceLayoutIR{backing: l.Backing, element: l.Element, offset: l.Offset, length: l.Length, capacity: l.Capacity}, ok
}

func makeSliceCapacityBoundIR(fn *FunctionIR, id ValueID, analysis *functionAnalysis, state flowStateIR, seen map[ValueID]bool) (int64, bool) {
	return check.MakeSliceCapacityBoundIR(fn, id, analysis, state, seen)
}

func boundedStringLengthIR(value *ValueIR, analysis *functionAnalysis, seen map[*ValueIR]bool) (int64, bool) {
	return check.BoundedStringLengthIR(value, analysis, seen)
}

func boundedSliceLengthIR(value *ValueIR, analysis *functionAnalysis, seen map[*ValueIR]bool) (int64, bool) {
	return check.BoundedSliceLengthIR(value, analysis, seen)
}

func constantInt64ValueIR(value *ValueIR) (int64, bool) {
	if value == nil || value.Kind != ValConst || value.Const == nil {
		return 0, false
	}
	return constant.Int64Val(constant.ToInt(value.Const))
}

func (b *backend) lowerXDPDataResizeIR(inst *InstructionIR) error {
	if inst == nil || len(inst.Args) != 2 {
		return FormatError("ctx.Data resize has invalid IR operands")
	}
	view, ok := analysisPacketViewForIR(b.analysis, inst.Args[1])
	if !ok {
		return FormatError("ctx.Data resize requires a proven packet slice view")
	}
	if view.start < 0 || view.start > math.MaxInt32 || view.tailTrim < 0 || view.tailTrim > math.MaxInt32 {
		return FormatError("ctx.Data resize bounds exceed int32 range")
	}
	if view.end >= 0 && (view.end < view.start || view.end-view.start > math.MaxInt32) {
		return FormatError("ctx.Data resize slice bounds are invalid")
	}
	resizeTrap := b.valueLabelIR(inst.ID, "xdp_data_resize_trap")
	resizeDone := b.valueLabelIR(inst.ID, "xdp_data_resize_done")
	emittedHelper := false
	if view.start > 0 {
		emittedHelper = true
		b.emit(
			asm.LoadMem(asm.R1, asm.R10, b.contextSlot, asm.DWord),
			asm.Mov.Imm(asm.R2, int32(view.start)),
			kernelHelperInstruction(asm.FnXdpAdjustHead),
			asm.JNE.Imm(asm.R0, 0, resizeTrap),
		)
	}
	if view.end >= 0 {
		emittedHelper = true
		targetLen := int32(view.end - view.start)
		skipTail := b.valueLabelIR(inst.ID, "xdp_data_tail_skip")
		b.emit(asm.LoadMem(asm.R1, asm.R10, b.contextSlot, asm.DWord))
		if b.contract.Flags&mir.BPFFlagXDPHasFrags != 0 {
			// AdjustTail trims the whole packet. Measure it after any head
			// adjustment, since data_end only covers the linear bytes.
			b.emit(
				kernelHelperInstruction(asm.FnXdpGetBuffLen),
				asm.Mov.Reg(asm.R2, asm.R0),
				asm.LoadMem(asm.R1, asm.R10, b.contextSlot, asm.DWord),
			)
		} else {
			b.emit(
				asm.LoadMem(asm.R2, asm.R1, 4, asm.Word), // data_end
				asm.LoadMem(asm.R3, asm.R1, 0, asm.Word), // data
				asm.JLT.Reg(asm.R2, asm.R3, skipTail),
				asm.Sub.Reg(asm.R2, asm.R3),
			)
		}
		b.emit(
			asm.Mov.Imm(asm.R3, targetLen),
			asm.JLE.Reg(asm.R2, asm.R3, skipTail),
			asm.Sub.Reg(asm.R3, asm.R2), // R3 = targetLen - pktLen (< 0)
			asm.Mov.Reg(asm.R2, asm.R3),
			kernelHelperInstruction(asm.FnXdpAdjustTail),
			asm.JNE.Imm(asm.R0, 0, resizeTrap),
		)
		b.mark(skipTail)
	} else if view.tailTrim > 0 {
		emittedHelper = true
		b.emit(
			asm.LoadMem(asm.R1, asm.R10, b.contextSlot, asm.DWord),
			asm.Mov.Imm(asm.R2, -int32(view.tailTrim)),
			kernelHelperInstruction(asm.FnXdpAdjustTail),
			asm.JNE.Imm(asm.R0, 0, resizeTrap),
		)
	}
	if emittedHelper {
		b.emit(asm.Ja.Label(resizeDone))
		b.mark(resizeTrap)
		b.emitRuntimeTrap()
		b.mark(resizeDone)
	}
	return nil
}

func (b *backend) packetDynptrFromKfunc() (string, bool) {
	switch b.contract.Kind {
	case ebpf.XDP:
		return "bpf_dynptr_from_xdp", true
	case ebpf.SchedCLS, ebpf.SchedACT:
		return "bpf_dynptr_from_skb", true
	default:
		return "", false
	}
}

func (b *backend) loadPacketViewLengthIR(id ValueID, reg asm.Register) error {
	view, ok := analysisPacketViewForIR(b.analysis, id)
	if !ok {
		return b.loadSliceDescriptorIR(id, "len", reg)
	}
	if view.end >= 0 {
		b.emit(asm.Mov.Imm(reg, int32(view.end-view.start)))
		return nil
	}
	b.loadPacketEndIR(view.root, reg)
	scratch := asm.R5
	if reg == asm.R5 {
		scratch = asm.R4
	}
	if err := b.loadIR(id, scratch); err != nil {
		return err
	}
	b.emit(asm.Sub.Reg(reg, scratch))
	if view.tailTrim != 0 {
		b.emit(asm.Sub.Imm(reg, int32(view.tailTrim)))
	}
	return nil
}

func (b *backend) lowerPacketSliceCopyIR(call *InstructionIR) (bool, error) {
	if !check.PacketDynptrCopyAllowedIR(call, b.analysis) {
		return false, nil
	}
	fromKfunc, ok := b.packetDynptrFromKfunc()
	if !ok {
		return false, nil
	}
	if b.packetDynptrSlot == 0 {
		return true, FormatError("packet copy dynptr scratch was not allocated")
	}
	dstVal := b.irValue(call.Call.Args[0])
	srcVal := b.irValue(call.Call.Args[1])
	if dstVal == nil || srcVal == nil {
		return true, FormatError("packet copy operand is missing from module IR")
	}

	// Compute n = min(len(dst), len(src)), clamped >= 0, and store as copy return value.
	if err := b.loadPacketViewLengthIR(dstVal.ID, asm.R0); err != nil {
		return true, err
	}
	if err := b.loadPacketViewLengthIR(srcVal.ID, asm.R1); err != nil {
		return true, err
	}
	minDone := b.valueLabelIR(call.ID, "pkt_copy_min_done")
	zeroLen := b.valueLabelIR(call.ID, "pkt_copy_zero")
	done := b.valueLabelIR(call.ID, "pkt_copy_done")
	b.emit(
		asm.JLE.Reg(asm.R0, asm.R1, minDone),
		asm.Mov.Reg(asm.R0, asm.R1),
	)
	b.mark(minDone)
	b.emit(
		asm.JSGT.Imm(asm.R0, 0, zeroLen),
		asm.Mov.Imm(asm.R0, 0),
	)
	b.mark(zeroLen)
	if err := b.storeIR(call.ID, asm.R0); err != nil {
		return true, err
	}
	b.emit(asm.JEq.Imm(asm.R0, 0, done))

	slot := b.packetDynptrSlot
	b.emit(asm.StoreMem(asm.R10, slot+48, asm.R0, asm.DWord))

	if b.target.HasDynptrCopy {
		layout := b.packetLayout()
		if err := b.loadIR(dstVal.ID, asm.R2); err != nil {
			return true, err
		}
		if err := b.loadIR(srcVal.ID, asm.R3); err != nil {
			return true, err
		}
		b.emit(
			asm.LoadMem(asm.R1, asm.R10, b.contextSlot, asm.DWord),
			asm.LoadMem(asm.R4, asm.R1, layout.dataOffset, layout.dataSize),
			asm.Sub.Reg(asm.R2, asm.R4),
			asm.Sub.Reg(asm.R3, asm.R4),
			asm.StoreMem(asm.R10, slot+32, asm.R2, asm.DWord),
			asm.StoreMem(asm.R10, slot+40, asm.R3, asm.DWord),
			// Initialize dst dynptr at slot+0.
			asm.Mov.Imm(asm.R2, 0),
			asm.Mov.Reg(asm.R3, asm.R10),
			asm.Add.Imm(asm.R3, int32(slot)),
			kfuncCall(fromKfunc),
			asm.JNE.Imm(asm.R0, 0, done),
			// Initialize src dynptr at slot+16.
			asm.LoadMem(asm.R1, asm.R10, b.contextSlot, asm.DWord),
			asm.Mov.Imm(asm.R2, 0),
			asm.Mov.Reg(asm.R3, asm.R10),
			asm.Add.Imm(asm.R3, int32(slot+16)),
			kfuncCall(fromKfunc),
			asm.JNE.Imm(asm.R0, 0, done),
			// bpf_dynptr_copy(&dstDp, dstOff, &srcDp, srcOff, n)
			asm.Mov.Reg(asm.R1, asm.R10),
			asm.Add.Imm(asm.R1, int32(slot)),
			asm.LoadMem(asm.R2, asm.R10, slot+32, asm.DWord),
			asm.Mov.Reg(asm.R3, asm.R10),
			asm.Add.Imm(asm.R3, int32(slot+16)),
			asm.LoadMem(asm.R4, asm.R10, slot+40, asm.DWord),
			asm.LoadMem(asm.R5, asm.R10, slot+48, asm.DWord),
			kfuncCall("bpf_dynptr_copy"),
		)
		b.mark(done)
		return true, nil
	}

	// Portable memmove fallback for targets without bpf_dynptr_copy.
	const maxBytes = 256
	layout := b.packetLayout()
	if err := b.loadIR(dstVal.ID, asm.R1); err != nil {
		return true, err
	}
	if err := b.loadIR(srcVal.ID, asm.R2); err != nil {
		return true, err
	}
	b.emit(
		asm.StoreMem(asm.R10, slot+32, asm.R1, asm.DWord),
		asm.StoreMem(asm.R10, slot+40, asm.R2, asm.DWord),
	)
	clampOK := b.valueLabelIR(call.ID, "pkt_copy_clamp")
	revBranch := b.valueLabelIR(call.ID, "pkt_copy_rev")
	fwdLoop := b.valueLabelIR(call.ID, "pkt_copy_fwd_loop")
	revLoop := b.valueLabelIR(call.ID, "pkt_copy_rev_loop")
	b.emit(
		asm.LoadMem(asm.R3, asm.R10, slot+48, asm.DWord),
		asm.JLE.Imm(asm.R3, maxBytes, clampOK),
		asm.Mov.Imm(asm.R3, maxBytes),
	)
	b.mark(clampOK)
	b.emit(
		asm.StoreMem(asm.R10, slot+48, asm.R3, asm.DWord),
		asm.JGT.Reg(asm.R1, asm.R2, revBranch),
		// Forward copy: i = 0 .. n-1.
		asm.Mov.Imm(asm.R3, 0),
	)
	b.mark(fwdLoop)
	b.emit(
		asm.LoadMem(asm.R0, asm.R10, slot+48, asm.DWord),
		asm.JGE.Reg(asm.R3, asm.R0, done),
		asm.JGE.Imm(asm.R3, maxBytes, done),
		asm.LoadMem(asm.R4, asm.R10, b.contextSlot, asm.DWord),
		asm.LoadMem(asm.R4, asm.R4, layout.dataEndOffset, layout.dataSize),
		asm.LoadMem(asm.R2, asm.R10, slot+40, asm.DWord),
		asm.Add.Reg(asm.R2, asm.R3),
		asm.Mov.Reg(asm.R5, asm.R2),
		asm.Add.Imm(asm.R5, 1),
		asm.JGT.Reg(asm.R5, asm.R4, done),
		asm.LoadMem(asm.R0, asm.R2, 0, asm.Byte),
		asm.LoadMem(asm.R1, asm.R10, slot+32, asm.DWord),
		asm.Add.Reg(asm.R1, asm.R3),
		asm.Mov.Reg(asm.R5, asm.R1),
		asm.Add.Imm(asm.R5, 1),
		asm.JGT.Reg(asm.R5, asm.R4, done),
		asm.StoreMem(asm.R1, 0, asm.R0, asm.Byte),
		asm.Add.Imm(asm.R3, 1),
		asm.Ja.Label(fwdLoop),
	)
	b.mark(revBranch)
	b.emit(
		// Reverse copy: i = n-1 .. 0.
		asm.LoadMem(asm.R3, asm.R10, slot+48, asm.DWord),
		asm.Sub.Imm(asm.R3, 1),
	)
	b.mark(revLoop)
	b.emit(
		asm.JSLT.Imm(asm.R3, 0, done),
		asm.JGE.Imm(asm.R3, maxBytes, done),
		asm.LoadMem(asm.R4, asm.R10, b.contextSlot, asm.DWord),
		asm.LoadMem(asm.R4, asm.R4, layout.dataEndOffset, layout.dataSize),
		asm.LoadMem(asm.R2, asm.R10, slot+40, asm.DWord),
		asm.Add.Reg(asm.R2, asm.R3),
		asm.Mov.Reg(asm.R5, asm.R2),
		asm.Add.Imm(asm.R5, 1),
		asm.JGT.Reg(asm.R5, asm.R4, done),
		asm.LoadMem(asm.R0, asm.R2, 0, asm.Byte),
		asm.LoadMem(asm.R1, asm.R10, slot+32, asm.DWord),
		asm.Add.Reg(asm.R1, asm.R3),
		asm.Mov.Reg(asm.R5, asm.R1),
		asm.Add.Imm(asm.R5, 1),
		asm.JGT.Reg(asm.R5, asm.R4, done),
		asm.StoreMem(asm.R1, 0, asm.R0, asm.Byte),
		asm.Sub.Imm(asm.R3, 1),
		asm.Ja.Label(revLoop),
	)
	b.mark(done)
	return true, nil
}

func (b *backend) lowerPacketSliceClearIR(call *InstructionIR) (bool, error) {
	if !check.PacketDynptrClearAllowedIR(call, b.analysis) {
		return false, nil
	}
	fromKfunc, ok := b.packetDynptrFromKfunc()
	if !ok {
		return false, nil
	}
	if b.packetDynptrSlot == 0 {
		return true, FormatError("packet clear dynptr scratch was not allocated")
	}
	arg := b.irValue(call.Call.Args[0])
	if arg == nil {
		return true, FormatError("packet clear operand is missing from module IR")
	}

	if err := b.loadPacketViewLengthIR(arg.ID, asm.R0); err != nil {
		return true, err
	}
	done := b.valueLabelIR(call.ID, "pkt_clear_done")
	b.emit(asm.JSLE.Imm(asm.R0, 0, done))

	slot := b.packetDynptrSlot
	b.emit(asm.StoreMem(asm.R10, slot+48, asm.R0, asm.DWord))

	if b.target.HasDynptrCopy {
		layout := b.packetLayout()
		if err := b.loadIR(arg.ID, asm.R2); err != nil {
			return true, err
		}
		b.emit(
			asm.LoadMem(asm.R1, asm.R10, b.contextSlot, asm.DWord),
			asm.LoadMem(asm.R4, asm.R1, layout.dataOffset, layout.dataSize),
			asm.Sub.Reg(asm.R2, asm.R4),
			asm.StoreMem(asm.R10, slot+32, asm.R2, asm.DWord),
			asm.Mov.Imm(asm.R2, 0),
			asm.Mov.Reg(asm.R3, asm.R10),
			asm.Add.Imm(asm.R3, int32(slot)),
			kfuncCall(fromKfunc),
			asm.JNE.Imm(asm.R0, 0, done),
			// bpf_dynptr_memset(&dp, off, n, 0)
			asm.Mov.Reg(asm.R1, asm.R10),
			asm.Add.Imm(asm.R1, int32(slot)),
			asm.LoadMem(asm.R2, asm.R10, slot+32, asm.DWord),
			asm.LoadMem(asm.R3, asm.R10, slot+48, asm.DWord),
			asm.Mov.Imm(asm.R4, 0),
			kfuncCall("bpf_dynptr_memset"),
		)
		b.mark(done)
		return true, nil
	}

	const maxBytes = 256
	layout := b.packetLayout()
	if err := b.loadIR(arg.ID, asm.R1); err != nil {
		return true, err
	}
	clampOK := b.valueLabelIR(call.ID, "pkt_clear_clamp")
	loop := b.valueLabelIR(call.ID, "pkt_clear_loop")
	b.emit(
		asm.StoreMem(asm.R10, slot+32, asm.R1, asm.DWord),
		asm.LoadMem(asm.R3, asm.R10, slot+48, asm.DWord),
		asm.JLE.Imm(asm.R3, maxBytes, clampOK),
		asm.Mov.Imm(asm.R3, maxBytes),
	)
	b.mark(clampOK)
	b.emit(
		asm.StoreMem(asm.R10, slot+48, asm.R3, asm.DWord),
		asm.Mov.Imm(asm.R3, 0),
	)
	b.mark(loop)
	b.emit(
		asm.LoadMem(asm.R0, asm.R10, slot+48, asm.DWord),
		asm.JGE.Reg(asm.R3, asm.R0, done),
		asm.JGE.Imm(asm.R3, maxBytes, done),
		asm.LoadMem(asm.R4, asm.R10, b.contextSlot, asm.DWord),
		asm.LoadMem(asm.R4, asm.R4, layout.dataEndOffset, layout.dataSize),
		asm.LoadMem(asm.R1, asm.R10, slot+32, asm.DWord),
		asm.Add.Reg(asm.R1, asm.R3),
		asm.Mov.Reg(asm.R5, asm.R1),
		asm.Add.Imm(asm.R5, 1),
		asm.JGT.Reg(asm.R5, asm.R4, done),
		asm.StoreImm(asm.R1, 0, 0, asm.Byte),
		asm.Add.Imm(asm.R3, 1),
		asm.Ja.Label(loop),
	)
	b.mark(done)
	return true, nil
}

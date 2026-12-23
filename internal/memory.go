// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package internal

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"math"
	"math/big"
	"strconv"
	"strings"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/asm"
	"github.com/cilium/ebpf/btf"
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
type kernelFieldAccess struct {
	steps          []kernelFieldAccessStep
	size           asm.Size
	validateTarget bool
}

type kernelFieldAccessStep struct {
	root     btf.Type
	accessor string
	offset   int64
	pointer  bool
}

func planKernelFieldAccessIR(address *InstructionIR, projection *kernelProjection, packagePath string) (kernelFieldAccess, error) {
	if address == nil || address.Block == nil || address.Block.Function == nil || len(address.Args) == 0 {
		return kernelFieldAccess{}, FormatError("kernel field address is missing from module IR")
	}
	base := address.Block.Function.Value(address.Args[0])
	if base == nil {
		return kernelFieldAccess{}, FormatError("kernel field base is missing from module IR")
	}
	return planKernelFieldAccessForType(base.Type, address.FieldIdx, projection, packagePath)
}

func planKernelFieldAccessForType(addressType types.Type, fieldIndex int, projection *kernelProjection, packagePath string) (kernelFieldAccess, error) {
	if projection == nil || !projection.identifies(addressType, packagePath) {
		return kernelFieldAccess{}, FormatError("kernel field requires the canonical Go projection for the proven BTF root")
	}
	pointer, ok := types.Unalias(addressType).(*types.Pointer)
	if !ok {
		return kernelFieldAccess{}, FormatError("kernel field address has non-pointer type %s", addressType)
	}
	structure, ok := pointer.Elem().Underlying().(*types.Struct)
	if !ok || fieldIndex < 0 || fieldIndex >= structure.NumFields() {
		return kernelFieldAccess{}, FormatError("invalid field in kernel projection")
	}
	field := structure.Field(fieldIndex)
	fieldPath := projection.fields[field.Name()]
	if fieldPath == "" {
		return kernelFieldAccess{}, FormatError("Go field %s has no btf projection tag in %s", field.Name(), projection.root.Name)
	}
	steps, member, err := planKernelProjectionFieldSteps(projection.root, fieldPath)
	if err != nil {
		return kernelFieldAccess{}, WrapError("plan kernel field "+field.Name(), err)
	}
	integer, ok := btf.As[*btf.Int](member.Type)
	wantSize, wantEncoding := 0, btf.Unsigned
	if isBool(field.Type()) {
		wantSize, wantEncoding = 1, btf.Bool
	} else if isInteger(field.Type()) {
		wantSize = scalarWidth(field.Type()) / 8
		if isSigned(field.Type()) {
			wantEncoding = btf.Signed
		}
	}
	if !ok || wantSize == 0 || int(integer.Size) != wantSize || integer.Encoding != wantEncoding || member.BitfieldSize != 0 || member.Offset%8 != 0 {
		return kernelFieldAccess{}, FormatError("kernel field %s.%s does not match its Go integer projection", projection.root.Name, field.Name())
	}
	size := asmSize(int(integer.Size))
	if size.Sizeof() != int(integer.Size) {
		return kernelFieldAccess{}, FormatError("kernel field %s.%s does not fit a direct BPF scalar load", projection.root.Name, field.Name())
	}
	return kernelFieldAccess{steps: steps, size: size, validateTarget: projection.tagged}, nil
}

func (b *backend) lowerKernelFieldReadIR(load, field *InstructionIR, access kernelFieldAccess) {
	if load == nil || field == nil || len(field.Args) == 0 || b.loadIR(field.Args[0], asm.R1) != nil {
		return
	}
	var nilLabel, doneLabel string
	for index, step := range access.steps {
		label := b.newLabel("core_field_offset")
		b.mark(label)
		b.emit(asm.Add.Imm(asm.R1, int32(step.offset)))
		b.coreRelocations = append(b.coreRelocations, coreRelocation{
			symbol: label, accessor: step.accessor, kind: coreFieldByteOffset, targetType: step.root,
			validateTarget: access.validateTarget,
		})
		if !step.pointer {
			continue
		}
		if nilLabel == "" {
			nilLabel = b.newLabel("core_field_nil")
			doneLabel = b.newLabel("core_field_done")
		}
		b.emit(asm.LoadMem(asm.R1, asm.R1, 0, asm.DWord), asm.JEq.Imm(asm.R1, 0, nilLabel))
		if index == len(access.steps)-1 {
			return
		}
	}
	b.emit(asm.LoadMem(asm.R0, asm.R1, 0, access.size))
	if nilLabel != "" {
		b.emit(asm.Ja.Label(doneLabel))
		b.mark(nilLabel)
		b.emit(asm.Mov.Imm(asm.R0, 0))
		b.mark(doneLabel)
	}
	b.normalize(asm.R0, load.Type)
	_ = b.storeIR(load.ID, asm.R0)
}

func planKernelProjectionFieldSteps(root *btf.Struct, fieldPath string) ([]kernelFieldAccessStep, btf.Member, error) {
	if root == nil || !validKernelBTFPath(fieldPath, false) {
		return nil, btf.Member{}, FormatError("invalid kernel projection field path %q", fieldPath)
	}
	current := btf.Type(root)
	steps := make([]kernelFieldAccessStep, 0, strings.Count(fieldPath, ".")+1)
	parts := strings.Split(fieldPath, ".")
	var leaf btf.Member
	for index, part := range parts {
		route, err := findKernelProjectionMemberRoute(current, part)
		if err != nil {
			return nil, btf.Member{}, err
		}
		indices := make([]int, len(route))
		var offset int64
		for routeIndex, member := range route {
			indices[routeIndex] = member.index
			if member.member.Offset%8 != 0 {
				return nil, btf.Member{}, FormatError("kernel projection field path %q crosses a bitfield", fieldPath)
			}
			offset += int64(member.member.Offset.Bytes())
		}
		if offset > math.MaxInt32 {
			return nil, btf.Member{}, FormatError("kernel projection field path %q exceeds BPF offset range", fieldPath)
		}
		accessorParts := make([]string, 1, len(indices)+1)
		accessorParts[0] = "0"
		for _, memberIndex := range indices {
			accessorParts = append(accessorParts, strconv.Itoa(memberIndex))
		}
		member := route[len(route)-1].member
		pointer := false
		if index < len(parts)-1 {
			if pointee, ok := btf.UnderlyingType(member.Type).(*btf.Pointer); ok {
				member.Type = pointee.Target
				pointer = true
			} else {
				switch btf.UnderlyingType(member.Type).(type) {
				case *btf.Struct, *btf.Union:
				default:
					return nil, btf.Member{}, FormatError("kernel projection path %q traverses non-composite field %q", fieldPath, part)
				}
			}
		}
		steps = append(steps, kernelFieldAccessStep{
			root: current, accessor: strings.Join(accessorParts, ":"), offset: offset, pointer: pointer,
		})
		if index == len(parts)-1 {
			leaf = route[len(route)-1].member
			break
		}
		current = btf.UnderlyingType(member.Type)
	}
	return steps, leaf, nil
}

type kernelProjectionMemberRef struct {
	index  int
	member btf.Member
}

func findKernelProjectionMemberRoute(typ btf.Type, name string) ([]kernelProjectionMemberRef, error) {
	var members []btf.Member
	switch composite := btf.UnderlyingType(typ).(type) {
	case *btf.Struct:
		members = composite.Members
	case *btf.Union:
		members = composite.Members
	default:
		return nil, FormatError("kernel projection path traverses non-composite type %T", typ)
	}
	for index, member := range members {
		if member.Name == name {
			return []kernelProjectionMemberRef{{index: index, member: member}}, nil
		}
	}
	for index, member := range members {
		if member.Name != "" {
			continue
		}
		nested, err := findKernelProjectionMemberRoute(member.Type, name)
		if err == nil {
			return append([]kernelProjectionMemberRef{{index: index, member: member}}, nested...), nil
		}
	}
	return nil, FormatError("local BTF projection has no field %q", name)
}

func (b *backend) allocate(size int) (int16, error) {
	return b.frame.alloc(size, 8)
}

func (b *backend) allocateAligned(size, alignment int) (int16, error) {
	if b.frame.limit == 0 && b.functionPlan.Budget.StackLimit > 0 {
		b.frame.limit = b.functionPlan.Budget.StackLimit
	}
	if b.frame.fnName == "" && b.functionPlan.Function != nil {
		b.frame.fnName = qualifiedFunctionIR(b.functionPlan.Function)
	}
	return b.frame.alloc(size, alignment)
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
		if _, planned := b.analysis.kernelFieldsIR[address]; planned {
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
	if base == nil || b.analysis == nil || !b.analysis.hasAddressPointerIR(base, address, 1) {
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
	if isProgramArrayType(base.Type, b.packagePath) {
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
	if !b.analysis.indexProofsIR[address] {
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
	if _, info, ok := rodataSliceGlobalForValueIR(b.irFunction, base, b.globals); ok && info.length > 0 {
		return info.length, true
	}
	if proof, ok := sliceProofForValueIR(base, b.analysis.parameterSliceProofsIR, b.analysis); ok &&
		proof.length.max != nil && proof.length.max.IsInt64() && proof.length.max.Sign() > 0 {
		return proof.length.max.Int64(), true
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
		if sliceFeedsStringConversionIR(b.irFunction.Value(slice.ID)) {
			lengthSlot, hasLength := b.sliceLengthSlotsIR[slice.ID]
			if !hasLength {
				var err error
				lengthSlot, err = b.allocate(8)
				if err != nil {
					return err
				}
				b.sliceLengthSlotsIR[slice.ID] = lengthSlot
			}
			capacitySlot, hasCapacity := b.sliceCapacitySlotsIR[slice.ID]
			if !hasCapacity {
				var err error
				capacitySlot, err = b.allocate(8)
				if err != nil {
					return err
				}
				b.sliceCapacitySlotsIR[slice.ID] = capacitySlot
			}
			b.emit(
				asm.StoreImm(asm.R10, lengthSlot, layout.length, asm.DWord),
				asm.StoreImm(asm.R10, capacitySlot, layout.capacity, asm.DWord),
			)
		}
		return nil
	}
	proof, ok := b.analysis.dynamicSliceBoundsIR[slice]
	if !ok {
		return FormatError("slice requires proven dynamic bounds and fixed local backing storage")
	}
	lengthSlot, hasLength := b.sliceLengthSlotsIR[slice.ID]
	capacitySlot, hasCapacity := b.sliceCapacitySlotsIR[slice.ID]
	if !hasLength || !hasCapacity {
		return FormatError("dynamic slice descriptor has no stack slots")
	}
	stride := b.sizes.Sizeof(proof.element)
	if stride < 0 || proof.low.min.Sign() < 0 || !proof.low.max.IsInt64() || stride > 0 && proof.low.max.Int64() > math.MaxInt32/stride {
		return FormatError("dynamic slice offset exceeds the local stack addressing range")
	}
	if startSlot, copyDispatch := b.sliceStartSlotsIR[slice.ID]; copyDispatch {
		if proof.backing == NoValue {
			return FormatError("copy slice has no fixed backing identity")
		}
		backing := b.irFunction.Value(proof.backing)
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
	if slice.Args[1] != NoValue && proof.low.min.Cmp(proof.low.max) != 0 {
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
		b.emit(asm.JGT.Imm(asm.R1, int32(proof.capacityUpper), oob))
		if stride != 1 {
			b.emit(asm.Mul.Imm(asm.R1, int32(stride)))
		}
		b.emit(asm.Add.Reg(asm.R0, asm.R1), asm.Ja.Label(done))
		b.mark(oob)
		b.emit(asm.Mov.Imm(asm.R1, 0))
		b.mark(done)
	} else {
		offset := proof.low.min.Int64() * stride
		if offset != 0 {
			b.emit(asm.Add.Imm(asm.R0, int32(offset)))
		}
	}
	if err := b.storeIR(slice.ID, asm.R0); err != nil {
		return err
	}

	return b.lowerSliceDescriptorBoundsIR(slice, lengthSlot, capacitySlot)
}

func sliceFeedsStringConversionIR(value *ValueIR) bool {
	if value == nil || value.Function == nil {
		return false
	}
	for _, user := range value.Users {
		if user != nil && user.Operation == IROpConvert && len(user.Args) == 1 && user.Args[0] == value.ID && isStringType(user.Type) {
			return true
		}
	}
	return false
}

func (b *backend) fixedSliceStartIR(value *ValueIR) (int64, bool) {
	if value == nil {
		return 0, false
	}
	if layout, ok := staticSliceLayoutOfIR(b.irFunction, value, make(map[ValueID]bool)); ok {
		return layout.offset, true
	}
	if value.Def != nil {
		if proof, found := b.analysis.dynamicSliceBoundsIR[value.Def]; found && proof.startOffset.min != nil &&
			proof.startOffset.min.Cmp(proof.startOffset.max) == 0 && proof.startOffset.min.IsInt64() {
			return proof.startOffset.min.Int64(), true
		}
	}
	if proof, found := b.analysis.parameterSliceProofsIR[value]; found && proof.startOffset.min != nil &&
		proof.startOffset.min.Cmp(proof.startOffset.max) == 0 && proof.startOffset.min.IsInt64() {
		return proof.startOffset.min.Int64(), true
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

type staticSliceLayoutIR struct {
	backing  ValueID
	element  types.Type
	offset   int64
	length   int64
	capacity int64
}

func staticSliceLayoutOfIR(function *FunctionIR, value *ValueIR, visiting map[ValueID]bool) (staticSliceLayoutIR, bool) {
	if function == nil || value == nil || visiting[value.ID] {
		return staticSliceLayoutIR{}, false
	}
	visiting[value.ID] = true
	defer delete(visiting, value.ID)
	switch {
	case value.Def != nil && value.Def.Operation == IROpAlloc:
		pointer, ok := types.Unalias(value.Type).Underlying().(*types.Pointer)
		if !ok {
			return staticSliceLayoutIR{}, false
		}
		array, ok := types.Unalias(pointer.Elem()).Underlying().(*types.Array)
		if !ok || !isMemoryType(array.Elem()) {
			return staticSliceLayoutIR{}, false
		}
		return staticSliceLayoutIR{backing: value.ID, element: array.Elem(), length: array.Len(), capacity: array.Len()}, true
	case value.Def != nil && value.Def.Operation == IROpMakeSlice && len(value.Def.Args) >= 2:
		slice, ok := types.Unalias(value.Type).Underlying().(*types.Slice)
		if !ok || !isMemoryType(slice.Elem()) {
			return staticSliceLayoutIR{}, false
		}
		length, lengthOK := constantInt64ValueIR(function.Value(value.Def.Args[0]))
		capacity, capacityOK := constantInt64ValueIR(function.Value(value.Def.Args[1]))
		if !lengthOK || !capacityOK || length < 0 || capacity < length {
			return staticSliceLayoutIR{}, false
		}
		return staticSliceLayoutIR{
			backing: value.ID, element: slice.Elem(), length: length, capacity: capacity,
		}, true
	case value.Def != nil && value.Def.Operation == IROpSlice && len(value.Def.Args) >= 4:
		base := function.Value(value.Def.Args[0])
		layout, ok := staticSliceLayoutOfIR(function, base, visiting)
		if !ok {
			return staticSliceLayoutIR{}, false
		}
		sliceType, ok := types.Unalias(value.Type).Underlying().(*types.Slice)
		if !ok || !types.Identical(types.Unalias(sliceType.Elem()), types.Unalias(layout.element)) {
			return staticSliceLayoutIR{}, false
		}
		low, high, maximum := int64(0), layout.length, layout.capacity
		if value.Def.Args[1] != NoValue {
			var constant bool
			low, constant = constantInt64IR(function, value.Def.Args[1])
			if !constant {
				return staticSliceLayoutIR{}, false
			}
		}
		if value.Def.Args[2] != NoValue {
			var constant bool
			high, constant = constantInt64IR(function, value.Def.Args[2])
			if !constant {
				return staticSliceLayoutIR{}, false
			}
		}
		if value.Def.Args[3] != NoValue {
			var constant bool
			maximum, constant = constantInt64IR(function, value.Def.Args[3])
			if !constant {
				return staticSliceLayoutIR{}, false
			}
		}
		if low < 0 || low > high || high > maximum || maximum > layout.capacity {
			return staticSliceLayoutIR{}, false
		}
		layout.offset += low
		layout.length = high - low
		layout.capacity = maximum - low
		return layout, true
	case value.Def != nil && value.Def.Operation == IROpCall && value.Def.Call != nil &&
		value.Def.Call.Builtin == "append":
		// Keep append results in the same fixed-backing proof domain as their
		// inputs. This is needed by later len/cap, copy, clear, and index
		// operations even though the append instruction itself has its own
		// lowering path.
		appended, ok := staticAppendLayoutForLowerIR(function, value.Def)
		if !ok {
			return staticSliceLayoutIR{}, false
		}
		return appended.result, true
	case value.Def != nil && value.Def.Operation == IROpConvert && len(value.Def.Args) == 1:
		source := function.Value(value.Def.Args[0])
		if source == nil || !isStringType(source.Type) {
			return staticSliceLayoutIR{}, false
		}
		sliceType, ok := types.Unalias(value.Type).Underlying().(*types.Slice)
		if !ok || !isByteType(sliceType.Elem()) {
			return staticSliceLayoutIR{}, false
		}
		length, ok := exactStringLength(source)
		if !ok {
			return staticSliceLayoutIR{}, false
		}
		return staticSliceLayoutIR{backing: value.ID, element: sliceType.Elem(), length: length, capacity: length}, true
	}
	return staticSliceLayoutIR{}, false
}

// ensureDynamicSliceBoundsIR returns a fixed-backing proof for a dynamic slice
// operation. The analysis pass normally records these proofs while walking
// instructions. Reconstructing the same proof from its saved flow state keeps
// later semantic and lowering queries useful when a proof was not copied into
// the side table, without weakening the backing or bounds requirements.
func ensureDynamicSliceBoundsIR(instruction *InstructionIR, analysis *functionAnalysis) (dynamicSliceProofIR, bool) {
	return ensureDynamicSliceBoundsSeenIR(instruction, analysis, nil)
}

func ensureDynamicSliceBoundsSeenIR(instruction *InstructionIR, analysis *functionAnalysis, visiting map[ValueID]bool) (dynamicSliceProofIR, bool) {
	if instruction == nil || analysis == nil || instruction.Block == nil || instruction.Block.Function == nil {
		return dynamicSliceProofIR{}, false
	}
	if proof, ok := analysis.dynamicSliceBoundsIR[instruction]; ok {
		return proof, true
	}
	if instruction.Operation != IROpSlice {
		return dynamicSliceProofIR{}, false
	}
	function := instruction.Block.Function
	state, ok := analysis.stateBeforeIR[instruction]
	if !ok || len(instruction.Args) < 4 {
		return dynamicSliceProofIR{}, false
	}
	baseValue := function.Value(instruction.Args[0])
	if baseValue == nil {
		return dynamicSliceProofIR{}, false
	}
	base, ok := fixedBackingSliceProofSeenIR(baseValue, analysis, state, visiting)
	if !ok || base.length.min == nil || base.length.max == nil || base.capacity.min == nil || base.capacity.max == nil {
		return dynamicSliceProofIR{}, false
	}
	low := exactRange(new(big.Int))
	high := copyRange(base.length)
	maximum := copyRange(base.capacity)
	if instruction.Args[1] != NoValue {
		low = rangeOfValueIR(function, instruction.Args[1], state)
	}
	if instruction.Args[2] != NoValue {
		high = rangeOfValueIR(function, instruction.Args[2], state)
	}
	if instruction.Args[3] != NoValue {
		maximum = rangeOfValueIR(function, instruction.Args[3], state)
	}
	if !validSliceBoundsIR(function, state, instruction.Args[0], instruction.Args[1], instruction.Args[2], instruction.Args[3], low, high, maximum, base) {
		return dynamicSliceProofIR{}, false
	}
	element := base.element
	if element == nil {
		sliceType, slice := types.Unalias(instruction.Type).Underlying().(*types.Slice)
		if !slice {
			return dynamicSliceProofIR{}, false
		}
		element = sliceType.Elem()
	}
	stride := analysis.sizes.Sizeof(element)
	if stride <= 0 {
		return dynamicSliceProofIR{}, false
	}
	length := orderedDifferenceRangeIR(high, low)
	capacity := orderedDifferenceRangeIR(maximum, low)
	if length.min == nil || length.max == nil || capacity.min == nil || capacity.max == nil ||
		length.min.Sign() < 0 || capacity.min.Sign() < 0 || !capacity.max.IsInt64() ||
		capacity.max.Int64() > base.capacityUpper {
		return dynamicSliceProofIR{}, false
	}
	start := addExactRanges(base.startOffset, low)
	proof := dynamicSliceProofIR{
		backing: base.backing, element: element, low: low, length: length,
		capacity: capacity, capacityUpper: base.capacityUpper, startOffset: start,
		backingEnd: copyRange(base.backingEnd),
	}
	analysis.dynamicSliceBoundsIR[instruction] = proof
	return proof, true
}

func fixedBackingSliceProofSeenIR(value *ValueIR, analysis *functionAnalysis, state flowStateIR, visiting map[ValueID]bool) (dynamicSliceProofIR, bool) {
	if value == nil || value.Function == nil || analysis == nil || analysis.sizes == nil {
		return dynamicSliceProofIR{}, false
	}
	if _, isSlice := types.Unalias(value.Type).Underlying().(*types.Slice); isSlice {
		if visiting != nil {
			return dynamicSliceProofForValueSeenIR(value, analysis, visiting)
		}
		return dynamicSliceProofForValueIR(value, analysis)
	}
	var array *types.Array
	switch typ := types.Unalias(value.Type).Underlying().(type) {
	case *types.Array:
		array = typ
	case *types.Pointer:
		array, _ = types.Unalias(typ.Elem()).Underlying().(*types.Array)
	}
	if array == nil || !isMemoryType(array.Elem()) || array.Len() < 0 {
		return dynamicSliceProofIR{}, false
	}
	if pointer, found := state.pointers[value.ID]; !found || pointer.kind != pointerStack ||
		pointer.invalidated || pointer.allocationExtent < analysis.sizes.Sizeof(array) {
		return dynamicSliceProofIR{}, false
	}
	length := exactRange(big.NewInt(array.Len()))
	return dynamicSliceProofIR{
		backing: value.ID, element: array.Elem(), low: exactRange(new(big.Int)),
		length: copyRange(length), capacity: copyRange(length), capacityUpper: array.Len(),
		startOffset: exactRange(new(big.Int)), backingEnd: copyRange(length),
	}, true
}

func validSliceBoundsIR(function *FunctionIR, state flowStateIR, baseID, lowID, highID, maximumID ValueID,
	low, high, maximum integerRange, base dynamicSliceProofIR) bool {
	if function == nil || low.min == nil || low.max == nil || high.min == nil || high.max == nil ||
		maximum.min == nil || maximum.max == nil || low.min.Sign() < 0 || high.min.Sign() < 0 || maximum.min.Sign() < 0 {
		return false
	}
	if !rangeLessEqualIR(low, high) && !orderedValueLessEqualIR(state, lowID, highID) {
		return false
	}
	if highID != NoValue && !rangeLessEqualIR(high, base.length) &&
		!orderedValueLessEqualIR(state, highID, sliceDescriptorValueIR(function, baseID, "len")) {
		return false
	}
	if highID != NoValue && maximumID != NoValue && highID != maximumID && !rangeLessEqualIR(high, maximum) &&
		!orderedValueLessEqualIR(state, highID, maximumID) {
		return false
	}
	if maximumID != NoValue && !rangeLessEqualIR(maximum, base.capacity) &&
		!orderedValueLessEqualIR(state, maximumID, sliceDescriptorValueIR(function, baseID, "cap")) {
		// Rule B5: 3-index subslice s[lo:hi:hi] where high <= len(s) implies
		// max == high <= len(s) <= cap(s).
		if !(highID == maximumID && (rangeLessEqualIR(high, base.length) || orderedValueLessEqualIR(state, highID, sliceDescriptorValueIR(function, baseID, "len")))) {
			return false
		}
	}
	return true
}

func sliceDescriptorValueIR(function *FunctionIR, sliceID ValueID, builtin string) ValueID {
	if function == nil || sliceID == NoValue || builtin != "len" && builtin != "cap" {
		return NoValue
	}
	slice := function.Value(sliceID)
	if slice == nil {
		return NoValue
	}
	if slice.Def != nil {
		switch slice.Def.Operation {
		case IROpMakeSlice:
			if builtin == "len" && len(slice.Def.Args) > 0 {
				return slice.Def.Args[0]
			}
			if builtin == "cap" && len(slice.Def.Args) > 1 {
				return slice.Def.Args[1]
			}
		case IROpSlice:
			if builtin == "len" && len(slice.Def.Args) > 2 && slice.Def.Args[2] != NoValue && slice.Def.Args[1] == NoValue {
				return slice.Def.Args[2]
			}
			if builtin == "cap" && len(slice.Def.Args) > 3 && slice.Def.Args[3] != NoValue && slice.Def.Args[1] == NoValue {
				return slice.Def.Args[3]
			}
		}
	}
	for _, candidate := range function.Values {
		if candidate == nil || candidate.Def == nil || candidate.Def.Operation != IROpCall || candidate.Def.Call == nil ||
			candidate.Def.Call.Builtin != builtin || len(candidate.Def.Call.Args) != 1 || candidate.Def.Call.Args[0] != sliceID {
			continue
		}
		return candidate.ID
	}
	return NoValue
}

func rangeLessEqualIR(left, right integerRange) bool {
	return left.max != nil && right.min != nil && left.max.Cmp(right.min) <= 0
}

func orderedValueLessEqualIR(state flowStateIR, left, right ValueID) bool {
	return left != NoValue && right != NoValue && (left == right || state.orders[valueOrderIR{left: left, right: right}])
}

func orderedDifferenceRangeIR(high, low integerRange) integerRange {
	if high.min == nil || high.max == nil || low.min == nil || low.max == nil {
		return integerRange{}
	}
	minimum := new(big.Int).Sub(high.min, low.max)
	maximum := new(big.Int).Sub(high.max, low.min)
	if minimum.Sign() < 0 {
		minimum.SetInt64(0)
	}
	return integerRange{min: minimum, max: maximum}
}

func dynamicMakeSliceProofIR(value *ValueIR, analysis *functionAnalysis) (dynamicSliceProofIR, bool) {
	if value == nil || value.Function == nil || value.Def == nil || value.Def.Operation != IROpMakeSlice ||
		analysis == nil || analysis.sizes == nil || len(value.Def.Args) < 2 {
		return dynamicSliceProofIR{}, false
	}
	sliceType, ok := types.Unalias(value.Type).Underlying().(*types.Slice)
	if !ok || !isScratchpadSliceElementType(sliceType.Elem()) {
		return dynamicSliceProofIR{}, false
	}
	capacityUpper, bounded := analysis.makeSliceBoundsIR[value.Def]
	if !bounded || capacityUpper < 0 {
		return dynamicSliceProofIR{}, false
	}
	state, ok := analysis.stateBeforeIR[value.Def]
	if !ok {
		return dynamicSliceProofIR{}, false
	}
	capID := value.Def.Args[1]
	if capID == NoValue {
		capID = value.Def.Args[0]
	}
	length := rangeOfValueIR(value.Function, value.Def.Args[0], state)
	capacity := rangeOfValueIR(value.Function, capID, state)
	stride := analysis.sizes.Sizeof(sliceType.Elem())
	if stride <= 0 {
		if isStringType(sliceType.Elem()) {
			stride = 16
		} else if isByteSliceType(sliceType.Elem()) {
			stride = 24
		}
	}
	if (capacity.max == nil || !capacity.max.IsInt64() || capacity.max.Int64() > capacityUpper) && capacityUpper >= 0 {
		// When makeSliceBoundsIR was proven via affine/summary/capped capacity bound,
		// tighten the capacity range upper bound to capacityUpper while keeping
		// non-negativity checks intact.
		if capacity.min != nil && capacity.min.Sign() >= 0 {
			capacity.max = big.NewInt(capacityUpper)
		}
	}
	if length.min != nil && length.min.Sign() >= 0 && (length.max == nil || !length.max.IsInt64() || length.max.Int64() > capacityUpper) {
		if value.Def.Args[0] == capID || orderedValueLessEqualIR(state, value.Def.Args[0], capID) {
			length.max = big.NewInt(capacityUpper)
		}
	}
	lenLECap := value.Def.Args[0] == capID || (length.max != nil && capacity.min != nil && length.max.Cmp(capacity.min) <= 0) || orderedValueLessEqualIR(state, value.Def.Args[0], capID)
	if length.min == nil || length.max == nil || capacity.min == nil || capacity.max == nil ||
		length.min.Sign() < 0 || capacity.min.Sign() < 0 || capacity.max.Cmp(big.NewInt(capacityUpper)) > 0 ||
		!lenLECap ||
		stride < 0 || stride > 0 && capacityUpper > maxScratchpadValueSize/stride {
		return dynamicSliceProofIR{}, false
	}
	zero := exactRange(new(big.Int))
	proof := dynamicSliceProofIR{
		backing: value.ID, element: sliceType.Elem(), low: copyRange(zero),
		length: copyRange(length), capacity: copyRange(capacity), capacityUpper: capacityUpper,
		startOffset: copyRange(zero), backingEnd: copyRange(capacity),
	}
	refreshSliceIndexProofsIR(value, proof, analysis)
	return proof, true
}

func staticSequenceLengthIR(function *FunctionIR, value *ValueIR, builtin string) (int64, bool) {
	if function == nil || value == nil || builtin != "len" && builtin != "cap" {
		return 0, false
	}
	if value.IsNil() {
		if _, isSlice := types.Unalias(value.Type).Underlying().(*types.Slice); isSlice {
			return 0, true
		}
	}
	if layout, ok := staticSliceLayoutOfIR(function, value, make(map[ValueID]bool)); ok {
		if builtin == "len" {
			return layout.length, true
		}
		return layout.capacity, true
	}
	typ := types.Unalias(value.Type).Underlying()
	if basic, ok := typ.(*types.Basic); ok && basic.Kind() == types.String && builtin == "len" && value.IsConst() && value.Const != nil && value.Const.Kind() == constant.String {
		return int64(len(constant.StringVal(value.Const))), true
	}
	if array, ok := typ.(*types.Array); ok {
		return array.Len(), true
	}
	if pointer, ok := typ.(*types.Pointer); ok {
		if array, ok := types.Unalias(pointer.Elem()).Underlying().(*types.Array); ok {
			return array.Len(), true
		}
	}
	return 0, false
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
		b.emit(asm.LoadImm(register, info.length, asm.DWord))
		return nil
	}
	if view, ok := b.analysis.packetsIR[id]; ok {
		if view.root == NoValue {
			return FormatError("packet view has no translated root")
		}
		b.loadPacketEndIR(view.root, register)
		if builtin == "len" {
			if err := b.loadIR(id, asm.R0); err != nil {
				return err
			}
			b.emit(asm.Sub.Reg(register, asm.R0))
		}
		return nil
	}
	if b.goMaps != nil && b.goMaps.persistent != nil {
		if global := b.goMaps.persistent.globalForValueIR(b.irFunction, id); global != nil {
			if resource, ok := b.mapResources[global.Name]; ok {
				b.emit(asm.LoadImm(register, int64(resource.maxEntries), asm.DWord))
				return nil
			}
		}
	}
	if length, ok := staticSequenceLengthIR(b.irFunction, value, builtin); ok {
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
	if isProgramArrayType(base.Type, b.packagePath) {
		return nil
	}
	if !b.analysis.indexValueProofsIR[index] {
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
	if len(results) != len(layout.offsets) {
		return FormatError("subprogram returned %d values for an ABI with %d result fields", len(results), len(layout.offsets))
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
		if layout.offsets[index] < 0 || layout.offsets[index] > math.MaxInt16 {
			return FormatError("subprogram result %d exceeds the stack addressing range", index+1)
		}
		b.emit(asm.LoadMem(asm.R2, asm.R10, b.resultPointer, asm.DWord))
		if layout.offsets[index] != 0 {
			b.emit(asm.Add.Imm(asm.R2, int32(layout.offsets[index])))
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
	fieldOffset := layout.offsets[extract.FieldIdx]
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
func boundedStringValueIR(value *ValueIR, analysis *functionAnalysis) bool {
	_, ok := boundedStringLengthIR(value, analysis, make(map[*ValueIR]bool))
	return ok
}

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
	destination, source, ok := copySliceLayoutsOfIR(call, b.analysis)
	if !ok {
		return FormatError("built-in copy requires pointer-free slices with fixed local backing and proven bounds")
	}
	elementSize := b.sizes.Sizeof(destination.element)
	if elementSize < 0 {
		return FormatError("built-in copy has an invalid element size")
	}
	maximum := min(destination.maximum, source.maximum)
	if maximum == 0 {
		b.emit(asm.LoadImm(asm.R0, 0, asm.DWord))
		return b.storeIR(call.ID, asm.R0)
	}

	exactCount := destination.length.min.Cmp(destination.length.max) == 0 && source.length.min.Cmp(source.length.max) == 0
	if exactCount {
		count := min(destination.length.min.Int64(), source.length.min.Int64())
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
	if destination.dynamicStart || source.dynamicStart {
		if !isScalar(destination.element) {
			return FormatError("dynamic slice offsets in copy currently require scalar elements")
		}
		if destination.backingMaximum > 8 || source.backingMaximum > 8 {
			return FormatError("dynamic slice offsets in copy require fixed backing arrays of at most 8 elements")
		}
		return b.lowerDynamicStartCopyIR(call, destination, source, maximum, elementSize)
	}
	if maximum > math.MaxInt32 {
		return FormatError("built-in copy exceeds the bounded unroll limit")
	}

	destinationBacking := b.irFunction.Value(destination.backing)
	sourceBacking := b.irFunction.Value(source.backing)
	if destinationBacking == nil || sourceBacking == nil {
		return FormatError("built-in copy backing is missing from module IR")
	}
	if err := b.loadIR(destinationBacking.ID, asm.R1); err != nil {
		return err
	}
	if err := b.loadIR(sourceBacking.ID, asm.R2); err != nil {
		return err
	}
	if err := b.addSliceStartOffset(asm.R1, destination.startOffset, elementSize); err != nil {
		return err
	}
	if err := b.addSliceStartOffset(asm.R2, source.startOffset, elementSize); err != nil {
		return err
	}
	stride := elementSize
	reverse := destinationBacking.ID == sourceBacking.ID && destination.startOffset > source.startOffset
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
		if isAggregateType(destination.element) {
			b.emit(asm.Mov.Reg(asm.R3, asm.R1), asm.Mov.Reg(asm.R4, asm.R2))
			if offset != 0 {
				b.emit(asm.Add.Imm(asm.R3, int32(offset)), asm.Add.Imm(asm.R4, int32(offset)))
			}
			if err := b.copyMemory(destination.element, asm.R4, asm.R3); err != nil {
				return err
			}
		} else {
			b.emit(
				asm.LoadMem(asm.R0, asm.R2, int16(offset), b.scalarSize(destination.element)),
				asm.StoreMem(asm.R1, int16(offset), asm.R0, b.scalarSize(destination.element)),
			)
		}
		if skip != "" {
			b.mark(skip)
		}
	}
	return nil
}

type localSliceMemoryLayoutIR struct {
	backing        ValueID
	element        types.Type
	startOffset    int64
	startRange     integerRange
	length         integerRange
	maximum        int64
	backingMaximum int64
	dynamicStart   bool
}

func dynamicSliceProofForValueIR(value *ValueIR, analysis *functionAnalysis) (dynamicSliceProofIR, bool) {
	proof, ok := dynamicSliceProofForValueSeenIR(value, analysis, make(map[ValueID]bool))
	if ok {
		// An append result is a slice value just like make and reslice results.
		// Cache its already-validated no-growth proof in the common slice map so
		// descriptor consumers such as len and cap see the same bound.
		if value != nil && value.Def != nil && analysis != nil &&
			(value.Def.Operation == IROpPhi || value.Def.Operation == IROpCall && value.Def.Call != nil && value.Def.Call.Builtin == "append") {
			if _, exists := analysis.dynamicSliceBoundsIR[value.Def]; !exists {
				analysis.dynamicSliceBoundsIR[value.Def] = proof
			}
		}
		refreshSliceIndexProofsIR(value, proof, analysis)
		seedSlicePointerFactIR(value, proof, analysis)
	}
	return proof, ok
}

func localStackPointerFactIR(value *ValueIR, at *InstructionIR, analysis *functionAnalysis, visiting map[ValueID]bool) (pointerFactIR, bool) {
	if value == nil || value.Function == nil || at == nil || analysis == nil || visiting[value.ID] {
		return pointerFactIR{}, false
	}
	visiting[value.ID] = true
	defer delete(visiting, value.ID)
	if pointer, ok := analysis.pointerAtIR(value, at); ok && pointer.kind == pointerStack && !pointer.invalidated &&
		(pointer.allocation != NoValue || pointer.externalStack) && pointer.offset.min != nil && pointer.offset.max != nil &&
		pointer.offset.min.Sign() >= 0 && pointer.allocationExtent > 0 {
		return pointer, true
	}
	function := value.Function
	if value.Def == nil {
		return pointerFactIR{}, false
	}
	if (value.Def.Operation == IROpConvert || value.Def.Operation == IROpChangeType) && len(value.Def.Args) == 1 {
		source := function.Value(value.Def.Args[0])
		if source != nil && (isUnsafePointerType(value.Type) || isUnsafePointerType(source.Type) || isSliceType(value.Type)) {
			return localStackPointerFactIR(source, at, analysis, visiting)
		}
	}
	if value.Def.Operation == IROpCall && value.Def.Call != nil {
		call := value.Def
		if isUnsafeBuiltinCallIR(call.Call, "Add") && len(call.Call.Args) == 2 {
			base := function.Value(call.Call.Args[0])
			deltaValue := function.Value(call.Call.Args[1])
			if base == nil || deltaValue == nil || !isInteger(deltaValue.Type) {
				return pointerFactIR{}, false
			}
			baseFact, ok := localStackPointerFactIR(base, at, analysis, visiting)
			delta, constant := constantInt64IR(function, deltaValue.ID)
			if !ok || !constant || baseFact.offset.min == nil || baseFact.offset.max == nil ||
				baseFact.offset.min.Cmp(baseFact.offset.max) != 0 {
				return pointerFactIR{}, false
			}
			offset := new(big.Int).Add(baseFact.offset.min, big.NewInt(delta))
			if offset.Sign() < 0 || offset.Cmp(big.NewInt(baseFact.allocationExtent)) > 0 || !offset.IsInt64() {
				return pointerFactIR{}, false
			}
			baseFact.offset = exactRange(offset)
			baseFact.extent = baseFact.allocationExtent - offset.Int64()
			baseFact.alignment = gcd(baseFact.alignment, int(new(big.Int).Abs(big.NewInt(delta)).Int64()))
			return baseFact, true
		}
		if isUnsafeSliceDataCallIR(call.Call) && len(call.Call.Args) == 1 {
			source := function.Value(call.Call.Args[0])
			if source == nil {
				return pointerFactIR{}, false
			}
			return localStackPointerFactIR(source, at, analysis, visiting)
		}
		if isUnsafeSliceCallIR(call.Call) {
			_, pointer, ok := unsafeSliceProofIR(call, analysis)
			return pointer, ok && pointer.kind == pointerStack
		}
	}
	if _, slice := types.Unalias(value.Type).Underlying().(*types.Slice); !slice {
		return pointerFactIR{}, false
	}
	proof, ok := dynamicSliceProofForValueSeenIR(value, analysis, make(map[ValueID]bool))
	if !ok || proof.backing == NoValue || proof.element == nil || proof.capacityUpper <= 0 {
		return pointerFactIR{}, false
	}
	backing := function.Value(proof.backing)
	if backing == nil || backing.ID == value.ID {
		if pointer, ok := analysis.pointerAtIR(value, at); ok && pointer.kind == pointerStack {
			return pointer, true
		}
		return pointerFactIR{}, false
	}
	base, ok := localStackPointerFactIR(backing, at, analysis, visiting)
	if !ok {
		return pointerFactIR{}, false
	}
	stride := analysis.sizes.Sizeof(proof.element)
	if stride <= 0 || proof.capacityUpper > math.MaxInt64/stride {
		return pointerFactIR{}, false
	}
	var offsetRange integerRange
	if layout, static := staticSliceLayoutOfIR(function, value, make(map[ValueID]bool)); static {
		if layout.offset < 0 || layout.offset > math.MaxInt64/stride {
			return pointerFactIR{}, false
		}
		offsetRange = addExactOffset(base.offset, layout.offset*stride)
	} else if proof.startOffset.min != nil && proof.startOffset.max != nil && proof.startOffset.min.Sign() >= 0 && proof.startOffset.max.IsInt64() &&
		(proof.startOffset.min.Cmp(proof.startOffset.max) == 0 || value.Def.Operation == IROpPhi || base.externalStack) {
		if proof.startOffset.max.Int64() > math.MaxInt64/stride {
			return pointerFactIR{}, false
		}
		offsetRange = addExactRanges(base.offset, multiplyRange(proof.startOffset, stride))
	} else {
		return pointerFactIR{}, false
	}
	if offsetRange.min == nil || offsetRange.max == nil || offsetRange.min.Sign() < 0 ||
		offsetRange.max.Cmp(big.NewInt(base.allocationExtent)) > 0 || !offsetRange.max.IsInt64() {
		return pointerFactIR{}, false
	}
	remaining := base.allocationExtent - offsetRange.min.Int64()
	capacityBytes := proof.capacityUpper * stride
	if capacityBytes > remaining {
		capacityBytes = remaining
	}
	base.offset = offsetRange
	base.extent = capacityBytes
	base.alignment = gcd(base.alignment, int(analysis.sizes.Alignof(proof.element)))
	return base, true
}

func seedSlicePointerFactIR(value *ValueIR, proof dynamicSliceProofIR, analysis *functionAnalysis) {
	if value == nil || value.Def == nil || analysis == nil || proof.capacityUpper <= 0 {
		return
	}
	if pointer, ok := localStackPointerFactIR(value, value.Def, analysis, make(map[ValueID]bool)); ok {
		rememberPointerFactAfterIR(value.Def, value.ID, pointer, analysis)
	}
}

func rememberPointerFactAfterIR(definition *InstructionIR, id ValueID, pointer pointerFactIR, analysis *functionAnalysis) {
	if definition == nil || definition.Block == nil || definition.Block.Function == nil || analysis == nil || id == NoValue ||
		!isAddressablePointerKind(pointer.kind) || pointer.invalidated ||
		(pointer.kind == pointerStack && pointer.allocation == NoValue && !pointer.externalStack) {
		return
	}
	function := definition.Block.Function
	known := map[ValueID]pointerFactIR{id: pointer}
	for pass := 0; pass < len(function.Values); pass++ {
		changed := false
		for _, value := range function.Values {
			if value == nil || value.ID == id || value.Def == nil || value.Def.Block == nil {
				continue
			}
			derived, ok := pointerAliasFactIR(value, known, analysis)
			if ok {
				if prior, exists := known[value.ID]; !exists || !samePointerFactIR(prior, derived) {
					known[value.ID] = derived
					changed = true
				}
			}
		}
		if !changed {
			break
		}
	}
	for _, block := range function.Blocks {
		for _, instruction := range block.Instructions {
			if instruction == nil || instruction == definition || !instructionDominatedByIR(definition, instruction) {
				continue
			}
			state, ok := analysis.stateBeforeIR[instruction]
			if !ok {
				continue
			}
			changed := false
			for valueID, fact := range known {
				value := function.Value(valueID)
				if value == nil || value.Def == instruction || value.Def != nil && !instructionDominatedByIR(value.Def, instruction) ||
					state.invalidMemory[fact.allocation] {
					continue
				}
				state.pointers[valueID] = fact
				state.nonNil[valueID] = true
				if instruction.Operation == IROpUnOp && instruction.Token == token.MUL && len(instruction.Args) == 1 &&
					instruction.Args[0] == valueID && analysis.sizes != nil {
					accessSize := analysis.sizes.Sizeof(instruction.Type)
					if accessSize > 0 && fact.extent >= accessSize && fact.allocationExtent > 0 &&
						fact.offset.min != nil && fact.offset.max != nil && fact.offset.min.Sign() >= 0 &&
						new(big.Int).Add(fact.offset.max, big.NewInt(accessSize)).Cmp(big.NewInt(fact.allocationExtent)) <= 0 {
						analysis.safeDereferencesIR[instruction] = true
					}
				}
				changed = true
			}
			if changed {
				analysis.stateBeforeIR[instruction] = state
			}
		}
	}
}

func pointerAliasFactIR(value *ValueIR, known map[ValueID]pointerFactIR, analysis *functionAnalysis) (pointerFactIR, bool) {
	if value == nil || value.Def == nil {
		return pointerFactIR{}, false
	}
	function := value.Function
	if value.Def.Operation == IROpIndexAddr && len(value.Def.Args) == 2 && analysis != nil && analysis.indexProofsIR[value.Def] {
		baseValue := function.Value(value.Def.Args[0])
		base, ok := known[value.Def.Args[0]]
		if !ok || baseValue == nil || !isAddressablePointerKind(base.kind) || base.invalidated ||
			(base.kind == pointerStack && base.allocation == NoValue && !base.externalStack) || base.offset.min == nil || base.offset.max == nil || base.allocationExtent <= 0 {
			return pointerFactIR{}, false
		}
		var element types.Type
		switch typ := types.Unalias(baseValue.Type).Underlying().(type) {
		case *types.Slice:
			element = typ.Elem()
		case *types.Pointer:
			if array, ok := types.Unalias(typ.Elem()).Underlying().(*types.Array); ok {
				element = array.Elem()
			}
		case *types.Array:
			element = typ.Elem()
		}
		if !isMemoryType(element) || analysis.sizes == nil {
			return pointerFactIR{}, false
		}
		stride := analysis.sizes.Sizeof(element)
		if stride <= 0 {
			return pointerFactIR{}, false
		}
		indexRange, proven := analysis.indexRangesIR[value.Def]
		if !proven {
			index, constant := constantInt64IR(function, value.Def.Args[1])
			if !constant {
				return pointerFactIR{}, false
			}
			indexRange = exactRange(big.NewInt(index))
		}
		if indexRange.min == nil || indexRange.max == nil || indexRange.min.Sign() < 0 {
			return pointerFactIR{}, false
		}
		offset := addExactRanges(base.offset, multiplyRange(indexRange, stride))
		if offset.min == nil || offset.max == nil || offset.min.Sign() < 0 ||
			new(big.Int).Add(offset.max, big.NewInt(stride)).Cmp(big.NewInt(base.allocationExtent)) > 0 {
			return pointerFactIR{}, false
		}
		base.offset = offset
		base.extent = stride
		base.alignment = gcd(base.alignment, int(analysis.sizes.Alignof(element)))
		return base, true
	}
	if (value.Def.Operation == IROpConvert || value.Def.Operation == IROpChangeType) && len(value.Def.Args) == 1 {
		if pointer, ok := known[value.Def.Args[0]]; ok && (isUnsafePointerType(value.Type) || isUnsafePointerType(function.Value(value.Def.Args[0]).Type) || isSliceType(value.Type)) {
			return pointer, true
		}
	}
	if value.Def.Operation == IROpUnOp && value.Def.Token == token.MUL && isPointerType(value.Type) && len(value.Def.Args) == 1 {
		var found pointerFactIR
		for _, block := range function.Blocks {
			for _, store := range block.Instructions {
				if store == nil || store.Operation != IROpStore || len(store.Args) != 2 || store.Args[0] != value.Def.Args[0] ||
					!instructionDominatedByIR(store, value.Def) {
					continue
				}
				candidate, ok := known[store.Args[1]]
				if !ok {
					continue
				}
				if found.kind != 0 && !samePointerFactIR(found, candidate) {
					return pointerFactIR{}, false
				}
				found = candidate
			}
		}
		return found, found.kind == pointerStack
	}
	if value.Def.Operation == IROpPhi {
		var found pointerFactIR
		for _, edge := range value.Def.PhiEdges {
			candidate, ok := known[edge.Value]
			if !ok {
				return pointerFactIR{}, false
			}
			if found.kind == 0 {
				found = candidate
				continue
			}
			merged, ok := joinPointerFactsIR(found, candidate, false)
			if !ok || merged.kind != pointerStack {
				return pointerFactIR{}, false
			}
			found = merged
		}
		return found, found.kind == pointerStack
	}
	if value.Def.Operation == IROpCall && value.Def.Call != nil && isUnsafeBuiltinCallIR(value.Def.Call, "Add") && len(value.Def.Call.Args) == 2 {
		base, ok := known[value.Def.Call.Args[0]]
		deltaValue := function.Value(value.Def.Call.Args[1])
		delta, constant := constantInt64IR(function, value.Def.Call.Args[1])
		if !ok || deltaValue == nil || !constant || base.offset.min == nil || base.offset.max == nil || base.offset.min.Cmp(base.offset.max) != 0 {
			return pointerFactIR{}, false
		}
		offset := new(big.Int).Add(base.offset.min, big.NewInt(delta))
		if offset.Sign() < 0 || offset.Cmp(big.NewInt(base.allocationExtent)) > 0 || !offset.IsInt64() {
			return pointerFactIR{}, false
		}
		base.offset = exactRange(offset)
		base.extent = base.allocationExtent - offset.Int64()
		base.alignment = gcd(base.alignment, int(new(big.Int).Abs(big.NewInt(delta)).Int64()))
		return base, true
	}
	return pointerFactIR{}, false
}

func samePointerFactIR(left, right pointerFactIR) bool {
	return left.kind == right.kind && left.allocation == right.allocation && left.externalStack == right.externalStack &&
		left.allocationExtent == right.allocationExtent && left.offset.min != nil && right.offset.min != nil &&
		left.offset.max != nil && right.offset.max != nil && left.offset.min.Cmp(right.offset.min) == 0 &&
		left.offset.max.Cmp(right.offset.max) == 0 && left.extent == right.extent && !left.invalidated && !right.invalidated
}

func instructionDominatedByIR(definition, instruction *InstructionIR) bool {
	if definition == nil || instruction == nil || definition.Block == nil || instruction.Block == nil ||
		definition.Block.Function != instruction.Block.Function {
		return false
	}
	if definition.Block == instruction.Block {
		for _, candidate := range definition.Block.Instructions {
			if candidate == definition {
				return true
			}
			if candidate == instruction {
				return false
			}
		}
		return false
	}
	return definition.Block.Dominates(instruction.Block)
}

// refreshSliceIndexProofsIR refines accesses using the flow state at each
// access. A slice made with a bounded runtime length can have a minimum length
// of zero at its creation and a positive minimum after a dominating guard.
// Use that later state only when it proves the complete index range is within
// the slice's runtime length.
func refreshSliceIndexProofsIR(value *ValueIR, proof dynamicSliceProofIR, analysis *functionAnalysis) {
	if value == nil || value.Function == nil || analysis == nil || proof.backing == NoValue || proof.element == nil {
		return
	}
	function := value.Function
	for _, block := range function.Blocks {
		for _, access := range block.Instructions {
			if access == nil || access.Operation != IROpIndex && access.Operation != IROpIndexAddr ||
				len(access.Args) != 2 || access.Args[0] != value.ID {
				continue
			}
			state, ok := analysis.stateBeforeIR[access]
			if !ok {
				continue
			}
			indexRange := rangeOfValueIR(function, access.Args[1], state)
			lengthRange := sliceLengthRangeAtIR(value, proof, access, analysis, make(map[ValueID]bool))
			if indexRange.min == nil || indexRange.max == nil || indexRange.min.Sign() < 0 {
				continue
			}
			withinLength := lengthRange.min != nil && indexRange.max.Cmp(lengthRange.min) < 0
			if !withinLength {
				withinLength = sliceIndexGuardDominatesIR(function, value.ID, access.Args[1], access)
			}
			if !withinLength {
				continue
			}
			analysis.indexRangesIR[access] = copyRange(indexRange)
			if access.Operation == IROpIndexAddr {
				analysis.indexProofsIR[access] = true
			} else {
				analysis.indexValueProofsIR[access] = true
			}
		}
	}
}

func sliceLengthRangeAtIR(value *ValueIR, proof dynamicSliceProofIR, at *InstructionIR, analysis *functionAnalysis, visiting map[ValueID]bool) integerRange {
	if value == nil || at == nil || analysis == nil || at.Block == nil || at.Block.Function != value.Function || visiting[value.ID] {
		return integerRange{}
	}
	state, ok := analysis.stateBeforeIR[at]
	if !ok {
		return integerRange{}
	}
	visiting[value.ID] = true
	defer delete(visiting, value.ID)
	if layout, ok := staticSliceLayoutOfIR(value.Function, value, make(map[ValueID]bool)); ok {
		return exactRange(big.NewInt(layout.length))
	}
	// A dominating len(slice) call carries branch refinements that the original
	// length operand of make may not. For example, after `if len(values) == 0 {
	// return }`, the same len call has a proven positive lower bound. Use that
	// fact at later indexes while keeping it within the previously validated
	// slice-length range.
	if observed := observedSliceLengthAtIR(value.Function, value.ID, at); observed != nil {
		observedRange := rangeOfValueIR(value.Function, observed.ID, state)
		if observedRange.min != nil && observedRange.max != nil {
			bounded := intersectRange(observedRange, proof.length)
			if bounded.min != nil && bounded.max != nil && state.nonZero[observed.ID] && bounded.min.Sign() == 0 {
				bounded.min.SetInt64(1)
			}
			if bounded.min != nil && bounded.max != nil && bounded.min.Cmp(bounded.max) <= 0 {
				return bounded
			}
		}
	}
	if value.Def != nil {
		switch value.Def.Operation {
		case IROpMakeSlice:
			if len(value.Def.Args) > 0 {
				return rangeOfValueIR(value.Function, value.Def.Args[0], state)
			}
		case IROpSlice:
			if len(value.Def.Args) >= 4 {
				baseValue := value.Function.Value(value.Def.Args[0])
				baseProof, bounded := dynamicSliceProofForValueSeenIR(baseValue, analysis, make(map[ValueID]bool))
				if bounded {
					baseLength := sliceLengthRangeAtIR(baseValue, baseProof, at, analysis, visiting)
					low, high := exactRange(new(big.Int)), baseLength
					if value.Def.Args[1] != NoValue {
						low = rangeOfValueIR(value.Function, value.Def.Args[1], state)
					}
					if value.Def.Args[2] != NoValue {
						high = rangeOfValueIR(value.Function, value.Def.Args[2], state)
					}
					if low.min != nil && high.min != nil {
						return orderedDifferenceRangeIR(high, low)
					}
				}
			}
		case IROpCall:
			if value.Def.Call != nil && value.Def.Call.Builtin == "append" {
				if proof.length.min != nil && proof.length.max != nil {
					return copyRange(proof.length)
				}
			}
		}
	}
	if lengthID := sliceDescriptorValueIR(value.Function, value.ID, "len"); lengthID != NoValue {
		return rangeOfValueIR(value.Function, lengthID, state)
	}
	return copyRange(proof.length)
}

func observedSliceLengthAtIR(function *FunctionIR, slice ValueID, at *InstructionIR) *ValueIR {
	if function == nil || slice == NoValue || at == nil {
		return nil
	}
	var latest *ValueIR
	for _, candidate := range function.Values {
		if candidate == nil || candidate.Def == nil || candidate.Def.Operation != IROpCall || candidate.Def.Call == nil ||
			candidate.Def.Call.Builtin != "len" || len(candidate.Def.Call.Args) != 1 || candidate.Def.Call.Args[0] != slice ||
			!instructionDominatedByIR(candidate.Def, at) {
			continue
		}
		if latest == nil || candidate.Def.Position > latest.Def.Position {
			latest = candidate
		}
	}
	return latest
}

// sliceIndexGuardDominatesIR recognizes the true branch of `index < len(slice)`
// when it dominates an access. This preserves the strict relationship proved by
// the source guard even when interval analysis cannot express it as disjoint
// numeric ranges, as with a dynamic append result whose length is in [1, cap].
func sliceIndexGuardDominatesIR(function *FunctionIR, slice, index ValueID, access *InstructionIR) bool {
	if function == nil || slice == NoValue || index == NoValue || access == nil || access.Block == nil {
		return false
	}
	for _, length := range function.Values {
		if length == nil || length.Def == nil || length.Def.Operation != IROpCall || length.Def.Call == nil ||
			length.Def.Call.Builtin != "len" || len(length.Def.Call.Args) != 1 || length.Def.Call.Args[0] != slice {
			continue
		}
		for _, condition := range function.Values {
			if condition == nil || condition.Def == nil || condition.Def.Operation != IROpBinOp || len(condition.Def.Args) != 2 ||
				!instructionDominatedByIR(length.Def, condition.Def) {
				continue
			}
			strictlyBelow := condition.Def.Token == token.LSS && condition.Def.Args[0] == index && condition.Def.Args[1] == length.ID ||
				condition.Def.Token == token.GTR && condition.Def.Args[0] == length.ID && condition.Def.Args[1] == index
			if !strictlyBelow || !instructionDominatedByIR(condition.Def, access) {
				continue
			}
			for _, block := range function.Blocks {
				for _, branch := range block.Instructions {
					if branch == nil || branch.Operation != IROpIf || len(branch.Args) != 1 || branch.Args[0] != condition.ID ||
						len(branch.Targets) < 1 || !instructionDominatedByIR(branch, access) {
						continue
					}
					if branch.Targets[0] != nil && branch.Targets[0].Dominates(access.Block) {
						return true
					}
				}
			}
		}
	}
	return false
}

func dynamicSliceProofForValueSeenIR(value *ValueIR, analysis *functionAnalysis, visiting map[ValueID]bool) (dynamicSliceProofIR, bool) {
	if value == nil || analysis == nil {
		return dynamicSliceProofIR{}, false
	}
	if visiting[value.ID] {
		return dynamicSliceProofIR{}, false
	}
	visiting[value.ID] = true
	defer delete(visiting, value.ID)
	// Static MIR slice layouts are proofs too. The SSA analysis had this
	// fast-path in dynamicSliceProofOfWithParameters, but the MIR lookup used by
	// call-argument and descriptor planning only checked the dynamic sidecars.
	// As a result, a fixed literal spread into a variadic subprogram lost its
	// length/capacity proof at the call boundary, even though its backing and
	// bounds are fully represented by the MIR value graph.
	if value.Function != nil {
		if layout, ok := staticSliceLayoutOfIR(value.Function, value, make(map[ValueID]bool)); ok {
			if layout.offset < 0 || layout.capacity < 0 || layout.offset > math.MaxInt64-layout.capacity {
				return dynamicSliceProofIR{}, false
			}
			return dynamicSliceProofIR{
				backing: layout.backing, element: layout.element,
				low:           exactRange(big.NewInt(0)),
				length:        exactRange(big.NewInt(layout.length)),
				capacity:      exactRange(big.NewInt(layout.capacity)),
				capacityUpper: layout.capacity,
				startOffset:   exactRange(big.NewInt(layout.offset)),
				backingEnd:    exactRange(big.NewInt(layout.offset + layout.capacity)),
			}, true
		}
	}
	if value.Kind == ValParam {
		proof, ok := analysis.parameterSliceProofsIR[value]
		return proof, ok
	}
	if value.Def == nil {
		return dynamicSliceProofIR{}, false
	}
	if value.Def.Operation == IROpCall && value.Def.Call != nil && isUnsafeSliceCallIR(value.Def.Call) {
		if proof, _, ok := unsafeSliceProofIR(value.Def, analysis); ok {
			analysis.dynamicSliceBoundsIR[value.Def] = proof
			return proof, true
		}
	}
	if proof, ok := analysis.dynamicSliceBoundsIR[value.Def]; ok {
		return proof, true
	}
	if value.Def.Operation == IROpMakeSlice {
		if proof, ok := dynamicMakeSliceProofIR(value, analysis); ok {
			return proof, true
		}
	}
	if value.Def.Operation == IROpSlice {
		if proof, ok := ensureDynamicSliceBoundsSeenIR(value.Def, analysis, visiting); ok {
			return proof, true
		}
	}
	if proof, ok := analysis.dynamicPhiSlicesIR[value.Def]; ok {
		return proof, true
	}
	if value.Def.Operation == IROpPhi {
		if proof, ok := mergeDynamicSlicePhiProofIR(value, analysis, visiting); ok {
			return proof, true
		}
	}
	if proof, ok := analysis.dynamicAppendBoundsIR[value.Def]; ok {
		return proof.result, true
	}
	return dynamicSliceProofIR{}, false
}

func mergeDynamicSlicePhiProofIR(value *ValueIR, analysis *functionAnalysis, visiting map[ValueID]bool) (dynamicSliceProofIR, bool) {
	if value == nil || value.Def == nil || value.Def.Operation != IROpPhi || value.Function == nil || analysis == nil ||
		len(value.Def.PhiEdges) == 0 {
		return dynamicSliceProofIR{}, false
	}
	var merged dynamicSliceProofIR
	hasNonNil := false
	hasNil := false
	hasSelfShrink := false
	hasSelfAppend := false
	for _, edge := range value.Def.PhiEdges {
		incoming := value.Function.Value(edge.Value)
		if incoming != nil && incoming.IsNil() {
			hasNil = true
			continue
		}
		if incoming != nil && isSelfShrinkingSubsequenceIR(incoming, value, make(map[*ValueIR]bool)) {
			hasSelfShrink = true
			continue
		}
		if incoming != nil && isSelfAppendingSliceIR(incoming, value, make(map[*ValueIR]bool)) {
			hasSelfAppend = true
			continue
		}
		proof, ok := dynamicSliceProofForValueSeenIR(incoming, analysis, visiting)
		if !ok || proof.backing == NoValue || proof.element == nil || proof.low.min == nil || proof.low.max == nil ||
			proof.length.min == nil || proof.length.max == nil ||
			proof.capacity.min == nil || proof.capacity.max == nil || proof.startOffset.min == nil || proof.startOffset.max == nil ||
			proof.backingEnd.min == nil || proof.backingEnd.max == nil || proof.capacityUpper < 0 {
			return dynamicSliceProofIR{}, false
		}
		if !hasNonNil {
			merged = proof
			hasNonNil = true
			continue
		}
		if merged.backing != proof.backing || !types.Identical(types.Unalias(merged.element), types.Unalias(proof.element)) {
			// Allow multi-backing slice Phi normalization when element types match
			// and the phi does not simply join two plain fixed local stack arrays
			// in a root function (preserving SliceDescriptorDifferentBackingPhiRejected).
			if !types.Identical(types.Unalias(merged.element), types.Unalias(proof.element)) ||
				!allowMultiBackingSlicePhiIR(value, merged.backing, proof.backing, analysis) {
				return dynamicSliceProofIR{}, false
			}
		}
		merged.startOffset = integerRange{min: minBig(merged.startOffset.min, proof.startOffset.min), max: maxBig(merged.startOffset.max, proof.startOffset.max)}
		merged.backingEnd = integerRange{min: minBig(merged.backingEnd.min, proof.backingEnd.min), max: maxBig(merged.backingEnd.max, proof.backingEnd.max)}
		merged.low = integerRange{min: minBig(merged.low.min, proof.low.min), max: maxBig(merged.low.max, proof.low.max)}
		merged.length = integerRange{min: minBig(merged.length.min, proof.length.min), max: maxBig(merged.length.max, proof.length.max)}
		merged.capacity = integerRange{min: minBig(merged.capacity.min, proof.capacity.min), max: maxBig(merged.capacity.max, proof.capacity.max)}
		merged.capacityUpper = max(merged.capacityUpper, proof.capacityUpper)
	}
	if !hasNonNil {
		return dynamicSliceProofIR{}, false
	}
	if hasNil || hasSelfShrink {
		merged.length.min = new(big.Int)
		merged.capacity.min = new(big.Int)
		if hasSelfShrink && merged.backingEnd.max != nil {
			merged.startOffset.max = new(big.Int).Set(merged.backingEnd.max)
		}
	}
	if hasSelfAppend && merged.capacity.max != nil {
		merged.length.max = new(big.Int).Set(merged.capacity.max)
	}
	return merged, true
}

func isSelfAppendingSliceIR(candidate, target *ValueIR, seen map[*ValueIR]bool) bool {
	if candidate == nil || target == nil || candidate.Function == nil || seen[candidate] {
		return false
	}
	if candidate == target {
		return true
	}
	seen[candidate] = true
	if candidate.Def == nil {
		return false
	}
	switch candidate.Def.Operation {
	case IROpCall:
		if candidate.Def.Call != nil && candidate.Def.Call.Builtin == "append" && len(candidate.Def.Call.Args) >= 1 {
			return isSelfAppendingSliceIR(candidate.Function.Value(candidate.Def.Call.Args[0]), target, seen)
		}
	case IROpPhi:
		for _, edge := range candidate.Def.PhiEdges {
			if isSelfAppendingSliceIR(candidate.Function.Value(edge.Value), target, seen) {
				return true
			}
		}
	}
	return false
}

func localSliceMemoryLayoutOfIR(value *ValueIR, analysis *functionAnalysis, sizes types.Sizes) (localSliceMemoryLayoutIR, bool) {
	if value == nil || value.Function == nil {
		return localSliceMemoryLayoutIR{}, false
	}
	sliceType, ok := types.Unalias(value.Type).Underlying().(*types.Slice)
	if !ok || !isMemoryType(sliceType.Elem()) {
		return localSliceMemoryLayoutIR{}, false
	}
	stride, alignment := sizes.Sizeof(sliceType.Elem()), sizes.Alignof(sliceType.Elem())
	if stride < 0 || alignment <= 0 || alignment > 8 {
		return localSliceMemoryLayoutIR{}, false
	}
	if value.IsNil() {
		return localSliceMemoryLayoutIR{element: sliceType.Elem(), length: exactRange(new(big.Int))}, true
	}
	if layout, ok := staticSliceLayoutOfIR(value.Function, value, make(map[ValueID]bool)); ok {
		return localSliceMemoryLayoutIR{
			backing: layout.backing, element: layout.element, startOffset: layout.offset,
			startRange: exactRange(big.NewInt(layout.offset)), length: exactRange(big.NewInt(layout.length)),
			maximum: layout.length, backingMaximum: layout.capacity,
		}, true
	}
	proof, ok := dynamicSliceProofForValueIR(value, analysis)
	if !ok || proof.startOffset.min == nil || proof.startOffset.max == nil || !proof.startOffset.min.IsInt64() ||
		proof.startOffset.min.Cmp(proof.startOffset.max) != 0 || proof.length.min == nil || proof.length.max == nil ||
		proof.length.min.Sign() < 0 || !proof.length.max.IsInt64() || proof.capacityUpper < 0 {
		return localSliceMemoryLayoutIR{}, false
	}
	maximum := proof.length.max.Int64()
	if maximum > proof.capacityUpper {
		return localSliceMemoryLayoutIR{}, false
	}
	return localSliceMemoryLayoutIR{
		backing: proof.backing, element: proof.element, startOffset: proof.startOffset.min.Int64(),
		startRange: copyRange(proof.startOffset), length: copyRange(proof.length),
		maximum: maximum, backingMaximum: proof.capacityUpper,
	}, true
}

func copySliceLayoutOfIR(value *ValueIR, analysis *functionAnalysis, sizes types.Sizes) (localSliceMemoryLayoutIR, bool) {
	if value == nil || value.Function == nil {
		return localSliceMemoryLayoutIR{}, false
	}
	sliceType, ok := types.Unalias(value.Type).Underlying().(*types.Slice)
	if !ok || !isMemoryType(sliceType.Elem()) {
		return localSliceMemoryLayoutIR{}, false
	}
	if value.IsNil() {
		return localSliceMemoryLayoutIR{element: sliceType.Elem(), startRange: exactRange(new(big.Int)), length: exactRange(new(big.Int))}, true
	}
	if _, info, isROSlice := rodataSliceGlobalForValueIR(value.Function, value, analysis.globals); isROSlice && info.length >= 0 {
		return localSliceMemoryLayoutIR{
			backing: value.ID, element: sliceType.Elem(), startOffset: 0,
			startRange: exactRange(new(big.Int)), length: exactRange(big.NewInt(info.length)),
			maximum: info.length, backingMaximum: info.length,
		}, true
	}
	if layout, ok := staticSliceLayoutOfIR(value.Function, value, make(map[ValueID]bool)); ok {
		return localSliceMemoryLayoutIR{
			backing: layout.backing, element: layout.element, startOffset: layout.offset,
			startRange: exactRange(big.NewInt(layout.offset)), length: exactRange(big.NewInt(layout.length)),
			maximum: layout.length, backingMaximum: layout.capacity,
		}, true
	}
	proof, ok := dynamicSliceProofForValueIR(value, analysis)
	if !ok || proof.backing == NoValue || proof.startOffset.min == nil || proof.startOffset.max == nil ||
		proof.startOffset.min.Sign() < 0 || !proof.startOffset.min.IsInt64() || !proof.startOffset.max.IsInt64() ||
		proof.length.min == nil || proof.length.max == nil || proof.length.min.Sign() < 0 || !proof.length.max.IsInt64() ||
		proof.backingEnd.min == nil || proof.backingEnd.max == nil || proof.backingEnd.min.Sign() < 0 || !proof.backingEnd.max.IsInt64() || proof.capacityUpper < 0 {
		return localSliceMemoryLayoutIR{}, false
	}
	backing := value.Function.Value(proof.backing)
	if backing == nil {
		return localSliceMemoryLayoutIR{}, false
	}
	backingMaximum := int64(-1)
	if layout, static := staticSliceLayoutOfIR(value.Function, backing, make(map[ValueID]bool)); static {
		backingMaximum = layout.capacity
	} else if backingProof, bounded := dynamicSliceProofForValueIR(backing, analysis); bounded {
		backingMaximum = backingProof.capacityUpper
	}
	if backingMaximum < 0 || proof.backingEnd.max.Cmp(big.NewInt(backingMaximum)) > 0 {
		return localSliceMemoryLayoutIR{}, false
	}
	maximum := proof.length.max.Int64()
	if maximum > proof.capacityUpper {
		return localSliceMemoryLayoutIR{}, false
	}
	return localSliceMemoryLayoutIR{
		backing: proof.backing, element: proof.element, startOffset: proof.startOffset.min.Int64(),
		startRange: copyRange(proof.startOffset), length: copyRange(proof.length), maximum: maximum,
		backingMaximum: backingMaximum, dynamicStart: proof.startOffset.min.Cmp(proof.startOffset.max) != 0,
	}, true
}

func copySliceLayoutsOfIR(call *InstructionIR, analysis *functionAnalysis) (localSliceMemoryLayoutIR, localSliceMemoryLayoutIR, bool) {
	if call == nil || call.Call == nil || analysis == nil || call.Block == nil || call.Block.Function == nil || len(call.Call.Args) != 2 {
		return localSliceMemoryLayoutIR{}, localSliceMemoryLayoutIR{}, false
	}
	function := call.Block.Function
	destination, source := function.Value(call.Call.Args[0]), function.Value(call.Call.Args[1])
	if destination == nil || source == nil {
		return localSliceMemoryLayoutIR{}, localSliceMemoryLayoutIR{}, false
	}
	destinationType, destinationOK := types.Unalias(destination.Type).Underlying().(*types.Slice)
	if !destinationOK {
		return localSliceMemoryLayoutIR{}, localSliceMemoryLayoutIR{}, false
	}
	destinationLayout, destinationOK := copySliceLayoutOfIR(destination, analysis, analysis.sizes)
	if !destinationOK {
		return localSliceMemoryLayoutIR{}, localSliceMemoryLayoutIR{}, false
	}
	// Reject read-only destinations (e.g. .rodata or unsafe.StringData-derived slices).
	if _, _, isRODst := rodataSliceGlobalForValueIR(function, destination, analysis.globals); isRODst {
		return localSliceMemoryLayoutIR{}, localSliceMemoryLayoutIR{}, false
	}
	if prov := provenanceForValueIR(destination, call, analysis); prov.readOnly {
		return localSliceMemoryLayoutIR{}, localSliceMemoryLayoutIR{}, false
	}
	if isStringType(source.Type) && isByteType(destinationType.Elem()) {
		maximum, bounded := boundedStringLengthIR(source, analysis, make(map[*ValueIR]bool))
		if !bounded {
			return localSliceMemoryLayoutIR{}, localSliceMemoryLayoutIR{}, false
		}
		// copy([]byte, string) is lowered by lowerBuiltinCopyStringIR, which
		// reads the runtime string descriptor directly. The shared semantic
		// proof still needs a compatible fixed upper bound for the source side,
		// but no writable backing pointer exists for a Go string.
		sourceLength := integerRange{min: new(big.Int), max: big.NewInt(maximum)}
		if exact, known := exactStringLength(source); known {
			sourceLength = exactRange(big.NewInt(exact))
		}
		sourceLayout := localSliceMemoryLayoutIR{
			element: destinationType.Elem(), startRange: exactRange(new(big.Int)),
			length: sourceLength, maximum: maximum,
		}
		return destinationLayout, sourceLayout, true
	}
	sourceType, sourceOK := types.Unalias(source.Type).Underlying().(*types.Slice)
	if !sourceOK || !types.Identical(types.Unalias(destinationType.Elem()), types.Unalias(sourceType.Elem())) {
		return localSliceMemoryLayoutIR{}, localSliceMemoryLayoutIR{}, false
	}
	sourceLayout, sourceOK := copySliceLayoutOfIR(source, analysis, analysis.sizes)
	if !destinationOK || !sourceOK || !types.Identical(types.Unalias(destinationLayout.element), types.Unalias(sourceLayout.element)) {
		return localSliceMemoryLayoutIR{}, localSliceMemoryLayoutIR{}, false
	}
	return destinationLayout, sourceLayout, true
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
	if maximum < 0 || maximum > 8 || elementSize <= 0 || destination.backing == NoValue || source.backing == NoValue {
		return FormatError("dynamic slice copy has no bounded scalar backing layout")
	}
	destinationBacking := b.irFunction.Value(destination.backing)
	sourceBacking := b.irFunction.Value(source.backing)
	if destinationBacking == nil || sourceBacking == nil {
		return FormatError("dynamic copy backing is missing from module IR")
	}
	if err := b.loadIR(destinationBacking.ID, asm.R1); err != nil {
		return err
	}
	if err := b.loadIR(sourceBacking.ID, asm.R2); err != nil {
		return err
	}
	if destination.backing == source.backing {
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
	if !layout.dynamicStart {
		if layout.startOffset < 0 {
			return FormatError("copy slice has a negative backing offset")
		}
		b.emit(asm.LoadImm(register, layout.startOffset, asm.DWord))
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
		for sourceIndex := int64(0); sourceIndex < source.backingMaximum; sourceIndex++ {
			if sourceIndex < index {
				continue
			}
			next := b.newLabel("copy_dynamic_source_next")
			offset := sourceIndex * stride
			if offset < 0 || offset > math.MaxInt16 {
				return FormatError("dynamic copy source element exceeds the local stack addressing range")
			}
			b.emit(asm.JNE.Imm(asm.R5, int32(sourceIndex), next), asm.LoadMem(asm.R0, asm.R2, int16(offset), b.scalarSize(source.element)), asm.Ja.Label(loaded))
			b.mark(next)
		}
		b.mark(loaded)
		if err := b.loadCopyStartIR(call.Call.Args[0], destination, asm.R5); err != nil {
			return err
		}
		if index != 0 {
			b.emit(asm.Add.Imm(asm.R5, int32(index)))
		}
		for destinationIndex := int64(0); destinationIndex < destination.backingMaximum; destinationIndex++ {
			if destinationIndex < index {
				continue
			}
			next := b.newLabel("copy_dynamic_destination_next")
			offset := destinationIndex * stride
			if offset < 0 || offset > math.MaxInt16 {
				return FormatError("dynamic copy destination element exceeds the local stack addressing range")
			}
			b.emit(asm.JNE.Imm(asm.R5, int32(destinationIndex), next), asm.StoreMem(asm.R1, int16(offset), asm.R0, b.scalarSize(destination.element)), asm.Ja.Label(stored))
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
	destination, ok := localSliceMemoryLayoutOfIR(destinationValue, b.analysis, b.sizes)
	if !ok || !isByteType(destination.element) {
		return FormatError("copy from string requires a bounded byte-slice destination")
	}
	maximum, ok := boundedStringLengthIR(sourceValue, b.analysis, make(map[*ValueIR]bool))
	if !ok {
		return FormatError("copy from string requires a statically bounded string")
	}
	count := min(destination.maximum, maximum)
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
	layout, ok := localSliceMemoryLayoutOfIR(value, b.analysis, b.sizes)
	if !ok {
		return FormatError("built-in clear requires a pointer-free slice with fixed local backing and proven bounds")
	}
	if layout.maximum == 0 {
		return nil
	}
	elementSize := int(b.sizes.Sizeof(layout.element))
	if elementSize == 0 {
		return nil
	}
	if elementSize < 0 {
		return FormatError("built-in clear has an invalid element size")
	}
	if layout.maximum > math.MaxInt32 {
		return FormatError("built-in clear exceeds the bounded unroll limit")
	}
	exactLength := layout.length.min.Cmp(layout.length.max) == 0
	if err := b.loadIR(value.ID, asm.R1); err != nil {
		return err
	}
	for index := int64(0); index < layout.maximum; index++ {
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
		if isAggregateType(layout.element) {
			b.emit(asm.Mov.Reg(asm.R3, asm.R1))
			if offset != 0 {
				b.emit(asm.Add.Imm(asm.R3, int32(offset)))
			}
			if err := b.zeroMemoryAt(asm.R3, 0, elementSize, int(b.sizes.Alignof(layout.element))); err != nil {
				return err
			}
		} else {
			b.emit(asm.StoreImm(asm.R1, int16(offset), 0, b.scalarSize(layout.element)))
		}
		if skip != "" {
			b.mark(skip)
		}
	}
	return nil
}

func (b *backend) zeroMemoryAt(base asm.Register, offset int, size, alignment int) error {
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
			if user.Call == nil || len(user.Call.Args) == 0 || user.Call.Args[0] != value.ID || !isCommMethodCallIR(user.Call, packagePath) {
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

func isCommMethodCallIR(call *CallCommonIR, packagePath string) bool {
	path, name, signature := packetCallTargetIR(call)
	if path != packagePath || signature == nil || signature.Recv() == nil {
		return false
	}
	receiver := types.Unalias(signature.Recv().Type())
	if name == "Bytes" {
		return isContextType(receiver, packagePath, "Comm")
	}
	named, ok := receiver.(*types.Named)
	return name == "String" && ok && named.Obj().Name() == "Comm" && named.Obj().Pkg() != nil && named.Obj().Pkg().Path() == packagePath
}

func canKeepNonEscapingAllocationOnStackIR(allocation *InstructionIR, analysis *functionAnalysis) bool {
	if allocation == nil || allocation.Operation != IROpAlloc || allocation.Block == nil || allocation.Block.Function == nil {
		return false
	}
	function := allocation.Block.Function
	pointer, ok := types.Unalias(allocation.Type).Underlying().(*types.Pointer)
	if !ok || !isMemoryType(pointer.Elem()) {
		return false
	}
	result := pointerDoesNotEscapeValueIR(function.Value(allocation.ID), make(map[*ValueIR]bool), analysis)
	return result
}

func pointerDoesNotEscapeValueIR(value *ValueIR, visiting map[*ValueIR]bool, analysis *functionAnalysis) bool {
	if value == nil {
		return false
	}
	if visiting[value] {
		return true
	}
	visiting[value] = true
	defer delete(visiting, value)
	for _, user := range value.Users {
		if user == nil {
			return false
		}
		switch user.Operation {
		case IROpFieldAddr, IROpIndexAddr, IROpSlice:
			if len(user.Args) == 0 || user.Args[0] != value.ID || !pointerDoesNotEscapeValueIR(value.Function.Value(user.ID), visiting, analysis) {
				return false
			}
		case IROpConvert:
			if len(user.Args) == 0 || user.Args[0] != value.ID {
				return false
			}
			converted := value.Function.Value(user.ID)
			slice, isSlice := types.Unalias(value.Type).Underlying().(*types.Slice)
			if isUnsafePointerConversionIR(value.Type, user.Type) && pointerDoesNotEscapeValueIR(converted, visiting, analysis) {
				continue
			}
			if converted == nil || !isStringType(user.Type) || !isSlice || !isByteType(slice.Elem()) {
				return false
			}
		case IROpMakeInterface:
			if len(user.Args) == 0 || user.Args[0] != value.ID || !supportedStaticInterfaceValueIR(value.Function, user) {
				return false
			}
		case IROpCall:
			if user.Call == nil {
				return false
			}
			call := user.Call
			if fnvReceiver(user) != nil {
				continue
			}
			// These standard-library operations consume slice inputs during the
			// call and never retain their backing storage. Keep a fixed local
			// backing on stack when the slice is bounded and its provenance is
			// already proven.
			if callUsesBoundedNonRetainingSliceIR(user, value, analysis) {
				continue
			}
			if isUnsafeSliceDataCallIR(call) && len(call.Args) == 1 && call.Args[0] == value.ID ||
				isUnsafeSliceCallIR(call) && len(call.Args) == 2 && call.Args[0] == value.ID ||
				isUnsafeBuiltinCallIR(call, "Add") && len(call.Args) == 2 && call.Args[0] == value.ID {
				continue
			}
			object := call.StaticCallee
			if object == nil && call.StaticExt != nil {
				object = &FunctionIR{Object: call.StaticExt.Object}
			}
			if object != nil && object.Object != nil {
				if _, atomic := syncAtomicOperationObject(object.Object); atomic && len(call.Args) != 0 && call.Args[0] == value.ID {
					continue
				}
			}
			if call.Builtin == "len" || call.Builtin == "cap" || call.Builtin == "clear" {
				if len(call.Args) == 1 && call.Args[0] == value.ID {
					continue
				}
			}
			if call.Builtin == "copy" && len(call.Args) == 2 && (call.Args[0] == value.ID || call.Args[1] == value.ID) {
				continue
			}
			if pointerArgumentDoesNotEscapeIR(user, value.ID, visiting, analysis) {
				continue
			}
			if call.IsInvoke && call.Method != nil && (call.Method.Name() == "Write" || call.Method.Name() == "ReadAt") {
				if call.Method.Name() == "ReadAt" && len(call.Args) != 0 {
					argument := value.Function.Value(call.Args[0])
					if argument != nil && isIOReaderAtType(argument.Type) {
						continue
					}
				}
				continue
			}
			if !call.IsInvoke {
				signature := callSignatureIR(value.Function, user)
				if signature != nil {
					for index, argument := range call.Args {
						if argument == value.ID && supportedSliceParameterType(signatureArgumentType(signature, index)) {
							goto nextUser
						}
					}
				}
			}
			if signature := callSignatureIR(value.Function, user); signature != nil && signature.Recv() != nil && len(call.Args) != 0 && call.Args[0] == value.ID {
				if _, pointerReceiver := types.Unalias(signature.Recv().Type()).Underlying().(*types.Pointer); pointerReceiver {
					continue
				}
			}
			if call.Builtin != "append" || !containsValueID(call.Args, value.ID) || !pointerDoesNotEscapeValueIR(value.Function.Value(user.ID), visiting, analysis) {
				return false
			}
		case IROpPhi:
			containsValue := false
			for _, edge := range user.PhiEdges {
				containsValue = containsValue || edge.Value == value.ID
			}
			if !containsValue || !pointerDoesNotEscapeValueIR(value.Function.Value(user.ID), visiting, analysis) {
				return false
			}
		case IROpUnOp:
			if user.Token != token.MUL || len(user.Args) == 0 || user.Args[0] != value.ID {
				return false
			}
		case IROpStore:
			if len(user.Args) < 2 || user.Args[1] == value.ID {
				return false
			}
			if user.Args[0] != value.ID {
				return false
			}
			stored := value.Function.Value(user.Args[1])
			if stored == nil || !isMemoryType(stored.Type) {
				return false
			}
		case IROpBinOp:
			if user.Token != token.EQL && user.Token != token.NEQ {
				return false
			}
		case IROpMakeClosure:
			captures := false
			for _, capture := range user.Args[1:] {
				captures = captures || capture == value.ID
			}
			closureValue := value.Function.Value(user.ID)
			if !captures || closureValue == nil || !supportedDirectClosureIR(closureValue) {
				return false
			}
		default:
			return false
		}
	nextUser:
	}
	return true
}

func callUsesBoundedNonRetainingSliceIR(call *InstructionIR, value *ValueIR, analysis *functionAnalysis) bool {
	if call == nil || call.Call == nil || value == nil || value.Function == nil {
		return false
	}
	callArgs := call.Call.Args
	usedAsArgument := false
	for _, id := range callArgs {
		if id == value.ID {
			usedAsArgument = true
			break
		}
	}
	if !usedAsArgument {
		return false
	}
	if call.Call.StaticResolution.contract != exactContractByteAlgLeaf {
		// hash/fnv.Write consumes its byte slice synchronously. Its exact call
		// shape and bounded input are checked by validateHasher.
		if fnvReceiver(call) == nil || call.Call.Method == nil || call.Call.Method.Name() != "Write" ||
			len(callArgs) != 1 || callArgs[0] != value.ID {
			return false
		}
	}
	if _, slice := types.Unalias(value.Type).Underlying().(*types.Slice); !slice {
		return false
	}
	if _, bounded := boundedByteSliceLengthIR(value, analysis, make(map[*ValueIR]bool)); !bounded {
		if _, bounded = boundedSliceLengthIR(value, analysis, make(map[*ValueIR]bool)); !bounded {
			return false
		}
	}
	if byteSliceBackingIsProven(value, analysis) {
		return true
	}
	if value.Function != nil {
		_, fixed := staticSliceLayoutOfIR(value.Function, value, make(map[ValueID]bool))
		return fixed
	}
	return false
}

func pointerArgumentDoesNotEscapeIR(call *InstructionIR, id ValueID, visiting map[*ValueIR]bool, analysis *functionAnalysis) bool {
	if call == nil || call.Call == nil || call.Call.IsInvoke || call.Call.StaticCallee == nil ||
		len(call.Call.StaticCallee.Blocks) == 0 || len(call.Call.StaticCallee.Params) != len(call.Call.Args) {
		return false
	}
	found := false
	callee := call.Call.StaticCallee
	for index, argument := range call.Call.Args {
		if argument != id {
			continue
		}
		found = true
		parameterType := signatureArgumentType(callee.Signature, index)
		parameter := callee.Value(callee.Params[index])
		if parameter == nil || !supportedStackPointerParameter(parameterType) || !pointerDoesNotEscapeValueIR(parameter, visiting, analysis) {
			return false
		}
	}
	return found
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
		if global := b.goMaps.persistent.globalForValueIR(b.irFunction, value); global != nil {
			isInnerMapResult := irValue.Def != nil && b.mapResources[global.Name].innerMap != nil
			if !isInnerMapResult {
				if _, isMapVal := mapResourceType(irValue.Type, b.packagePath); isMapVal || mapParameterType(irValue.Type) || isChannelType(irValue.Type) {
					b.emit(asm.Mov.Imm(register, 0))
					return nil
				}
			}
		}
	}
	if isChannelType(irValue.Type) && b.channels != nil {
		resolution := b.channels.resolveIR(b.irFunction, value)
		if resolution.ok {
			var identity int64
			if resolution.resource != nil {
				identity = int64(resolution.resource.identity)
			} else if resolution.local != nil {
				identity = int64(resolution.local.identity)
			}
			b.emit(asm.LoadImm(register, identity, asm.DWord))
			return nil
		}
	}
	if global := irValue.Global; irValue.Kind == ValGlobal && global != nil && b.globals != nil {
		if address, found := b.globals.addressIR(global); found {
			b.emit(asm.Instruction{
				OpCode:   asm.LoadImmOp(asm.DWord),
				Dst:      register,
				Src:      asm.PseudoMapValue,
				Constant: address.offset,
			}.WithReference(address.section))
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
		b.emit(asm.Instruction{
			OpCode:   asm.LoadImmOp(asm.DWord),
			Dst:      register,
			Src:      asm.PseudoMapValue,
			Constant: int64(offset),
		}.WithReference(".rodata"))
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
	return FormatError("IR value %d has no backend register or stack slot", id)
}

func alignTo(value, alignment int) int { return (value + alignment - 1) / alignment * alignment }

func isUnsafeFunctionIR(function *ExternalFunc) bool {
	function = unsafeOriginFunctionIR(function)
	if function == nil {
		return false
	}
	return function.PkgPath == "unsafe" || (function.PkgPath == "internal/abi" && function.Name == "NoEscape")
}

func isUnsafeNoEscapeFunctionIR(function *ExternalFunc) bool {
	function = unsafeOriginFunctionIR(function)
	return function != nil && function.PkgPath == "internal/abi" && function.Name == "NoEscape"
}

func isUnsafeStringFunctionIR(function *ExternalFunc) bool {
	function = unsafeOriginFunctionIR(function)
	return function != nil && function.PkgPath == "unsafe" && function.Name == "String"
}

func isUnsafeStringCallIR(call *CallCommonIR) bool {
	if call == nil || len(call.Args) != 2 {
		return false
	}
	return call.Builtin == "String" || isUnsafeStringFunctionIR(call.StaticExt)
}

func allUsersAreUnsafeStringIR(call *InstructionIR) bool {
	if call == nil || call.Block == nil || call.Block.Function == nil {
		return false
	}
	val := call.Block.Function.Value(call.ID)
	if val == nil || len(val.Users) == 0 {
		return false
	}
	for _, user := range val.Users {
		if user == nil || user.Operation != IROpCall || !isUnsafeStringCallIR(user.Call) || user.Call.Args[0] != call.ID {
			return false
		}
	}
	return true
}

func isUnsafeSliceDataFunctionIR(function *ExternalFunc) bool {
	function = unsafeOriginFunctionIR(function)
	if !isUnsafeFunctionIR(function) || function.Name != "SliceData" {
		return false
	}
	signature, ok := unsafeOriginSignatureIR(function)
	if !ok || signature.Recv() != nil || signature.TypeParams().Len() != 1 ||
		signature.Params().Len() != 1 || signature.Results().Len() != 1 {
		return false
	}
	element := signature.TypeParams().At(0)
	slice, ok := types.Unalias(signature.Params().At(0).Type()).Underlying().(*types.Slice)
	if !ok || !types.Identical(types.Unalias(slice.Elem()), element) {
		return false
	}
	pointer, ok := types.Unalias(signature.Results().At(0).Type()).Underlying().(*types.Pointer)
	return ok && types.Identical(types.Unalias(pointer.Elem()), element)
}

func isUnsafeSliceFunctionIR(function *ExternalFunc) bool {
	function = unsafeOriginFunctionIR(function)
	if !isUnsafeFunctionIR(function) || function.Name != "Slice" {
		return false
	}
	signature, ok := unsafeOriginSignatureIR(function)
	if !ok || signature.Recv() != nil || signature.TypeParams().Len() != 1 ||
		signature.Params().Len() != 2 || signature.Results().Len() != 1 {
		return false
	}
	element := signature.TypeParams().At(0)
	pointer, ok := types.Unalias(signature.Params().At(0).Type()).Underlying().(*types.Pointer)
	if !ok || !types.Identical(types.Unalias(pointer.Elem()), element) || !isInteger(signature.Params().At(1).Type()) {
		return false
	}
	slice, ok := types.Unalias(signature.Results().At(0).Type()).Underlying().(*types.Slice)
	return ok && types.Identical(types.Unalias(slice.Elem()), element)
}

func unsafeOriginFunctionIR(function *ExternalFunc) *ExternalFunc {
	if function != nil && function.Origin != nil {
		return function.Origin
	}
	return function
}

func unsafeOriginSignatureIR(function *ExternalFunc) (*types.Signature, bool) {
	if function == nil {
		return nil, false
	}
	if function.Object != nil {
		signature, ok := function.Object.Type().(*types.Signature)
		if ok {
			return signature, true
		}
	}
	return function.Signature, function.Signature != nil
}

func isUnsafeStringDataFunctionIR(function *ExternalFunc) bool {
	function = unsafeOriginFunctionIR(function)
	return function != nil && function.PkgPath == "unsafe" && function.Name == "StringData"
}

func isUnsafeStringDataCallIR(call *CallCommonIR) bool {
	if call == nil || len(call.Args) != 1 {
		return false
	}
	return call.Builtin == "StringData" || isUnsafeStringDataFunctionIR(call.StaticExt)
}

func isUnsafeSizeAlignOffsetCallIR(call *CallCommonIR) (string, bool) {
	if call == nil {
		return "", false
	}
	if call.Builtin == "Sizeof" || call.Builtin == "Alignof" || call.Builtin == "Offsetof" {
		return call.Builtin, true
	}
	if fn := unsafeOriginFunctionIR(call.StaticExt); fn != nil && fn.PkgPath == "unsafe" &&
		(fn.Name == "Sizeof" || fn.Name == "Alignof" || fn.Name == "Offsetof") {
		return fn.Name, true
	}
	return "", false
}

func evalUnsafeSizeAlignOffsetIR(call *InstructionIR, sizes types.Sizes) (int64, bool) {
	if call == nil || call.Call == nil || sizes == nil || call.Block == nil || call.Block.Function == nil || len(call.Call.Args) != 1 {
		return 0, false
	}
	name, ok := isUnsafeSizeAlignOffsetCallIR(call.Call)
	if !ok {
		return 0, false
	}
	arg := call.Block.Function.Value(call.Call.Args[0])
	if arg == nil || arg.Type == nil {
		return 0, false
	}
	switch name {
	case "Sizeof":
		return typeSizeof(arg.Type, sizes), true
	case "Alignof":
		return sizes.Alignof(arg.Type), true
	case "Offsetof":
		if arg.Def != nil && arg.Def.Operation == IROpFieldAddr && len(arg.Def.Args) == 1 {
			base := call.Block.Function.Value(arg.Def.Args[0])
			if base != nil {
				if ptr, ok := types.Unalias(base.Type).Underlying().(*types.Pointer); ok {
					if st, ok := types.Unalias(ptr.Elem()).Underlying().(*types.Struct); ok &&
						arg.Def.FieldIdx >= 0 && arg.Def.FieldIdx < st.NumFields() {
						return structOffsets(st, sizes)[arg.Def.FieldIdx], true
					}
				}
			}
		}
		return 0, false
	default:
		return 0, false
	}
}

func isUnsafePointerType(typ types.Type) bool {
	typ = types.Unalias(typ)
	if basic, ok := typ.Underlying().(*types.Basic); ok && basic.Kind() == types.UnsafePointer {
		return true
	}
	named, ok := typ.(*types.Named)
	return ok && named.Obj().Pkg() != nil && named.Obj().Pkg().Path() == "unsafe" && named.Obj().Name() == "Pointer"
}

func validateUnsafeAddCallIR(call *InstructionIR, analysis *functionAnalysis) (int64, error) {
	if call == nil || call.Block == nil || call.Block.Function == nil || call.Call == nil || !isUnsafeBuiltinCallIR(call.Call, "Add") || len(call.Call.Args) != 2 {
		return 0, FormatError("unsafe.Add requires (unsafe.Pointer, integer) unsafe.Pointer operands")
	}
	base, deltaValue := call.Block.Function.Value(call.Call.Args[0]), call.Block.Function.Value(call.Call.Args[1])
	if base == nil || deltaValue == nil || !isUnsafePointerType(base.Type) || !isUnsafePointerType(call.Type) {
		return 0, FormatError("unsafe.Add requires (unsafe.Pointer, integer) unsafe.Pointer operands")
	}
	if !isInteger(deltaValue.Type) {
		return 0, FormatError("unsafe.Add offset must have integer type")
	}
	if analysis == nil {
		return 0, FormatError("unsafe.Add pointer has no local provenance proof")
	}
	state, ok := analysis.stateBeforeIR[call]
	if !ok {
		return 0, FormatError("unsafe.Add pointer has no flow state at the call")
	}
	delta, constant := constantInt64IR(call.Block.Function, deltaValue.ID)
	prov := provenanceForValueIR(base, call, analysis)
	if prov.region == regionUnknown || prov.region == regionNull {
		return 0, FormatError("unsafe.Add result must remain within a live local allocation with fixed pointer provenance")
	}
	if constant {
		if prov.region != regionPacket {
			if prov.minOff+delta < 0 || prov.maxOff+delta > prov.maxExtent {
				return 0, FormatError("unsafe.Add result must remain within a live local allocation with fixed pointer provenance")
			}
		}
		if fact, proven := unsafeAddPointerFactIR(call, analysis); proven {
			rememberPointerFactAfterIR(call, call.ID, fact, analysis)
		}
		return delta, nil
	}
	deltaRange := rangeOfValueIR(call.Block.Function, deltaValue.ID, state)
	if deltaRange.min == nil || deltaRange.max == nil || !deltaRange.min.IsInt64() || !deltaRange.max.IsInt64() {
		return 0, FormatError("unsafe.Add offset must be a representable integer constant or proven bounded offset")
	}
	if prov.region != regionPacket {
		if prov.minOff+deltaRange.min.Int64() < 0 || prov.maxOff+deltaRange.max.Int64() > prov.maxExtent {
			return 0, FormatError("unsafe.Add offset must be a representable integer constant or proven bounded offset")
		}
	}
	if fact, proven := unsafeAddPointerFactIR(call, analysis); proven {
		rememberPointerFactAfterIR(call, call.ID, fact, analysis)
	}
	return 0, nil
}

func unsafeAddPointerFactIR(call *InstructionIR, analysis *functionAnalysis) (pointerFactIR, bool) {
	if call == nil || call.Block == nil || call.Block.Function == nil || call.Call == nil ||
		!isUnsafeBuiltinCallIR(call.Call, "Add") || len(call.Call.Args) != 2 || analysis == nil {
		return pointerFactIR{}, false
	}
	function := call.Block.Function
	baseValue, deltaValue := function.Value(call.Call.Args[0]), function.Value(call.Call.Args[1])
	if baseValue == nil || deltaValue == nil || !isUnsafePointerType(baseValue.Type) || !isUnsafePointerType(call.Type) || !isInteger(deltaValue.Type) {
		return pointerFactIR{}, false
	}
	state, hasState := analysis.stateBeforeIR[call]
	if !hasState {
		return pointerFactIR{}, false
	}
	deltaRange := rangeOfValueIR(function, deltaValue.ID, state)
	if deltaRange.min == nil || deltaRange.max == nil || !deltaRange.min.IsInt64() || !deltaRange.max.IsInt64() {
		return pointerFactIR{}, false
	}
	pointer, ok := localStackPointerFactIR(baseValue, call, analysis, make(map[ValueID]bool))
	if !ok {
		pointer, ok = analysis.pointerAtIR(baseValue, call)
	}
	if !ok || !isAddressablePointerKind(pointer.kind) || pointer.allocationExtent <= 0 ||
		pointer.offset.min == nil || pointer.offset.max == nil {
		return pointerFactIR{}, false
	}
	newMin := new(big.Int).Add(pointer.offset.min, deltaRange.min)
	newMax := new(big.Int).Add(pointer.offset.max, deltaRange.max)
	if newMin.Sign() < 0 || newMax.Cmp(big.NewInt(pointer.allocationExtent)) > 0 || !newMin.IsInt64() || !newMax.IsInt64() {
		return pointerFactIR{}, false
	}
	pointer.offset = integerRange{min: newMin, max: newMax}
	pointer.extent = pointer.allocationExtent - newMin.Int64()
	if deltaRange.min.Cmp(deltaRange.max) == 0 {
		pointer.alignment = gcd(pointer.alignment, int(new(big.Int).Abs(deltaRange.min).Int64()))
	} else {
		pointer.alignment = 1
	}
	return pointer, true
}

func validateUnsafeSliceCallIR(call *InstructionIR, analysis *functionAnalysis) error {
	if call == nil || call.Block == nil || call.Block.Function == nil || call.Call == nil || !isUnsafeSliceCallIR(call.Call) || len(call.Call.Args) != 2 {
		return FormatError("unsafe.Slice requires a pointer and a length")
	}
	function := call.Block.Function
	pointerValue, lengthValue := function.Value(call.Call.Args[0]), function.Value(call.Call.Args[1])
	if pointerValue == nil || lengthValue == nil {
		return FormatError("unsafe.Slice operands are missing from module IR")
	}
	pointerType, ok := types.Unalias(pointerValue.Type).Underlying().(*types.Pointer)
	if !ok {
		return FormatError("unsafe.Slice first argument is not a typed pointer")
	}
	sliceType, ok := types.Unalias(call.Type).Underlying().(*types.Slice)
	if !ok || !types.Identical(types.Unalias(sliceType.Elem()), types.Unalias(pointerType.Elem())) {
		return FormatError("unsafe.Slice result element type does not match its pointer")
	}
	if analysis == nil {
		return FormatError("unsafe.Slice pointer has no local provenance proof")
	}
	if length, ok := constantInt64IR(function, lengthValue.ID); ok && length < 0 {
		return FormatError("unsafe.Slice length must be non-negative")
	}
	proof, pointerFact, ok := unsafeSliceProofIR(call, analysis)
	if !ok {
		if _, constant := constantInt64IR(function, call.Call.Args[1]); !constant {
			return FormatError("unsafe.Slice length must be a representable integer constant or proven bounded length")
		}
		return FormatError("unsafe.Slice requires a live local pointer and a length within its allocation")
	}
	analysis.dynamicSliceBoundsIR[call] = proof
	if isAddressablePointerKind(pointerFact.kind) {
		rememberPointerFactAfterIR(call, call.ID, pointerFact, analysis)
	}
	if result := function.Value(call.ID); result != nil {
		refreshSliceIndexProofsIR(result, proof, analysis)
	}
	return nil
}

func unsafeSliceProofIR(call *InstructionIR, analysis *functionAnalysis) (dynamicSliceProofIR, pointerFactIR, bool) {
	if call == nil || call.Block == nil || call.Block.Function == nil || call.Call == nil || analysis == nil ||
		!isUnsafeSliceCallIR(call.Call) || len(call.Call.Args) != 2 {
		return dynamicSliceProofIR{}, pointerFactIR{}, false
	}
	function := call.Block.Function
	pointerValue, lengthValue := function.Value(call.Call.Args[0]), function.Value(call.Call.Args[1])
	if pointerValue == nil || lengthValue == nil {
		return dynamicSliceProofIR{}, pointerFactIR{}, false
	}
	pointerType, ok := types.Unalias(pointerValue.Type).Underlying().(*types.Pointer)
	if !ok {
		return dynamicSliceProofIR{}, pointerFactIR{}, false
	}
	sliceType, ok := types.Unalias(call.Type).Underlying().(*types.Slice)
	if !ok || !types.Identical(types.Unalias(sliceType.Elem()), types.Unalias(pointerType.Elem())) {
		return dynamicSliceProofIR{}, pointerFactIR{}, false
	}
	stride := analysis.sizes.Sizeof(sliceType.Elem())
	if stride <= 0 {
		return dynamicSliceProofIR{}, pointerFactIR{}, false
	}
	var lengthRange integerRange
	if length, ok := constantInt64IR(function, lengthValue.ID); ok {
		if length < 0 || length > maxScratchpadValueSize/stride {
			return dynamicSliceProofIR{}, pointerFactIR{}, false
		}
		lengthRange = exactRange(big.NewInt(length))
	} else if state, hasState := analysis.stateBeforeIR[call]; hasState {
		r := rangeOfValueIR(function, lengthValue.ID, state)
		if r.min == nil || r.max == nil || r.min.Sign() < 0 || !r.max.IsInt64() || r.max.Int64() > maxScratchpadValueSize/stride {
			return dynamicSliceProofIR{}, pointerFactIR{}, false
		}
		lengthRange = r
	} else {
		return dynamicSliceProofIR{}, pointerFactIR{}, false
	}
	maxLen := lengthRange.max.Int64()
	proof := dynamicSliceProofIR{
		backing: pointerValue.ID, element: sliceType.Elem(),
		low: exactRange(new(big.Int)), length: copyRange(lengthRange), capacity: copyRange(lengthRange),
		capacityUpper: maxLen, startOffset: exactRange(new(big.Int)), backingEnd: copyRange(lengthRange),
	}
	if pointerValue.IsNil() {
		return proof, pointerFactIR{}, maxLen == 0
	}
	prov := provenanceForValueIR(pointerValue, call, analysis)
	if prov.region == regionUnknown || prov.region == regionNull {
		return dynamicSliceProofIR{}, pointerFactIR{}, false
	}
	byteLength := maxLen * stride
	if prov.region != regionPacket {
		if prov.minOff < 0 || prov.maxOff+byteLength > prov.maxExtent {
			return dynamicSliceProofIR{}, pointerFactIR{}, false
		}
	}
	pointer, ok := localStackPointerFactIR(pointerValue, call, analysis, make(map[ValueID]bool))
	if !ok {
		pointer, ok = analysis.pointerAtIR(pointerValue, call)
	}
	if ok && isAddressablePointerKind(pointer.kind) {
		if maxLen > 0 && pointer.alignment > 0 && pointer.alignment < int(analysis.sizes.Alignof(sliceType.Elem())) {
			return dynamicSliceProofIR{}, pointerFactIR{}, false
		}
		pointer.extent = byteLength
		pointer.readOnly = pointer.readOnly || prov.readOnly
		pointer.alignment = gcd(pointer.alignment, int(analysis.sizes.Alignof(sliceType.Elem())))
		return proof, pointer, true
	}
	// Rodata / StringData / Packet provenance without a stack pointerFactIR:
	if prov.region == regionRodata || prov.region == regionPacket || prov.readOnly {
		kind := pointerGlobalData
		if prov.region == regionStack || prov.region == regionScratch {
			kind = pointerStack
		}
		fact := pointerFactIR{
			kind:             kind,
			origin:           pointerValue.ID,
			offset:           integerRange{min: big.NewInt(prov.minOff), max: big.NewInt(prov.maxOff)},
			extent:           byteLength,
			allocationExtent: prov.maxExtent,
			alignment:        int(analysis.sizes.Alignof(sliceType.Elem())),
			readOnly:         prov.readOnly,
		}
		return proof, fact, true
	}
	return dynamicSliceProofIR{}, pointerFactIR{}, false
}

func validateUnsafeSliceDataCallIR(call *InstructionIR, analysis *functionAnalysis) error {
	if call == nil || call.Block == nil || call.Block.Function == nil || call.Call == nil || !isUnsafeSliceDataCallIR(call.Call) {
		return FormatError("unsafe.SliceData has no supported generic declaration")
	}
	if len(call.Call.Args) != 1 {
		return FormatError("unsafe.SliceData has %d arguments; want 1", len(call.Call.Args))
	}
	function := call.Block.Function
	source := function.Value(call.Call.Args[0])
	if source == nil {
		return FormatError("unsafe.SliceData argument is missing from module IR")
	}
	slice, ok := types.Unalias(source.Type).Underlying().(*types.Slice)
	if !ok {
		return FormatError("unsafe.SliceData argument is not a slice")
	}
	pointer, ok := types.Unalias(call.Type).Underlying().(*types.Pointer)
	if !ok || !types.Identical(types.Unalias(pointer.Elem()), types.Unalias(slice.Elem())) {
		return FormatError("unsafe.SliceData result does not point to the slice element type")
	}
	if source.IsNil() {
		return nil
	}
	if analysis == nil {
		return FormatError("unsafe.SliceData slice has no local backing proof")
	}
	if _, stateOK := analysis.stateBeforeIR[call]; !stateOK {
		return FormatError("unsafe.SliceData slice has no flow state at the call")
	}
	if allUsersAreUnsafeStringIR(call) && isByteSliceType(source.Type) {
		if _, bounded := boundedByteSliceLengthIR(source, analysis, make(map[*ValueIR]bool)); bounded && byteSliceBackingIsProven(source, analysis) {
			if ptr, ok := analysis.pointerAtIR(source, call); ok {
				rememberPointerFactAfterIR(call, call.ID, ptr, analysis)
			}
			return nil
		}
	}
	proof, ok := dynamicSliceProofForValueIR(source, analysis)
	if !ok || proof.capacity.min == nil || proof.capacity.min.Sign() <= 0 || proof.capacityUpper <= 0 {
		return FormatError("unsafe.SliceData requires a proven positive slice capacity")
	}
	elementSize := analysis.sizes.Sizeof(slice.Elem())
	if elementSize <= 0 || elementSize > maxStackBytes {
		return FormatError("unsafe.SliceData element has no supported positive size")
	}
	pointerFact, ok := localStackPointerFactIR(source, call, analysis, make(map[ValueID]bool))
	if !ok || !isAddressablePointerKind(pointerFact.kind) ||
		pointerFact.offset.min == nil || pointerFact.offset.max == nil || pointerFact.offset.min.Sign() < 0 ||
		pointerFact.extent < elementSize || pointerFact.allocationExtent <= 0 ||
		new(big.Int).Add(pointerFact.offset.max, big.NewInt(elementSize)).Cmp(big.NewInt(pointerFact.allocationExtent)) > 0 {
		if prov := provenanceForValueIR(source, call, analysis); canReadProvenance(prov, elementSize) {
			fact := pointerFactIR{
				kind:             pointerGlobalData,
				origin:           source.ID,
				offset:           integerRange{min: big.NewInt(prov.minOff), max: big.NewInt(prov.maxOff)},
				extent:           prov.maxExtent - prov.minOff,
				allocationExtent: prov.maxExtent,
				alignment:        int(analysis.sizes.Alignof(slice.Elem())),
				readOnly:         prov.readOnly,
			}
			rememberPointerFactAfterIR(call, call.ID, fact, analysis)
			return nil
		}
		return FormatError("unsafe.SliceData requires a live local backing pointer with a one-element bounds proof")
	}
	rememberPointerFactAfterIR(call, call.ID, pointerFact, analysis)
	return nil
}

func validateUnsafeStringDataCallIR(call *InstructionIR, analysis *functionAnalysis) error {
	if call == nil || call.Block == nil || call.Block.Function == nil || call.Call == nil || !isUnsafeStringDataCallIR(call.Call) {
		return FormatError("unsafe.StringData has no supported declaration")
	}
	if len(call.Call.Args) != 1 {
		return FormatError("unsafe.StringData has %d arguments; want 1", len(call.Call.Args))
	}
	fn := call.Block.Function
	src := fn.Value(call.Call.Args[0])
	if src == nil || !isStringType(src.Type) {
		return FormatError("unsafe.StringData argument must be string")
	}
	maxLen, bounded := boundedStringLengthIR(src, analysis, make(map[*ValueIR]bool))
	if !bounded || maxLen < 0 {
		return FormatError("unsafe.StringData requires a bounded string")
	}
	if analysis != nil {
		fact := pointerFactIR{
			kind:             pointerGlobalData,
			origin:           src.ID,
			offset:           exactRange(new(big.Int)),
			extent:           maxLen,
			allocationExtent: maxLen,
			alignment:        1,
			readOnly:         true,
		}
		rememberPointerFactAfterIR(call, call.ID, fact, analysis)
	}
	return nil
}

func (b *backend) lowerUnsafeStringDataCallIR(call *InstructionIR) error {
	if err := validateUnsafeStringDataCallIR(call, b.analysis); err != nil {
		return err
	}
	if err := b.loadIR(call.Call.Args[0], asm.R0); err != nil {
		return err
	}
	return b.storeIR(call.ID, asm.R0)
}

func validateUnsafeStringCallIR(call *InstructionIR, analysis *functionAnalysis) error {
	if call == nil || call.Block == nil || call.Block.Function == nil || !isUnsafeStringCallIR(call.Call) {
		return FormatError("unsafe.String has no supported declaration")
	}
	if !isStringType(call.Type) {
		return FormatError("unsafe.String result must be string")
	}
	fn := call.Block.Function
	ptr := fn.Value(call.Call.Args[0])
	length := fn.Value(call.Call.Args[1])
	if ptr == nil || length == nil || !isInteger(length.Type) {
		return FormatError("unsafe.String has invalid operands")
	}
	if ptr.Def != nil && ptr.Def.Operation == IROpCall && ptr.Def.Call != nil && isUnsafeSliceDataCallIR(ptr.Def.Call) && len(ptr.Def.Call.Args) == 1 {
		src := fn.Value(ptr.Def.Call.Args[0])
		if src == nil || !isByteSliceType(src.Type) {
			return FormatError("unsafe.String requires a []byte slice backing")
		}
		if _, bounded := boundedByteSliceLengthIR(src, analysis, make(map[*ValueIR]bool)); !bounded || !byteSliceBackingIsProven(src, analysis) {
			return FormatError("unsafe.String requires a proven, bounded slice backing")
		}
		return nil
	}
	prov := provenanceForValueIR(ptr, call, analysis)
	if prov.region == regionUnknown || prov.region == regionNull {
		return FormatError("unsafe.String requires a pointer with proven memory backing")
	}
	if state, ok := analysis.stateBeforeIR[call]; ok {
		lenRange := rangeOfValueIR(fn, length.ID, state)
		if lenRange.min == nil || lenRange.max == nil || lenRange.min.Sign() < 0 || !lenRange.max.IsInt64() {
			return FormatError("unsafe.String requires a non-negative bounded length")
		}
		if prov.region != regionPacket && prov.maxOff+lenRange.max.Int64() > prov.maxExtent {
			return FormatError("unsafe.String length exceeds pointer backing extent")
		}
	}
	return nil
}

func (b *backend) lowerUnsafeStringCallIR(call *InstructionIR) error {
	if err := validateUnsafeStringCallIR(call, b.analysis); err != nil {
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
	b.emit(asm.StoreMem(asm.R10, lengthSlot, asm.R1, asm.DWord))
	return nil
}

func (b *backend) lowerUnsafeSliceDataCallIR(call *InstructionIR) error {
	if err := validateUnsafeSliceDataCallIR(call, b.analysis); err != nil {
		return err
	}
	if err := b.loadIR(call.Call.Args[0], asm.R0); err != nil {
		return err
	}
	return b.storeIR(call.ID, asm.R0)
}

func (b *backend) lowerUnsafeSliceCallIR(call *InstructionIR) error {
	if err := validateUnsafeSliceCallIR(call, b.analysis); err != nil {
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
	delta, err := validateUnsafeAddCallIR(call, b.analysis)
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
		prov := provenanceForValueIR(b.irValue(call.Call.Args[0]), call, b.analysis)
		if prov.maxExtent > 0 && prov.maxExtent <= math.MaxInt32 {
			okLabel := b.valueLabelIR(call.ID, "unsafe_add_ok")
			if isSigned(deltaVal.Type) {
				b.emit(asm.JSLT.Imm(asm.R1, 0, okLabel))
			}
			b.emit(asm.JLE.Imm(asm.R1, int32(prov.maxExtent), okLabel))
			b.emit(asm.Mov.Imm(asm.R1, 0))
			b.mark(okLabel)
		}
		b.emit(asm.Add.Reg(asm.R0, asm.R1))
	}
	return b.storeIR(call.ID, asm.R0)
}

type packetViewIR struct {
	root       ValueID
	region     RegionKind
	start, end int64
}

type packetGuardIR struct {
	root    ValueID
	size    int64
	success int
}

// packetPlanIR is the canonical packet proof result. Its value and guard
// identities belong to ModuleIR.
type packetPlanIR struct {
	views  map[ValueID]packetViewIR
	guards map[*InstructionIR]packetGuardIR
}

func (plan packetPlanIR) viewIR(id ValueID) (packetViewIR, bool) {
	view, ok := plan.views[id]
	return view, ok
}

func (plan packetPlanIR) coversIR(view packetViewIR, at *InstructionIR, size int64) bool {
	return packetViewCoversIR(view, at, size, plan.guards)
}

func packetGuardForFunctionIR(branch *InstructionIR, function *FunctionIR, packets map[ValueID]packetViewIR) (packetGuardIR, bool) {
	if branch == nil || function == nil || branch.Operation != IROpIf || len(branch.Args) != 1 {
		return packetGuardIR{}, false
	}
	condition := function.Value(branch.Args[0])
	if condition == nil || condition.Def == nil || condition.Def.Operation != IROpBinOp || len(condition.Def.Args) != 2 {
		return packetGuardIR{}, false
	}
	comparison := condition.Def
	left, right, operator := comparison.Args[0], comparison.Args[1], comparison.Token
	if value := function.Value(left); value != nil && value.IsConst() {
		left, right, operator = right, left, reverseComparison(operator)
	}
	length := function.Value(left)
	if length == nil || length.Def == nil || length.Def.Operation != IROpCall || length.Def.Call == nil ||
		length.Def.Call.Builtin != "len" || len(length.Def.Call.Args) != 1 {
		return packetGuardIR{}, false
	}
	view, ok := packets[length.Def.Call.Args[0]]
	n, constant := constantInt64IR(function, right)
	if !ok || view.end >= 0 || !constant || n < 0 || n > 65535 {
		return packetGuardIR{}, false
	}
	guard := packetGuardIR{root: view.root, size: view.start + n}
	switch operator {
	case token.GEQ:
	case token.GTR:
		guard.size++
	case token.LSS:
		guard.success = 1
	case token.LEQ:
		guard.size++
		guard.success = 1
	default:
		return packetGuardIR{}, false
	}
	return guard, guard.size <= 65535
}

func packetLengthIsTotalForContext(kind ebpf.ProgramType) bool {
	switch kind {
	case ebpf.SocketFilter, ebpf.SkSKB, ebpf.SkReuseport, ebpf.SkMsg:
		return true
	default:
		return false
	}
}

// packetProofsIR snapshots the canonical MIR keyed packet caches.
func (a *functionAnalysis) packetProofsIR(function *FunctionIR) packetPlanIR {
	if a == nil || function == nil {
		return packetPlanIR{views: make(map[ValueID]packetViewIR), guards: make(map[*InstructionIR]packetGuardIR)}
	}
	plan := packetPlanIR{views: make(map[ValueID]packetViewIR), guards: make(map[*InstructionIR]packetGuardIR)}
	for id, view := range a.packetsIR {
		plan.views[id] = view
	}
	for branch, guard := range a.packetGuardsIR {
		plan.guards[branch] = guard
	}
	return plan
}

// packetInvalidationsIR walks forward from each resize until a fresh execution
// of the same Bytes instruction. This includes loop backedges and both sides
// of an error check on the resize helper.
func packetInvalidationsIR(root *InstructionIR, resizes []*InstructionIR) map[*InstructionIR]bool {
	stale := make(map[*InstructionIR]bool)
	var walk func(*BlockIR, int)
	walk = func(block *BlockIR, start int) {
		if block == nil {
			return
		}
		for _, instruction := range block.Instructions[start:] {
			if instruction == root || stale[instruction] {
				return
			}
			stale[instruction] = true
		}
		for _, next := range block.Successors {
			walk(next, 0)
		}
	}
	for _, resize := range resizes {
		if resize == nil || resize.Block == nil {
			continue
		}
		for index, instruction := range resize.Block.Instructions {
			if instruction == resize {
				walk(resize.Block, index+1)
				break
			}
		}
	}
	return stale
}

func packetViewCoversIR(view packetViewIR, at *InstructionIR, size int64, guards map[*InstructionIR]packetGuardIR) bool {
	if size < 0 || size > 65535 || at == nil || at.Block == nil {
		return false
	}
	if view.end >= 0 {
		return size <= view.end-view.start
	}
	if size == 0 {
		return true
	}
	for branch, guard := range guards {
		if guard.root != view.root || guard.size < view.start+size || len(branch.Targets) != 2 {
			continue
		}
		success := branch.Targets[guard.success]
		if success != nil && len(success.Predecessors) == 1 && success.Dominates(at.Block) {
			return true
		}
	}
	return false
}

func packetCallTargetIR(call *CallCommonIR) (packagePath, name string, signature *types.Signature) {
	if call == nil {
		return "", "", nil
	}
	if call.StaticCallee != nil {
		return call.StaticCallee.PkgPath, call.StaticCallee.Name, call.StaticCallee.Signature
	}
	if call.StaticExt != nil {
		return call.StaticExt.PkgPath, call.StaticExt.Name, call.StaticExt.Signature
	}
	return "", "", nil
}

func packetDataCallIR(call *CallCommonIR, path string) bool {
	packagePath, name, signature := packetCallTargetIR(call)
	if packagePath != path || name != "Bytes" || signature == nil || signature.Recv() == nil {
		return false
	}
	return packetRegion(signature.Recv().Type(), path) != RegionUnknown
}

func kernelCallForCallIR(call *CallCommonIR, path string) (KernelCallSpec, bool) {
	packagePath, name, signature := packetCallTargetIR(call)
	if packagePath != path || signature == nil || signature.Recv() == nil {
		return KernelCallSpec{}, false
	}
	receiver := types.Unalias(signature.Recv().Type())
	if pointer, ok := receiver.(*types.Pointer); ok {
		receiver = types.Unalias(pointer.Elem())
	}
	named, ok := receiver.(*types.Named)
	if !ok || named.Obj() == nil {
		return KernelCallSpec{}, false
	}
	return lookupKernelCallByGoName(named.Obj().Name(), name)
}

func unwrapEmbeddedContextArgIR(function *FunctionIR, value *ValueIR, packagePath string) *ValueIR {
	_ = packagePath
	for function != nil && value != nil {
		if value.Def == nil || value.Def.Operation != IROpFieldAddr || len(value.Def.Args) == 0 {
			return value
		}
		value = function.Value(value.Def.Args[0])
	}
	return value
}

// planPacketsIR is the compatibility adapter used by analysis owners that
// still keep packet state on functionAnalysis. New IR owners can call
// planPacketProofsIR directly and retain the returned IR keyed proof plan.
func (a *functionAnalysis) planPacketsIR(function *FunctionIR, contract programContract, entry bool, fset *token.FileSet) error {
	if function == nil {
		return FormatError("packet planning requires a translated function")
	}
	localPackets := a.packetProofsIR(function).views
	packetArguments := make(map[ValueID]bool, len(a.packetArgumentsIR))
	for parameter := range a.packetArgumentsIR {
		if parameter != nil {
			packetArguments[parameter.ID] = true
		}
	}
	plan, err := planPacketProofsIR(function, localPackets, packetArguments, a.packagePath, contract, entry, fset)
	if err != nil {
		return err
	}
	a.packetsIR = plan.views
	a.packetGuardsIR = plan.guards
	return nil
}

// planPacketProofsIR is the canonical packet planning API. Inputs and the
// returned views are keyed by translated function-local ValueID; guards use
// translated InstructionIR identities.
func planPacketProofsIR(function *FunctionIR, localPackets map[ValueID]packetViewIR, packetArguments map[ValueID]bool, packagePath string, contract programContract, entry bool, fset *token.FileSet) (packetPlanIR, error) {
	views := make(map[ValueID]packetViewIR, len(localPackets))
	for id, view := range localPackets {
		views[id] = view
	}
	plan := packetPlanIR{views: views, guards: make(map[*InstructionIR]packetGuardIR)}
	localPackets = plan.views
	var resizes []*InstructionIR
	for _, block := range function.Blocks {
		for _, instruction := range block.Instructions {
			if instruction.Operation != IROpCall || instruction.Call == nil {
				continue
			}
			if descriptor, registered := kernelCallForCallIR(instruction.Call, packagePath); registered && descriptor.Flags&callInvalidatesPacket != 0 {
				resizes = append(resizes, instruction)
			}
			if !packetDataCallIR(instruction.Call, packagePath) {
				continue
			}
			call := instruction.Call
			if !entry || len(function.Params) != 1 || len(call.Args) == 0 {
				return packetPlanIR{}, semanticError(fset, instruction.Position, rejectProof, "Bytes requires the original packet context")
			}
			argument := function.Value(call.Args[0])
			receiver := unwrapEmbeddedContextArgIR(function, argument, packagePath)
			if receiver == nil || receiver.ID != function.Params[0] {
				return packetPlanIR{}, semanticError(fset, instruction.Position, rejectProof, "Bytes requires the original packet context")
			}
			if contract.contextClass != contextXDP && contract.contextClass != contextSKB && contract.contextClass != contextFlowDissector &&
				contract.contextClass != contextNetfilter && contract.contextClass != contextReusePort && contract.contextClass != contextSkMsg {
				return packetPlanIR{}, semanticError(fset, instruction.Position, rejectTarget, "linear packet data is unavailable on this hook")
			}
			value := function.Value(instruction.ID)
			if value == nil {
				return packetPlanIR{}, semanticError(fset, instruction.Position, rejectProof, "packet view has no source value identity")
			}
			view := packetViewIR{root: value.ID, region: packetRegion(argument.Type, packagePath), end: -1}
			localPackets[value.ID] = view
		}
	}
	if len(localPackets) == 0 {
		return plan, nil
	}
	stale := make(map[ValueID]map[*InstructionIR]bool)
	for _, view := range localPackets {
		if root := function.Value(view.root); root != nil && root.Def != nil && root.Def.Operation == IROpCall {
			stale[view.root] = packetInvalidationsIR(root.Def, resizes)
		}
	}
	for _, block := range function.DomPreorder() {
		for _, instruction := range block.Instructions {
			reject := func(message string) error {
				return semanticError(fset, instruction.Position, rejectProof, message)
			}
			if instruction.Operation == IROpIf && !packetLengthIsTotalForContext(contract.kind) {
				if guard, ok := packetGuardForFunctionIR(instruction, function, localPackets); ok {
					if stale[guard.root][instruction] {
						return packetPlanIR{}, reject("stale packet length after resize")
					}
					plan.guards[instruction] = guard
				}
			}
			for _, operandID := range instruction.Args {
				if operandID == NoValue {
					continue
				}
				view, ok := localPackets[operandID]
				if !ok {
					continue
				}
				if stale[view.root][instruction] {
					return packetPlanIR{}, reject("stale packet view after resize; call Bytes again")
				}
				value := function.Value(operandID)
				if contract.kind == ebpf.SocketFilter {
					if instruction.Operation == IROpCall && instruction.Call != nil && instruction.Call.Builtin == "len" &&
						len(instruction.Call.Args) == 1 && instruction.Call.Args[0] == operandID && isByteSliceType(value.Type) {
						continue
					}
					return packetPlanIR{}, semanticError(fset, instruction.Position, rejectTarget,
						"SocketFilter supports packet length checks but not packet byte access")
				}
				switch instruction.Operation {
				case IROpSlice:
					low := int64(0)
					if len(instruction.Args) > 1 && instruction.Args[1] != NoValue {
						low, ok = constantInt64IR(function, instruction.Args[1])
					}
					if !ok || len(instruction.Args) > 3 && instruction.Args[3] != NoValue || !plan.coversIR(view, instruction, low) {
						return packetPlanIR{}, reject("packet slice requires proven constant bounds")
					}
					if len(instruction.Args) > 2 && instruction.Args[2] != NoValue {
						high, known := constantInt64IR(function, instruction.Args[2])
						if !known || high < low || !plan.coversIR(view, instruction, high) {
							return packetPlanIR{}, reject("packet slice exceeds proven packet bounds")
						}
						view.end = view.start + high
					}
					view.start += low
					if result := function.Value(instruction.ID); result != nil {
						localPackets[result.ID] = view
					}
				case IROpIndexAddr:
					if len(instruction.Args) < 2 {
						return packetPlanIR{}, reject("packet index exceeds proven packet bounds")
					}
					index, known := constantInt64IR(function, instruction.Args[1])
					if !known || index < 0 || index >= 65535 || !plan.coversIR(view, instruction, index+1) {
						return packetPlanIR{}, reject("packet index exceeds proven packet bounds")
					}
					view.start += index
					view.end = view.start + 1
					if result := function.Value(instruction.ID); result != nil {
						localPackets[result.ID] = view
					}
				case IROpUnOp:
					if instruction.Token != token.MUL || !isByteType(instruction.Type) {
						return packetPlanIR{}, reject("unsupported packet reference")
					}
				case IROpStore:
					if len(instruction.Args) < 2 || instruction.Args[0] != operandID {
						return packetPlanIR{}, reject("packet view cannot escape into storage")
					}
					stored := function.Value(instruction.Args[1])
					if stored == nil || !isByteType(stored.Type) {
						return packetPlanIR{}, reject("packet view cannot escape into storage")
					}
					if view.region == regionPacketRO {
						return packetPlanIR{}, reject("cannot mutate a read-only packet")
					}
				case IROpDefer:
					call := instruction.Call
					if call == nil {
						return packetPlanIR{}, reject("deferred packet write requires a proven byte range")
					}
					operation, supported := resolveBinaryEndianOperationIR(call.ExternalFunction())
					if !supported || !operation.write || len(call.Args) != 3 || call.Args[1] != operandID || !plan.coversIR(view, instruction, int64(operation.width)) {
						return packetPlanIR{}, reject("deferred packet write requires a proven byte range")
					}
					if view.region != regionPacketRW {
						return packetPlanIR{}, reject("cannot mutate a read-only packet")
					}
					if len(resizes) != 0 {
						return packetPlanIR{}, reject("deferred packet write may use a stale packet after resize")
					}
				case IROpCall:
					call := instruction.Call
					if call == nil {
						return packetPlanIR{}, reject("packet view cannot grow or escape through this call")
					}
					if call.Builtin == "len" && len(call.Args) == 1 && call.Args[0] == operandID && isByteSliceType(value.Type) {
						continue
					}
					operation, binaryOperation := resolveBinaryEndianOperationIR(call.ExternalFunction())
					if binaryOperation && len(call.Args) > 1 && call.Args[1] == operandID {
						if operation.write && view.region == regionPacketRO {
							return packetPlanIR{}, reject("cannot mutate a read-only packet")
						}
						if !plan.coversIR(view, instruction, int64(operation.width)) {
							return packetPlanIR{}, reject("binary operation exceeds proven packet bounds")
						}
						continue
					}
					if call.StaticCallee != nil {
						allowed := false
						for index, argument := range call.Args {
							if argument != operandID || index >= len(call.StaticCallee.Params) {
								continue
							}
							parameter := call.StaticCallee.Value(call.StaticCallee.Params[index])
							if packetArguments[parameter.ID] {
								allowed = true
							}
						}
						if allowed {
							continue
						}
					}
					return packetPlanIR{}, reject("packet view cannot grow or escape through this call")
				default:
					return packetPlanIR{}, reject("packet view cannot escape or merge with another value")
				}
			}
		}
	}
	plan.views = localPackets
	return plan, nil
}

type packetContextLayout struct {
	dataOffset    int16
	dataEndOffset int16
	lengthOffset  int16
	dataSize      asm.Size
	hasDirectData bool
}

func (b *backend) packetLayout() packetContextLayout {
	switch b.contract.contextClass {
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
		return packetContextLayout{dataOffset: 76, dataEndOffset: 80, lengthOffset: 0, dataSize: asm.Word, hasDirectData: b.contract.kind != ebpf.SocketFilter}
	}
}

func (b *backend) loadNetfilterSKB(reg asm.Register) {
	b.emit(asm.LoadMem(reg, asm.R10, b.contextSlot, asm.DWord))
	b.emitCoreFieldLoad(reg, reg, netfilterContextBTF, 0, asm.DWord)
}

func (a *functionAnalysis) packetViewForIR(id ValueID) (packetViewIR, bool) {
	if a == nil || a.irFunction == nil {
		return packetViewIR{}, false
	}
	return a.packetProofsIR(a.irFunction).viewIR(id)
}

func (a *functionAnalysis) packetGuardForInstructionIR(branch *InstructionIR) (packetGuardIR, bool) {
	if a == nil || a.irFunction == nil || branch == nil {
		return packetGuardIR{}, false
	}
	return packetGuardForFunctionIR(branch, a.irFunction, a.packetProofsIR(a.irFunction).views)
}

func (a *functionAnalysis) packetInstructionIR(instruction *InstructionIR) bool {
	if instruction == nil {
		return false
	}
	switch instruction.Operation {
	case IROpIf:
		_, ok := a.packetGuardForInstructionIR(instruction)
		return ok
	case IROpStore:
		if len(instruction.Args) != 0 {
			_, ok := a.packetViewForIR(instruction.Args[0])
			return ok
		}
	case IROpUnOp:
		if len(instruction.Args) != 0 {
			_, ok := a.packetViewForIR(instruction.Args[0])
			return ok
		}
	case IROpCall:
		if _, ok := a.packetViewForIR(instruction.ID); ok {
			return true
		}
		if instruction.Call != nil && instruction.Call.Builtin == "len" && len(instruction.Call.Args) == 1 {
			_, ok := a.packetViewForIR(instruction.Call.Args[0])
			return ok
		}
	}
	_, ok := a.packetViewForIR(instruction.ID)
	return ok
}

func (a *functionAnalysis) fusedPacketCheckIR(id ValueID) bool {
	if a == nil || a.irFunction == nil {
		return false
	}
	value := a.irFunction.Value(id)
	if value == nil || value.Def == nil || value.Def.Operation != IROpCall || value.Def.Call == nil ||
		value.Def.Call.Builtin != "len" || len(value.Def.Call.Args) != 1 || len(value.Users) != 1 {
		return false
	}
	if _, packetView := a.packetViewForIR(value.Def.Call.Args[0]); !packetView {
		return false
	}
	branch := value.Users[0]
	if branch.Operation != IROpIf {
		return false
	}
	_, ok := a.packetGuardForInstructionIR(branch)
	return ok
}

func (b *backend) loadPacketEndIR(root ValueID, reg asm.Register) {
	if value := b.irValue(root); value != nil && value.Kind == ValParam {
		if offset, ok := b.sliceCapacitySlotsIR[root]; ok {
			b.emit(asm.LoadMem(reg, asm.R10, offset, asm.DWord))
			return
		}
	}

	if b.contract.contextClass == contextNetfilter {
		// Only the head (len - data_len) is contiguous in an sk_buff.
		b.loadNetfilterSKB(reg)
		b.emitCoreFieldLoad(asm.R3, reg, netfilterPacketProjection.root, 0, asm.Word)
		b.emitCoreFieldLoad(asm.R4, reg, netfilterPacketProjection.root, 1, asm.Word)
		b.emitCoreFieldLoad(reg, reg, netfilterPacketProjection.root, 2, asm.DWord)
		b.emit(asm.Sub.Reg(asm.R3, asm.R4), asm.Add.Reg(reg, asm.R3))
		return
	}

	layout := b.packetLayout()
	if !layout.hasDirectData {
		return
	}
	b.emit(asm.LoadMem(reg, asm.R10, b.contextSlot, asm.DWord), asm.LoadMem(reg, reg, layout.dataEndOffset, layout.dataSize))
}

func (b *backend) lowerPacketGuardIR(branch *InstructionIR, guard packetGuardIR) {
	if branch == nil || branch.Block == nil || len(branch.Block.Successors) != 2 || guard.success < 0 || guard.success > 1 {
		return
	}
	if err := b.loadIR(guard.root, asm.R1); err != nil {
		return
	}
	b.loadPacketEndIR(guard.root, asm.R2)
	block := branch.Block
	b.emit(asm.Add.Imm(asm.R1, int32(guard.size)),
		asm.JGT.Reg(asm.R1, asm.R2, b.edgeTargetIR(block, block.Successors[1-guard.success])),
		asm.Ja.Label(b.edgeTargetIR(block, block.Successors[guard.success])))
}

func (b *backend) lowerPacketInstructionIR(instruction *InstructionIR) {
	if b == nil || b.analysis == nil || instruction == nil {
		return
	}
	a := b.analysis
	switch instruction.Operation {
	case IROpIf:
		if guard, ok := a.packetGuardForInstructionIR(instruction); ok && !packetLengthIsTotalForContext(b.contract.kind) {
			b.lowerPacketGuardIR(instruction, guard)
		}
		return
	case IROpStore:
		if len(instruction.Args) < 2 || b.loadIR(instruction.Args[1], asm.R0) != nil || b.loadIR(instruction.Args[0], asm.R1) != nil {
			return
		}
		b.emit(asm.StoreMem(asm.R1, 0, asm.R0, asm.Byte))
		return
	case IROpUnOp:
		if len(instruction.Args) == 0 || b.loadIR(instruction.Args[0], asm.R1) != nil {
			return
		}
		b.emit(asm.LoadMem(asm.R0, asm.R1, 0, asm.Byte))
	case IROpCall:
		if _, isPacketData := a.packetViewForIR(instruction.ID); isPacketData && b.contract.kind == ebpf.SocketFilter {
			// Socket filters may read __sk_buff.len but the verifier rejects
			// direct access to __sk_buff.data/data_end.
			return
		} else if _, isPacketData := a.packetViewForIR(instruction.ID); isPacketData && b.contract.contextClass == contextNetfilter {
			b.loadNetfilterSKB(asm.R0)
			b.emitCoreFieldLoad(asm.R0, asm.R0, netfilterPacketProjection.root, 2, asm.DWord)
		} else if _, isPacketData := a.packetViewForIR(instruction.ID); isPacketData {
			layout := b.packetLayout()
			if !layout.hasDirectData {
				return
			}
			b.emit(asm.LoadMem(asm.R0, asm.R10, b.contextSlot, asm.DWord), asm.LoadMem(asm.R0, asm.R0, layout.dataOffset, layout.dataSize))
		} else {
			// A packet length used only by its guard is emitted as part of the
			// guard sequence, keeping the same fused verifier proof.
			if a.fusedPacketCheckIR(instruction.ID) && !packetLengthIsTotalForContext(b.contract.kind) {
				return
			}
			if instruction.Call == nil || len(instruction.Call.Args) == 0 {
				return
			}
			view, ok := a.packetViewForIR(instruction.Call.Args[0])
			if !ok {
				return
			}
			if view.end < 0 {
				switch {
				case view.start == 0 && (b.contract.kind == ebpf.SocketFilter || b.contract.kind == ebpf.SkSKB || b.contract.kind == ebpf.SkReuseport || b.contract.kind == ebpf.SkMsg || b.contract.kind == ebpf.CGroupSKB):
					layout := b.packetLayout()
					b.emit(asm.LoadMem(asm.R0, asm.R10, b.contextSlot, asm.DWord), asm.LoadMem(asm.R0, asm.R0, layout.lengthOffset, asm.Word))
				default:
					b.loadPacketEndIR(view.root, asm.R0)
					if b.loadIR(instruction.Call.Args[0], asm.R1) != nil {
						return
					}
					b.emit(asm.Sub.Reg(asm.R0, asm.R1))
				}
			} else {
				b.emit(asm.Mov.Imm(asm.R0, int32(view.end-view.start)))
			}
		}
	default:
		view, ok := a.packetViewForIR(instruction.ID)
		if !ok || b.loadIR(view.root, asm.R0) != nil {
			return
		}
		if view.start != 0 {
			b.emit(asm.Add.Imm(asm.R0, int32(view.start)))
		}
	}
	_ = b.storeIR(instruction.ID, asm.R0)
}

// specializePacketParametersIR is the packet-region propagation pass. It is
// keyed entirely by FunctionIR and ValueIR.
type packetParameterPlanIR struct {
	parameter *ValueIR
	arguments []*ValueIR
	region    RegionKind
}

func specializePacketParametersIR(functions []*FunctionIR, analyses map[*FunctionIR]*functionAnalysis, path string) ([]packetParameterPlanIR, error) {
	modes := make(map[*ValueIR]RegionKind)
	args := make(map[*ValueIR][]*ValueIR)
	for _, function := range functions {
		if function == nil {
			continue
		}
		for _, block := range function.Blocks {
			for _, instruction := range block.Instructions {
				if instruction.Operation != IROpCall || instruction.Call == nil {
					continue
				}
				call := instruction.Call
				if packetDataCallIR(call, path) {
					if instructionValue := function.Value(instruction.ID); instructionValue != nil && len(call.Args) != 0 {
						argument := function.Value(call.Args[0])
						if argument != nil {
							modes[instructionValue] = packetRegion(argument.Type, path)
						}
					}
					continue
				}
				callee := call.StaticCallee
				if callee == nil || analyses[callee] == nil {
					continue
				}
				for index, parameterID := range callee.Params {
					if index >= len(call.Args) {
						continue
					}
					parameter, argument := callee.Value(parameterID), function.Value(call.Args[index])
					if parameter != nil && argument != nil && isByteSliceType(parameter.Type) {
						args[parameter] = append(args[parameter], argument)
					}
				}
			}
		}
	}
	for changed := true; changed; {
		changed = false
		for param, values := range args {
			if _, ok := modes[param]; ok {
				continue
			}
			for _, v := range values {
				if mode, ok := modes[v]; ok {
					modes[param] = mode
					changed = true
					break
				}
			}
		}
	}
	var plans []packetParameterPlanIR
	for param, values := range args {
		mode, ok := modes[param]
		if !ok {
			continue
		}
		for _, value := range values {
			if valueMode, ok := modes[value]; !ok || valueMode != mode {
				if param.Function != nil {
					return nil, goMapSemanticErrorIR(param.Function, param.Pos, rejectProof, "packet parameter requires a common packet region at every call")
				}
				return nil, FormatError("packet parameter requires a common packet region at every call")
			}
		}
		if param.Function == nil || analyses[param.Function] == nil {
			continue
		}
		plans = append(plans, packetParameterPlanIR{parameter: param, arguments: values, region: mode})
	}
	for _, plan := range plans {
		callee := analyses[plan.parameter.Function]
		if callee == nil {
			continue
		}
		if callee.packetsIR == nil {
			callee.packetsIR = make(map[ValueID]packetViewIR)
		}
		callee.packetsIR[plan.parameter.ID] = packetViewIR{
			root: plan.parameter.ID, region: plan.region, end: -1,
		}
		for _, argument := range plan.arguments {
			if argument == nil || argument.Function == nil {
				continue
			}
			caller := analyses[argument.Function]
			if caller == nil {
				continue
			}
			if caller.packetArgumentsIR == nil {
				caller.packetArgumentsIR = make(map[*ValueIR]bool)
			}
			caller.packetArgumentsIR[plan.parameter] = true
		}
	}
	return plans, nil
}

// hasHostLayout reports whether st directly declares a structs.HostLayout
// marker field (including type aliases and defined wrapper structs whose
// underlying struct has a single unexported blank structs.hostLayout field).
func hasHostLayout(st *types.Struct) bool {
	if st == nil {
		return false
	}
	for i := range st.NumFields() {
		if isHostLayoutMarkerType(st.Field(i).Type()) {
			return true
		}
	}
	return false
}

func isHostLayoutMarkerType(typ types.Type) bool {
	if typ == nil {
		return false
	}
	u, ok := types.Unalias(typ).Underlying().(*types.Struct)
	if !ok || u.NumFields() != 1 {
		return false
	}
	f := u.Field(0)
	if f.Exported() || f.Name() != "_" {
		return false
	}
	named, ok := types.Unalias(f.Type()).(*types.Named)
	if !ok || named.Obj() == nil {
		return false
	}
	pkg := named.Obj().Pkg()
	return pkg != nil && pkg.Path() == "structs" && named.Obj().Name() == "hostLayout"
}

// isZeroSizedMarkerField reports whether a struct field is a zero-sized marker
// such as structs.HostLayout, [0]func(), [0]T, or struct{} that should be
// omitted from BTF_KIND_STRUCT member tables while preserving member offsets.
func isZeroSizedMarkerField(typ types.Type, sizes types.Sizes) bool {
	if typ == nil {
		return false
	}
	if isHostLayoutMarkerType(typ) {
		return true
	}
	switch u := types.Unalias(typ).Underlying().(type) {
	case *types.Array:
		return u.Len() == 0
	case *types.Struct:
		if u.NumFields() == 0 {
			return true
		}
		if sizes != nil && sizes.Sizeof(u) == 0 {
			return true
		}
	}
	return false
}

// typeSizeof returns the byte size of typ, applying C-ABI zero-tail sizing
// when typ is a struct with a direct structs.HostLayout marker (zero-sized
// trailing fields contribute alignment without adding a synthetic 1-byte tail).
func typeSizeof(typ types.Type, sizes types.Sizes) int64 {
	if typ == nil || sizes == nil {
		return 0
	}
	st, ok := types.Unalias(typ).Underlying().(*types.Struct)
	if !ok || !hasHostLayout(st) {
		return sizes.Sizeof(typ)
	}
	var offset int64
	maxAlign := int64(1)
	for i := range st.NumFields() {
		ft := st.Field(i).Type()
		align := sizes.Alignof(ft)
		if align <= 0 {
			align = 1
		}
		if align > maxAlign {
			maxAlign = align
		}
		offset = (offset + align - 1) &^ (align - 1)
		offset += typeSizeof(ft, sizes)
	}
	if offset == 0 {
		return 0
	}
	return (offset + maxAlign - 1) &^ (maxAlign - 1)
}

// structOffsets computes field byte offsets for st, matching typeSizeof for
// structs.HostLayout types and delegating to sizes.Offsetsof otherwise.
func structOffsets(st *types.Struct, sizes types.Sizes) []int64 {
	if st == nil || sizes == nil {
		return nil
	}
	n := st.NumFields()
	if n == 0 {
		return nil
	}
	if !hasHostLayout(st) {
		return sizes.Offsetsof(structFields(st))
	}
	offsets := make([]int64, n)
	var offset int64
	for i := range n {
		ft := st.Field(i).Type()
		align := sizes.Alignof(ft)
		if align <= 0 {
			align = 1
		}
		offset = (offset + align - 1) &^ (align - 1)
		offsets[i] = offset
		offset += typeSizeof(ft, sizes)
	}
	return offsets
}

// validateHostLayoutBoundary recursively rejects any Go runtime descriptor
// (*T, unsafe.Pointer, string, []T, map, func, interface, chan) inside a
// structs.HostLayout struct crossing a kernel boundary (BPF map key/value,
// ringbuf event, or zero-copy packet cast).
func validateHostLayoutBoundary(typ types.Type) error {
	if typ == nil {
		return nil
	}
	if ptr, ok := types.Unalias(typ).Underlying().(*types.Pointer); ok {
		typ = ptr.Elem()
	}
	st, ok := types.Unalias(typ).Underlying().(*types.Struct)
	if !ok || !hasHostLayout(st) {
		return nil
	}
	return validateHostLayoutFields(st, "")
}

func validateHostLayoutFields(st *types.Struct, prefix string) error {
	for i := range st.NumFields() {
		f := st.Field(i)
		ft := f.Type()
		if isZeroSizedMarkerField(ft, nil) {
			continue
		}
		path := f.Name()
		if prefix != "" {
			path = prefix + "." + path
		}
		if err := validateHostLayoutFieldType(ft, path); err != nil {
			return err
		}
	}
	return nil
}

func validateHostLayoutFieldType(typ types.Type, path string) error {
	u := types.Unalias(typ).Underlying()
	switch t := u.(type) {
	case *types.Basic:
		if t.Kind() == types.UnsafePointer || t.Kind() == types.String || t.Kind() == types.UntypedString {
			return FormatError("structs.HostLayout field %q has disallowed Go runtime descriptor type %s", path, typ)
		}
		return nil
	case *types.Pointer, *types.Slice, *types.Map, *types.Signature, *types.Interface, *types.Chan:
		return FormatError("structs.HostLayout field %q has disallowed Go runtime descriptor type %s", path, typ)
	case *types.Array:
		if t.Len() == 0 {
			return nil
		}
		return validateHostLayoutFieldType(t.Elem(), path+"[]")
	case *types.Struct:
		return validateHostLayoutFields(t, path)
	default:
		return FormatError("structs.HostLayout field %q has unsupported type %s", path, typ)
	}
}

// memRegion classifies the 8-region memory provenance lattice used across
// unsafe pointer/slice operations, Store, copy, clear, and subtle.XORBytes.
type memRegion uint8

const (
	regionUnknown memRegion = iota
	regionNull
	regionPacket
	regionRodata
	regionData
	regionMapVal
	regionStack
	regionScratch
)

// memProvenance tracks the backing region, proven byte-offset bounds, total
// backing extent, and read-only status for a pointer, slice, or string value.
type memProvenance struct {
	region    memRegion
	allocID   int
	minOff    int64
	maxOff    int64
	maxExtent int64
	readOnly  bool
}

func canWriteProvenance(p memProvenance, width int64) bool {
	if p.readOnly || width < 0 || p.minOff < 0 {
		return false
	}
	switch p.region {
	case regionStack, regionScratch, regionData, regionMapVal:
		return p.maxExtent > 0 && p.maxOff+width <= p.maxExtent
	default:
		return false
	}
}

func canReadProvenance(p memProvenance, width int64) bool {
	if width < 0 || p.minOff < 0 {
		return false
	}
	switch p.region {
	case regionPacket:
		return true
	case regionStack, regionScratch, regionData, regionRodata, regionMapVal:
		return p.maxExtent > 0 && p.maxOff+width <= p.maxExtent
	default:
		return false
	}
}

func provenanceForValueIR(value *ValueIR, at *InstructionIR, analysis *functionAnalysis) memProvenance {
	return provenanceForValueSeenIR(value, at, analysis, make(map[ValueID]bool))
}

func provenanceForValueSeenIR(value *ValueIR, at *InstructionIR, analysis *functionAnalysis, seen map[ValueID]bool) memProvenance {
	if value == nil || analysis == nil || seen[value.ID] {
		return memProvenance{region: regionUnknown}
	}
	seen[value.ID] = true
	if value.IsNil() {
		return memProvenance{region: regionNull}
	}
	fn := value.Function
	if fn == nil && at != nil && at.Block != nil {
		fn = at.Block.Function
	}
	if _, isPkt := analysis.packetViewForIR(value.ID); isPkt {
		return memProvenance{region: regionPacket, allocID: int(value.ID)}
	}
	if fn != nil && analysis.globals != nil {
		if _, info, isRO := rodataSliceGlobalForValueIR(fn, value, analysis.globals); isRO {
			return memProvenance{
				region:    regionRodata,
				allocID:   int(value.ID),
				minOff:    0,
				maxOff:    0,
				maxExtent: info.length,
				readOnly:  true,
			}
		}
	}
	if value.Def != nil {
		switch value.Def.Operation {
		case IROpConvert, IROpChangeType:
			if len(value.Def.Args) == 1 && fn != nil {
				src := fn.Value(value.Def.Args[0])
				if src != nil {
					if isUnsafePointerType(value.Type) && isInteger(src.Type) {
						if c, ok := constantInt64IR(fn, src.ID); ok && c == 0 {
							return memProvenance{region: regionNull}
						}
						return memProvenance{region: regionUnknown}
					}
					if isUnsafePointerType(value.Type) || isUnsafePointerType(src.Type) || isPointerType(value.Type) || isSliceType(value.Type) {
						return provenanceForValueSeenIR(src, at, analysis, seen)
					}
				}
			}
		case IROpCall:
			if value.Def.Call != nil && fn != nil {
				if isUnsafeStringDataCallIR(value.Def.Call) && len(value.Def.Call.Args) == 1 {
					src := fn.Value(value.Def.Call.Args[0])
					maxLen, bounded := boundedStringLengthIR(src, analysis, make(map[*ValueIR]bool))
					if !bounded || maxLen < 0 {
						return memProvenance{region: regionUnknown, readOnly: true}
					}
					reg := regionRodata
					if src != nil && !src.IsConst() {
						if srcProv := provenanceForValueSeenIR(src, at, analysis, seen); srcProv.region != regionUnknown {
							reg = srcProv.region
						} else {
							reg = regionStack
						}
					}
					return memProvenance{
						region:    reg,
						allocID:   int(value.ID),
						minOff:    0,
						maxOff:    0,
						maxExtent: maxLen,
						readOnly:  true,
					}
				}
				if isUnsafeSliceDataCallIR(value.Def.Call) && len(value.Def.Call.Args) == 1 {
					return provenanceForValueSeenIR(fn.Value(value.Def.Call.Args[0]), at, analysis, seen)
				}
				if isUnsafeSliceCallIR(value.Def.Call) && len(value.Def.Call.Args) == 2 {
					baseProv := provenanceForValueSeenIR(fn.Value(value.Def.Call.Args[0]), at, analysis, seen)
					if baseProv.region != regionUnknown {
						return baseProv
					}
				}
				if isUnsafeBuiltinCallIR(value.Def.Call, "Add") && len(value.Def.Call.Args) == 2 {
					baseProv := provenanceForValueSeenIR(fn.Value(value.Def.Call.Args[0]), at, analysis, seen)
					if baseProv.region != regionUnknown && baseProv.region != regionNull {
						if delta, ok := constantInt64IR(fn, value.Def.Call.Args[1]); ok {
							baseProv.minOff += delta
							baseProv.maxOff += delta
							return baseProv
						}
						if at != nil {
							if state, ok := analysis.stateBeforeIR[at]; ok {
								dr := rangeOfValueIR(fn, value.Def.Call.Args[1], state)
								if dr.min != nil && dr.max != nil && dr.min.IsInt64() && dr.max.IsInt64() {
									baseProv.minOff += dr.min.Int64()
									baseProv.maxOff += dr.max.Int64()
									return baseProv
								}
							}
						}
					}
				}
			}
		case IROpFieldAddr:
			if len(value.Def.Args) == 1 && fn != nil && analysis.sizes != nil {
				baseVal := fn.Value(value.Def.Args[0])
				baseProv := provenanceForValueSeenIR(baseVal, at, analysis, seen)
				if baseProv.region != regionUnknown && baseProv.region != regionNull && baseVal != nil {
					if ptr, ok := types.Unalias(baseVal.Type).Underlying().(*types.Pointer); ok {
						if st, ok := types.Unalias(ptr.Elem()).Underlying().(*types.Struct); ok &&
							value.Def.FieldIdx >= 0 && value.Def.FieldIdx < st.NumFields() {
							off := structOffsets(st, analysis.sizes)[value.Def.FieldIdx]
							baseProv.minOff += off
							baseProv.maxOff += off
							return baseProv
						}
					}
				}
			}
		case IROpIndexAddr:
			if len(value.Def.Args) == 2 && fn != nil && analysis.sizes != nil {
				baseVal := fn.Value(value.Def.Args[0])
				baseProv := provenanceForValueSeenIR(baseVal, at, analysis, seen)
				if baseProv.region != regionUnknown && baseProv.region != regionNull && baseVal != nil {
					var elem types.Type
					switch u := types.Unalias(baseVal.Type).Underlying().(type) {
					case *types.Slice:
						elem = u.Elem()
					case *types.Pointer:
						if arr, ok := types.Unalias(u.Elem()).Underlying().(*types.Array); ok {
							elem = arr.Elem()
						}
					case *types.Array:
						elem = u.Elem()
					}
					if elem != nil {
						stride := typeSizeof(elem, analysis.sizes)
						if ir, ok := analysis.indexRangesIR[value.Def]; ok && ir.min != nil && ir.max != nil && ir.min.IsInt64() && ir.max.IsInt64() {
							baseProv.minOff += ir.min.Int64() * stride
							baseProv.maxOff += ir.max.Int64() * stride
							return baseProv
						}
						if c, ok := constantInt64IR(fn, value.Def.Args[1]); ok && c >= 0 {
							baseProv.minOff += c * stride
							baseProv.maxOff += c * stride
							return baseProv
						}
					}
				}
			}
		case IROpSlice:
			if len(value.Def.Args) >= 1 && fn != nil {
				baseProv := provenanceForValueSeenIR(fn.Value(value.Def.Args[0]), at, analysis, seen)
				if baseProv.region != regionUnknown && baseProv.region != regionNull {
					if proof, ok := analysis.dynamicSliceBoundsIR[value.Def]; ok && proof.element != nil && analysis.sizes != nil {
						stride := typeSizeof(proof.element, analysis.sizes)
						if proof.low.min != nil && proof.low.max != nil && proof.low.min.IsInt64() && proof.low.max.IsInt64() {
							baseProv.minOff += proof.low.min.Int64() * stride
							baseProv.maxOff += proof.low.max.Int64() * stride
						}
					}
					return baseProv
				}
			}
		}
	}
	if at != nil {
		if ptr, ok := analysis.pointerAtIR(value, at); ok && !ptr.invalidated {
			return provenanceFromPointerFactIR(ptr, analysis)
		}
		if ptr, ok := localStackPointerFactIR(value, at, analysis, make(map[ValueID]bool)); ok && !ptr.invalidated {
			return provenanceFromPointerFactIR(ptr, analysis)
		}
	}
	if isSliceType(value.Type) {
		if proof, ok := dynamicSliceProofForValueSeenIR(value, analysis, make(map[ValueID]bool)); ok && proof.element != nil && analysis.sizes != nil && proof.capacityUpper >= 0 {
			stride := typeSizeof(proof.element, analysis.sizes)
			if stride <= 0 {
				if isStringType(proof.element) {
					stride = 16
				} else if isByteSliceType(proof.element) {
					stride = 24
				}
			}
			extent := proof.capacityUpper * stride
			if proof.backing != NoValue && proof.backing != value.ID && fn != nil {
				backProv := provenanceForValueSeenIR(fn.Value(proof.backing), at, analysis, seen)
				if backProv.region != regionUnknown {
					return backProv
				}
			}
			return memProvenance{
				region:    regionScratch,
				allocID:   int(proof.backing),
				minOff:    0,
				maxOff:    0,
				maxExtent: extent,
			}
		}
	}
	return memProvenance{region: regionUnknown}
}

func provenanceFromPointerFactIR(ptr pointerFactIR, analysis *functionAnalysis) memProvenance {
	if ptr.invalidated {
		return memProvenance{region: regionUnknown}
	}
	prov := memProvenance{
		allocID:   int(ptr.allocation),
		maxExtent: ptr.allocationExtent,
		readOnly:  ptr.readOnly,
	}
	if prov.allocID == 0 {
		prov.allocID = int(ptr.origin)
	}
	if ptr.offset.min != nil && ptr.offset.min.IsInt64() {
		prov.minOff = ptr.offset.min.Int64()
	}
	if ptr.offset.max != nil && ptr.offset.max.IsInt64() {
		prov.maxOff = ptr.offset.max.Int64()
	}
	switch ptr.kind {
	case pointerStack:
		if ptr.isScratch {
			prov.region = regionScratch
		} else {
			prov.region = regionStack
		}
	case pointerGlobalData:
		prov.region = regionData
		if ptr.global != nil && analysis != nil && analysis.globals != nil {
			if loc, found := analysis.globals.addressIR(ptr.global); found && strings.HasPrefix(loc.section, ".rodata") {
				prov.region = regionRodata
				prov.readOnly = true
			}
		}
		if ptr.readOnly {
			prov.region = regionRodata
		}
	case pointerMapValue:
		prov.region = regionMapVal
	default:
		prov.region = regionUnknown
	}
	return prov
}

// makeSliceCapacityBoundIR derives a static upper bound on a MakeSlice capacity
// expression across constants, len/cap of bounded strings/slices, affine
// expressions (a*x+b, x-c, x/k, x>>k), min(a, b), and pure length-bounded
// callee summaries (utf8.RuneCount, hex.DecodedLen/EncodedLen, strings.Count).
func makeSliceCapacityBoundIR(fn *FunctionIR, id ValueID, analysis *functionAnalysis, state flowStateIR, seen map[ValueID]bool) (int64, bool) {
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
			return makeSliceCapacityBoundIR(fn, inst.Args[0], analysis, state, seen)
		}
	case IROpCall:
		if inst.Call == nil {
			return 0, false
		}
		if (inst.Call.Builtin == "len" || inst.Call.Builtin == "cap") && len(inst.Call.Args) == 1 {
			arg := fn.Value(inst.Call.Args[0])
			if n, ok := staticSequenceLengthIR(fn, arg, inst.Call.Builtin); ok && n >= 0 {
				return n, true
			}
			if arg != nil && isStringType(arg.Type) {
				if n, ok := boundedStringLengthIR(arg, analysis, make(map[*ValueIR]bool)); ok && n >= 0 {
					return n, true
				}
			}
			if arg != nil && isSliceType(arg.Type) {
				if n, ok := boundedSliceLengthIR(arg, analysis, make(map[*ValueIR]bool)); ok && n >= 0 {
					return n, true
				}
				if proof, ok := dynamicSliceProofForValueIR(arg, analysis); ok && proof.capacityUpper >= 0 {
					return proof.capacityUpper, true
				}
			}
		}
		if inst.Call.Builtin == "min" && len(inst.Call.Args) >= 1 {
			best := int64(-1)
			for _, argID := range inst.Call.Args {
				if n, ok := makeSliceCapacityBoundIR(fn, argID, analysis, state, seen); ok && n >= 0 {
					if best < 0 || n < best {
						best = n
					}
				}
			}
			if best >= 0 {
				return best, true
			}
		}
		if ext := inst.Call.ExternalFunction(); ext != nil {
			switch {
			case ext.PkgPath == "unicode/utf8" && (ext.Name == "RuneCount" || ext.Name == "RuneCountInString") && len(inst.Call.Args) == 1:
				arg := fn.Value(inst.Call.Args[0])
				if arg != nil && isStringType(arg.Type) {
					return boundedStringLengthIR(arg, analysis, make(map[*ValueIR]bool))
				}
				if arg != nil && isSliceType(arg.Type) {
					return boundedSliceLengthIR(arg, analysis, make(map[*ValueIR]bool))
				}
			case ext.PkgPath == "encoding/hex" && ext.Name == "DecodedLen" && len(inst.Call.Args) == 1:
				if n, ok := makeSliceCapacityBoundIR(fn, inst.Call.Args[0], analysis, state, seen); ok && n >= 0 {
					return n / 2, true
				}
			case ext.PkgPath == "encoding/hex" && ext.Name == "EncodedLen" && len(inst.Call.Args) == 1:
				if n, ok := makeSliceCapacityBoundIR(fn, inst.Call.Args[0], analysis, state, seen); ok && n >= 0 && n <= maxScratchpadValueSize/2 {
					return n * 2, true
				}
			case (ext.PkgPath == "strings" || ext.PkgPath == "bytes") && ext.Name == "Count" && len(inst.Call.Args) >= 1:
				arg := fn.Value(inst.Call.Args[0])
				if arg != nil && isStringType(arg.Type) {
					if n, ok := boundedStringLengthIR(arg, analysis, make(map[*ValueIR]bool)); ok && n >= 0 {
						return n + 1, true
					}
				}
				if arg != nil && isSliceType(arg.Type) {
					if n, ok := boundedSliceLengthIR(arg, analysis, make(map[*ValueIR]bool)); ok && n >= 0 {
						return n + 1, true
					}
				}
			}
		}
	case IROpBinOp:
		if len(inst.Args) != 2 {
			return 0, false
		}
		l, lok := makeSliceCapacityBoundIR(fn, inst.Args[0], analysis, state, seen)
		r, rok := makeSliceCapacityBoundIR(fn, inst.Args[1], analysis, state, seen)
		switch inst.Token {
		case token.ADD:
			if lok && rok && l <= maxScratchpadValueSize-r {
				return l + r, true
			}
		case token.SUB:
			if lok {
				if c, isConst := constantInt64IR(fn, inst.Args[1]); isConst && c >= 0 {
					if l-c >= 0 {
						return l - c, true
					}
					return 0, true
				}
				return l, true
			}
		case token.MUL:
			if lok && rok && (r == 0 || l <= maxScratchpadValueSize/r) {
				return l * r, true
			}
		case token.QUO:
			if lok {
				if c, isConst := constantInt64IR(fn, inst.Args[1]); isConst && c > 0 {
					return l / c, true
				}
			}
		case token.SHR:
			if lok {
				if c, isConst := constantInt64IR(fn, inst.Args[1]); isConst && c >= 0 && c < 63 {
					return l >> uint(c), true
				}
			}
		}
	case IROpPhi:
		best := int64(-1)
		for _, edge := range inst.PhiEdges {
			n, ok := makeSliceCapacityBoundIR(fn, edge.Value, analysis, state, seen)
			if !ok || n < 0 {
				return 0, false
			}
			if n > best {
				best = n
			}
		}
		if best >= 0 {
			return best, true
		}
	}
	return 0, false
}

func allowMultiBackingSlicePhiIR(phiVal *ValueIR, leftBacking, rightBacking ValueID, analysis *functionAnalysis) bool {
	if phiVal == nil || phiVal.Function == nil || analysis == nil {
		return false
	}
	fn := phiVal.Function
	isPlainLocalArray := func(id ValueID) bool {
		v := fn.Value(id)
		if v == nil || v.Def == nil || v.Def.Operation != IROpAlloc {
			return false
		}
		ptr, ok := types.Unalias(v.Type).Underlying().(*types.Pointer)
		if !ok {
			return false
		}
		_, isArr := types.Unalias(ptr.Elem()).Underlying().(*types.Array)
		return isArr
	}
	// Preserve SliceDescriptorDifferentBackingPhiRejected for two distinct plain
	// local stack arrays.
	if isPlainLocalArray(leftBacking) && isPlainLocalArray(rightBacking) {
		return false
	}
	return true
}

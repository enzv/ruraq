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
	"math/big"
	"sort"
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
	if projection == nil || !projection.Identifies(addressType, packagePath) {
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
	fieldPath := projection.Fields[field.Name()]
	if fieldPath == "" {
		return kernelFieldAccess{}, FormatError("Go field %s has no btf projection tag in %s", field.Name(), projection.Root.Name)
	}
	steps, member, err := planKernelProjectionFieldSteps(projection.Root, fieldPath)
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
		return kernelFieldAccess{}, FormatError("kernel field %s.%s does not match its Go integer projection", projection.Root.Name, field.Name())
	}
	size := asmSize(int(integer.Size))
	if size.Sizeof() != int(integer.Size) {
		return kernelFieldAccess{}, FormatError("kernel field %s.%s does not fit a direct BPF scalar load", projection.Root.Name, field.Name())
	}
	return kernelFieldAccess{steps: steps, size: size, validateTarget: projection.Tagged}, nil
}

func (b *backend) lowerKernelFieldReadIR(load, field *InstructionIR, access kernelFieldAccess) {
	if load == nil || field == nil || len(field.Args) == 0 || b.loadIR(field.Args[0], asm.R1) != nil {
		return
	}
	if !b.coreEnabled && len(access.steps) == 1 && access.steps[0].root == registersProjection.Root {
		if idx, err := strconv.Atoi(strings.TrimPrefix(access.steps[0].accessor, "0:")); err == nil &&
			idx >= 0 && idx < len(registersProjection.Root.Members) {
			memberName := registersProjection.Root.Members[idx].Name
			for _, cf := range b.contract.ContextFields {
				if cf.Member == memberName {
					b.emit(asm.LoadMem(asm.R0, asm.R1, cf.Offset, access.size))
					b.normalize(asm.R0, load.Type)
					_ = b.storeIR(load.ID, asm.R0)
					return
				}
			}
		}
	}
	var nilLabel, doneLabel string
	for index, step := range access.steps {
		label := b.newLabel("core_field_offset")
		b.mark(label)
		b.emit(asm.Add.Imm(asm.R1, int32(step.offset)))
		b.coreRelocations = append(b.coreRelocations, coreRelocation{
			Symbol: label, Accessor: step.accessor, Kind: coreFieldByteOffset, TargetType: step.root,
			ValidateTarget: access.validateTarget,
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
	if proof, ok := sliceProofForValueIR(base, b.analysis.ParameterSliceProofsIR, b.analysis); ok &&
		proof.Length.Max != nil && proof.Length.Max.IsInt64() && proof.Length.Max.Sign() > 0 {
		return proof.Length.Max.Int64(), true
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
	if stride < 0 || proof.Low.Min.Sign() < 0 || !proof.Low.Max.IsInt64() || stride > 0 && proof.Low.Max.Int64() > math.MaxInt32/stride {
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
	if slice.Args[1] != NoValue && proof.Low.Min.Cmp(proof.Low.Max) != 0 {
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
		offset := proof.Low.Min.Int64() * stride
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
		if proof, found := b.analysis.DynamicSliceBoundsIR[value.Def]; found && proof.StartOffset.Min != nil &&
			proof.StartOffset.Min.Cmp(proof.StartOffset.Max) == 0 && proof.StartOffset.Min.IsInt64() {
			return proof.StartOffset.Min.Int64(), true
		}
	}
	if proof, found := b.analysis.ParameterSliceProofsIR[value]; found && proof.StartOffset.Min != nil &&
		proof.StartOffset.Min.Cmp(proof.StartOffset.Max) == 0 && proof.StartOffset.Min.IsInt64() {
		return proof.StartOffset.Min.Int64(), true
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

type staticSliceLayoutResult struct {
	layout staticSliceLayoutIR
	ok     bool
}

type int64BoolResult struct {
	val int64
	ok  bool
}

type pointerFactResult struct {
	fact pointerFactIR
	ok   bool
}

type dynamicSliceProofResult struct {
	proof dynamicSliceProofIR
	ok    bool
}

func staticSliceLayoutOfIR(function *FunctionIR, value *ValueIR, visiting map[ValueID]bool) (staticSliceLayoutIR, bool) {
	if visiting == nil {
		visiting = make(map[ValueID]bool)
	}
	return staticSliceLayoutOfMemoIR(function, value, visiting, make(map[ValueID]staticSliceLayoutResult))
}

func staticSliceLayoutOfMemoIR(function *FunctionIR, value *ValueIR, visiting map[ValueID]bool, memo map[ValueID]staticSliceLayoutResult) (staticSliceLayoutIR, bool) {
	if function == nil || value == nil {
		return staticSliceLayoutIR{}, false
	}
	if res, ok := memo[value.ID]; ok {
		return res.layout, res.ok
	}
	if visiting[value.ID] {
		return staticSliceLayoutIR{}, false
	}
	visiting[value.ID] = true
	layout, ok := evalStaticSliceLayoutOfIR(function, value, visiting, memo)
	delete(visiting, value.ID)
	memo[value.ID] = staticSliceLayoutResult{layout: layout, ok: ok}
	return layout, ok
}

func evalStaticSliceLayoutOfIR(function *FunctionIR, value *ValueIR, visiting map[ValueID]bool, memo map[ValueID]staticSliceLayoutResult) (staticSliceLayoutIR, bool) {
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
		layout, ok := staticSliceLayoutOfMemoIR(function, base, visiting, memo)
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
	return ensureDynamicSliceBoundsMemoIR(instruction, analysis, make(map[ValueID]bool), make(map[ValueID]dynamicSliceProofResult))
}

func ensureDynamicSliceBoundsMemoIR(instruction *InstructionIR, analysis *functionAnalysis, visiting map[ValueID]bool, memo map[ValueID]dynamicSliceProofResult) (dynamicSliceProofIR, bool) {
	if instruction == nil || analysis == nil || instruction.Block == nil || instruction.Block.Function == nil {
		return dynamicSliceProofIR{}, false
	}
	if proof, ok := analysis.DynamicSliceBoundsIR[instruction]; ok {
		return proof, true
	}
	if instruction.Operation != IROpSlice {
		return dynamicSliceProofIR{}, false
	}
	function := instruction.Block.Function
	state, ok := analysis.StateBeforeIR[instruction]
	if !ok || len(instruction.Args) < 4 {
		return dynamicSliceProofIR{}, false
	}
	baseValue := function.Value(instruction.Args[0])
	if baseValue == nil {
		return dynamicSliceProofIR{}, false
	}
	base, ok := fixedBackingSliceProofMemoIR(baseValue, analysis, state, visiting, memo)
	if !ok || base.Length.Min == nil || base.Length.Max == nil || base.Capacity.Min == nil || base.Capacity.Max == nil {
		return dynamicSliceProofIR{}, false
	}
	low := exactRange(new(big.Int))
	high := copyRange(base.Length)
	maximum := copyRange(base.Capacity)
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
	element := base.Element
	if element == nil {
		sliceType, slice := types.Unalias(instruction.Type).Underlying().(*types.Slice)
		if !slice {
			return dynamicSliceProofIR{}, false
		}
		element = sliceType.Elem()
	}
	stride := analysis.Sizes.Sizeof(element)
	if stride <= 0 {
		return dynamicSliceProofIR{}, false
	}
	length := orderedDifferenceRangeIR(high, low)
	capacity := orderedDifferenceRangeIR(maximum, low)
	if length.Min == nil || length.Max == nil || capacity.Min == nil || capacity.Max == nil ||
		length.Min.Sign() < 0 || capacity.Min.Sign() < 0 || !capacity.Max.IsInt64() ||
		capacity.Max.Int64() > base.CapacityUpper {
		return dynamicSliceProofIR{}, false
	}
	start := addExactRanges(base.StartOffset, low)
	proof := dynamicSliceProofIR{
		Backing: base.Backing, Element: element, Low: low, Length: length,
		Capacity: capacity, CapacityUpper: base.CapacityUpper, StartOffset: start,
		BackingEnd: copyRange(base.BackingEnd),
	}
	analysis.DynamicSliceBoundsIR[instruction] = proof
	return proof, true
}

func fixedBackingSliceProofMemoIR(value *ValueIR, analysis *functionAnalysis, state flowStateIR, visiting map[ValueID]bool, memo map[ValueID]dynamicSliceProofResult) (dynamicSliceProofIR, bool) {
	if value == nil || value.Function == nil || analysis == nil || analysis.Sizes == nil {
		return dynamicSliceProofIR{}, false
	}
	if _, isSlice := types.Unalias(value.Type).Underlying().(*types.Slice); isSlice {
		return dynamicSliceProofForValueMemoIR(value, analysis, visiting, memo)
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
	if pointer, found := state.Pointers[value.ID]; !found || pointer.Kind != pointerStack ||
		pointer.Invalidated || pointer.AllocationExtent < analysis.Sizes.Sizeof(array) {
		return dynamicSliceProofIR{}, false
	}
	length := exactRange(big.NewInt(array.Len()))
	return dynamicSliceProofIR{
		Backing: value.ID, Element: array.Elem(), Low: exactRange(new(big.Int)),
		Length: copyRange(length), Capacity: copyRange(length), CapacityUpper: array.Len(),
		StartOffset: exactRange(new(big.Int)), BackingEnd: copyRange(length),
	}, true
}

func validSliceBoundsIR(function *FunctionIR, state flowStateIR, baseID, lowID, highID, maximumID ValueID,
	low, high, maximum integerRange, base dynamicSliceProofIR) bool {
	if function == nil || low.Min == nil || low.Max == nil || high.Min == nil || high.Max == nil ||
		maximum.Min == nil || maximum.Max == nil || low.Min.Sign() < 0 || high.Min.Sign() < 0 || maximum.Min.Sign() < 0 {
		return false
	}
	if !rangeLessEqualIR(low, high) && !orderedValueLessEqualIR(state, lowID, highID) {
		return false
	}
	if highID != NoValue && !rangeLessEqualIR(high, base.Length) &&
		!orderedValueLessEqualIR(state, highID, sliceDescriptorValueIR(function, baseID, "len")) {
		return false
	}
	if highID != NoValue && maximumID != NoValue && highID != maximumID && !rangeLessEqualIR(high, maximum) &&
		!orderedValueLessEqualIR(state, highID, maximumID) {
		return false
	}
	if maximumID != NoValue && !rangeLessEqualIR(maximum, base.Capacity) &&
		!orderedValueLessEqualIR(state, maximumID, sliceDescriptorValueIR(function, baseID, "cap")) {
		// Rule B5: 3-index subslice s[lo:hi:hi] where high <= len(s) implies
		// max == high <= len(s) <= cap(s).
		if !(highID == maximumID && (rangeLessEqualIR(high, base.Length) || orderedValueLessEqualIR(state, highID, sliceDescriptorValueIR(function, baseID, "len")))) {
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
	return left.Max != nil && right.Min != nil && left.Max.Cmp(right.Min) <= 0
}

func orderedValueLessEqualIR(state flowStateIR, left, right ValueID) bool {
	return left != NoValue && right != NoValue && (left == right || state.Orders[valueOrderIR{Left: left, Right: right}])
}

func orderedDifferenceRangeIR(high, low integerRange) integerRange {
	if high.Min == nil || high.Max == nil || low.Min == nil || low.Max == nil {
		return integerRange{}
	}
	minimum := new(big.Int).Sub(high.Min, low.Max)
	maximum := new(big.Int).Sub(high.Max, low.Min)
	if minimum.Sign() < 0 {
		minimum.SetInt64(0)
	}
	return integerRange{Min: minimum, Max: maximum}
}

func dynamicMakeSliceProofIR(value *ValueIR, analysis *functionAnalysis) (dynamicSliceProofIR, bool) {
	if value == nil || value.Function == nil || value.Def == nil || value.Def.Operation != IROpMakeSlice ||
		analysis == nil || analysis.Sizes == nil || len(value.Def.Args) < 2 {
		return dynamicSliceProofIR{}, false
	}
	sliceType, ok := types.Unalias(value.Type).Underlying().(*types.Slice)
	if !ok || !isScratchpadSliceElementType(sliceType.Elem()) {
		return dynamicSliceProofIR{}, false
	}
	capacityUpper, bounded := analysis.MakeSliceBoundsIR[value.Def]
	if !bounded || capacityUpper < 0 {
		return dynamicSliceProofIR{}, false
	}
	state, ok := analysis.StateBeforeIR[value.Def]
	if !ok {
		return dynamicSliceProofIR{}, false
	}
	capID := value.Def.Args[1]
	if capID == NoValue {
		capID = value.Def.Args[0]
	}
	length := rangeOfValueIR(value.Function, value.Def.Args[0], state)
	capacity := rangeOfValueIR(value.Function, capID, state)
	stride := analysis.Sizes.Sizeof(sliceType.Elem())
	if stride <= 0 {
		if isStringType(sliceType.Elem()) {
			stride = 16
		} else if isByteSliceType(sliceType.Elem()) {
			stride = 24
		}
	}
	if (capacity.Max == nil || !capacity.Max.IsInt64() || capacity.Max.Int64() > capacityUpper) && capacityUpper >= 0 {
		// When makeSliceBoundsIR was proven via affine/summary/capped capacity bound,
		// tighten the capacity range upper bound to capacityUpper while keeping
		// non-negativity checks intact.
		if capacity.Min != nil && capacity.Min.Sign() >= 0 {
			capacity.Max = big.NewInt(capacityUpper)
		}
	}
	if length.Min != nil && length.Min.Sign() >= 0 && (length.Max == nil || !length.Max.IsInt64() || length.Max.Int64() > capacityUpper) {
		if value.Def.Args[0] == capID || orderedValueLessEqualIR(state, value.Def.Args[0], capID) {
			length.Max = big.NewInt(capacityUpper)
		}
	}
	lenLECap := value.Def.Args[0] == capID || (length.Max != nil && capacity.Min != nil && length.Max.Cmp(capacity.Min) <= 0) || orderedValueLessEqualIR(state, value.Def.Args[0], capID)
	if length.Min == nil || length.Max == nil || capacity.Min == nil || capacity.Max == nil ||
		length.Min.Sign() < 0 || capacity.Min.Sign() < 0 || capacity.Max.Cmp(big.NewInt(capacityUpper)) > 0 ||
		!lenLECap ||
		stride < 0 || stride > 0 && capacityUpper > maxScratchpadValueSize/stride {
		return dynamicSliceProofIR{}, false
	}
	zero := exactRange(new(big.Int))
	proof := dynamicSliceProofIR{
		Backing: value.ID, Element: sliceType.Elem(), Low: copyRange(zero),
		Length: copyRange(length), Capacity: copyRange(capacity), CapacityUpper: capacityUpper,
		StartOffset: copyRange(zero), BackingEnd: copyRange(capacity),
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
		b.emit(asm.LoadImm(register, info.Length, asm.DWord))
		return nil
	}
	if _, ssInfo, isROStrSlice := rodataStringSliceGlobalForValueIR(b.irFunction, value, b.globals); isROStrSlice {
		b.emit(asm.LoadImm(register, int64(len(ssInfo.Elems)), asm.DWord))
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
		if global := persistentGlobalForValueIR(b.goMaps.persistent, b.irFunction, id); global != nil {
			if resource, ok := b.mapResources[global.Name]; ok {
				b.emit(asm.LoadImm(register, int64(resource.MaxEntries), asm.DWord))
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

	exactCount := destination.length.Min.Cmp(destination.length.Max) == 0 && source.length.Min.Cmp(source.length.Max) == 0
	if exactCount {
		count := min(destination.length.Min.Int64(), source.length.Min.Int64())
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
			if _, exists := analysis.DynamicSliceBoundsIR[value.Def]; !exists {
				analysis.DynamicSliceBoundsIR[value.Def] = proof
			}
		}
		refreshSliceIndexProofsIR(value, proof, analysis)
		seedSlicePointerFactIR(value, proof, analysis)
	}
	return proof, ok
}

func localStackPointerFactIR(value *ValueIR, at *InstructionIR, analysis *functionAnalysis, visiting map[ValueID]bool) (pointerFactIR, bool) {
	if visiting == nil {
		visiting = make(map[ValueID]bool)
	}
	return localStackPointerFactMemoIR(value, at, analysis, visiting, make(map[ValueID]pointerFactResult))
}

func localStackPointerFactMemoIR(value *ValueIR, at *InstructionIR, analysis *functionAnalysis, visiting map[ValueID]bool, memo map[ValueID]pointerFactResult) (pointerFactIR, bool) {
	if value == nil || value.Function == nil || at == nil || analysis == nil {
		return pointerFactIR{}, false
	}
	if res, ok := memo[value.ID]; ok {
		return res.fact, res.ok
	}
	if visiting[value.ID] {
		return pointerFactIR{}, false
	}
	visiting[value.ID] = true
	fact, ok := evalLocalStackPointerFactIR(value, at, analysis, visiting, memo)
	delete(visiting, value.ID)
	memo[value.ID] = pointerFactResult{fact: fact, ok: ok}
	return fact, ok
}

func evalLocalStackPointerFactIR(value *ValueIR, at *InstructionIR, analysis *functionAnalysis, visiting map[ValueID]bool, memo map[ValueID]pointerFactResult) (pointerFactIR, bool) {
	if pointer, ok := analysis.PointerAtIR(value, at); ok && pointer.Kind == pointerStack && !pointer.Invalidated &&
		(pointer.Allocation != NoValue || pointer.ExternalStack) && pointer.Offset.Min != nil && pointer.Offset.Max != nil &&
		pointer.Offset.Min.Sign() >= 0 && pointer.AllocationExtent > 0 {
		return pointer, true
	}
	function := value.Function
	if value.Def == nil {
		return pointerFactIR{}, false
	}
	if (value.Def.Operation == IROpConvert || value.Def.Operation == IROpChangeType) && len(value.Def.Args) == 1 {
		source := function.Value(value.Def.Args[0])
		if source != nil && (isUnsafePointerType(value.Type) || isUnsafePointerType(source.Type) || isSliceType(value.Type)) {
			return localStackPointerFactMemoIR(source, at, analysis, visiting, memo)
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
			baseFact, ok := localStackPointerFactMemoIR(base, at, analysis, visiting, memo)
			delta, constant := constantInt64IR(function, deltaValue.ID)
			if !ok || !constant || baseFact.Offset.Min == nil || baseFact.Offset.Max == nil ||
				baseFact.Offset.Min.Cmp(baseFact.Offset.Max) != 0 {
				return pointerFactIR{}, false
			}
			offset := new(big.Int).Add(baseFact.Offset.Min, big.NewInt(delta))
			if offset.Sign() < 0 || offset.Cmp(big.NewInt(baseFact.AllocationExtent)) > 0 || !offset.IsInt64() {
				return pointerFactIR{}, false
			}
			baseFact.Offset = exactRange(offset)
			baseFact.Extent = baseFact.AllocationExtent - offset.Int64()
			baseFact.Alignment = gcd(baseFact.Alignment, int(new(big.Int).Abs(big.NewInt(delta)).Int64()))
			return baseFact, true
		}
		if isUnsafeSliceDataCallIR(call.Call) && len(call.Call.Args) == 1 {
			source := function.Value(call.Call.Args[0])
			if source == nil {
				return pointerFactIR{}, false
			}
			return localStackPointerFactMemoIR(source, at, analysis, visiting, memo)
		}
		if isUnsafeSliceCallIR(call.Call) {
			_, pointer, ok := unsafeSliceProofIR(call, analysis)
			return pointer, ok && pointer.Kind == pointerStack
		}
	}
	if _, slice := types.Unalias(value.Type).Underlying().(*types.Slice); !slice {
		return pointerFactIR{}, false
	}
	proof, ok := dynamicSliceProofForValueSeenIR(value, analysis, make(map[ValueID]bool))
	if !ok || proof.Backing == NoValue || proof.Element == nil || proof.CapacityUpper <= 0 {
		return pointerFactIR{}, false
	}
	backing := function.Value(proof.Backing)
	if backing == nil || backing.ID == value.ID {
		if pointer, ok := analysis.PointerAtIR(value, at); ok && pointer.Kind == pointerStack {
			return pointer, true
		}
		return pointerFactIR{}, false
	}
	base, ok := localStackPointerFactMemoIR(backing, at, analysis, visiting, memo)
	if !ok {
		return pointerFactIR{}, false
	}
	stride := analysis.Sizes.Sizeof(proof.Element)
	if stride <= 0 || proof.CapacityUpper > math.MaxInt64/stride {
		return pointerFactIR{}, false
	}
	var offsetRange integerRange
	if layout, static := staticSliceLayoutOfIR(function, value, make(map[ValueID]bool)); static {
		if layout.offset < 0 || layout.offset > math.MaxInt64/stride {
			return pointerFactIR{}, false
		}
		offsetRange = addExactOffset(base.Offset, layout.offset*stride)
	} else if proof.StartOffset.Min != nil && proof.StartOffset.Max != nil && proof.StartOffset.Min.Sign() >= 0 && proof.StartOffset.Max.IsInt64() &&
		(proof.StartOffset.Min.Cmp(proof.StartOffset.Max) == 0 || value.Def.Operation == IROpPhi || base.ExternalStack) {
		if proof.StartOffset.Max.Int64() > math.MaxInt64/stride {
			return pointerFactIR{}, false
		}
		offsetRange = addExactRanges(base.Offset, multiplyRange(proof.StartOffset, stride))
	} else {
		return pointerFactIR{}, false
	}
	if offsetRange.Min == nil || offsetRange.Max == nil || offsetRange.Min.Sign() < 0 ||
		offsetRange.Max.Cmp(big.NewInt(base.AllocationExtent)) > 0 || !offsetRange.Max.IsInt64() {
		return pointerFactIR{}, false
	}
	remaining := base.AllocationExtent - offsetRange.Min.Int64()
	capacityBytes := proof.CapacityUpper * stride
	if capacityBytes > remaining {
		capacityBytes = remaining
	}
	base.Offset = offsetRange
	base.Extent = capacityBytes
	base.Alignment = gcd(base.Alignment, int(analysis.Sizes.Alignof(proof.Element)))
	return base, true
}

func seedSlicePointerFactIR(value *ValueIR, proof dynamicSliceProofIR, analysis *functionAnalysis) {
	if value == nil || value.Def == nil || analysis == nil || proof.CapacityUpper <= 0 {
		return
	}
	if pointer, ok := localStackPointerFactIR(value, value.Def, analysis, make(map[ValueID]bool)); ok {
		rememberPointerFactAfterIR(value.Def, value.ID, pointer, analysis)
	}
}

func rememberPointerFactAfterIR(definition *InstructionIR, id ValueID, pointer pointerFactIR, analysis *functionAnalysis) {
	if definition == nil || definition.Block == nil || definition.Block.Function == nil || analysis == nil || id == NoValue ||
		!isAddressablePointerKind(pointer.Kind) || pointer.Invalidated ||
		(pointer.Kind == pointerStack && pointer.Allocation == NoValue && !pointer.ExternalStack) {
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
			state, ok := analysis.StateBeforeIR[instruction]
			if !ok {
				continue
			}
			changed := false
			for valueID, fact := range known {
				value := function.Value(valueID)
				if value == nil || value.Def == instruction || value.Def != nil && !instructionDominatedByIR(value.Def, instruction) ||
					state.InvalidMemory[fact.Allocation] {
					continue
				}
				state.Pointers[valueID] = fact
				state.NonNil[valueID] = true
				if instruction.Operation == IROpUnOp && instruction.Token == token.MUL && len(instruction.Args) == 1 &&
					instruction.Args[0] == valueID && analysis.Sizes != nil {
					accessSize := analysis.Sizes.Sizeof(instruction.Type)
					if accessSize > 0 && fact.Extent >= accessSize && fact.AllocationExtent > 0 &&
						fact.Offset.Min != nil && fact.Offset.Max != nil && fact.Offset.Min.Sign() >= 0 &&
						new(big.Int).Add(fact.Offset.Max, big.NewInt(accessSize)).Cmp(big.NewInt(fact.AllocationExtent)) <= 0 {
						analysis.SafeDereferencesIR[instruction] = true
					}
				}
				changed = true
			}
			if changed {
				analysis.StateBeforeIR[instruction] = state
			}
		}
	}
}

func pointerAliasFactIR(value *ValueIR, known map[ValueID]pointerFactIR, analysis *functionAnalysis) (pointerFactIR, bool) {
	if value == nil || value.Def == nil {
		return pointerFactIR{}, false
	}
	function := value.Function
	if value.Def.Operation == IROpIndexAddr && len(value.Def.Args) == 2 && analysis != nil && analysis.IndexProofsIR[value.Def] {
		baseValue := function.Value(value.Def.Args[0])
		base, ok := known[value.Def.Args[0]]
		if !ok || baseValue == nil || !isAddressablePointerKind(base.Kind) || base.Invalidated ||
			(base.Kind == pointerStack && base.Allocation == NoValue && !base.ExternalStack) || base.Offset.Min == nil || base.Offset.Max == nil || base.AllocationExtent <= 0 {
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
		if !isMemoryType(element) || analysis.Sizes == nil {
			return pointerFactIR{}, false
		}
		stride := analysis.Sizes.Sizeof(element)
		if stride <= 0 {
			return pointerFactIR{}, false
		}
		indexRange, proven := analysis.IndexRangesIR[value.Def]
		if !proven {
			index, constant := constantInt64IR(function, value.Def.Args[1])
			if !constant {
				return pointerFactIR{}, false
			}
			indexRange = exactRange(big.NewInt(index))
		}
		if indexRange.Min == nil || indexRange.Max == nil || indexRange.Min.Sign() < 0 {
			return pointerFactIR{}, false
		}
		offset := addExactRanges(base.Offset, multiplyRange(indexRange, stride))
		if offset.Min == nil || offset.Max == nil || offset.Min.Sign() < 0 ||
			new(big.Int).Add(offset.Max, big.NewInt(stride)).Cmp(big.NewInt(base.AllocationExtent)) > 0 {
			return pointerFactIR{}, false
		}
		base.Offset = offset
		base.Extent = stride
		base.Alignment = gcd(base.Alignment, int(analysis.Sizes.Alignof(element)))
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
				if found.Kind != 0 && !samePointerFactIR(found, candidate) {
					return pointerFactIR{}, false
				}
				found = candidate
			}
		}
		return found, found.Kind == pointerStack
	}
	if value.Def.Operation == IROpPhi {
		var found pointerFactIR
		for _, edge := range value.Def.PhiEdges {
			candidate, ok := known[edge.Value]
			if !ok {
				return pointerFactIR{}, false
			}
			if found.Kind == 0 {
				found = candidate
				continue
			}
			merged, ok := joinPointerFactsIR(found, candidate, false)
			if !ok || merged.Kind != pointerStack {
				return pointerFactIR{}, false
			}
			found = merged
		}
		return found, found.Kind == pointerStack
	}
	if value.Def.Operation == IROpCall && value.Def.Call != nil && isUnsafeBuiltinCallIR(value.Def.Call, "Add") && len(value.Def.Call.Args) == 2 {
		base, ok := known[value.Def.Call.Args[0]]
		deltaValue := function.Value(value.Def.Call.Args[1])
		delta, constant := constantInt64IR(function, value.Def.Call.Args[1])
		if !ok || deltaValue == nil || !constant || base.Offset.Min == nil || base.Offset.Max == nil || base.Offset.Min.Cmp(base.Offset.Max) != 0 {
			return pointerFactIR{}, false
		}
		offset := new(big.Int).Add(base.Offset.Min, big.NewInt(delta))
		if offset.Sign() < 0 || offset.Cmp(big.NewInt(base.AllocationExtent)) > 0 || !offset.IsInt64() {
			return pointerFactIR{}, false
		}
		base.Offset = exactRange(offset)
		base.Extent = base.AllocationExtent - offset.Int64()
		base.Alignment = gcd(base.Alignment, int(new(big.Int).Abs(big.NewInt(delta)).Int64()))
		return base, true
	}
	return pointerFactIR{}, false
}

func samePointerFactIR(left, right pointerFactIR) bool {
	return left.Kind == right.Kind && left.Allocation == right.Allocation && left.ExternalStack == right.ExternalStack &&
		left.AllocationExtent == right.AllocationExtent && left.Offset.Min != nil && right.Offset.Min != nil &&
		left.Offset.Max != nil && right.Offset.Max != nil && left.Offset.Min.Cmp(right.Offset.Min) == 0 &&
		left.Offset.Max.Cmp(right.Offset.Max) == 0 && left.Extent == right.Extent && !left.Invalidated && !right.Invalidated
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
	if value == nil || value.Function == nil || analysis == nil || proof.Backing == NoValue || proof.Element == nil {
		return
	}
	function := value.Function
	for _, block := range function.Blocks {
		for _, access := range block.Instructions {
			if access == nil || access.Operation != IROpIndex && access.Operation != IROpIndexAddr ||
				len(access.Args) != 2 || access.Args[0] != value.ID {
				continue
			}
			state, ok := analysis.StateBeforeIR[access]
			if !ok {
				continue
			}
			indexRange := rangeOfValueIR(function, access.Args[1], state)
			lengthRange := sliceLengthRangeAtIR(value, proof, access, analysis, make(map[ValueID]bool))
			if indexRange.Min == nil || indexRange.Max == nil || indexRange.Min.Sign() < 0 {
				continue
			}
			withinLength := lengthRange.Min != nil && indexRange.Max.Cmp(lengthRange.Min) < 0
			if !withinLength {
				withinLength = sliceIndexGuardDominatesIR(function, value.ID, access.Args[1], access)
			}
			if !withinLength {
				continue
			}
			analysis.IndexRangesIR[access] = copyRange(indexRange)
			if access.Operation == IROpIndexAddr {
				analysis.IndexProofsIR[access] = true
			} else {
				analysis.IndexValueProofsIR[access] = true
			}
		}
	}
}

func sliceLengthRangeAtIR(value *ValueIR, proof dynamicSliceProofIR, at *InstructionIR, analysis *functionAnalysis, visiting map[ValueID]bool) integerRange {
	if visiting == nil {
		visiting = make(map[ValueID]bool)
	}
	return sliceLengthRangeAtMemoIR(value, proof, at, analysis, visiting, make(map[ValueID]integerRange))
}

func sliceLengthRangeAtMemoIR(value *ValueIR, proof dynamicSliceProofIR, at *InstructionIR, analysis *functionAnalysis, visiting map[ValueID]bool, memo map[ValueID]integerRange) integerRange {
	if value == nil || at == nil || analysis == nil || at.Block == nil || at.Block.Function != value.Function {
		return integerRange{}
	}
	if res, ok := memo[value.ID]; ok {
		return copyRange(res)
	}
	if visiting[value.ID] {
		return integerRange{}
	}
	state, ok := analysis.StateBeforeIR[at]
	if !ok {
		return integerRange{}
	}
	visiting[value.ID] = true
	res := evalSliceLengthRangeAtIR(value, proof, at, analysis, state, visiting, memo)
	delete(visiting, value.ID)
	memo[value.ID] = copyRange(res)
	return res
}

func evalSliceLengthRangeAtIR(value *ValueIR, proof dynamicSliceProofIR, at *InstructionIR, analysis *functionAnalysis, state flowStateIR, visiting map[ValueID]bool, memo map[ValueID]integerRange) integerRange {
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
		if observedRange.Min != nil && observedRange.Max != nil {
			bounded := intersectRange(observedRange, proof.Length)
			if bounded.Min != nil && bounded.Max != nil && state.NonZero[observed.ID] && bounded.Min.Sign() == 0 {
				bounded.Min.SetInt64(1)
			}
			if bounded.Min != nil && bounded.Max != nil && bounded.Min.Cmp(bounded.Max) <= 0 {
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
					baseLength := sliceLengthRangeAtMemoIR(baseValue, baseProof, at, analysis, visiting, memo)
					low, high := exactRange(new(big.Int)), baseLength
					if value.Def.Args[1] != NoValue {
						low = rangeOfValueIR(value.Function, value.Def.Args[1], state)
					}
					if value.Def.Args[2] != NoValue {
						high = rangeOfValueIR(value.Function, value.Def.Args[2], state)
					}
					if low.Min != nil && high.Min != nil {
						return orderedDifferenceRangeIR(high, low)
					}
				}
			}
		case IROpCall:
			if value.Def.Call != nil && value.Def.Call.Builtin == "append" {
				if proof.Length.Min != nil && proof.Length.Max != nil {
					return copyRange(proof.Length)
				}
			}
		}
	}
	if lengthID := sliceDescriptorValueIR(value.Function, value.ID, "len"); lengthID != NoValue {
		return rangeOfValueIR(value.Function, lengthID, state)
	}
	return copyRange(proof.Length)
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
	if visiting == nil {
		visiting = make(map[ValueID]bool)
	}
	return dynamicSliceProofForValueMemoIR(value, analysis, visiting, make(map[ValueID]dynamicSliceProofResult))
}

func dynamicSliceProofForValueMemoIR(value *ValueIR, analysis *functionAnalysis, visiting map[ValueID]bool, memo map[ValueID]dynamicSliceProofResult) (dynamicSliceProofIR, bool) {
	if value == nil || analysis == nil {
		return dynamicSliceProofIR{}, false
	}
	if res, ok := memo[value.ID]; ok {
		return res.proof, res.ok
	}
	if visiting[value.ID] {
		return dynamicSliceProofIR{}, false
	}
	visiting[value.ID] = true
	proof, ok := evalDynamicSliceProofForValueIR(value, analysis, visiting, memo)
	delete(visiting, value.ID)
	memo[value.ID] = dynamicSliceProofResult{proof: proof, ok: ok}
	return proof, ok
}

func evalDynamicSliceProofForValueIR(value *ValueIR, analysis *functionAnalysis, visiting map[ValueID]bool, memo map[ValueID]dynamicSliceProofResult) (dynamicSliceProofIR, bool) {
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
				Backing: layout.backing, Element: layout.element,
				Low:           exactRange(big.NewInt(0)),
				Length:        exactRange(big.NewInt(layout.length)),
				Capacity:      exactRange(big.NewInt(layout.capacity)),
				CapacityUpper: layout.capacity,
				StartOffset:   exactRange(big.NewInt(layout.offset)),
				BackingEnd:    exactRange(big.NewInt(layout.offset + layout.capacity)),
			}, true
		}
	}
	if value.Kind == ValParam {
		proof, ok := analysis.ParameterSliceProofsIR[value]
		return proof, ok
	}
	if value.Def == nil {
		return dynamicSliceProofIR{}, false
	}
	if value.Def.Operation == IROpCall && value.Def.Call != nil && isUnsafeSliceCallIR(value.Def.Call) {
		if proof, _, ok := unsafeSliceProofIR(value.Def, analysis); ok {
			analysis.DynamicSliceBoundsIR[value.Def] = proof
			return proof, true
		}
	}
	if proof, ok := analysis.DynamicSliceBoundsIR[value.Def]; ok {
		return proof, true
	}
	if value.Def.Operation == IROpMakeSlice {
		if proof, ok := dynamicMakeSliceProofIR(value, analysis); ok {
			return proof, true
		}
	}
	if value.Def.Operation == IROpSlice {
		if proof, ok := ensureDynamicSliceBoundsMemoIR(value.Def, analysis, visiting, memo); ok {
			return proof, true
		}
	}
	if proof, ok := analysis.DynamicPhiSlicesIR[value.Def]; ok {
		return proof, true
	}
	if value.Def.Operation == IROpPhi {
		if proof, ok := mergeDynamicSlicePhiProofMemoIR(value, analysis, visiting, memo); ok {
			return proof, true
		}
	}
	if proof, ok := analysis.DynamicAppendBoundsIR[value.Def]; ok {
		return proof.Result, true
	}
	return dynamicSliceProofIR{}, false
}

func mergeDynamicSlicePhiProofIR(value *ValueIR, analysis *functionAnalysis, visiting map[ValueID]bool) (dynamicSliceProofIR, bool) {
	if visiting == nil {
		visiting = make(map[ValueID]bool)
	}
	return mergeDynamicSlicePhiProofMemoIR(value, analysis, visiting, make(map[ValueID]dynamicSliceProofResult))
}

func mergeDynamicSlicePhiProofMemoIR(value *ValueIR, analysis *functionAnalysis, visiting map[ValueID]bool, memo map[ValueID]dynamicSliceProofResult) (dynamicSliceProofIR, bool) {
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
		proof, ok := dynamicSliceProofForValueMemoIR(incoming, analysis, visiting, memo)
		if !ok || proof.Backing == NoValue || proof.Element == nil || proof.Low.Min == nil || proof.Low.Max == nil ||
			proof.Length.Min == nil || proof.Length.Max == nil ||
			proof.Capacity.Min == nil || proof.Capacity.Max == nil || proof.StartOffset.Min == nil || proof.StartOffset.Max == nil ||
			proof.BackingEnd.Min == nil || proof.BackingEnd.Max == nil || proof.CapacityUpper < 0 {
			return dynamicSliceProofIR{}, false
		}
		if !hasNonNil {
			merged = proof
			hasNonNil = true
			continue
		}
		if merged.Backing != proof.Backing || !types.Identical(types.Unalias(merged.Element), types.Unalias(proof.Element)) {
			// Allow multi-backing slice Phi normalization when element types match
			// and the phi does not simply join two plain fixed local stack arrays
			// in a root function (preserving SliceDescriptorDifferentBackingPhiRejected).
			if !types.Identical(types.Unalias(merged.Element), types.Unalias(proof.Element)) ||
				!allowMultiBackingSlicePhiIR(value, merged.Backing, proof.Backing, analysis) {
				return dynamicSliceProofIR{}, false
			}
		}
		merged.StartOffset = integerRange{Min: minBig(merged.StartOffset.Min, proof.StartOffset.Min), Max: maxBig(merged.StartOffset.Max, proof.StartOffset.Max)}
		merged.BackingEnd = integerRange{Min: minBig(merged.BackingEnd.Min, proof.BackingEnd.Min), Max: maxBig(merged.BackingEnd.Max, proof.BackingEnd.Max)}
		merged.Low = integerRange{Min: minBig(merged.Low.Min, proof.Low.Min), Max: maxBig(merged.Low.Max, proof.Low.Max)}
		merged.Length = integerRange{Min: minBig(merged.Length.Min, proof.Length.Min), Max: maxBig(merged.Length.Max, proof.Length.Max)}
		merged.Capacity = integerRange{Min: minBig(merged.Capacity.Min, proof.Capacity.Min), Max: maxBig(merged.Capacity.Max, proof.Capacity.Max)}
		merged.CapacityUpper = max(merged.CapacityUpper, proof.CapacityUpper)
	}
	if !hasNonNil {
		return dynamicSliceProofIR{}, false
	}
	if hasNil || hasSelfShrink {
		merged.Length.Min = new(big.Int)
		merged.Capacity.Min = new(big.Int)
		if hasSelfShrink && merged.BackingEnd.Max != nil {
			merged.StartOffset.Max = new(big.Int).Set(merged.BackingEnd.Max)
		}
	}
	if hasSelfAppend && merged.Capacity.Max != nil {
		merged.Length.Max = new(big.Int).Set(merged.Capacity.Max)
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
	if !ok || proof.StartOffset.Min == nil || proof.StartOffset.Max == nil || !proof.StartOffset.Min.IsInt64() ||
		proof.StartOffset.Min.Cmp(proof.StartOffset.Max) != 0 || proof.Length.Min == nil || proof.Length.Max == nil ||
		proof.Length.Min.Sign() < 0 || !proof.Length.Max.IsInt64() || proof.CapacityUpper < 0 {
		return localSliceMemoryLayoutIR{}, false
	}
	maximum := proof.Length.Max.Int64()
	if maximum > proof.CapacityUpper {
		return localSliceMemoryLayoutIR{}, false
	}
	return localSliceMemoryLayoutIR{
		backing: proof.Backing, element: proof.Element, startOffset: proof.StartOffset.Min.Int64(),
		startRange: copyRange(proof.StartOffset), length: copyRange(proof.Length),
		maximum: maximum, backingMaximum: proof.CapacityUpper,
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
	if _, info, isROSlice := rodataSliceGlobalForValueIR(value.Function, value, analysis.Globals); isROSlice && info.Length >= 0 {
		return localSliceMemoryLayoutIR{
			backing: value.ID, element: sliceType.Elem(), startOffset: 0,
			startRange: exactRange(new(big.Int)), length: exactRange(big.NewInt(info.Length)),
			maximum: info.Length, backingMaximum: info.Length,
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
	if !ok || proof.Backing == NoValue || proof.StartOffset.Min == nil || proof.StartOffset.Max == nil ||
		proof.StartOffset.Min.Sign() < 0 || !proof.StartOffset.Min.IsInt64() || !proof.StartOffset.Max.IsInt64() ||
		proof.Length.Min == nil || proof.Length.Max == nil || proof.Length.Min.Sign() < 0 || !proof.Length.Max.IsInt64() ||
		proof.BackingEnd.Min == nil || proof.BackingEnd.Max == nil || proof.BackingEnd.Min.Sign() < 0 || !proof.BackingEnd.Max.IsInt64() || proof.CapacityUpper < 0 {
		return localSliceMemoryLayoutIR{}, false
	}
	backing := value.Function.Value(proof.Backing)
	if backing == nil {
		return localSliceMemoryLayoutIR{}, false
	}
	backingMaximum := int64(-1)
	if layout, static := staticSliceLayoutOfIR(value.Function, backing, make(map[ValueID]bool)); static {
		backingMaximum = layout.capacity
	} else if backingProof, bounded := dynamicSliceProofForValueIR(backing, analysis); bounded {
		backingMaximum = backingProof.CapacityUpper
	}
	if backingMaximum < 0 || proof.BackingEnd.Max.Cmp(big.NewInt(backingMaximum)) > 0 {
		return localSliceMemoryLayoutIR{}, false
	}
	maximum := proof.Length.Max.Int64()
	if maximum > proof.CapacityUpper {
		return localSliceMemoryLayoutIR{}, false
	}
	return localSliceMemoryLayoutIR{
		backing: proof.Backing, element: proof.Element, startOffset: proof.StartOffset.Min.Int64(),
		startRange: copyRange(proof.StartOffset), length: copyRange(proof.Length), maximum: maximum,
		backingMaximum: backingMaximum, dynamicStart: proof.StartOffset.Min.Cmp(proof.StartOffset.Max) != 0,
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
	dstView, dstIsPacket := analysisPacketViewForIR(analysis, destination.ID)
	srcView, srcIsPacket := analysisPacketViewForIR(analysis, source.ID)
	if dstIsPacket && srcIsPacket {
		return localSliceMemoryLayoutIR{}, localSliceMemoryLayoutIR{}, false
	}
	if dstIsPacket || srcIsPacket {
		return packetCopySliceLayoutsOfIR(call, analysis, destination, source, dstView, dstIsPacket, srcView, srcIsPacket)
	}
	destinationType, destinationOK := types.Unalias(destination.Type).Underlying().(*types.Slice)
	if !destinationOK {
		return localSliceMemoryLayoutIR{}, localSliceMemoryLayoutIR{}, false
	}
	destinationLayout, destinationOK := copySliceLayoutOfIR(destination, analysis, analysis.Sizes)
	if !destinationOK {
		return localSliceMemoryLayoutIR{}, localSliceMemoryLayoutIR{}, false
	}
	// Reject read-only destinations (e.g. .rodata or unsafe.StringData-derived slices).
	if _, _, isRODst := rodataSliceGlobalForValueIR(function, destination, analysis.Globals); isRODst {
		return localSliceMemoryLayoutIR{}, localSliceMemoryLayoutIR{}, false
	}
	if prov := provenanceForValueIR(destination, call, analysis); prov.ReadOnly {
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
		sourceLength := integerRange{Min: new(big.Int), Max: big.NewInt(maximum)}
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
	sourceLayout, sourceOK := copySliceLayoutOfIR(source, analysis, analysis.Sizes)
	if !destinationOK || !sourceOK || !types.Identical(types.Unalias(destinationLayout.element), types.Unalias(sourceLayout.element)) {
		return localSliceMemoryLayoutIR{}, localSliceMemoryLayoutIR{}, false
	}
	return destinationLayout, sourceLayout, true
}

func packetCopySliceLayoutsOfIR(call *InstructionIR, analysis *functionAnalysis, destination, source *ValueIR, dstView packetViewIR, dstIsPacket bool, srcView packetViewIR, srcIsPacket bool) (localSliceMemoryLayoutIR, localSliceMemoryLayoutIR, bool) {
	if !isByteSliceType(destination.Type) || !isByteSliceType(source.Type) {
		return localSliceMemoryLayoutIR{}, localSliceMemoryLayoutIR{}, false
	}
	function := call.Block.Function
	proofs := analysisPacketProofsIR(analysis, function)
	if dstIsPacket {
		if dstView.region != regionPacketRW {
			return localSliceMemoryLayoutIR{}, localSliceMemoryLayoutIR{}, false
		}
		srcLayout, ok := copySliceLayoutOfIR(source, analysis, analysis.Sizes)
		if !ok || !isByteType(srcLayout.element) || srcLayout.dynamicStart || srcLayout.length.Min.Cmp(srcLayout.length.Max) != 0 {
			return localSliceMemoryLayoutIR{}, localSliceMemoryLayoutIR{}, false
		}
		count := srcLayout.length.Min.Int64()
		if dstView.end >= 0 {
			if pktLen := dstView.end - dstView.start; pktLen < count {
				count = pktLen
			}
		}
		if count < 0 || !proofs.coversIR(dstView, call, count) {
			return localSliceMemoryLayoutIR{}, localSliceMemoryLayoutIR{}, false
		}
		dstLayout := localSliceMemoryLayoutIR{
			backing:        destination.ID,
			element:        srcLayout.element,
			startOffset:    0,
			startRange:     exactRange(new(big.Int)),
			length:         exactRange(big.NewInt(count)),
			maximum:        count,
			backingMaximum: count,
		}
		return dstLayout, srcLayout, true
	}
	if srcIsPacket {
		if _, _, isRODst := rodataSliceGlobalForValueIR(function, destination, analysis.Globals); isRODst {
			return localSliceMemoryLayoutIR{}, localSliceMemoryLayoutIR{}, false
		}
		if prov := provenanceForValueIR(destination, call, analysis); prov.ReadOnly {
			return localSliceMemoryLayoutIR{}, localSliceMemoryLayoutIR{}, false
		}
		dstLayout, ok := copySliceLayoutOfIR(destination, analysis, analysis.Sizes)
		if !ok || !isByteType(dstLayout.element) || dstLayout.dynamicStart || dstLayout.length.Min.Cmp(dstLayout.length.Max) != 0 {
			return localSliceMemoryLayoutIR{}, localSliceMemoryLayoutIR{}, false
		}
		count := dstLayout.length.Min.Int64()
		if srcView.end >= 0 {
			if pktLen := srcView.end - srcView.start; pktLen < count {
				count = pktLen
			}
		}
		if count < 0 || !proofs.coversIR(srcView, call, count) {
			return localSliceMemoryLayoutIR{}, localSliceMemoryLayoutIR{}, false
		}
		srcLayout := localSliceMemoryLayoutIR{
			backing:        source.ID,
			element:        dstLayout.element,
			startOffset:    0,
			startRange:     exactRange(new(big.Int)),
			length:         exactRange(big.NewInt(count)),
			maximum:        count,
			backingMaximum: count,
		}
		return dstLayout, srcLayout, true
	}
	return localSliceMemoryLayoutIR{}, localSliceMemoryLayoutIR{}, false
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
	exactLength := layout.length.Min.Cmp(layout.length.Max) == 0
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
	if visiting == nil {
		visiting = make(map[*ValueIR]bool)
	}
	return pointerDoesNotEscapeValueMemoIR(value, visiting, make(map[*ValueIR]bool), analysis)
}

func pointerDoesNotEscapeValueMemoIR(value *ValueIR, visiting, memo map[*ValueIR]bool, analysis *functionAnalysis) bool {
	if value == nil {
		return false
	}
	if res, ok := memo[value]; ok {
		return res
	}
	if visiting[value] {
		return true
	}
	visiting[value] = true
	res := evalPointerDoesNotEscapeValueIR(value, visiting, memo, analysis)
	delete(visiting, value)
	memo[value] = res
	return res
}

func evalPointerDoesNotEscapeValueIR(value *ValueIR, visiting, memo map[*ValueIR]bool, analysis *functionAnalysis) bool {
	for _, user := range value.Users {
		if user == nil {
			return false
		}
		switch user.Operation {
		case IROpFieldAddr, IROpIndexAddr, IROpSlice:
			if len(user.Args) == 0 || user.Args[0] != value.ID || !pointerDoesNotEscapeValueMemoIR(value.Function.Value(user.ID), visiting, memo, analysis) {
				return false
			}
		case IROpConvert:
			if len(user.Args) == 0 || user.Args[0] != value.ID {
				return false
			}
			converted := value.Function.Value(user.ID)
			slice, isSlice := types.Unalias(value.Type).Underlying().(*types.Slice)
			if isUnsafePointerConversionIR(value.Type, user.Type) && pointerDoesNotEscapeValueMemoIR(converted, visiting, memo, analysis) {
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
			if pointerArgumentDoesNotEscapeIR(user, value.ID, visiting, memo, analysis) {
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
			if call.Builtin != "append" || !containsValueID(call.Args, value.ID) || !pointerDoesNotEscapeValueMemoIR(value.Function.Value(user.ID), visiting, memo, analysis) {
				return false
			}
		case IROpPhi:
			containsValue := false
			for _, edge := range user.PhiEdges {
				containsValue = containsValue || edge.Value == value.ID
			}
			if !containsValue || !pointerDoesNotEscapeValueMemoIR(value.Function.Value(user.ID), visiting, memo, analysis) {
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
	if call.Call.StaticResolution.Contract != exactContractByteAlgLeaf {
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

func pointerArgumentDoesNotEscapeIR(call *InstructionIR, id ValueID, visiting, memo map[*ValueIR]bool, analysis *functionAnalysis) bool {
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
		if parameter == nil || !supportedStackPointerParameter(parameterType) || !pointerDoesNotEscapeValueMemoIR(parameter, visiting, memo, analysis) {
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
		if global := persistentGlobalForValueIR(b.goMaps.persistent, b.irFunction, value); global != nil {
			isInnerMapResult := irValue.Def != nil && b.mapResources[global.Name].InnerMap != nil
			if !isInnerMapResult {
				if _, isMapVal := mapResourceType(irValue.Type, b.packagePath); isMapVal || mapParameterType(irValue.Type) || isChannelType(irValue.Type) {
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
	if len(value.Users) == 0 && (isScalar(value.Type) || isPointerType(value.Type)) {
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
	state, ok := analysis.StateBeforeIR[call]
	if !ok {
		return 0, FormatError("unsafe.Add pointer has no flow state at the call")
	}
	delta, constant := constantInt64IR(call.Block.Function, deltaValue.ID)
	prov := provenanceForValueIR(base, call, analysis)
	if prov.Region == regionUnknown || prov.Region == regionNull {
		return 0, FormatError("unsafe.Add result must remain within a live local allocation with fixed pointer provenance")
	}
	if constant {
		if prov.Region != regionPacket {
			if prov.MinOff+delta < 0 || prov.MaxOff+delta > prov.MaxExtent {
				return 0, FormatError("unsafe.Add result must remain within a live local allocation with fixed pointer provenance")
			}
		}
		if fact, proven := unsafeAddPointerFactIR(call, analysis); proven {
			rememberPointerFactAfterIR(call, call.ID, fact, analysis)
		}
		return delta, nil
	}
	deltaRange := rangeOfValueIR(call.Block.Function, deltaValue.ID, state)
	if deltaRange.Min == nil || deltaRange.Max == nil || !deltaRange.Min.IsInt64() || !deltaRange.Max.IsInt64() {
		return 0, FormatError("unsafe.Add offset must be a representable integer constant or proven bounded offset")
	}
	if prov.Region != regionPacket {
		if prov.MinOff+deltaRange.Min.Int64() < 0 || prov.MaxOff+deltaRange.Max.Int64() > prov.MaxExtent {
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
	state, hasState := analysis.StateBeforeIR[call]
	if !hasState {
		return pointerFactIR{}, false
	}
	deltaRange := rangeOfValueIR(function, deltaValue.ID, state)
	if deltaRange.Min == nil || deltaRange.Max == nil || !deltaRange.Min.IsInt64() || !deltaRange.Max.IsInt64() {
		return pointerFactIR{}, false
	}
	pointer, ok := localStackPointerFactIR(baseValue, call, analysis, make(map[ValueID]bool))
	if !ok {
		pointer, ok = analysis.PointerAtIR(baseValue, call)
	}
	if !ok || !isAddressablePointerKind(pointer.Kind) || pointer.AllocationExtent <= 0 ||
		pointer.Offset.Min == nil || pointer.Offset.Max == nil {
		return pointerFactIR{}, false
	}
	newMin := new(big.Int).Add(pointer.Offset.Min, deltaRange.Min)
	newMax := new(big.Int).Add(pointer.Offset.Max, deltaRange.Max)
	if newMin.Sign() < 0 || newMax.Cmp(big.NewInt(pointer.AllocationExtent)) > 0 || !newMin.IsInt64() || !newMax.IsInt64() {
		return pointerFactIR{}, false
	}
	pointer.Offset = integerRange{Min: newMin, Max: newMax}
	pointer.Extent = pointer.AllocationExtent - newMin.Int64()
	if deltaRange.Min.Cmp(deltaRange.Max) == 0 {
		pointer.Alignment = gcd(pointer.Alignment, int(new(big.Int).Abs(deltaRange.Min).Int64()))
	} else {
		pointer.Alignment = 1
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
	analysis.DynamicSliceBoundsIR[call] = proof
	if isAddressablePointerKind(pointerFact.Kind) {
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
	stride := analysis.Sizes.Sizeof(sliceType.Elem())
	if stride <= 0 {
		return dynamicSliceProofIR{}, pointerFactIR{}, false
	}
	var lengthRange integerRange
	if length, ok := constantInt64IR(function, lengthValue.ID); ok {
		if length < 0 || length > maxScratchpadValueSize/stride {
			return dynamicSliceProofIR{}, pointerFactIR{}, false
		}
		lengthRange = exactRange(big.NewInt(length))
	} else if state, hasState := analysis.StateBeforeIR[call]; hasState {
		r := rangeOfValueIR(function, lengthValue.ID, state)
		if r.Min == nil || r.Max == nil || r.Min.Sign() < 0 || !r.Max.IsInt64() || r.Max.Int64() > maxScratchpadValueSize/stride {
			return dynamicSliceProofIR{}, pointerFactIR{}, false
		}
		lengthRange = r
	} else {
		return dynamicSliceProofIR{}, pointerFactIR{}, false
	}
	maxLen := lengthRange.Max.Int64()
	proof := dynamicSliceProofIR{
		Backing: pointerValue.ID, Element: sliceType.Elem(),
		Low: exactRange(new(big.Int)), Length: copyRange(lengthRange), Capacity: copyRange(lengthRange),
		CapacityUpper: maxLen, StartOffset: exactRange(new(big.Int)), BackingEnd: copyRange(lengthRange),
	}
	if pointerValue.IsNil() {
		return proof, pointerFactIR{}, maxLen == 0
	}
	prov := provenanceForValueIR(pointerValue, call, analysis)
	if prov.Region == regionUnknown || prov.Region == regionNull {
		return dynamicSliceProofIR{}, pointerFactIR{}, false
	}
	byteLength := maxLen * stride
	if prov.Region != regionPacket {
		if prov.MinOff < 0 || prov.MaxOff+byteLength > prov.MaxExtent {
			return dynamicSliceProofIR{}, pointerFactIR{}, false
		}
	}
	pointer, ok := localStackPointerFactIR(pointerValue, call, analysis, make(map[ValueID]bool))
	if !ok {
		pointer, ok = analysis.PointerAtIR(pointerValue, call)
	}
	if ok && isAddressablePointerKind(pointer.Kind) {
		if maxLen > 0 && pointer.Alignment > 0 && pointer.Alignment < int(analysis.Sizes.Alignof(sliceType.Elem())) {
			return dynamicSliceProofIR{}, pointerFactIR{}, false
		}
		pointer.Extent = byteLength
		pointer.ReadOnly = pointer.ReadOnly || prov.ReadOnly
		pointer.Alignment = gcd(pointer.Alignment, int(analysis.Sizes.Alignof(sliceType.Elem())))
		return proof, pointer, true
	}
	// Rodata / StringData / Packet provenance without a stack pointerFactIR:
	if prov.Region == regionRodata || prov.Region == regionPacket || prov.ReadOnly {
		kind := pointerGlobalData
		if prov.Region == regionStack || prov.Region == regionScratch {
			kind = pointerStack
		}
		fact := pointerFactIR{
			Kind:             kind,
			Origin:           pointerValue.ID,
			Offset:           integerRange{Min: big.NewInt(prov.MinOff), Max: big.NewInt(prov.MaxOff)},
			Extent:           byteLength,
			AllocationExtent: prov.MaxExtent,
			Alignment:        int(analysis.Sizes.Alignof(sliceType.Elem())),
			ReadOnly:         prov.ReadOnly,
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
	if _, stateOK := analysis.StateBeforeIR[call]; !stateOK {
		return FormatError("unsafe.SliceData slice has no flow state at the call")
	}
	if allUsersAreUnsafeStringIR(call) && isByteSliceType(source.Type) {
		if _, bounded := boundedByteSliceLengthIR(source, analysis, make(map[*ValueIR]bool)); bounded && byteSliceBackingIsProven(source, analysis) {
			if ptr, ok := analysis.PointerAtIR(source, call); ok {
				rememberPointerFactAfterIR(call, call.ID, ptr, analysis)
			}
			return nil
		}
	}
	proof, ok := dynamicSliceProofForValueIR(source, analysis)
	if !ok || proof.Capacity.Min == nil || proof.Capacity.Min.Sign() <= 0 || proof.CapacityUpper <= 0 {
		return FormatError("unsafe.SliceData requires a proven positive slice capacity")
	}
	elementSize := analysis.Sizes.Sizeof(slice.Elem())
	if elementSize <= 0 || elementSize > maxStackBytes {
		return FormatError("unsafe.SliceData element has no supported positive size")
	}
	pointerFact, ok := localStackPointerFactIR(source, call, analysis, make(map[ValueID]bool))
	if !ok || !isAddressablePointerKind(pointerFact.Kind) ||
		pointerFact.Offset.Min == nil || pointerFact.Offset.Max == nil || pointerFact.Offset.Min.Sign() < 0 ||
		pointerFact.Extent < elementSize || pointerFact.AllocationExtent <= 0 ||
		new(big.Int).Add(pointerFact.Offset.Max, big.NewInt(elementSize)).Cmp(big.NewInt(pointerFact.AllocationExtent)) > 0 {
		if prov := provenanceForValueIR(source, call, analysis); canReadProvenance(prov, elementSize) {
			fact := pointerFactIR{
				Kind:             pointerGlobalData,
				Origin:           source.ID,
				Offset:           integerRange{Min: big.NewInt(prov.MinOff), Max: big.NewInt(prov.MaxOff)},
				Extent:           prov.MaxExtent - prov.MinOff,
				AllocationExtent: prov.MaxExtent,
				Alignment:        int(analysis.Sizes.Alignof(slice.Elem())),
				ReadOnly:         prov.ReadOnly,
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
			Kind:             pointerGlobalData,
			Origin:           src.ID,
			Offset:           exactRange(new(big.Int)),
			Extent:           maxLen,
			AllocationExtent: maxLen,
			Alignment:        1,
			ReadOnly:         true,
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
	if prov.Region == regionUnknown || prov.Region == regionNull {
		return FormatError("unsafe.String requires a pointer with proven memory backing")
	}
	if state, ok := analysis.StateBeforeIR[call]; ok {
		lenRange := rangeOfValueIR(fn, length.ID, state)
		if lenRange.Min == nil || lenRange.Max == nil || lenRange.Min.Sign() < 0 || !lenRange.Max.IsInt64() {
			return FormatError("unsafe.String requires a non-negative bounded length")
		}
		if prov.Region != regionPacket && prov.MaxOff+lenRange.Max.Int64() > prov.MaxExtent {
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

func analysisHasDirectPacketAccessIR(a *functionAnalysis) bool {
	if a == nil || a.IrFunction == nil {
		return false
	}
	for _, block := range a.IrFunction.Blocks {
		for _, inst := range block.Instructions {
			switch inst.Operation {
			case IROpIndexAddr, IROpUnOp, IROpStore:
				if len(inst.Args) != 0 {
					if _, ok := analysisPacketViewForIR(a, inst.Args[0]); ok {
						return true
					}
				}
			case IROpCall:
				if inst.Call == nil {
					continue
				}
				if inst.Call.Builtin == "copy" && len(inst.Call.Args) == 2 {
					if _, ok := analysisPacketViewForIR(a, inst.Call.Args[0]); ok {
						return true
					}
					if _, ok := analysisPacketViewForIR(a, inst.Call.Args[1]); ok {
						return true
					}
				}
				if _, ok := resolveBinaryEndianOperationIR(inst.Call.ExternalFunction()); ok && len(inst.Call.Args) > 1 {
					if _, isPkt := analysisPacketViewForIR(a, inst.Call.Args[1]); isPkt {
						return true
					}
				}
				if inst.Call.StaticCallee != nil {
					for i, argID := range inst.Call.Args {
						if i < len(inst.Call.StaticCallee.Params) {
							param := inst.Call.StaticCallee.Value(inst.Call.StaticCallee.Params[i])
							if param != nil && a.PacketArgumentsIR[param] {
								if _, isPkt := analysisPacketViewForIR(a, argID); isPkt {
									return true
								}
							}
						}
					}
				}
			}
		}
	}
	return false
}

func (b *backend) usesPacketTotalLengthGuard() bool {
	if packetLengthIsTotalForContext(b.contract.Kind) {
		return true
	}
	if b.contract.Kind != ebpf.CGroupSKB {
		return false
	}
	return !analysisHasDirectPacketAccessIR(b.analysis)
}

// packetProofsIR snapshots the canonical MIR keyed packet caches.
func analysisPacketProofsIR(a *functionAnalysis, function *FunctionIR) packetPlanIR {
	if a == nil || function == nil {
		return packetPlanIR{views: make(map[ValueID]packetViewIR), guards: make(map[*InstructionIR]packetGuardIR)}
	}
	plan := packetPlanIR{views: make(map[ValueID]packetViewIR), guards: make(map[*InstructionIR]packetGuardIR)}
	for id, view := range a.PacketsIR {
		plan.views[id] = packetViewIR{root: view.Root, region: view.Region, start: view.Start, end: view.End}
	}
	for branch, guard := range a.PacketGuardsIR {
		plan.guards[branch] = packetGuardIR{root: guard.Root, size: guard.Size, success: guard.Success}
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
func analysisPlanPacketsIR(a *functionAnalysis, function *FunctionIR, contract programContract, entry bool, fset *token.FileSet) error {
	if function == nil {
		return FormatError("packet planning requires a translated function")
	}
	localPackets := analysisPacketProofsIR(a, function).views
	packetArguments := make(map[ValueID]bool, len(a.PacketArgumentsIR))
	for parameter := range a.PacketArgumentsIR {
		if parameter != nil {
			packetArguments[parameter.ID] = true
		}
	}
	plan, err := planPacketProofsIR(a, function, localPackets, packetArguments, a.PackagePath, contract, entry, fset)
	if err != nil {
		return err
	}
	a.PacketsIR = make(map[ValueID]PacketView, len(plan.views))
	for id, view := range plan.views {
		a.PacketsIR[id] = PacketView{Root: view.root, Region: view.region, Start: view.start, End: view.end}
	}
	a.PacketGuardsIR = make(map[*InstructionIR]PacketGuard, len(plan.guards))
	for branch, guard := range plan.guards {
		a.PacketGuardsIR[branch] = PacketGuard{Root: guard.root, Size: guard.size, Success: guard.success}
	}
	return nil
}

// planPacketProofsIR is the canonical packet planning API. Inputs and the
// returned views are keyed by translated function-local ValueID; guards use
// translated InstructionIR identities.
func planPacketProofsIR(analysis *functionAnalysis, function *FunctionIR, localPackets map[ValueID]packetViewIR, packetArguments map[ValueID]bool, packagePath string, contract programContract, entry bool, fset *token.FileSet) (packetPlanIR, error) {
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
			if contract.ContextClass != contextXDP && contract.ContextClass != contextSKB && contract.ContextClass != contextFlowDissector &&
				contract.ContextClass != contextNetfilter && contract.ContextClass != contextReusePort && contract.ContextClass != contextSkMsg &&
				contract.Kind != ebpf.CGroupSockopt {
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
			if instruction.Operation == IROpIf && !packetLengthIsTotalForContext(contract.Kind) {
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
				if contract.Kind == ebpf.SocketFilter {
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
					if call.Builtin == "copy" && len(call.Args) == 2 && isByteSliceType(value.Type) {
						dstID, srcID := call.Args[0], call.Args[1]
						_, dstIsPkt := localPackets[dstID]
						_, srcIsPkt := localPackets[srcID]
						if dstIsPkt && srcIsPkt {
							return packetPlanIR{}, reject("packet view cannot grow or escape through this call")
						}
						if operandID == dstID && view.region != regionPacketRW {
							return packetPlanIR{}, reject("cannot mutate a read-only packet")
						}
						otherID := srcID
						if operandID == srcID {
							otherID = dstID
						}
						other := function.Value(otherID)
						if other == nil || !isByteSliceType(other.Type) || analysis == nil {
							return packetPlanIR{}, reject("packet view cannot grow or escape through this call")
						}
						otherLayout, ok := copySliceLayoutOfIR(other, analysis, analysis.Sizes)
						if !ok || !isByteType(otherLayout.element) || otherLayout.dynamicStart || otherLayout.length.Min.Cmp(otherLayout.length.Max) != 0 {
							return packetPlanIR{}, reject("packet view cannot grow or escape through this call")
						}
						need := otherLayout.length.Min.Int64()
						if view.end >= 0 {
							if pktLen := view.end - view.start; pktLen < need {
								need = pktLen
							}
						}
						if need < 0 || !plan.coversIR(view, instruction, need) {
							return packetPlanIR{}, reject("built-in copy exceeds proven packet bounds")
						}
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

func analysisPacketViewForIR(a *functionAnalysis, id ValueID) (packetViewIR, bool) {
	if a == nil || a.IrFunction == nil {
		return packetViewIR{}, false
	}
	return analysisPacketProofsIR(a, a.IrFunction).viewIR(id)
}

func analysisPacketGuardForInstructionIR(a *functionAnalysis, branch *InstructionIR) (packetGuardIR, bool) {
	if a == nil || a.IrFunction == nil || branch == nil {
		return packetGuardIR{}, false
	}
	return packetGuardForFunctionIR(branch, a.IrFunction, analysisPacketProofsIR(a, a.IrFunction).views)
}

func analysisPacketInstructionIR(a *functionAnalysis, instruction *InstructionIR) bool {
	if instruction == nil {
		return false
	}
	switch instruction.Operation {
	case IROpIf:
		_, ok := analysisPacketGuardForInstructionIR(a, instruction)
		return ok
	case IROpStore:
		if len(instruction.Args) != 0 {
			_, ok := analysisPacketViewForIR(a, instruction.Args[0])
			return ok
		}
	case IROpUnOp:
		if len(instruction.Args) != 0 {
			_, ok := analysisPacketViewForIR(a, instruction.Args[0])
			return ok
		}
	case IROpCall:
		if _, ok := analysisPacketViewForIR(a, instruction.ID); ok {
			return true
		}
		if instruction.Call != nil && instruction.Call.Builtin == "len" && len(instruction.Call.Args) == 1 {
			_, ok := analysisPacketViewForIR(a, instruction.Call.Args[0])
			return ok
		}
	}
	_, ok := analysisPacketViewForIR(a, instruction.ID)
	return ok
}

func analysisFusedPacketCheckIR(a *functionAnalysis, id ValueID) bool {
	if a == nil || a.IrFunction == nil {
		return false
	}
	value := a.IrFunction.Value(id)
	if value == nil || value.Def == nil || value.Def.Operation != IROpCall || value.Def.Call == nil ||
		value.Def.Call.Builtin != "len" || len(value.Def.Call.Args) != 1 || len(value.Users) != 1 {
		return false
	}
	if _, packetView := analysisPacketViewForIR(a, value.Def.Call.Args[0]); !packetView {
		return false
	}
	branch := value.Users[0]
	if branch.Operation != IROpIf {
		return false
	}
	_, ok := analysisPacketGuardForInstructionIR(a, branch)
	return ok
}

func (b *backend) loadPacketEndIR(root ValueID, reg asm.Register) {
	if value := b.irValue(root); value != nil && value.Kind == ValParam {
		if offset, ok := b.sliceCapacitySlotsIR[root]; ok {
			b.emit(asm.LoadMem(reg, asm.R10, offset, asm.DWord))
			return
		}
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
		if guard, ok := analysisPacketGuardForInstructionIR(a, instruction); ok && !b.usesPacketTotalLengthGuard() {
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
		if _, isPacketData := analysisPacketViewForIR(a, instruction.ID); isPacketData && b.contract.Kind == ebpf.SocketFilter {
			// Socket filters may read __sk_buff.len but the verifier rejects
			// direct access to __sk_buff.data/data_end.
			return
		} else if _, isPacketData := analysisPacketViewForIR(a, instruction.ID); isPacketData && b.contract.ContextClass == contextNetfilter {
			b.loadNetfilterSKB(asm.R0)
			b.emitCoreFieldLoad(asm.R0, asm.R0, netfilterPacketProjection.Root, 2, asm.DWord)
		} else if _, isPacketData := analysisPacketViewForIR(a, instruction.ID); isPacketData {
			layout := b.packetLayout()
			if !layout.hasDirectData {
				return
			}
			b.emit(asm.LoadMem(asm.R0, asm.R10, b.contextSlot, asm.DWord), asm.LoadMem(asm.R0, asm.R0, layout.dataOffset, layout.dataSize))
		} else {
			// A packet length used only by its guard is emitted as part of the
			// guard sequence, keeping the same fused verifier proof.
			if analysisFusedPacketCheckIR(a, instruction.ID) && !b.usesPacketTotalLengthGuard() {
				return
			}
			if instruction.Call == nil || len(instruction.Call.Args) == 0 {
				return
			}
			view, ok := analysisPacketViewForIR(a, instruction.Call.Args[0])
			if !ok {
				return
			}
			if view.end < 0 {
				switch {
				case b.entry && b.contextSlot != 0 && view.start == 0 && (b.contract.Kind == ebpf.SocketFilter || b.contract.Kind == ebpf.SkSKB || b.contract.Kind == ebpf.SkReuseport || b.contract.Kind == ebpf.SkMsg || b.contract.Kind == ebpf.CGroupSKB):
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
		view, ok := analysisPacketViewForIR(a, instruction.ID)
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
		for _, function := range functions {
			if function == nil {
				continue
			}
			for _, block := range function.Blocks {
				for _, instruction := range block.Instructions {
					if instruction.Operation != IROpSlice || len(instruction.Args) == 0 {
						continue
					}
					dst := function.Value(instruction.ID)
					base := function.Value(instruction.Args[0])
					if dst == nil || base == nil || !isByteSliceType(dst.Type) {
						continue
					}
					if _, ok := modes[dst]; ok {
						continue
					}
					if mode, ok := modes[base]; ok {
						modes[dst] = mode
						changed = true
					}
				}
			}
		}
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
		if callee.PacketsIR == nil {
			callee.PacketsIR = make(map[ValueID]PacketView)
		}
		callee.PacketsIR[plan.parameter.ID] = PacketView{
			Root: plan.parameter.ID, Region: plan.region, End: -1,
		}
		for _, argument := range plan.arguments {
			if argument == nil || argument.Function == nil {
				continue
			}
			caller := analyses[argument.Function]
			if caller == nil {
				continue
			}
			if caller.PacketArgumentsIR == nil {
				caller.PacketArgumentsIR = make(map[*ValueIR]bool)
			}
			caller.PacketArgumentsIR[plan.parameter] = true
		}
	}
	return plans, nil
}

func provenanceForValueIR(value *ValueIR, at *InstructionIR, analysis *functionAnalysis) memProvenance {
	return provenanceForValueSeenIR(value, at, analysis, make(map[ValueID]bool))
}

func provenanceForValueSeenIR(value *ValueIR, at *InstructionIR, analysis *functionAnalysis, seen map[ValueID]bool) memProvenance {
	if value == nil || analysis == nil || seen[value.ID] {
		return memProvenance{Region: regionUnknown}
	}
	seen[value.ID] = true
	if value.IsNil() {
		return memProvenance{Region: regionNull}
	}
	fn := value.Function
	if fn == nil && at != nil && at.Block != nil {
		fn = at.Block.Function
	}
	if _, isPkt := analysisPacketViewForIR(analysis, value.ID); isPkt {
		return memProvenance{Region: regionPacket, AllocID: int(value.ID)}
	}
	if fn != nil && analysis.Globals != nil {
		if _, info, isRO := rodataSliceGlobalForValueIR(fn, value, analysis.Globals); isRO {
			return memProvenance{
				Region:    regionRodata,
				AllocID:   int(value.ID),
				MinOff:    0,
				MaxOff:    0,
				MaxExtent: info.Length,
				ReadOnly:  true,
			}
		}
		if _, entry, isROStr := RodataStringGlobalForValueIR(fn, value, analysis.Globals); isROStr {
			return memProvenance{
				Region:    regionRodata,
				AllocID:   int(value.ID),
				MinOff:    0,
				MaxOff:    0,
				MaxExtent: entry.Length,
				ReadOnly:  true,
			}
		}
		if _, memInfo, isROMemPtr := rodataMemPtrForValueIR(fn, value, analysis.Globals); isROMemPtr {
			return memProvenance{
				Region:    regionRodata,
				AllocID:   int(value.ID),
				MinOff:    0,
				MaxOff:    0,
				MaxExtent: memInfo.Size,
				ReadOnly:  true,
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
							return memProvenance{Region: regionNull}
						}
						return memProvenance{Region: regionUnknown}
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
						return memProvenance{Region: regionUnknown, ReadOnly: true}
					}
					reg := regionRodata
					if src != nil && !src.IsConst() {
						if srcProv := provenanceForValueSeenIR(src, at, analysis, seen); srcProv.Region != regionUnknown {
							reg = srcProv.Region
						} else {
							reg = regionStack
						}
					}
					return memProvenance{
						Region:    reg,
						AllocID:   int(value.ID),
						MinOff:    0,
						MaxOff:    0,
						MaxExtent: maxLen,
						ReadOnly:  true,
					}
				}
				if isUnsafeSliceDataCallIR(value.Def.Call) && len(value.Def.Call.Args) == 1 {
					return provenanceForValueSeenIR(fn.Value(value.Def.Call.Args[0]), at, analysis, seen)
				}
				if isUnsafeSliceCallIR(value.Def.Call) && len(value.Def.Call.Args) == 2 {
					baseProv := provenanceForValueSeenIR(fn.Value(value.Def.Call.Args[0]), at, analysis, seen)
					if baseProv.Region != regionUnknown {
						return baseProv
					}
				}
				if isUnsafeBuiltinCallIR(value.Def.Call, "Add") && len(value.Def.Call.Args) == 2 {
					baseProv := provenanceForValueSeenIR(fn.Value(value.Def.Call.Args[0]), at, analysis, seen)
					if baseProv.Region != regionUnknown && baseProv.Region != regionNull {
						if delta, ok := constantInt64IR(fn, value.Def.Call.Args[1]); ok {
							baseProv.MinOff += delta
							baseProv.MaxOff += delta
							return baseProv
						}
						if at != nil {
							if state, ok := analysis.StateBeforeIR[at]; ok {
								dr := rangeOfValueIR(fn, value.Def.Call.Args[1], state)
								if dr.Min != nil && dr.Max != nil && dr.Min.IsInt64() && dr.Max.IsInt64() {
									baseProv.MinOff += dr.Min.Int64()
									baseProv.MaxOff += dr.Max.Int64()
									return baseProv
								}
							}
						}
					}
				}
			}
		case IROpFieldAddr:
			if len(value.Def.Args) == 1 && fn != nil && analysis.Sizes != nil {
				baseVal := fn.Value(value.Def.Args[0])
				baseProv := provenanceForValueSeenIR(baseVal, at, analysis, seen)
				if baseProv.Region != regionUnknown && baseProv.Region != regionNull && baseVal != nil {
					if ptr, ok := types.Unalias(baseVal.Type).Underlying().(*types.Pointer); ok {
						if st, ok := types.Unalias(ptr.Elem()).Underlying().(*types.Struct); ok &&
							value.Def.FieldIdx >= 0 && value.Def.FieldIdx < st.NumFields() {
							off := structOffsets(st, analysis.Sizes)[value.Def.FieldIdx]
							baseProv.MinOff += off
							baseProv.MaxOff += off
							return baseProv
						}
					}
				}
			}
		case IROpIndexAddr:
			if len(value.Def.Args) == 2 && fn != nil && analysis.Sizes != nil {
				baseVal := fn.Value(value.Def.Args[0])
				baseProv := provenanceForValueSeenIR(baseVal, at, analysis, seen)
				if baseProv.Region != regionUnknown && baseProv.Region != regionNull && baseVal != nil {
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
						stride := typeSizeof(elem, analysis.Sizes)
						if ir, ok := analysis.IndexRangesIR[value.Def]; ok && ir.Min != nil && ir.Max != nil && ir.Min.IsInt64() && ir.Max.IsInt64() {
							baseProv.MinOff += ir.Min.Int64() * stride
							baseProv.MaxOff += ir.Max.Int64() * stride
							return baseProv
						}
						if c, ok := constantInt64IR(fn, value.Def.Args[1]); ok && c >= 0 {
							baseProv.MinOff += c * stride
							baseProv.MaxOff += c * stride
							return baseProv
						}
					}
					if baseProv.ReadOnly {
						return memProvenance{
							Region:   baseProv.Region,
							AllocID:  baseProv.AllocID,
							ReadOnly: true,
						}
					}
				}
			}
		case IROpSlice:
			if len(value.Def.Args) >= 1 && fn != nil {
				baseProv := provenanceForValueSeenIR(fn.Value(value.Def.Args[0]), at, analysis, seen)
				if baseProv.Region != regionUnknown && baseProv.Region != regionNull {
					if proof, ok := analysis.DynamicSliceBoundsIR[value.Def]; ok && proof.Element != nil && analysis.Sizes != nil {
						stride := typeSizeof(proof.Element, analysis.Sizes)
						if proof.Low.Min != nil && proof.Low.Max != nil && proof.Low.Min.IsInt64() && proof.Low.Max.IsInt64() {
							baseProv.MinOff += proof.Low.Min.Int64() * stride
							baseProv.MaxOff += proof.Low.Max.Int64() * stride
						}
					}
					return baseProv
				}
			}
		}
	}
	if at != nil {
		if ptr, ok := analysis.PointerAtIR(value, at); ok && !ptr.Invalidated {
			return provenanceFromPointerFactIR(ptr, analysis)
		}
		if ptr, ok := localStackPointerFactIR(value, at, analysis, make(map[ValueID]bool)); ok && !ptr.Invalidated {
			return provenanceFromPointerFactIR(ptr, analysis)
		}
	}
	if isSliceType(value.Type) {
		if proof, ok := dynamicSliceProofForValueSeenIR(value, analysis, make(map[ValueID]bool)); ok && proof.Element != nil && analysis.Sizes != nil && proof.CapacityUpper >= 0 {
			stride := typeSizeof(proof.Element, analysis.Sizes)
			if stride <= 0 {
				if isStringType(proof.Element) {
					stride = 16
				} else if isByteSliceType(proof.Element) {
					stride = 24
				}
			}
			extent := proof.CapacityUpper * stride
			if proof.Backing != NoValue && proof.Backing != value.ID && fn != nil {
				backProv := provenanceForValueSeenIR(fn.Value(proof.Backing), at, analysis, seen)
				if backProv.Region != regionUnknown {
					return backProv
				}
			}
			return memProvenance{
				Region:    regionScratch,
				AllocID:   int(proof.Backing),
				MinOff:    0,
				MaxOff:    0,
				MaxExtent: extent,
			}
		}
	}
	return memProvenance{Region: regionUnknown}
}

func provenanceFromPointerFactIR(ptr pointerFactIR, analysis *functionAnalysis) memProvenance {
	if ptr.Invalidated {
		return memProvenance{Region: regionUnknown}
	}
	prov := memProvenance{
		AllocID:   int(ptr.Allocation),
		MaxExtent: ptr.AllocationExtent,
		ReadOnly:  ptr.ReadOnly,
	}
	if prov.AllocID == 0 {
		prov.AllocID = int(ptr.Origin)
	}
	if ptr.Offset.Min != nil && ptr.Offset.Min.IsInt64() {
		prov.MinOff = ptr.Offset.Min.Int64()
	}
	if ptr.Offset.Max != nil && ptr.Offset.Max.IsInt64() {
		prov.MaxOff = ptr.Offset.Max.Int64()
	}
	switch ptr.Kind {
	case pointerStack:
		if ptr.IsScratch {
			prov.Region = regionScratch
		} else {
			prov.Region = regionStack
		}
	case pointerGlobalData:
		prov.Region = regionData
		if ptr.Global != nil && analysis != nil && analysis.Globals != nil {
			if loc, found := analysis.Globals.Address(ptr.Global); found && strings.HasPrefix(loc.Section, ".rodata") {
				prov.Region = regionRodata
				prov.ReadOnly = true
			}
		}
		if ptr.ReadOnly {
			prov.Region = regionRodata
		}
	case pointerMapValue:
		prov.Region = regionMapVal
	default:
		prov.Region = regionUnknown
	}
	return prov
}

// makeSliceCapacityBoundIR derives a static upper bound on a MakeSlice capacity
// expression across constants, len/cap of bounded strings/slices, affine
// expressions (a*x+b, x-c, x/k, x>>k), min(a, b), and pure length-bounded
// callee summaries (utf8.RuneCount, hex.DecodedLen/EncodedLen, strings.Count).
func makeSliceCapacityBoundIR(fn *FunctionIR, id ValueID, analysis *functionAnalysis, state flowStateIR, seen map[ValueID]bool) (int64, bool) {
	if seen == nil {
		seen = make(map[ValueID]bool)
	}
	return makeSliceCapacityBoundMemoIR(fn, id, analysis, state, seen, make(map[ValueID]int64BoolResult))
}

func makeSliceCapacityBoundMemoIR(fn *FunctionIR, id ValueID, analysis *functionAnalysis, state flowStateIR, visiting map[ValueID]bool, memo map[ValueID]int64BoolResult) (int64, bool) {
	if fn == nil || id == NoValue {
		return 0, false
	}
	if res, ok := memo[id]; ok {
		return res.val, res.ok
	}
	if visiting[id] {
		return 0, false
	}
	visiting[id] = true
	val, ok := evalMakeSliceCapacityBoundIR(fn, id, analysis, state, visiting, memo)
	delete(visiting, id)
	memo[id] = int64BoolResult{val: val, ok: ok}
	return val, ok
}

func evalMakeSliceCapacityBoundIR(fn *FunctionIR, id ValueID, analysis *functionAnalysis, state flowStateIR, visiting map[ValueID]bool, memo map[ValueID]int64BoolResult) (int64, bool) {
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
			return makeSliceCapacityBoundMemoIR(fn, inst.Args[0], analysis, state, visiting, memo)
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
				if proof, ok := dynamicSliceProofForValueIR(arg, analysis); ok && proof.CapacityUpper >= 0 {
					return proof.CapacityUpper, true
				}
			}
		}
		if inst.Call.Builtin == "min" && len(inst.Call.Args) >= 1 {
			best := int64(-1)
			for _, argID := range inst.Call.Args {
				if n, ok := makeSliceCapacityBoundMemoIR(fn, argID, analysis, state, visiting, memo); ok && n >= 0 {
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
				if n, ok := makeSliceCapacityBoundMemoIR(fn, inst.Call.Args[0], analysis, state, visiting, memo); ok && n >= 0 {
					return n / 2, true
				}
			case ext.PkgPath == "encoding/hex" && ext.Name == "EncodedLen" && len(inst.Call.Args) == 1:
				if n, ok := makeSliceCapacityBoundMemoIR(fn, inst.Call.Args[0], analysis, state, visiting, memo); ok && n >= 0 && n <= maxScratchpadValueSize/2 {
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
		l, lok := makeSliceCapacityBoundMemoIR(fn, inst.Args[0], analysis, state, visiting, memo)
		r, rok := makeSliceCapacityBoundMemoIR(fn, inst.Args[1], analysis, state, visiting, memo)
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
			n, ok := makeSliceCapacityBoundMemoIR(fn, edge.Value, analysis, state, visiting, memo)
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
	lengthOffset, err := b.allocate(8)
	if err != nil {
		return err
	}
	capacityOffset, err := b.allocate(8)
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
			if minLen, ok := dominatingStringLenLowerBoundIR(b.irFunction, instruction, stringValue.ID); ok && minLen > offset {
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
	// lets Linux 5.15 LTS through 7.4 verifiers prove bounded pointer arithmetic.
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
				if minLen, ok := dominatingStringLenLowerBoundIR(b.irFunction, slice, base.ID); ok && minLen >= lowConst {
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
		} else {
			// Dispatch on constant offsets 0..maxLen so every path produces a
			// constant-offset stack pointer (Linux 5.15 rejects variable-offset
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
func boundedStringLengthIR(value *ValueIR, analysis *functionAnalysis, seen map[*ValueIR]bool) (int64, bool) {
	return boundedStringLengthWithParamsIR(value, analysis, nil, seen)
}

func boundedStringLengthWithParamsIR(value *ValueIR, analysis *functionAnalysis, paramBounds map[*ValueIR]int64, seen map[*ValueIR]bool) (int64, bool) {
	if seen == nil {
		seen = make(map[*ValueIR]bool)
	}
	return boundedStringLengthWithParamsMemoIR(value, analysis, paramBounds, seen, make(map[*ValueIR]int64BoolResult))
}

func boundedStringLengthWithParamsMemoIR(value *ValueIR, analysis *functionAnalysis, paramBounds map[*ValueIR]int64, visiting map[*ValueIR]bool, memo map[*ValueIR]int64BoolResult) (int64, bool) {
	if value == nil || value.ID == NoValue || !isStringType(value.Type) {
		return 0, false
	}
	if res, ok := memo[value]; ok {
		return res.val, res.ok
	}
	if visiting[value] {
		return 0, false
	}
	visiting[value] = true
	val, ok := evalBoundedStringLengthWithParamsIR(value, analysis, paramBounds, visiting, memo)
	delete(visiting, value)
	memo[value] = int64BoolResult{val: val, ok: ok}
	return val, ok
}

func evalBoundedStringLengthWithParamsIR(value *ValueIR, analysis *functionAnalysis, paramBounds map[*ValueIR]int64, visiting map[*ValueIR]bool, memo map[*ValueIR]int64BoolResult) (int64, bool) {
	if analysis != nil && analysis.Globals != nil {
		if _, entry, ok := RodataStringGlobalForValueIR(value.Function, value, analysis.Globals); ok {
			return entry.Length, true
		}
	}
	switch value.Kind {
	case ValConst:
		if value.Const == nil || value.Const.Kind() != constant.String {
			return 0, false
		}
		return int64(len(constant.StringVal(value.Const))), true
	case ValParam:
		if paramBounds != nil {
			if maximum, ok := paramBounds[value]; ok {
				return maximum, true
			}
		}
		if analysis == nil {
			return 0, false
		}
		maximum, ok := analysis.ParameterStringBoundsIR[value.ID]
		return maximum, ok
	case ValInstr:
		instruction := value.Def
		if instruction == nil || value.Function == nil {
			return 0, false
		}
		arg := func(index int) *ValueIR {
			if index < 0 || index >= len(instruction.Args) {
				return nil
			}
			return value.Function.Value(instruction.Args[index])
		}
		switch instruction.Operation {
		case IROpConvert:
			sourceValue := arg(0)
			if sourceValue == nil {
				return 0, false
			}
			switch source := types.Unalias(sourceValue.Type).Underlying().(type) {
			case *types.Slice:
				maximum, ok := boundedSliceLengthWithParamsIR(sourceValue, analysis, paramBounds, make(map[*ValueIR]bool))
				if !ok {
					return 0, false
				}
				basic, ok := types.Unalias(source.Elem()).Underlying().(*types.Basic)
				if !ok {
					return 0, false
				}
				switch basic.Kind() {
				case types.Uint8:
					return maximum, true
				case types.Int32:
					if maximum > math.MaxInt64/4 {
						return 0, false
					}
					return maximum * 4, true
				}
			case *types.Basic:
				if isInteger(sourceValue.Type) {
					return 4, true
				}
			}
		case IROpBinOp:
			if instruction.Token != token.ADD {
				return 0, false
			}
			left, leftOK := boundedStringLengthWithParamsMemoIR(arg(0), analysis, paramBounds, visiting, memo)
			right, rightOK := boundedStringLengthWithParamsMemoIR(arg(1), analysis, paramBounds, visiting, memo)
			if !leftOK || !rightOK || left > math.MaxInt64-right {
				return 0, false
			}
			return left + right, true
		case IROpCall:
			call := instruction.Call
			if call == nil {
				return 0, false
			}
			if isUnsafeStringCallIR(call) {
				ptr := value.Function.Value(call.Args[0])
				if ptr != nil && ptr.Def != nil && ptr.Def.Operation == IROpCall && ptr.Def.Call != nil &&
					isUnsafeSliceDataCallIR(ptr.Def.Call) && len(ptr.Def.Call.Args) == 1 {
					src := value.Function.Value(ptr.Def.Call.Args[0])
					if maxLen, ok := boundedSliceLengthWithParamsIR(src, analysis, paramBounds, make(map[*ValueIR]bool)); ok && maxLen >= 0 {
						if analysis != nil {
							nRange := analysis.RangeBeforeIR(instruction, call.Args[1])
							if nRange.Max != nil && nRange.Max.IsInt64() && nRange.Max.Sign() >= 0 && nRange.Max.Int64() < maxLen {
								maxLen = nRange.Max.Int64()
							}
						}
						return maxLen, true
					}
				}
			}
			if isCommCallIR(call.StaticCallee, call.StaticExt, analysis) {
				return 16, true
			}
			if (call.Builtin == "min" || call.Builtin == "max") && len(call.Args) != 0 {
				var maximum int64
				for _, id := range call.Args {
					length, ok := boundedStringLengthWithParamsMemoIR(value.Function.Value(id), analysis, paramBounds, visiting, memo)
					if !ok {
						return 0, false
					}
					maximum = max(maximum, length)
				}
				return maximum, true
			}
			if call.StaticCallee != nil && call.StaticCallee.Signature != nil &&
				call.StaticCallee.Signature.Results().Len() == 1 &&
				isStringType(call.StaticCallee.Signature.Results().At(0).Type()) {
				return boundedCallResultStringLengthIR(call.StaticCallee, 0, call.Args, value.Function, analysis, paramBounds, visiting, memo)
			}
		case IROpLookup:
			if analysis != nil && analysis.Globals != nil {
				if _, info, ok := rodataStringMapForLookupIR(value.Function, instruction, analysis.Globals); ok && isStringType(info.ValType) {
					var maxLen int64
					for _, e := range info.Entries {
						maxLen = max(maxLen, int64(len(e.StrValue)))
					}
					return maxLen, true
				}
			}
		case IROpExtract:
			if instruction.FieldIdx < 0 || len(instruction.Args) == 0 {
				return 0, false
			}
			tuple := value.Function.Value(instruction.Args[0])
			if tuple == nil || tuple.Def == nil {
				return 0, false
			}
			if tuple.Def.Operation == IROpLookup && instruction.FieldIdx == 0 && analysis != nil && analysis.Globals != nil {
				if _, info, ok := rodataStringMapForLookupIR(value.Function, tuple.Def, analysis.Globals); ok && isStringType(info.ValType) {
					var maxLen int64
					for _, e := range info.Entries {
						maxLen = max(maxLen, int64(len(e.StrValue)))
					}
					return maxLen, true
				}
			}
			if tuple.Def.Operation != IROpCall || tuple.Def.Call == nil {
				return 0, false
			}
			call := tuple.Def.Call
			callee := call.StaticCallee
			signature := call.Signature()
			if signature == nil || instruction.FieldIdx >= signature.Results().Len() ||
				!isStringType(signature.Results().At(instruction.FieldIdx).Type()) {
				return 0, false
			}
			if callee == nil {
				return 0, false
			}
			return boundedCallResultStringLengthIR(callee, instruction.FieldIdx, call.Args, value.Function, analysis, paramBounds, visiting, memo)
		case IROpSlice:
			maximum, ok := boundedStringLengthWithParamsMemoIR(arg(0), analysis, paramBounds, visiting, memo)
			if !ok {
				return 0, false
			}
			if high, ok := constantInt64ValueIR(arg(2)); ok && high >= 0 && high <= maximum {
				low := int64(0)
				if lowValue := arg(1); lowValue != nil {
					low, ok = constantInt64ValueIR(lowValue)
					if !ok {
						return high, true
					}
					if low < 0 || low > high {
						return 0, false
					}
				}
				return high - low, true
			}
			return maximum, true
		case IROpPhi:
			var maximum int64
			hasBoundedEdge := false
			for _, edge := range instruction.PhiEdges {
				ev := value.Function.Value(edge.Value)
				if isSelfShrinkingSubsequenceIR(ev, value, make(map[*ValueIR]bool)) {
					continue
				}
				length, ok := boundedStringLengthWithParamsMemoIR(ev, analysis, paramBounds, visiting, memo)
				if !ok {
					return 0, false
				}
				maximum = max(maximum, length)
				hasBoundedEdge = true
			}
			return maximum, hasBoundedEdge
		}
	}
	return 0, false
}

// isSelfShrinkingSubsequenceIR reports whether val is derived from targetPhi
// solely through IROpSlice (and nested IROpPhi of such slices), so len(val) <= len(targetPhi).
func isSelfShrinkingSubsequenceIR(val, targetPhi *ValueIR, seen map[*ValueIR]bool) bool {
	if val == nil || targetPhi == nil {
		return false
	}
	if val == targetPhi {
		return true
	}
	if seen[val] || val.Def == nil || val.Function == nil {
		return false
	}
	seen[val] = true
	switch val.Def.Operation {
	case IROpSlice:
		if len(val.Def.Args) > 0 {
			return isSelfShrinkingSubsequenceIR(val.Function.Value(val.Def.Args[0]), targetPhi, seen)
		}
	case IROpPhi:
		if len(val.Def.PhiEdges) == 0 {
			return false
		}
		for _, edge := range val.Def.PhiEdges {
			if !isSelfShrinkingSubsequenceIR(val.Function.Value(edge.Value), targetPhi, seen) {
				return false
			}
		}
		return true
	}
	return false
}

func boundedCallResultStringLengthIR(callee *FunctionIR, resultIndex int, arguments []ValueID, caller *FunctionIR, analysis *functionAnalysis, paramBounds map[*ValueIR]int64, visiting map[*ValueIR]bool, memo map[*ValueIR]int64BoolResult) (int64, bool) {
	if callee == nil || caller == nil {
		return 0, false
	}
	var calleeParamBounds map[*ValueIR]int64
	if len(callee.Params) == len(arguments) {
		for index, paramID := range callee.Params {
			param := callee.Value(paramID)
			if param == nil {
				continue
			}
			var (
				length int64
				ok     bool
			)
			if isStringType(param.Type) {
				length, ok = boundedStringLengthWithParamsMemoIR(caller.Value(arguments[index]), analysis, paramBounds, visiting, memo)
			} else if _, isSlice := types.Unalias(param.Type).Underlying().(*types.Slice); isSlice {
				length, ok = boundedSliceLengthWithParamsIR(caller.Value(arguments[index]), analysis, paramBounds, make(map[*ValueIR]bool))
			}
			if !ok {
				continue
			}
			if calleeParamBounds == nil {
				calleeParamBounds = make(map[*ValueIR]int64)
			}
			calleeParamBounds[param] = length
		}
	}
	calleeMemo := make(map[*ValueIR]int64BoolResult)
	var maximum int64
	returns := 0
	for _, block := range callee.Blocks {
		if len(block.Instructions) == 0 {
			continue
		}
		returned := block.Instructions[len(block.Instructions)-1]
		if returned.Operation != IROpReturn || resultIndex >= len(returned.Args) {
			continue
		}
		length, bounded := boundedStringLengthWithParamsMemoIR(callee.Value(returned.Args[resultIndex]), nil, calleeParamBounds, visiting, calleeMemo)
		if !bounded {
			return 0, false
		}
		maximum = max(maximum, length)
		returns++
	}
	return maximum, returns != 0
}

func isCommCallIR(callee *FunctionIR, external *ExternalFunc, analysis *functionAnalysis) bool {
	if analysis == nil {
		return false
	}
	var object *types.Func
	var name string
	var signature *types.Signature
	if callee != nil {
		object = callee.Object
		name, signature = callee.Name, callee.Signature
	} else if external != nil {
		object, name, signature = external.Object, external.Name, external.Signature
	}
	if object == nil || signature == nil || signature.Recv() == nil || object.Pkg() == nil || object.Pkg().Path() != analysis.PackagePath {
		return false
	}
	receiver := types.Unalias(signature.Recv().Type())
	if name == "Bytes" {
		return isContextType(receiver, analysis.PackagePath, "Comm")
	}
	named, ok := receiver.(*types.Named)
	return name == "String" && ok && named.Obj().Name() == "Comm" && named.Obj().Pkg() != nil && named.Obj().Pkg().Path() == analysis.PackagePath
}

func constantInt64ValueIR(value *ValueIR) (int64, bool) {
	if value == nil || value.Kind != ValConst || value.Const == nil {
		return 0, false
	}
	return constant.Int64Val(constant.ToInt(value.Const))
}

func boundedStringValue(value *ValueIR, analysis *functionAnalysis) bool {
	_, ok := boundedStringLengthIR(value, analysis, make(map[*ValueIR]bool))
	return ok
}

func exactStringLength(value *ValueIR) (int64, bool) {
	return exactStringLengthSeen(value, make(map[*ValueIR]bool))
}

func exactStringLengthSeen(value *ValueIR, seen map[*ValueIR]bool) (int64, bool) {
	if value == nil || seen[value] || !isStringType(value.Type) {
		return 0, false
	}
	seen[value] = true
	if value.Kind == ValConst && value.Const != nil && value.Const.Kind() == constant.String {
		return int64(len(constant.StringVal(value.Const))), true
	}
	if value.Kind != ValInstr || value.Def == nil || value.Function == nil {
		return 0, false
	}
	instruction := value.Def
	arg := func(index int) *ValueIR {
		if index < 0 || index >= len(instruction.Args) {
			return nil
		}
		return value.Function.Value(instruction.Args[index])
	}
	switch instruction.Operation {
	case IROpConvert:
		source := arg(0)
		if source == nil {
			return 0, false
		}
		if slice, ok := types.Unalias(source.Type).Underlying().(*types.Slice); ok && isByteType(slice.Elem()) {
			if layout, ok := staticSliceLayoutOfIR(source.Function, source, make(map[ValueID]bool)); ok {
				return layout.length, true
			}
		}
		if isInteger(source.Type) {
			if codePoint, ok := constantInt64ValueIR(source); ok {
				return int64(utf8RuneWidth(codePoint)), true
			}
		}
	case IROpSlice:
		base := arg(0)
		length, ok := exactStringLengthSeen(base, seen)
		if !ok {
			return 0, false
		}
		low, high := int64(0), length
		if lowValue := arg(1); lowValue != nil {
			low, ok = constantInt64ValueIR(lowValue)
			if !ok {
				return 0, false
			}
		}
		if highValue := arg(2); highValue != nil {
			high, ok = constantInt64ValueIR(highValue)
			if !ok {
				return 0, false
			}
		}
		if low < 0 || high < low || high > length {
			return 0, false
		}
		return high - low, true
	case IROpBinOp:
		if instruction.Token == token.ADD {
			left, leftOK := exactStringLengthSeen(arg(0), seen)
			right, rightOK := exactStringLengthSeen(arg(1), seen)
			if leftOK && rightOK && left <= math.MaxInt64-right {
				return left + right, true
			}
		}
	case IROpPhi:
		var length int64
		for index, edge := range instruction.PhiEdges {
			edgeLength, ok := exactStringLengthSeen(value.Function.Value(edge.Value), seen)
			if !ok || index != 0 && edgeLength != length {
				return 0, false
			}
			length = edgeLength
		}
		return length, len(instruction.PhiEdges) != 0
	}
	return 0, false
}

func stringHasSafeReturnLifetime(value *ValueIR, seen map[*ValueIR]bool) bool {
	if seen == nil {
		seen = make(map[*ValueIR]bool)
	}
	return stringHasSafeReturnLifetimeMemo(value, seen, make(map[*ValueIR]bool))
}

func stringHasSafeReturnLifetimeMemo(value *ValueIR, visiting, memo map[*ValueIR]bool) bool {
	if value == nil || !isStringType(value.Type) {
		return false
	}
	if res, ok := memo[value]; ok {
		return res
	}
	if visiting[value] {
		return false
	}
	visiting[value] = true
	res := evalStringHasSafeReturnLifetime(value, visiting, memo)
	delete(visiting, value)
	memo[value] = res
	return res
}

func evalStringHasSafeReturnLifetime(value *ValueIR, visiting, memo map[*ValueIR]bool) bool {
	if value.Kind == ValConst || value.Kind == ValParam {
		return true
	}
	if value.Kind != ValInstr || value.Def == nil || value.Function == nil {
		return false
	}
	switch value.Def.Operation {
	case IROpCall:
		if isUnsafeStringCallIR(value.Def.Call) {
			return true
		}
	case IROpSlice, IROpChangeType:
		if len(value.Def.Args) == 0 {
			return false
		}
		source := value.Function.Value(value.Def.Args[0])
		return source != nil && isStringType(source.Type) && stringHasSafeReturnLifetimeMemo(source, visiting, memo)
	case IROpPhi:
		if len(value.Def.PhiEdges) == 0 {
			return false
		}
		for _, edge := range value.Def.PhiEdges {
			if edge.Value == value.ID {
				continue
			}
			if !stringHasSafeReturnLifetimeMemo(value.Function.Value(edge.Value), visiting, memo) {
				return false
			}
		}
		return true
	}
	return false
}

func stringSliceBoundsWithAnalysis(slice *InstructionIR, analysis *functionAnalysis) bool {
	if _, _, ok := stringSliceBounds(slice); ok {
		return true
	}
	if slice == nil || slice.Operation != IROpSlice || len(slice.Args) < 3 || slice.Block == nil || slice.Block.Function == nil {
		return false
	}
	fn := slice.Block.Function
	base := fn.Value(slice.Args[0])
	if base == nil || !isStringType(base.Type) {
		return false
	}
	if maxLen, bounded := boundedStringLengthIR(base, analysis, make(map[*ValueIR]bool)); !bounded {
		return false
	} else {
		if slice.Args[1] == NoValue && slice.Args[2] == NoValue {
			return true
		}
		lowConst, hasLowConst := int64(0), false
		highConst, hasHighConst := maxLen, false
		if slice.Args[1] != NoValue {
			lowConst, hasLowConst = constantInt64ValueIR(fn.Value(slice.Args[1]))
			if hasLowConst && lowConst < 0 {
				return false
			}
			if hasLowConst && lowConst > maxLen {
				if minLen, ok := dominatingStringLenLowerBoundIR(fn, slice, base.ID); !ok || minLen < lowConst {
					return false
				}
			}
		}
		if slice.Args[2] != NoValue {
			highConst, hasHighConst = constantInt64ValueIR(fn.Value(slice.Args[2]))
			if hasHighConst && highConst < 0 {
				return false
			}
			if hasHighConst && highConst > maxLen {
				if minLen, ok := dominatingStringLenLowerBoundIR(fn, slice, base.ID); !ok || minLen < highConst {
					return false
				}
			}
		}
		if hasLowConst && hasHighConst && lowConst > highConst {
			return false
		}
		// lowerStringSlice emits verifier-safe runtime bounds checks against
		// both len(base) and maxLen for dynamic string subslices.
		if maxLen >= 0 && maxLen <= math.MaxInt16 {
			return true
		}
	}
	// If slicing s[low:] with low proven in [0, len(s)-1] by a dominating
	// forward/reverse loop induction, 0 <= low < len(s) holds directly.
	if slice.Args[1] != NoValue && slice.Args[2] == NoValue {
		if state, ok := analysis.StateBeforeIR[slice]; ok {
			if _, ok := rangeIndexInductionRangeIR(fn, slice, base.ID, slice.Args[1], analysis, state); ok {
				return true
			}
		}
	}

	var state flowStateIR
	hasState := false
	if analysis != nil {
		state, hasState = analysis.StateBeforeIR[slice]
	}

	// Collect all len(base) ValueIDs in fn so dominating order facts
	// (e.g. len(base) >= len(prefix) or low <= len(base)) match any len(base).
	var lenBaseIDs []ValueID
	for _, blk := range fn.Blocks {
		if blk == nil {
			continue
		}
		for _, inst := range blk.Instructions {
			if inst != nil && inst.Operation == IROpCall && inst.Call != nil &&
				inst.Call.Builtin == "len" && len(inst.Call.Args) == 1 && inst.Call.Args[0] == base.ID {
				lenBaseIDs = append(lenBaseIDs, inst.ID)
			}
		}
	}
	exactBaseLen, hasExactBaseLen := exactStringLength(base)

	rangeOf := func(id ValueID) integerRange {
		if id == NoValue {
			return integerRange{}
		}
		if c, ok := constantInt64ValueIR(fn.Value(id)); ok {
			return exactRange(big.NewInt(c))
		}
		if analysis != nil {
			return analysis.RangeBeforeIR(slice, id)
		}
		return integerRange{}
	}

	proveNonNeg := func(id ValueID) bool {
		if id == NoValue {
			return true
		}
		val := fn.Value(id)
		if val == nil || !isInteger(val.Type) {
			return false
		}
		if c, ok := constantInt64ValueIR(val); ok {
			return c >= 0
		}
		if val.Def != nil && val.Def.Operation == IROpCall && val.Def.Call != nil && val.Def.Call.Builtin == "len" {
			return true
		}
		r := rangeOf(id)
		if r.Min != nil && r.Min.Sign() >= 0 {
			return true
		}
		if minVal, ok := dominatingVarLowerBoundIR(fn, slice, id); ok && minVal >= 0 {
			return true
		}
		return false
	}

	isLenOfBase := func(id ValueID) bool {
		for _, lb := range lenBaseIDs {
			if lb == id {
				return true
			}
		}
		return false
	}

	// proveLenArgLessEqualBase checks whether id == len(other) and a dominating
	// branch in fn calls a bool-returning function whose true return paths are
	// all guarded by len(paramBase) >= len(paramOther) (e.g. HasPrefix(s, p)).
	proveDominatingCalleeLenGuard := func(id ValueID) bool {
		val := fn.Value(id)
		if val == nil || val.Def == nil || val.Def.Operation != IROpCall || val.Def.Call == nil ||
			val.Def.Call.Builtin != "len" || len(val.Def.Call.Args) != 1 {
			return false
		}
		otherID := val.Def.Call.Args[0]
		if otherID == base.ID {
			return true
		}
		// Walk immediate dominators of slice.Block looking for a dominating
		// single-predecessor true-branch edge `if callee(base, other)` where
		// callee's true return requires len(paramBase) >= len(paramOther).
		cur := slice.Block
		for cur != nil && cur.Idom != nil {
			dom := cur.Idom
			if len(cur.Predecessors) == 1 && cur.Predecessors[0] == dom && len(dom.Instructions) > 0 {
				term := dom.Instructions[len(dom.Instructions)-1]
				if term.Operation == IROpIf && len(term.Args) == 1 && len(term.Targets) == 2 &&
					term.Targets[0] == cur && term.Targets[1] != cur {
					cond := fn.Value(term.Args[0])
					if cond != nil && cond.Def != nil && cond.Def.Operation == IROpCall && cond.Def.Call != nil &&
						cond.Def.Call.StaticCallee != nil {
						call := cond.Def.Call
						baseIdx, otherIdx := -1, -1
						for i, argID := range call.Args {
							if argID == base.ID {
								baseIdx = i
							}
							if argID == otherID {
								otherIdx = i
							}
						}
						if baseIdx >= 0 && otherIdx >= 0 && baseIdx != otherIdx &&
							calleeTrueRequiresParamLenGE(call.StaticCallee, baseIdx, otherIdx) {
							return true
						}
					}
				}
			}
			cur = dom
		}
		return false
	}

	proveLessEqualBaseLen := func(id ValueID) bool {
		if id == NoValue {
			return true
		}
		if c, ok := constantInt64ValueIR(fn.Value(id)); ok {
			if c == 0 {
				return true
			}
			if hasExactBaseLen && c <= exactBaseLen {
				return true
			}
			if minLen, ok := dominatingStringLenLowerBoundIR(fn, slice, base.ID); ok && c <= minLen {
				return true
			}
		}
		r := rangeOf(id)
		if hasExactBaseLen && r.Max != nil && r.Max.IsInt64() && r.Max.Int64() <= exactBaseLen {
			return true
		}
		if hasState {
			for _, lb := range lenBaseIDs {
				if orderedValueLessEqualIR(state, id, lb) {
					return true
				}
				if rangeLessEqualIR(r, rangeOf(lb)) {
					return true
				}
			}
		}
		// Also check if id is len(other) where another len(other) instruction has
		// a recorded order <= len(base) (SSA emits distinct len() calls per block).
		if val := fn.Value(id); val != nil && val.Def != nil && val.Def.Operation == IROpCall &&
			val.Def.Call != nil && val.Def.Call.Builtin == "len" && len(val.Def.Call.Args) == 1 {
			otherID := val.Def.Call.Args[0]
			if otherID == base.ID {
				return true
			}
			if hasState {
				for _, blk := range fn.Blocks {
					if blk == nil {
						continue
					}
					for _, inst := range blk.Instructions {
						if inst != nil && inst.Operation == IROpCall && inst.Call != nil &&
							inst.Call.Builtin == "len" && len(inst.Call.Args) == 1 && inst.Call.Args[0] == otherID {
							for _, lb := range lenBaseIDs {
								if orderedValueLessEqualIR(state, inst.ID, lb) {
									return true
								}
							}
						}
					}
				}
			}
			if proveDominatingCalleeLenGuard(id) {
				return true
			}
		}
		// Recognize len(base) - x when 0 <= x <= len(base) (e.g. s[:len(s)-len(suffix)]).
		if val := fn.Value(id); val != nil && val.Def != nil && val.Def.Operation == IROpBinOp &&
			val.Def.Token == token.SUB && len(val.Def.Args) == 2 && isLenOfBase(val.Def.Args[0]) {
			subtrahend := val.Def.Args[1]
			if proveNonNeg(subtrahend) {
				return true
			}
		}
		// Rule B4: direct dominating strict bound id < len(base) or id <= len(base)-1.
		if dominatingStringIndexStrictLessLenIR(fn, slice, base.ID, id) {
			return true
		}
		// Rule B4: x + 1 <= len(base) when x < len(base) (e.g. io/fs.ValidPath s[i+1:],
		// strings.TrimSpace s[:hi+1], net/http.ParseHTTPVersion vers[dot+1:]).
		if val := fn.Value(id); val != nil && val.Def != nil && val.Def.Operation == IROpBinOp &&
			val.Def.Token == token.ADD && len(val.Def.Args) == 2 {
			var xID ValueID
			var k int64
			hasK := false
			if c, ok := constantInt64ValueIR(fn.Value(val.Def.Args[1])); ok && c == 1 {
				xID, k, hasK = val.Def.Args[0], c, true
			} else if c, ok := constantInt64ValueIR(fn.Value(val.Def.Args[0])); ok && c == 1 {
				xID, k, hasK = val.Def.Args[1], c, true
			}
			if hasK && k == 1 && dominatingStringIndexStrictLessLenIR(fn, slice, base.ID, xID) {
				return true
			}
		}
		return false
	}

	proveNonNegWithSub := func(id ValueID) bool {
		if proveNonNeg(id) {
			return true
		}
		if val := fn.Value(id); val != nil && val.Def != nil && val.Def.Operation == IROpBinOp &&
			val.Def.Token == token.SUB && len(val.Def.Args) == 2 && isLenOfBase(val.Def.Args[0]) {
			return proveLessEqualBaseLen(val.Def.Args[1])
		}
		return false
	}

	proveLessEqual := func(leftID, rightID ValueID) bool {
		if leftID == NoValue || rightID == NoValue || leftID == rightID {
			return true
		}
		if c, ok := constantInt64ValueIR(fn.Value(leftID)); ok {
			if c == 0 {
				return proveNonNegWithSub(rightID)
			}
			if minRight, ok := dominatingVarLowerBoundIR(fn, slice, rightID); ok && c <= minRight {
				return true
			}
		}
		if hasState && orderedValueLessEqualIR(state, leftID, rightID) {
			return true
		}
		return rangeLessEqualIR(rangeOf(leftID), rangeOf(rightID))
	}

	lowID, highID := slice.Args[1], slice.Args[2]
	if !proveNonNegWithSub(lowID) || !proveNonNegWithSub(highID) {
		return false
	}
	if !proveLessEqualBaseLen(lowID) || !proveLessEqualBaseLen(highID) {
		return false
	}
	if lowID != NoValue && highID != NoValue && !proveLessEqual(lowID, highID) {
		return false
	}
	return true
}

// calleeTrueRequiresParamLenGE reports whether every block in callee that can
// return true is dominated by a comparison proving len(params[a]) >= len(params[b]).
func calleeTrueRequiresParamLenGE(callee *FunctionIR, aIdx, bIdx int) bool {
	if callee == nil || aIdx < 0 || bIdx < 0 || aIdx >= len(callee.Params) || bIdx >= len(callee.Params) {
		return false
	}
	paramA, paramB := callee.Params[aIdx], callee.Params[bIdx]
	isLenOf := func(id, target ValueID) bool {
		v := callee.Value(id)
		return v != nil && v.Def != nil && v.Def.Operation == IROpCall &&
			v.Def.Call != nil && v.Def.Call.Builtin == "len" && len(v.Def.Call.Args) == 1 &&
			v.Def.Call.Args[0] == target
	}
	// Check whether a single-predecessor branch edge dom -> child proves
	// len(paramA) >= len(paramB) with no alternative reconverging path.
	branchProvesGE := func(dom, child *BlockIR) bool {
		if dom == nil || child == nil || len(child.Predecessors) != 1 || child.Predecessors[0] != dom || len(dom.Instructions) == 0 {
			return false
		}
		term := dom.Instructions[len(dom.Instructions)-1]
		if term.Operation != IROpIf || len(term.Args) != 1 || len(term.Targets) != 2 || term.Targets[0] == term.Targets[1] {
			return false
		}
		cond := callee.Value(term.Args[0])
		if cond == nil || cond.Def == nil || cond.Def.Operation != IROpBinOp || len(cond.Def.Args) != 2 {
			return false
		}
		op := cond.Def.Token
		if term.Targets[1] == child {
			op = inverseComparison(op)
		} else if term.Targets[0] != child {
			return false
		}
		x, y := cond.Def.Args[0], cond.Def.Args[1]
		switch op {
		case token.GEQ, token.GTR:
			return isLenOf(x, paramA) && isLenOf(y, paramB)
		case token.LEQ, token.LSS:
			return isLenOf(x, paramB) && isLenOf(y, paramA)
		}
		return false
	}
	blockGuarded := func(blk *BlockIR) bool {
		cur := blk
		for cur != nil && cur.Idom != nil {
			if branchProvesGE(cur.Idom, cur) {
				return true
			}
			cur = cur.Idom
		}
		return false
	}
	checked := false
	for _, blk := range callee.Blocks {
		if blk == nil || len(blk.Instructions) == 0 {
			continue
		}
		term := blk.Instructions[len(blk.Instructions)-1]
		if term.Operation != IROpReturn || len(term.Args) != 1 {
			continue
		}
		ret := callee.Value(term.Args[0])
		if ret == nil {
			return false
		}
		// Constant false return needs no guard.
		if ret.Kind == ValConst && ret.Const != nil && ret.Const.Kind() == constant.Bool && !constant.BoolVal(ret.Const) {
			continue
		}
		// Phi returning bool: every non-false incoming edge must be guarded.
		if ret.Def != nil && ret.Def.Operation == IROpPhi {
			for _, edge := range ret.Def.PhiEdges {
				ev := callee.Value(edge.Value)
				if ev != nil && ev.Kind == ValConst && ev.Const != nil && ev.Const.Kind() == constant.Bool && !constant.BoolVal(ev.Const) {
					continue
				}
				checked = true
				if !blockGuarded(edge.Pred) {
					return false
				}
			}
			continue
		}
		checked = true
		if !blockGuarded(blk) {
			return false
		}
	}
	return checked
}

func stringSliceBounds(slice *InstructionIR) (low, high int64, ok bool) {
	if slice == nil || slice.Operation != IROpSlice || len(slice.Args) < 3 || slice.Block == nil || slice.Block.Function == nil {
		return 0, 0, false
	}
	base := slice.Block.Function.Value(slice.Args[0])
	if base == nil || !isStringType(base.Type) {
		return 0, 0, false
	}
	if slice.Args[1] == NoValue && slice.Args[2] == NoValue {
		return 0, 0, true
	}
	length, exact := exactStringLength(base)
	if !exact {
		return 0, 0, false
	}
	low, high = 0, length
	if slice.Args[1] != NoValue {
		low, ok = constantInt64ValueIR(slice.Block.Function.Value(slice.Args[1]))
		if !ok {
			return 0, 0, false
		}
	}
	if slice.Args[2] != NoValue {
		high, ok = constantInt64ValueIR(slice.Block.Function.Value(slice.Args[2]))
		if !ok {
			return 0, 0, false
		}
	}
	return low, high, low >= 0 && low <= high && high <= length
}

func utf8RuneWidth(value int64) int {
	if value < 0 || value > 0x10ffff || value >= 0xd800 && value <= 0xdfff {
		return 3
	}
	switch {
	case value < 0x80:
		return 1
	case value < 0x800:
		return 2
	case value < 0x10000:
		return 3
	default:
		return 4
	}
}

func boundedSliceLengthIR(value *ValueIR, analysis *functionAnalysis, seen map[*ValueIR]bool) (int64, bool) {
	return boundedSliceLengthWithParamsIR(value, analysis, nil, seen)
}

func boundedSliceLengthWithParamsIR(value *ValueIR, analysis *functionAnalysis, paramBounds map[*ValueIR]int64, seen map[*ValueIR]bool) (int64, bool) {
	if seen == nil {
		seen = make(map[*ValueIR]bool)
	}
	return boundedSliceLengthWithParamsMemoIR(value, analysis, paramBounds, seen, make(map[*ValueIR]int64BoolResult))
}

func boundedSliceLengthWithParamsMemoIR(value *ValueIR, analysis *functionAnalysis, paramBounds map[*ValueIR]int64, visiting map[*ValueIR]bool, memo map[*ValueIR]int64BoolResult) (int64, bool) {
	if value == nil || value.ID == NoValue {
		return 0, false
	}
	if res, ok := memo[value]; ok {
		return res.val, res.ok
	}
	if visiting[value] {
		return 0, false
	}
	if value.IsNil() {
		if _, ok := types.Unalias(value.Type).Underlying().(*types.Slice); ok {
			memo[value] = int64BoolResult{0, true}
			return 0, true
		}
	}
	visiting[value] = true
	val, ok := evalBoundedSliceLengthWithParamsIR(value, analysis, paramBounds, visiting, memo)
	delete(visiting, value)
	memo[value] = int64BoolResult{val: val, ok: ok}
	return val, ok
}

func evalBoundedSliceLengthWithParamsIR(value *ValueIR, analysis *functionAnalysis, paramBounds map[*ValueIR]int64, visiting map[*ValueIR]bool, memo map[*ValueIR]int64BoolResult) (int64, bool) {
	if value.Kind == ValParam && paramBounds != nil {
		if maximum, ok := paramBounds[value]; ok {
			return maximum, true
		}
	}
	if analysis != nil {
		if _, info, isROSlice := rodataSliceGlobalForValueIR(value.Function, value, analysis.Globals); isROSlice {
			return info.Length, true
		}
		if _, ssInfo, isROStrSlice := rodataStringSliceGlobalForValueIR(value.Function, value, analysis.Globals); isROStrSlice {
			return int64(len(ssInfo.Elems)), true
		}
	}
	if layout, ok := staticSliceLayoutOfIR(value.Function, value, make(map[ValueID]bool)); ok {
		return layout.length, true
	}
	if paramBounds != nil && value.Kind == ValInstr && value.Def != nil && value.Function != nil {
		switch value.Def.Operation {
		case IROpSlice:
			if len(value.Def.Args) > 0 {
				if maximum, ok := boundedSliceLengthWithParamsMemoIR(value.Function.Value(value.Def.Args[0]), analysis, paramBounds, visiting, memo); ok {
					return maximum, true
				}
			}
		case IROpPhi:
			if len(value.Def.PhiEdges) > 0 {
				var maximum int64
				allOK := true
				hasBoundedEdge := false
				for _, edge := range value.Def.PhiEdges {
					ev := value.Function.Value(edge.Value)
					if isSelfShrinkingSubsequenceIR(ev, value, make(map[*ValueIR]bool)) {
						continue
					}
					edgeMax, ok := boundedSliceLengthWithParamsMemoIR(ev, analysis, paramBounds, visiting, memo)
					if !ok {
						allOK = false
						break
					}
					maximum = max(maximum, edgeMax)
					hasBoundedEdge = true
				}
				if allOK && hasBoundedEdge {
					return maximum, true
				}
			}
		}
	}
	if value.Kind != ValInstr || value.Def == nil || value.Function == nil || analysis == nil {
		if value.Kind == ValParam && analysis != nil {
			if proof, ok := analysis.ParameterSliceProofsIR[value]; ok && proof.Length.Max.IsInt64() && proof.Length.Max.Sign() >= 0 {
				return proof.Length.Max.Int64(), true
			}
		}
		return 0, false
	}
	instruction := value.Def
	if instruction.Operation == IROpMakeSlice {
		if maximum, ok := analysis.MakeSliceBoundsIR[instruction]; ok {
			return maximum, true
		}
		if len(instruction.Args) > 1 {
			if capacity, ok := constantInt64ValueIR(value.Function.Value(instruction.Args[1])); ok && capacity >= 0 {
				return capacity, true
			}
		}
	}
	if instruction.Operation == IROpCall && instruction.Call != nil &&
		isCommCallIR(instruction.Call.StaticCallee, instruction.Call.StaticExt, analysis) {
		// Comm stores exactly 16 bytes. Bytes() may return a prefix ending at the
		// first NUL, so 16 is a sound verifier bound even when the exact length is
		// only known at runtime.
		return 16, true
	}
	if proof, ok := analysis.DynamicSliceBoundsIR[instruction]; ok && proof.Length.Max.IsInt64() && proof.Length.Max.Sign() >= 0 {
		return proof.Length.Max.Int64(), true
	}
	if proof, ok := analysis.DynamicPhiSlicesIR[instruction]; ok && proof.Length.Max.IsInt64() && proof.Length.Max.Sign() >= 0 {
		return proof.Length.Max.Int64(), true
	}
	if instruction.Operation == IROpPhi && len(instruction.PhiEdges) > 0 {
		var maximum int64
		allOK := true
		hasBoundedEdge := false
		for _, edge := range instruction.PhiEdges {
			ev := value.Function.Value(edge.Value)
			if isSelfShrinkingSubsequenceIR(ev, value, make(map[*ValueIR]bool)) {
				continue
			}
			edgeMax, ok := boundedSliceLengthWithParamsMemoIR(ev, analysis, paramBounds, visiting, memo)
			if !ok {
				allOK = false
				break
			}
			maximum = max(maximum, edgeMax)
			hasBoundedEdge = true
		}
		if allOK && hasBoundedEdge {
			return maximum, true
		}
	}
	return 0, false
}

func byteSliceBackingIsProven(value *ValueIR, analysis *functionAnalysis) bool {
	if value == nil {
		return false
	}
	if value.IsNil() {
		_, ok := types.Unalias(value.Type).Underlying().(*types.Slice)
		return ok
	}
	if _, ok := staticSliceLayoutOfIR(value.Function, value, make(map[ValueID]bool)); ok {
		return true
	}
	if analysis == nil || value.Kind != ValInstr || value.Def == nil {
		if analysis != nil && value.Kind == ValParam {
			_, ok := analysis.ParameterSliceProofsIR[value]
			return ok
		}
		return false
	}
	instruction := value.Def
	switch instruction.Operation {
	case IROpMakeSlice:
		_, ok := analysis.MakeSliceBoundsIR[instruction]
		return ok
	case IROpSlice:
		_, ok := analysis.DynamicSliceBoundsIR[instruction]
		return ok
	case IROpCall:
		if instruction.Call == nil {
			return false
		}
		if _, ok := analysis.DynamicAppendBoundsIR[instruction]; ok {
			return true
		}
		if isCommCallIR(instruction.Call.StaticCallee, instruction.Call.StaticExt, analysis) {
			return true
		}
		return false
	case IROpPhi:
		_, ok := analysis.DynamicPhiSlicesIR[instruction]
		return ok
	case IROpConvert:
		if len(instruction.Args) == 0 {
			return false
		}
		source := value.Function.Value(instruction.Args[0])
		return source != nil && isStringType(source.Type) && isByteSliceType(value.Type) && boundedStringValue(source, analysis)
	}
	return false
}

func isLenOfStringIR(fn *FunctionIR, id, baseID ValueID) bool {
	if fn == nil || id == NoValue || baseID == NoValue {
		return false
	}
	val := fn.Value(id)
	return val != nil && val.Def != nil && val.Def.Operation == IROpCall &&
		val.Def.Call != nil && val.Def.Call.Builtin == "len" &&
		len(val.Def.Call.Args) == 1 && val.Def.Call.Args[0] == baseID
}

// dominatingStringLenLowerBoundIR implements Rule B3: walks immediate dominators
// of inst.Block for single-predecessor If edges proving len(base) >= k
// (e.g. utf8.ValidString's `len(s) >= 8` / `!(len(s) < 8)` guards).
func dominatingStringLenLowerBoundIR(fn *FunctionIR, inst *InstructionIR, baseID ValueID) (int64, bool) {
	if fn == nil || inst == nil || inst.Block == nil || baseID == NoValue {
		return 0, false
	}
	var best int64
	found := false
	record := func(minLen int64) {
		if !found || minLen > best {
			best = minLen
			found = true
		}
	}
	cur := inst.Block
	for cur != nil && cur.Idom != nil {
		dom := cur.Idom
		if len(cur.Predecessors) == 1 && cur.Predecessors[0] == dom && len(dom.Instructions) > 0 {
			term := dom.Instructions[len(dom.Instructions)-1]
			if term.Operation == IROpIf && len(term.Args) == 1 && len(term.Targets) == 2 && term.Targets[0] != term.Targets[1] {
				taken := term.Targets[0] == cur
				if !taken && term.Targets[1] != cur {
					cur = dom
					continue
				}
				cond := fn.Value(term.Args[0])
				if cond != nil && cond.Def != nil && cond.Def.Operation == IROpBinOp && len(cond.Def.Args) == 2 {
					lhs, rhs := cond.Def.Args[0], cond.Def.Args[1]
					tok := cond.Def.Token
					if isLenOfStringIR(fn, lhs, baseID) {
						if k, ok := constantInt64ValueIR(fn.Value(rhs)); ok {
							switch {
							case taken && (tok == token.GEQ || tok == token.EQL), !taken && tok == token.LSS:
								record(k)
							case taken && tok == token.GTR, !taken && tok == token.LEQ:
								record(k + 1)
							}
						}
					} else if isLenOfStringIR(fn, rhs, baseID) {
						if k, ok := constantInt64ValueIR(fn.Value(lhs)); ok {
							switch {
							case taken && (tok == token.LEQ || tok == token.EQL), !taken && tok == token.GTR:
								record(k)
							case taken && tok == token.LSS, !taken && tok == token.GEQ:
								record(k + 1)
							}
						}
					}
				}
			}
		}
		cur = dom
	}
	return best, found
}

// dominatingVarLowerBoundIR walks immediate dominators of inst.Block for
// single-predecessor If edges proving varID >= k (e.g. !(dot <= 5) -> dot >= 6
// in net/http.ParseHTTPVersion).
func dominatingVarLowerBoundIR(fn *FunctionIR, inst *InstructionIR, varID ValueID) (int64, bool) {
	if fn == nil || inst == nil || inst.Block == nil || varID == NoValue {
		return 0, false
	}
	var best int64
	found := false
	record := func(minVal int64) {
		if !found || minVal > best {
			best = minVal
			found = true
		}
	}
	cur := inst.Block
	for cur != nil && cur.Idom != nil {
		dom := cur.Idom
		if len(cur.Predecessors) == 1 && cur.Predecessors[0] == dom && len(dom.Instructions) > 0 {
			term := dom.Instructions[len(dom.Instructions)-1]
			if term.Operation == IROpIf && len(term.Args) == 1 && len(term.Targets) == 2 && term.Targets[0] != term.Targets[1] {
				taken := term.Targets[0] == cur
				if !taken && term.Targets[1] != cur {
					cur = dom
					continue
				}
				cond := fn.Value(term.Args[0])
				if cond != nil && cond.Def != nil && cond.Def.Operation == IROpBinOp && len(cond.Def.Args) == 2 {
					lhs, rhs := cond.Def.Args[0], cond.Def.Args[1]
					tok := cond.Def.Token
					if lhs == varID {
						if k, ok := constantInt64ValueIR(fn.Value(rhs)); ok {
							switch {
							case taken && (tok == token.GEQ || tok == token.EQL), !taken && tok == token.LSS:
								record(k)
							case taken && tok == token.GTR, !taken && tok == token.LEQ:
								record(k + 1)
							}
						}
					} else if rhs == varID {
						if k, ok := constantInt64ValueIR(fn.Value(lhs)); ok {
							switch {
							case taken && (tok == token.LEQ || tok == token.EQL), !taken && tok == token.GTR:
								record(k)
							case taken && tok == token.LSS, !taken && tok == token.GEQ:
								record(k + 1)
							}
						}
					}
				}
			}
		}
		cur = dom
	}
	return best, found
}

// isCountdownFromLenMinusOneIR recognizes Rule B2/B4 countdown cursors such as
// strings.TrimSpace's `hi := len(s) - 1; for hi >= 0; hi--`, where hi <= len(s)-1
// holds on every iteration.
func isCountdownFromLenMinusOneIR(fn *FunctionIR, baseID, idxID ValueID) bool {
	val := fn.Value(idxID)
	if val == nil || val.Def == nil {
		return false
	}
	// Direct `len(base) - 1`.
	if val.Def.Operation == IROpBinOp && val.Def.Token == token.SUB && len(val.Def.Args) == 2 {
		if isLenOfStringIR(fn, val.Def.Args[0], baseID) {
			if c, ok := constantInt64ValueIR(fn.Value(val.Def.Args[1])); ok && c >= 1 {
				return true
			}
		}
		return false
	}
	if val.Def.Operation != IROpPhi || len(val.Def.PhiEdges) < 2 {
		return false
	}
	hasInit := false
	for _, edge := range val.Def.PhiEdges {
		ev := fn.Value(edge.Value)
		if ev == nil || ev.Def == nil {
			return false
		}
		if ev.Def.Operation == IROpBinOp && ev.Def.Token == token.SUB && len(ev.Def.Args) == 2 {
			if isLenOfStringIR(fn, ev.Def.Args[0], baseID) {
				if c, ok := constantInt64ValueIR(fn.Value(ev.Def.Args[1])); ok && c >= 1 {
					hasInit = true
					continue
				}
			}
			if ev.Def.Args[0] == idxID {
				if c, ok := constantInt64ValueIR(fn.Value(ev.Def.Args[1])); ok && c >= 1 {
					continue
				}
			}
		}
		return false
	}
	return hasInit
}

// dominatingStringIndexStrictLessLenIR implements Rule B4: proves idxID < len(base)
// (so idxID + 1 <= len(base)) from:
//   - dominating `idxID < len(base)` or `!(idxID >= len(base))`
//   - dominating `idxID != len(base)` or `!(idxID == len(base))` (e.g. io/fs.ValidPath)
//   - dominating `idxID + 1 < len(base)` or `!(idxID + 1 >= len(base))` (e.g. net/http.ParseHTTPVersion)
//   - countdown loop `hi := len(s) - 1; for hi >= 0; hi--` (e.g. strings.TrimSpace)
func dominatingStringIndexStrictLessLenIR(fn *FunctionIR, inst *InstructionIR, baseID, idxID ValueID) bool {
	if fn == nil || inst == nil || inst.Block == nil || baseID == NoValue || idxID == NoValue {
		return false
	}
	if isCountdownFromLenMinusOneIR(fn, baseID, idxID) {
		return true
	}
	isIdxOrIdxPlusK := func(id ValueID) (isPlus bool, ok bool) {
		if id == idxID {
			return false, true
		}
		v := fn.Value(id)
		if v != nil && v.Def != nil && v.Def.Operation == IROpBinOp && v.Def.Token == token.ADD && len(v.Def.Args) == 2 {
			if v.Def.Args[0] == idxID {
				if c, ok := constantInt64ValueIR(fn.Value(v.Def.Args[1])); ok && c >= 1 {
					return true, true
				}
			}
			if v.Def.Args[1] == idxID {
				if c, ok := constantInt64ValueIR(fn.Value(v.Def.Args[0])); ok && c >= 1 {
					return true, true
				}
			}
		}
		return false, false
	}
	cur := inst.Block
	for cur != nil && cur.Idom != nil {
		dom := cur.Idom
		if len(cur.Predecessors) == 1 && cur.Predecessors[0] == dom && len(dom.Instructions) > 0 {
			term := dom.Instructions[len(dom.Instructions)-1]
			if term.Operation == IROpIf && len(term.Args) == 1 && len(term.Targets) == 2 && term.Targets[0] != term.Targets[1] {
				taken := term.Targets[0] == cur
				if !taken && term.Targets[1] != cur {
					cur = dom
					continue
				}
				cond := fn.Value(term.Args[0])
				if cond != nil && cond.Def != nil && cond.Def.Operation == IROpBinOp && len(cond.Def.Args) == 2 {
					lhs, rhs := cond.Def.Args[0], cond.Def.Args[1]
					tok := cond.Def.Token
					if isPlus, ok := isIdxOrIdxPlusK(lhs); ok && isLenOfStringIR(fn, rhs, baseID) {
						switch {
						case taken && tok == token.LSS, !taken && tok == token.GEQ:
							return true
						case isPlus && (taken && tok == token.LEQ || !taken && tok == token.GTR):
							return true
						case !isPlus && (taken && tok == token.NEQ || !taken && tok == token.EQL):
							return true
						}
					} else if isPlus, ok := isIdxOrIdxPlusK(rhs); ok && isLenOfStringIR(fn, lhs, baseID) {
						switch {
						case taken && tok == token.GTR, !taken && tok == token.LEQ:
							return true
						case isPlus && (taken && tok == token.GEQ || !taken && tok == token.LSS):
							return true
						case !isPlus && (taken && tok == token.NEQ || !taken && tok == token.EQL):
							return true
						}
					}
				}
			}
		}
		cur = dom
	}
	return false
}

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
				collectPureArrayReads := func(targetAlloc *InstructionIR, skipStore *InstructionIR) bool {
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
	addrVal := b.irFunction.Value(address.ID)
	if addrVal == nil || len(addrVal.Users) == 0 {
		return localRodataArray{}, false
	}
	for _, user := range addrVal.Users {
		if user == nil || user.Operation != IROpUnOp || user.Token != token.MUL ||
			len(user.Args) != 1 || user.Args[0] != address.ID {
			return localRodataArray{}, false
		}
	}
	return localRodataArray{
		offset:   uint32(loc.Offset),
		length:   arrType.Len(),
		stride:   int64(elemSize),
		elemType: arrType.Elem(),
	}, true
}

// rodataStructPtrGlobalForValueIR returns the global and metadata when val is a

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
	for i := 1; i < len(lengths); i++ {
		for j := i; j > 0 && lengths[j] < lengths[j-1]; j-- {
			lengths[j], lengths[j-1] = lengths[j-1], lengths[j]
		}
	}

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
				b.emit(asm.Instruction{
					OpCode:   asm.LoadImmOp(asm.DWord),
					Dst:      asm.R0,
					Src:      asm.PseudoMapValue,
					Constant: entry.StrOffset,
				}.WithReference(".rodata"))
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

// rodataSliceFieldAllNonZeroIR reports whether every element of an immutable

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
	if !ok {
		return localRodataArray{}, false
	}
	addrVal := b.irFunction.Value(address.ID)
	if addrVal == nil || len(addrVal.Users) == 0 {
		return localRodataArray{}, false
	}
	for _, u := range addrVal.Users {
		if u == nil || u.Operation != IROpUnOp || u.Token != token.MUL || len(u.Args) != 1 || u.Args[0] != address.ID {
			return localRodataArray{}, false
		}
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
	b.emit(
		asm.Instruction{
			OpCode:   asm.LoadImmOp(asm.DWord),
			Dst:      rPtr,
			Src:      asm.PseudoMapValue,
			Constant: info.Offset,
		}.WithReference(".rodata"),
		asm.Add.Reg(rPtr, rIdx),
	)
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
		if rng.Min != nil && rng.Max != nil && rng.Min.Sign() >= 0 && rng.Max.IsInt64() && rng.Max.Int64() < length {
			return true
		}
	}
	return false
}

// lowerRodataTableLoadIR lowers a lookup into a frozen .rodata table using
// BPF_PSEUDO_MAP_VALUE with consecutive LD_IMM64 + ADD64_REG + LDX so Linux
// 5.15+ verifiers prove bounded map-value dereferences in O(1) instructions.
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
		b.emit(
			asm.Instruction{
				OpCode:   asm.LoadImmOp(asm.DWord),
				Dst:      asm.R1,
				Src:      asm.PseudoMapValue,
				Constant: int64(tableOffset) + constIdx*stride,
			}.WithReference(".rodata"),
			asm.LoadMem(asm.R0, asm.R1, 0, loadSize),
		)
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
		b.emit(
			asm.Instruction{
				OpCode:   asm.LoadImmOp(asm.DWord),
				Dst:      asm.R1,
				Src:      asm.PseudoMapValue,
				Constant: int64(tableOffset),
			}.WithReference(".rodata"),
			asm.Add.Reg(asm.R1, asm.R2),
			asm.LoadMem(asm.R0, asm.R1, 0, loadSize),
		)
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
	b.emit(
		asm.Instruction{
			OpCode:   asm.LoadImmOp(asm.DWord),
			Dst:      asm.R1,
			Src:      asm.PseudoMapValue,
			Constant: int64(tableOffset),
		}.WithReference(".rodata"),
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
		offset, err := rodata.Intern(1, []byte(literal))
		if err != nil {
			return nil, err
		}
		offsets[literal] = offset
	}
	return offsets, nil
}


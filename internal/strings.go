// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package internal

import (
	"fmt"
	"go/constant"
	"go/token"
	"go/types"
	"math"
	"math/big"

	"github.com/cilium/ebpf/asm"
)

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
		b.emit(asm.LoadImm(register, entry.length, asm.DWord))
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
	if value == nil || value.ID == NoValue || seen[value] || !isStringType(value.Type) {
		return 0, false
	}
	seen[value] = true
	defer delete(seen, value)

	if analysis != nil && analysis.globals != nil {
		if _, entry, ok := RodataStringGlobalForValueIR(value.Function, value, analysis.globals); ok {
			return entry.length, true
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
		maximum, ok := analysis.parameterStringBoundsIR[value.ID]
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
			left, leftOK := boundedStringLengthWithParamsIR(arg(0), analysis, paramBounds, seen)
			right, rightOK := boundedStringLengthWithParamsIR(arg(1), analysis, paramBounds, seen)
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
							nRange := analysis.rangeBeforeIR(instruction, call.Args[1])
							if nRange.max != nil && nRange.max.IsInt64() && nRange.max.Sign() >= 0 && nRange.max.Int64() < maxLen {
								maxLen = nRange.max.Int64()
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
					length, ok := boundedStringLengthWithParamsIR(value.Function.Value(id), analysis, paramBounds, seen)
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
				return boundedCallResultStringLengthIR(call.StaticCallee, 0, call.Args, value.Function, analysis, paramBounds, seen)
			}
		case IROpExtract:
			if instruction.FieldIdx < 0 || len(instruction.Args) == 0 {
				return 0, false
			}
			tuple := value.Function.Value(instruction.Args[0])
			if tuple == nil || tuple.Def == nil || tuple.Def.Operation != IROpCall || tuple.Def.Call == nil {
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
			return boundedCallResultStringLengthIR(callee, instruction.FieldIdx, call.Args, value.Function, analysis, paramBounds, seen)
		case IROpSlice:
			maximum, ok := boundedStringLengthWithParamsIR(arg(0), analysis, paramBounds, seen)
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
				length, ok := boundedStringLengthWithParamsIR(ev, analysis, paramBounds, seen)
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

func boundedCallResultStringLengthIR(callee *FunctionIR, resultIndex int, arguments []ValueID, caller *FunctionIR, analysis *functionAnalysis, paramBounds map[*ValueIR]int64, seen map[*ValueIR]bool) (int64, bool) {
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
				length, ok = boundedStringLengthWithParamsIR(caller.Value(arguments[index]), analysis, paramBounds, seen)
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
		length, bounded := boundedStringLengthWithParamsIR(callee.Value(returned.Args[resultIndex]), nil, calleeParamBounds, seen)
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
	if object == nil || signature == nil || signature.Recv() == nil || object.Pkg() == nil || object.Pkg().Path() != analysis.packagePath {
		return false
	}
	receiver := types.Unalias(signature.Recv().Type())
	if name == "Bytes" {
		return isContextType(receiver, analysis.packagePath, "Comm")
	}
	named, ok := receiver.(*types.Named)
	return name == "String" && ok && named.Obj().Name() == "Comm" && named.Obj().Pkg() != nil && named.Obj().Pkg().Path() == analysis.packagePath
}

func (call *CallCommonIR) Signature() *types.Signature {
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

func (call *CallCommonIR) ExternalFunction() *ExternalFunc {
	if call == nil {
		return nil
	}
	if call.StaticExt != nil {
		return call.StaticExt
	}
	return externalFunctionFromIR(call.StaticCallee)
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
	if value == nil || seen[value] || !isStringType(value.Type) {
		return false
	}
	seen[value] = true
	defer delete(seen, value)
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
		return source != nil && isStringType(source.Type) && stringHasSafeReturnLifetime(source, seen)
	case IROpPhi:
		if len(value.Def.PhiEdges) == 0 {
			return false
		}
		for _, edge := range value.Def.PhiEdges {
			if edge.Value == value.ID {
				continue
			}
			if !stringHasSafeReturnLifetime(value.Function.Value(edge.Value), seen) {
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
		if state, ok := analysis.stateBeforeIR[slice]; ok {
			if _, ok := rangeIndexInductionRangeIR(fn, slice, base.ID, slice.Args[1], analysis, state); ok {
				return true
			}
		}
	}

	var state flowStateIR
	hasState := false
	if analysis != nil {
		state, hasState = analysis.stateBeforeIR[slice]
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
			return analysis.rangeBeforeIR(slice, id)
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
		if r.min != nil && r.min.Sign() >= 0 {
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
		if hasExactBaseLen && r.max != nil && r.max.IsInt64() && r.max.Int64() <= exactBaseLen {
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
	if value == nil || value.ID == NoValue || seen[value] {
		return 0, false
	}
	if value.IsNil() {
		if _, ok := types.Unalias(value.Type).Underlying().(*types.Slice); ok {
			return 0, true
		}
	}
	seen[value] = true
	defer delete(seen, value)
	if value.Kind == ValParam && paramBounds != nil {
		if maximum, ok := paramBounds[value]; ok {
			return maximum, true
		}
	}
	if analysis != nil {
		if _, info, isROSlice := rodataSliceGlobalForValueIR(value.Function, value, analysis.globals); isROSlice {
			return info.length, true
		}
	}
	if layout, ok := staticSliceLayoutOfIR(value.Function, value, make(map[ValueID]bool)); ok {
		return layout.length, true
	}
	if paramBounds != nil && value.Kind == ValInstr && value.Def != nil && value.Function != nil {
		switch value.Def.Operation {
		case IROpSlice:
			if len(value.Def.Args) > 0 {
				if maximum, ok := boundedSliceLengthWithParamsIR(value.Function.Value(value.Def.Args[0]), analysis, paramBounds, seen); ok {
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
					edgeMax, ok := boundedSliceLengthWithParamsIR(ev, analysis, paramBounds, seen)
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
			if proof, ok := analysis.parameterSliceProofsIR[value]; ok && proof.length.max.IsInt64() && proof.length.max.Sign() >= 0 {
				return proof.length.max.Int64(), true
			}
		}
		return 0, false
	}
	instruction := value.Def
	if instruction.Operation == IROpMakeSlice {
		if maximum, ok := analysis.makeSliceBoundsIR[instruction]; ok {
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
	if proof, ok := analysis.dynamicSliceBoundsIR[instruction]; ok && proof.length.max.IsInt64() && proof.length.max.Sign() >= 0 {
		return proof.length.max.Int64(), true
	}
	if proof, ok := analysis.dynamicPhiSlicesIR[instruction]; ok && proof.length.max.IsInt64() && proof.length.max.Sign() >= 0 {
		return proof.length.max.Int64(), true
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
			edgeMax, ok := boundedSliceLengthWithParamsIR(ev, analysis, paramBounds, seen)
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
			_, ok := analysis.parameterSliceProofsIR[value]
			return ok
		}
		return false
	}
	instruction := value.Def
	switch instruction.Operation {
	case IROpMakeSlice:
		_, ok := analysis.makeSliceBoundsIR[instruction]
		return ok
	case IROpSlice:
		_, ok := analysis.dynamicSliceBoundsIR[instruction]
		return ok
	case IROpCall:
		if instruction.Call == nil {
			return false
		}
		if _, ok := analysis.dynamicAppendBoundsIR[instruction]; ok {
			return true
		}
		if isCommCallIR(instruction.Call.StaticCallee, instruction.Call.StaticExt, analysis) {
			return true
		}
		return false
	case IROpPhi:
		_, ok := analysis.dynamicPhiSlicesIR[instruction]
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

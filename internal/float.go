// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package internal

import (
	"fmt"
	"go/token"
	"go/types"

	"github.com/cilium/ebpf/asm"
)

// ieee754Spec parameterizes IEEE-754 binary32 and binary64 lowering.
type ieee754Spec struct {
	bits     int
	expBits  uint8
	fracBits uint8
	expBias  uint64
	signMask uint64
	expMask  uint64
	fracMask uint64
	absMask  uint64
	size     asm.Size
}

var (
	ieee754Binary32 = ieee754Spec{
		bits: 32, expBits: 8, fracBits: 23, expBias: 127,
		signMask: 1 << 31, expMask: 0x7f800000, fracMask: 0x007fffff, absMask: 0x7fffffff,
		size: asm.Word,
	}
	ieee754Binary64 = ieee754Spec{
		bits: 64, expBits: 11, fracBits: 52, expBias: 1023,
		signMask: 1 << 63, expMask: 0x7ff0000000000000, fracMask: 0x000fffffffffffff, absMask: 0x7fffffffffffffff,
		size: asm.DWord,
	}
)

func ieee754SpecForWidth(width int) (ieee754Spec, bool) {
	switch width {
	case 32:
		return ieee754Binary32, true
	case 64:
		return ieee754Binary64, true
	default:
		return ieee754Spec{}, false
	}
}

// lowerFloatComparison implements IEEE ordered comparison using the raw
// binary32 or binary64 representation. eBPF has no floating-point ALU, so the
// comparison maps non-NaN values to monotonically ordered unsigned integers.
// NaNs and the two encodings of zero need explicit handling.
func (b *backend) lowerFloatComparison(operation *InstructionIR) error {
	if operation == nil || len(operation.Args) != 2 || !isFloat(b.irOperandType(operation, 0)) ||
		!isFloat(b.irOperandType(operation, 1)) || !isComparison(operation.Token) {
		return FormatError("software floating-point comparison requires two float operands")
	}
	if err := b.emitFloatComparisonIR(b.irValue(operation.ID), "comparison", operation.Args[0], operation.Args[1], operation.Token); err != nil {
		return err
	}
	return b.storeSoftFloatResultIR(operation, asm.R0)
}

func (b *backend) emitFloatComparisonIR(reference *ValueIR, suffix string, left, right ValueID, operator token.Token) error {
	leftValue, rightValue := b.irValue(left), b.irValue(right)
	if reference == nil || leftValue == nil || rightValue == nil || !isFloat(leftValue.Type) || !isFloat(rightValue.Type) || !isComparison(operator) {
		return FormatError("software floating-point comparison requires two float operands")
	}
	width := scalarWidth(leftValue.Type)
	spec, ok := ieee754SpecForWidth(width)
	if !ok {
		return FormatError("software floating-point comparison does not support %d-bit values", width)
	}
	if !sameType(leftValue.Type, rightValue.Type) {
		return FormatError("software floating-point comparison requires identical operand types")
	}

	signMask := spec.signMask
	exponentMask := spec.expMask
	fractionMask := spec.fracMask
	absoluteMask := spec.absMask

	label := func(name string) string {
		return fmt.Sprintf("%s_v%s_float_%s_%s", b.functionSym, reference.Name, suffix, name)
	}
	unordered := label("unordered")
	notLeftNaN := label("not_left_nan")
	notRightNaN := label("not_right_nan")
	notBothZero := label("not_both_zero")
	leftPositive := label("left_positive")
	leftKeyReady := label("left_key_ready")
	rightPositive := label("right_positive")
	rightKeyReady := label("right_key_ready")
	trueResult := label("true")
	falseResult := label("false")
	done := label("done")

	if err := b.loadIR(left, asm.R0); err != nil {
		return err
	}
	if err := b.loadIR(right, asm.R1); err != nil {
		return err
	}
	if width == 32 {
		b.emit(asm.Mov.Reg32(asm.R0, asm.R0), asm.Mov.Reg32(asm.R1, asm.R1))
	}

	// A NaN has an all-one exponent and a nonzero fraction. Any ordered
	// comparison with a NaN is false; != is the only true relation.
	b.emit(asm.Mov.Reg(asm.R2, asm.R0), asm.LoadImm(asm.R3, int64(exponentMask), asm.DWord), asm.And.Reg(asm.R2, asm.R3), asm.JNE.Reg(asm.R2, asm.R3, notLeftNaN))
	b.loadFloatMask(asm.R4, fractionMask, width)
	b.emit(asm.Mov.Reg(asm.R2, asm.R0), asm.And.Reg(asm.R2, asm.R4), asm.JNE.Imm(asm.R2, 0, unordered))
	b.mark(notLeftNaN)
	b.emit(asm.Mov.Reg(asm.R2, asm.R1), asm.LoadImm(asm.R3, int64(exponentMask), asm.DWord), asm.And.Reg(asm.R2, asm.R3), asm.JNE.Reg(asm.R2, asm.R3, notRightNaN))
	b.loadFloatMask(asm.R4, fractionMask, width)
	b.emit(asm.Mov.Reg(asm.R2, asm.R1), asm.And.Reg(asm.R2, asm.R4), asm.JNE.Imm(asm.R2, 0, unordered))
	b.mark(notRightNaN)

	// -0 and +0 compare equal. Handle this before constructing order keys,
	// where they otherwise occupy adjacent values.
	b.loadFloatMask(asm.R4, absoluteMask, width)
	b.emit(asm.Mov.Reg(asm.R2, asm.R0), asm.And.Reg(asm.R2, asm.R4), asm.JNE.Imm(asm.R2, 0, notBothZero))
	b.emit(asm.Mov.Reg(asm.R3, asm.R1), asm.And.Reg(asm.R3, asm.R4), asm.JNE.Imm(asm.R3, 0, notBothZero))
	if floatRelationForEqualValues(operator) {
		b.emit(asm.Ja.Label(trueResult))
	} else {
		b.emit(asm.Ja.Label(falseResult))
	}
	b.mark(notBothZero)

	// Reversing negative encodings and flipping positive sign bits creates
	// keys that preserve IEEE order under unsigned comparison.
	b.emit(asm.Mov.Reg(asm.R2, asm.R0), asm.Mov.Reg(asm.R4, asm.R0))
	b.loadFloatMask(asm.R5, signMask, width)
	b.emit(asm.And.Reg(asm.R4, asm.R5), asm.JEq.Imm(asm.R4, 0, leftPositive))
	if width == 32 {
		b.emit(asm.Xor.Imm32(asm.R2, -1), asm.Ja.Label(leftKeyReady))
	} else {
		b.emit(asm.Xor.Imm(asm.R2, -1), asm.Ja.Label(leftKeyReady))
	}
	b.mark(leftPositive)
	b.emit(asm.Xor.Reg(asm.R2, asm.R5), asm.Ja.Label(leftKeyReady))
	b.mark(leftKeyReady)

	b.emit(asm.Mov.Reg(asm.R3, asm.R1), asm.Mov.Reg(asm.R4, asm.R1), asm.And.Reg(asm.R4, asm.R5), asm.JEq.Imm(asm.R4, 0, rightPositive))
	if width == 32 {
		b.emit(asm.Xor.Imm32(asm.R3, -1), asm.Ja.Label(rightKeyReady))
	} else {
		b.emit(asm.Xor.Imm(asm.R3, -1), asm.Ja.Label(rightKeyReady))
	}
	b.mark(rightPositive)
	b.emit(asm.Xor.Reg(asm.R3, asm.R5), asm.Ja.Label(rightKeyReady))
	b.mark(rightKeyReady)

	jump, ok := comparisonJump(operator, false)
	if !ok {
		return FormatError("unsupported software floating-point relation %s", operator)
	}
	if width == 32 {
		b.emit(jump.Reg32(asm.R2, asm.R3, trueResult))
	} else {
		b.emit(jump.Reg(asm.R2, asm.R3, trueResult))
	}
	b.emit(asm.Ja.Label(falseResult))
	b.mark(unordered)
	if operator == token.NEQ {
		b.emit(asm.Ja.Label(trueResult))
	} else {
		b.emit(asm.Ja.Label(falseResult))
	}
	b.mark(trueResult)
	b.emit(asm.Mov.Imm(asm.R0, 1), asm.Ja.Label(done))
	b.mark(falseResult)
	b.emit(asm.Mov.Imm(asm.R0, 0))
	b.mark(done)
	return nil
}

func (b *backend) loadFloatMask(register asm.Register, mask uint64, width int) {
	if width == 32 {
		b.emit(asm.Mov.Imm32(register, int32(uint32(mask))))
		return
	}
	b.emit(asm.LoadImm(register, int64(mask), asm.DWord))
}

func floatRelationForEqualValues(operator token.Token) bool {
	switch operator {
	case token.EQL, token.LEQ, token.GEQ:
		return true
	default:
		return false
	}
}

type floatConvertScratch struct {
	raw, sign, exponent, fraction int16
	significand, shift, rounded   int16
	remainder                     int16
}

func (b *backend) allocateFloatConvertScratch() (*floatConvertScratch, error) {
	if b.floatConvertScratch != nil {
		return b.floatConvertScratch, nil
	}
	scratch := new(floatConvertScratch)
	for _, offset := range []*int16{
		&scratch.raw, &scratch.sign, &scratch.exponent, &scratch.fraction,
		&scratch.significand, &scratch.shift, &scratch.rounded, &scratch.remainder,
	} {
		allocated, err := b.allocateAligned(8, 8)
		if err != nil {
			return nil, err
		}
		*offset = allocated
	}
	b.floatConvertScratch = scratch
	return scratch, nil
}

func (b *backend) lowerFloatWidthConversion(register asm.Register, from, to int) error {
	if from == to {
		return nil
	}
	scratch, err := b.allocateFloatConvertScratch()
	if err != nil {
		return err
	}
	switch {
	case from == 32 && to == 64:
		return b.emitFloat32To64(register, scratch)
	case from == 64 && to == 32:
		return b.emitFloat64To32(register, scratch)
	default:
		return FormatError("software floating-point conversion does not support %d-bit to %d-bit", from, to)
	}
}

func (b *backend) emitFloat32To64(register asm.Register, scratch *floatConvertScratch) error {
	b.emit(asm.StoreMem(asm.R10, scratch.raw, register, asm.DWord),
		asm.LoadMem(asm.R0, asm.R10, scratch.raw, asm.DWord), asm.And.Imm32(asm.R0, -1<<31), asm.LSh.Imm(asm.R0, 32),
		asm.StoreMem(asm.R10, scratch.sign, asm.R0, asm.DWord),
		asm.LoadMem(asm.R0, asm.R10, scratch.raw, asm.DWord), asm.RSh.Imm(asm.R0, 23), asm.And.Imm(asm.R0, 0xff),
		asm.StoreMem(asm.R10, scratch.exponent, asm.R0, asm.DWord),
		asm.LoadMem(asm.R0, asm.R10, scratch.raw, asm.DWord), asm.And.Imm32(asm.R0, 0x7fffff),
		asm.StoreMem(asm.R10, scratch.fraction, asm.R0, asm.DWord))

	// Normalize a binary32 subnormal with a fixed SWAR population count. The
	// following masks select normal, subnormal, zero, and special encodings
	// without control-flow forks, keeping verifier state growth bounded.
	b.emit(asm.LoadMem(asm.R0, asm.R10, scratch.fraction, asm.DWord),
		asm.Mov.Reg(asm.R1, asm.R0), asm.RSh.Imm(asm.R1, 1), asm.Or.Reg(asm.R0, asm.R1),
		asm.Mov.Reg(asm.R1, asm.R0), asm.RSh.Imm(asm.R1, 2), asm.Or.Reg(asm.R0, asm.R1),
		asm.Mov.Reg(asm.R1, asm.R0), asm.RSh.Imm(asm.R1, 4), asm.Or.Reg(asm.R0, asm.R1),
		asm.Mov.Reg(asm.R1, asm.R0), asm.RSh.Imm(asm.R1, 8), asm.Or.Reg(asm.R0, asm.R1),
		asm.Mov.Reg(asm.R1, asm.R0), asm.RSh.Imm(asm.R1, 16), asm.Or.Reg(asm.R0, asm.R1),
		asm.Mov.Reg(asm.R1, asm.R0), asm.RSh.Imm(asm.R1, 1), asm.And.Imm(asm.R1, 0x55555555),
		asm.Sub.Reg(asm.R0, asm.R1),
		asm.Mov.Reg(asm.R1, asm.R0), asm.And.Imm(asm.R1, 0x33333333),
		asm.Mov.Reg(asm.R2, asm.R0), asm.RSh.Imm(asm.R2, 2), asm.And.Imm(asm.R2, 0x33333333),
		asm.Add.Reg(asm.R1, asm.R2),
		asm.Mov.Reg(asm.R0, asm.R1), asm.Mov.Reg(asm.R2, asm.R1), asm.RSh.Imm(asm.R2, 4),
		asm.Add.Reg(asm.R0, asm.R2), asm.And.Imm(asm.R0, 0x0f0f0f0f),
		asm.Mul.Imm(asm.R0, 0x01010101), asm.Mov.Reg32(asm.R0, asm.R0), asm.RSh.Imm(asm.R0, 24),
		asm.Mov.Imm(asm.R1, 24), asm.Sub.Reg(asm.R1, asm.R0),
		asm.StoreMem(asm.R10, scratch.shift, asm.R1, asm.DWord),
		asm.LoadMem(asm.R0, asm.R10, scratch.fraction, asm.DWord), asm.LSh.Reg(asm.R0, asm.R1),
		asm.And.Imm(asm.R0, 0x7fffff), asm.StoreMem(asm.R10, scratch.rounded, asm.R0, asm.DWord),
		asm.Mov.Imm(asm.R1, 897), asm.LoadMem(asm.R2, asm.R10, scratch.shift, asm.DWord),
		asm.Sub.Reg(asm.R1, asm.R2), asm.StoreMem(asm.R10, scratch.significand, asm.R1, asm.DWord))

	// The subnormal fraction is used only when the encoded exponent is zero;
	// normal values and NaNs keep the original fraction unchanged.
	b.emit(asm.LoadMem(asm.R0, asm.R10, scratch.exponent, asm.DWord))
	b.emitIsZero64(asm.R0, asm.R1, asm.R2)
	b.emit(asm.StoreMem(asm.R10, scratch.remainder, asm.R1, asm.DWord),
		asm.Mov.Imm(asm.R2, 0), asm.Sub.Reg(asm.R2, asm.R1),
		asm.Mov.Imm(asm.R3, -1), asm.Xor.Reg(asm.R3, asm.R2),
		asm.LoadMem(asm.R0, asm.R10, scratch.fraction, asm.DWord), asm.And.Reg(asm.R0, asm.R3),
		asm.LoadMem(asm.R3, asm.R10, scratch.rounded, asm.DWord), asm.And.Reg(asm.R3, asm.R2),
		asm.Or.Reg(asm.R0, asm.R3), asm.StoreMem(asm.R10, scratch.rounded, asm.R0, asm.DWord))

	// Select the normal exponent only for finite normal values.
	b.emit(asm.LoadMem(asm.R0, asm.R10, scratch.exponent, asm.DWord), asm.Xor.Imm(asm.R0, 0xff))
	b.emitIsZero64(asm.R0, asm.R1, asm.R2)
	b.emit(asm.StoreMem(asm.R10, scratch.raw, asm.R1, asm.DWord),
		asm.LoadMem(asm.R0, asm.R10, scratch.remainder, asm.DWord),
		asm.Mov.Imm(asm.R2, 1), asm.Sub.Reg(asm.R2, asm.R0),
		asm.LoadMem(asm.R3, asm.R10, scratch.raw, asm.DWord), asm.Sub.Reg(asm.R2, asm.R3),
		asm.Mov.Imm(asm.R3, 0), asm.Sub.Reg(asm.R3, asm.R2),
		asm.LoadMem(asm.R0, asm.R10, scratch.exponent, asm.DWord), asm.Add.Imm(asm.R0, 896),
		asm.And.Reg(asm.R0, asm.R3), asm.StoreMem(asm.R10, scratch.exponent, asm.R0, asm.DWord))

	// A zero encoding is a subnormal only when its fraction is nonzero. A
	// zero fraction must stay signed zero rather than receiving a subnormal
	// exponent from the fixed normalization path.
	b.emit(asm.LoadMem(asm.R0, asm.R10, scratch.fraction, asm.DWord))
	b.emitIsZero64(asm.R0, asm.R1, asm.R2)
	b.emit(asm.Mov.Imm(asm.R2, 1), asm.Sub.Reg(asm.R2, asm.R1),
		asm.LoadMem(asm.R0, asm.R10, scratch.remainder, asm.DWord), asm.And.Reg(asm.R0, asm.R2),
		asm.StoreMem(asm.R10, scratch.shift, asm.R0, asm.DWord),
		asm.Mov.Imm(asm.R1, 0), asm.Sub.Reg(asm.R1, asm.R0),
		asm.LoadMem(asm.R0, asm.R10, scratch.significand, asm.DWord), asm.And.Reg(asm.R0, asm.R1),
		asm.LoadMem(asm.R2, asm.R10, scratch.exponent, asm.DWord), asm.Or.Reg(asm.R2, asm.R0),
		asm.StoreMem(asm.R10, scratch.significand, asm.R2, asm.DWord))

	// Exponent 0xff maps to binary64's all-ones exponent. Its fraction is
	// already in the correctly aligned position in scratch.rounded.
	b.emit(asm.LoadMem(asm.R0, asm.R10, scratch.raw, asm.DWord),
		asm.Mov.Imm(asm.R1, 0), asm.Sub.Reg(asm.R1, asm.R0),
		asm.LoadImm(asm.R2, 0x7ff, asm.DWord), asm.And.Reg(asm.R2, asm.R1),
		asm.LoadMem(asm.R0, asm.R10, scratch.significand, asm.DWord), asm.Or.Reg(asm.R0, asm.R2),
		asm.LSh.Imm(asm.R0, 52), asm.LoadMem(asm.R1, asm.R10, scratch.rounded, asm.DWord),
		asm.LSh.Imm(asm.R1, 29), asm.Or.Reg(asm.R0, asm.R1),
		asm.LoadMem(asm.R1, asm.R10, scratch.sign, asm.DWord), asm.Or.Reg(asm.R0, asm.R1))
	if register != asm.R0 {
		b.emit(asm.Mov.Reg(register, asm.R0))
	}
	return nil
}

func (b *backend) emitFloat64To32(register asm.Register, scratch *floatConvertScratch) error {
	core := b.newLabel("float64_to32_core")
	overflow := b.newLabel("float64_to32_overflow")
	done := b.newLabel("float64_to32_done")
	b.emit(asm.StoreMem(asm.R10, scratch.raw, register, asm.DWord))
	b.emit(asm.LoadMem(asm.R0, asm.R10, scratch.raw, asm.DWord), asm.RSh.Imm(asm.R0, 32),
		asm.Mov.Reg32(asm.R0, asm.R0), asm.And.Imm32(asm.R0, -1<<31),
		asm.StoreMem(asm.R10, scratch.sign, asm.R0, asm.DWord))
	b.emit(asm.LoadMem(asm.R0, asm.R10, scratch.raw, asm.DWord), asm.RSh.Imm(asm.R0, 52),
		asm.And.Imm(asm.R0, 0x7ff), asm.StoreMem(asm.R10, scratch.exponent, asm.R0, asm.DWord))
	b.emit(asm.LoadMem(asm.R0, asm.R10, scratch.raw, asm.DWord), asm.LoadImm(asm.R1, 0x000fffffffffffff, asm.DWord),
		asm.And.Reg(asm.R0, asm.R1), asm.StoreMem(asm.R10, scratch.fraction, asm.R0, asm.DWord),
		asm.LoadImm(asm.R1, 1<<52, asm.DWord), asm.Or.Reg(asm.R0, asm.R1),
		asm.StoreMem(asm.R10, scratch.significand, asm.R0, asm.DWord))
	b.emit(asm.LoadMem(asm.R0, asm.R10, scratch.exponent, asm.DWord),
		asm.JEq.Imm(asm.R0, 0x7ff, core), asm.JGT.Imm(asm.R0, 1150, overflow))
	b.mark(core)

	// Clamp the subnormal right shift to 54. Values below the halfway point for
	// the smallest float32 subnormal then round to zero without an underflow
	// branch. The sign masks are ordinary integer ALU operations.
	b.emit(asm.Mov.Imm(asm.R0, 897), asm.LoadMem(asm.R1, asm.R10, scratch.exponent, asm.DWord),
		asm.Sub.Reg(asm.R0, asm.R1), asm.Mov.Reg(asm.R2, asm.R0), asm.ArSh.Imm(asm.R2, 63),
		asm.Mov.Imm(asm.R3, -1), asm.Xor.Reg(asm.R3, asm.R2), asm.And.Reg(asm.R0, asm.R3),
		asm.Mov.Reg(asm.R2, asm.R0), asm.Sub.Imm(asm.R2, 25), asm.ArSh.Imm(asm.R2, 63),
		asm.Mov.Imm(asm.R3, -1), asm.Xor.Reg(asm.R3, asm.R2),
		asm.And.Reg(asm.R0, asm.R2), asm.Mov.Imm(asm.R4, 25), asm.And.Reg(asm.R4, asm.R3),
		asm.Or.Reg(asm.R0, asm.R4), asm.Add.Imm(asm.R0, 29),
		asm.StoreMem(asm.R10, scratch.shift, asm.R0, asm.DWord))
	b.emit(asm.Mov.Imm(asm.R0, 1), asm.LoadMem(asm.R1, asm.R10, scratch.shift, asm.DWord),
		asm.LSh.Reg(asm.R0, asm.R1), asm.Mov.Reg(asm.R2, asm.R0), asm.Sub.Imm(asm.R2, 1),
		asm.LoadMem(asm.R3, asm.R10, scratch.significand, asm.DWord), asm.And.Reg(asm.R3, asm.R2),
		asm.StoreMem(asm.R10, scratch.remainder, asm.R3, asm.DWord),
		asm.Mov.Imm(asm.R2, 1), asm.Sub.Imm(asm.R1, 1), asm.LSh.Reg(asm.R2, asm.R1))
	b.emit(asm.LoadMem(asm.R0, asm.R10, scratch.significand, asm.DWord),
		asm.LoadMem(asm.R1, asm.R10, scratch.shift, asm.DWord), asm.RSh.Reg(asm.R0, asm.R1),
		asm.StoreMem(asm.R10, scratch.rounded, asm.R0, asm.DWord),
		asm.Mov.Reg(asm.R3, asm.R2), asm.LoadMem(asm.R4, asm.R10, scratch.remainder, asm.DWord),
		asm.Sub.Reg(asm.R3, asm.R4), asm.RSh.Imm(asm.R3, 63),
		asm.Mov.Reg(asm.R4, asm.R2), asm.LoadMem(asm.R5, asm.R10, scratch.remainder, asm.DWord),
		asm.Xor.Reg(asm.R4, asm.R5), asm.Mov.Imm(asm.R5, 0), asm.Sub.Reg(asm.R5, asm.R4),
		asm.Or.Reg(asm.R4, asm.R5), asm.RSh.Imm(asm.R4, 63),
		asm.Mov.Imm(asm.R5, 1), asm.Sub.Reg(asm.R5, asm.R4),
		asm.LoadMem(asm.R0, asm.R10, scratch.rounded, asm.DWord),
		asm.Mov.Reg(asm.R4, asm.R0), asm.And.Imm(asm.R4, 1),
		asm.And.Reg(asm.R5, asm.R4), asm.Or.Reg(asm.R3, asm.R5),
		asm.Add.Reg(asm.R0, asm.R3),
		asm.StoreMem(asm.R10, scratch.rounded, asm.R0, asm.DWord))

	// Compute the saturated output exponent and the carry produced by rounding.
	b.emit(asm.LoadMem(asm.R0, asm.R10, scratch.exponent, asm.DWord), asm.Sub.Imm(asm.R0, 896),
		asm.Mov.Reg(asm.R1, asm.R0), asm.ArSh.Imm(asm.R1, 63),
		asm.Mov.Imm(asm.R2, -1), asm.Xor.Reg(asm.R2, asm.R1), asm.And.Reg(asm.R0, asm.R2),
		asm.Mov.Reg(asm.R1, asm.R0), asm.Sub.Imm(asm.R1, 254), asm.ArSh.Imm(asm.R1, 63),
		asm.Mov.Imm(asm.R2, -1), asm.Xor.Reg(asm.R2, asm.R1),
		asm.Mov.Reg(asm.R3, asm.R0), asm.And.Reg(asm.R3, asm.R1),
		asm.Mov.Imm(asm.R4, 254), asm.And.Reg(asm.R4, asm.R2), asm.Or.Reg(asm.R3, asm.R4),
		asm.StoreMem(asm.R10, scratch.raw, asm.R3, asm.DWord))
	b.emit(asm.LoadMem(asm.R0, asm.R10, scratch.exponent, asm.DWord), asm.Sub.Imm(asm.R0, 1151),
		asm.Mov.Reg(asm.R1, asm.R0), asm.RSh.Imm(asm.R1, 63), asm.Mov.Imm(asm.R2, 1),
		asm.Sub.Reg(asm.R2, asm.R1), asm.StoreMem(asm.R10, scratch.significand, asm.R2, asm.DWord))
	b.emit(asm.LoadMem(asm.R0, asm.R10, scratch.exponent, asm.DWord), asm.Xor.Imm(asm.R0, 0x7ff),
		asm.Mov.Reg(asm.R1, asm.R0), asm.Mov.Imm(asm.R2, 0), asm.Sub.Reg(asm.R2, asm.R0),
		asm.Or.Reg(asm.R1, asm.R2), asm.RSh.Imm(asm.R1, 63), asm.Mov.Imm(asm.R2, 1),
		asm.Sub.Reg(asm.R2, asm.R1), asm.StoreMem(asm.R10, scratch.remainder, asm.R2, asm.DWord))

	b.emit(asm.LoadMem(asm.R0, asm.R10, scratch.raw, asm.DWord),
		asm.LoadMem(asm.R1, asm.R10, scratch.rounded, asm.DWord),
		asm.Mov.Reg(asm.R2, asm.R1), asm.RSh.Imm(asm.R2, 24),
		asm.LoadMem(asm.R3, asm.R10, scratch.significand, asm.DWord),
		asm.Mov.Imm(asm.R4, 0), asm.Sub.Reg(asm.R4, asm.R3),
		asm.Mov.Imm(asm.R5, -1), asm.Xor.Reg(asm.R5, asm.R4), asm.And.Reg(asm.R2, asm.R5),
		asm.Add.Reg(asm.R0, asm.R2),
		asm.Mov.Reg(asm.R4, asm.R0), asm.Mov.Imm(asm.R5, 0), asm.Sub.Reg(asm.R5, asm.R0),
		asm.Or.Reg(asm.R4, asm.R5), asm.RSh.Imm(asm.R4, 63), asm.Mov.Imm(asm.R5, 1),
		asm.Sub.Reg(asm.R5, asm.R4), asm.Mov.Reg(asm.R4, asm.R1), asm.RSh.Imm(asm.R4, 23),
		asm.And.Imm(asm.R4, 1), asm.And.Reg(asm.R4, asm.R5), asm.Add.Reg(asm.R0, asm.R4),
		asm.Add.Reg(asm.R0, asm.R3), asm.StoreMem(asm.R10, scratch.raw, asm.R0, asm.DWord))
	b.emit(asm.LoadMem(asm.R0, asm.R10, scratch.rounded, asm.DWord), asm.And.Imm(asm.R0, 0x7fffff),
		asm.LoadMem(asm.R1, asm.R10, scratch.raw, asm.DWord), asm.LSh.Imm(asm.R1, 23),
		asm.Or.Reg(asm.R0, asm.R1), asm.LoadMem(asm.R2, asm.R10, scratch.sign, asm.DWord),
		asm.Or.Reg(asm.R0, asm.R2), asm.StoreMem(asm.R10, scratch.rounded, asm.R0, asm.DWord))

	// NaN payloads are not observable Go semantics. Preserve the sign and emit
	// a quiet NaN, or preserve signed infinity, then select this special result
	// without adding verifier branches.
	b.emit(asm.LoadMem(asm.R0, asm.R10, scratch.fraction, asm.DWord),
		asm.Mov.Reg(asm.R1, asm.R0), asm.Mov.Imm(asm.R2, 0), asm.Sub.Reg(asm.R2, asm.R0),
		asm.Or.Reg(asm.R1, asm.R2), asm.RSh.Imm(asm.R1, 63),
		asm.Mov.Imm(asm.R2, 0), asm.Sub.Reg(asm.R2, asm.R1),
		asm.LoadMem(asm.R3, asm.R10, scratch.remainder, asm.DWord),
		asm.And.Reg(asm.R2, asm.R3), asm.LSh.Imm(asm.R2, 22),
		asm.LoadMem(asm.R0, asm.R10, scratch.sign, asm.DWord), asm.Or.Imm(asm.R0, 0x7f800000),
		asm.Or.Reg(asm.R0, asm.R2),
		asm.LoadMem(asm.R1, asm.R10, scratch.remainder, asm.DWord),
		asm.Mov.Imm(asm.R2, 0), asm.Sub.Reg(asm.R2, asm.R1),
		asm.Mov.Imm(asm.R3, -1), asm.Xor.Reg(asm.R3, asm.R2),
		asm.LoadMem(asm.R4, asm.R10, scratch.rounded, asm.DWord), asm.And.Reg(asm.R4, asm.R3),
		asm.And.Reg(asm.R0, asm.R2), asm.Or.Reg(asm.R0, asm.R4))
	b.emit(asm.Ja.Label(done))
	b.mark(overflow)
	b.emit(asm.LoadMem(asm.R0, asm.R10, scratch.sign, asm.DWord), asm.Or.Imm(asm.R0, 0x7f800000))
	b.mark(done)
	if register != asm.R0 {
		b.emit(asm.Mov.Reg(register, asm.R0))
	}
	return nil
}

type floatBitsOperation uint8

const (
	floatToBits32 floatBitsOperation = iota + 1
	floatFromBits32
	floatToBits64
	floatFromBits64
)

// isMathFloatBitsFunction matches the standard library declarations by their
// checked package identity. Matching source spelling would let an unrelated
// package accidentally acquire bit-cast semantics.
func isMathFloatBitsFunction(object types.Object) bool {
	function, ok := object.(*types.Func)
	if !ok || function == nil || function.Pkg() == nil || function.Pkg().Path() != "math" {
		return false
	}
	switch function.Name() {
	case "Float32bits", "Float32frombits", "Float64bits", "Float64frombits":
		return true
	default:
		return false
	}
}

func resolveFloatBitsOperation(object types.Object) (floatBitsOperation, bool) {
	function, ok := object.(*types.Func)
	if !ok || !isMathFloatBitsFunction(function) {
		return 0, false
	}
	switch function.Name() {
	case "Float32bits":
		return floatToBits32, true
	case "Float32frombits":
		return floatFromBits32, true
	case "Float64bits":
		return floatToBits64, true
	case "Float64frombits":
		return floatFromBits64, true
	default:
		return 0, false
	}
}

func validateFloatBitsCall(callee types.Object, arguments []types.Type, result types.Type) error {
	if len(arguments) != 1 {
		return FormatError("math floating-point bit conversion requires one statically resolved argument")
	}
	operation, ok := resolveFloatBitsOperation(callee)
	if !ok {
		return FormatError("math function has no supported floating-point bit conversion")
	}
	var argument, expectedResult types.Type
	switch operation {
	case floatToBits32:
		argument, expectedResult = types.Typ[types.Float32], types.Typ[types.Uint32]
	case floatFromBits32:
		argument, expectedResult = types.Typ[types.Uint32], types.Typ[types.Float32]
	case floatToBits64:
		argument, expectedResult = types.Typ[types.Float64], types.Typ[types.Uint64]
	case floatFromBits64:
		argument, expectedResult = types.Typ[types.Uint64], types.Typ[types.Float64]
	default:
		return FormatError("unknown floating-point bit conversion")
	}
	if !types.Identical(types.Unalias(arguments[0]), argument) ||
		!types.Identical(types.Unalias(result), expectedResult) {
		function, _ := callee.(*types.Func)
		name := "<unknown>"
		if function != nil {
			name = function.Name()
		}
		return FormatError("math.%s has an unexpected argument or result type", name)
	}
	return nil
}

func (b *backend) lowerFloatBitsCall(instruction *InstructionIR) error {
	if instruction == nil || instruction.Call == nil || instruction.Call.StaticExt == nil || len(instruction.Call.Args) != 1 {
		return FormatError("math floating-point bit conversion requires one statically resolved argument")
	}
	argument := b.irValue(instruction.Call.Args[0])
	if argument == nil {
		return FormatError("math floating-point bit conversion argument is missing from module IR")
	}
	if err := validateFloatBitsCall(instruction.Call.StaticExt.Object, []types.Type{argument.Type}, instruction.Type); err != nil {
		return err
	}
	if err := b.loadIR(instruction.Call.Args[0], asm.R0); err != nil {
		return err
	}
	return b.storeSoftFloatResultIR(instruction, asm.R0)
}

func (b *backend) lowerBuiltinMinMaxFloat(call *InstructionIR, name string) error {
	if name != "min" && name != "max" {
		return FormatError("unknown floating-point builtin %q", name)
	}
	if call == nil || call.Call == nil || len(call.Call.Args) == 0 || !isFloat(call.Type) {
		return FormatError("built-in %s requires at least one floating-point argument", name)
	}
	width := scalarWidth(call.Type)
	spec, ok := ieee754SpecForWidth(width)
	if !ok {
		return FormatError("built-in %s does not support %d-bit floating-point values", name, width)
	}
	for _, argumentID := range call.Call.Args {
		argument := b.irValue(argumentID)
		if argument == nil || !isFloat(argument.Type) || !types.AssignableTo(argument.Type, call.Type) ||
			scalarWidth(argument.Type) != width {
			return FormatError("built-in %s requires assignable floating-point arguments of one width", name)
		}
	}

	signMask := spec.signMask
	absoluteMask := spec.absMask
	if err := b.loadIR(call.Call.Args[0], asm.R0); err != nil {
		return err
	}
	if width == 32 {
		b.emit(asm.Mov.Reg32(asm.R0, asm.R0))
	}
	if err := b.storeSoftFloatResultIR(call, asm.R0); err != nil {
		return err
	}

	for index, argument := range call.Call.Args[1:] {
		prefix := fmt.Sprintf("%s_float_minmax_%d", name, index)
		label := func(suffix string) string {
			return fmt.Sprintf("%s_v%d_%s_%s", b.functionSym, call.ID, prefix, suffix)
		}
		choose := label("choose")
		keep := label("keep")
		notBothZero := label("not_both_zero")
		done := label("done")

		// Go min/max returns a NaN if any argument is a NaN. Keep the first
		// NaN when several are present; the language does not specify payload
		// selection, while the observable NaN classification is preserved.
		if err := b.emitFloatComparisonIR(b.irValue(call.ID), prefix+"_current_nan", call.ID, call.ID, token.NEQ); err != nil {
			return err
		}
		b.emit(asm.JNE.Imm(asm.R0, 0, keep))
		if err := b.emitFloatComparisonIR(b.irValue(call.ID), prefix+"_argument_nan", argument, argument, token.NEQ); err != nil {
			return err
		}
		b.emit(asm.JNE.Imm(asm.R0, 0, choose))

		// Ordered comparisons treat -0 and +0 as equal. min and max select
		// the zero with the sign required by the Go builtin contract.
		if err := b.loadIR(call.ID, asm.R2); err != nil {
			return err
		}
		if err := b.loadIR(argument, asm.R3); err != nil {
			return err
		}
		b.loadFloatMask(asm.R4, absoluteMask, width)
		b.emit(asm.And.Reg(asm.R2, asm.R4), asm.JNE.Imm(asm.R2, 0, notBothZero))
		b.emit(asm.And.Reg(asm.R3, asm.R4), asm.JNE.Imm(asm.R3, 0, notBothZero))
		b.loadFloatMask(asm.R4, signMask, width)
		if name == "min" {
			if err := b.loadIR(call.ID, asm.R2); err != nil {
				return err
			}
			b.emit(asm.And.Reg(asm.R2, asm.R4), asm.JNE.Imm(asm.R2, 0, keep))
			if err := b.loadIR(argument, asm.R2); err != nil {
				return err
			}
			b.emit(asm.And.Reg(asm.R2, asm.R4), asm.JEq.Imm(asm.R2, 0, keep), asm.Ja.Label(choose))
		} else {
			if err := b.loadIR(call.ID, asm.R2); err != nil {
				return err
			}
			b.emit(asm.And.Reg(asm.R2, asm.R4), asm.JEq.Imm(asm.R2, 0, keep))
			if err := b.loadIR(argument, asm.R2); err != nil {
				return err
			}
			b.emit(asm.And.Reg(asm.R2, asm.R4), asm.JNE.Imm(asm.R2, 0, keep), asm.Ja.Label(choose))
		}

		b.mark(notBothZero)
		operator := token.GTR
		if name == "max" {
			operator = token.LSS
		}
		if err := b.emitFloatComparisonIR(b.irValue(call.ID), prefix+"_ordered", call.ID, argument, operator); err != nil {
			return err
		}
		b.emit(asm.JNE.Imm(asm.R0, 0, choose), asm.Ja.Label(keep))

		b.mark(choose)
		if err := b.loadIR(argument, asm.R0); err != nil {
			return err
		}
		if width == 32 {
			b.emit(asm.Mov.Reg32(asm.R0, asm.R0))
		}
		if err := b.storeSoftFloatResultIR(call, asm.R0); err != nil {
			return err
		}
		b.emit(asm.Ja.Label(done))
		b.mark(keep)
		b.emit(asm.Ja.Label(done))
		b.mark(done)
	}

	if err := b.loadIR(call.ID, asm.R0); err != nil {
		return err
	}
	if err := b.storeSoftFloatResultIR(call, asm.R0); err != nil {
		return err
	}
	return nil
}

// lowerNumericConversion lowers Go's numeric conversions without relying on
// host floating-point instructions, which are not available in BPF programs.
func (b *backend) lowerNumericConversion(result, source ValueID) error {
	resultValue, sourceValue := b.irValue(result), b.irValue(source)
	if resultValue == nil || sourceValue == nil {
		return FormatError("numeric conversion has an operand missing from module IR")
	}
	switch {
	case isInteger(sourceValue.Type) && isInteger(resultValue.Type):
		if err := b.loadIR(source, asm.R0); err != nil {
			return err
		}
		b.normalize(asm.R0, resultValue.Type)
	case isFloat(sourceValue.Type) && isFloat(resultValue.Type):
		if err := b.loadIR(source, asm.R0); err != nil {
			return err
		}
		from, to := scalarWidth(sourceValue.Type), scalarWidth(resultValue.Type)
		if from != 32 && from != 64 || to != 32 && to != 64 {
			return FormatError("floating-point conversion requires float32 or float64")
		}
		if from == 32 {
			b.emit(asm.Mov.Reg32(asm.R0, asm.R0))
		}
		if err := b.lowerFloatWidthConversion(asm.R0, from, to); err != nil {
			return err
		}
	case isInteger(sourceValue.Type) && isFloat(resultValue.Type):
		if err := b.loadIR(source, asm.R0); err != nil {
			return err
		}
		if err := b.lowerIntegerToFloat(asm.R0, sourceValue.Type, scalarWidth(resultValue.Type)); err != nil {
			return err
		}
	case isFloat(sourceValue.Type) && isInteger(resultValue.Type):
		if err := b.loadIR(source, asm.R0); err != nil {
			return err
		}
		if err := b.lowerFloatToInteger(asm.R0, scalarWidth(sourceValue.Type), resultValue.Type); err != nil {
			return err
		}
	default:
		return FormatError("unsupported numeric conversion from %s to %s", sourceValue.Type, resultValue.Type)
	}
	return b.storeSoftFloatResultIR(resultValue.Def, asm.R0)
}

// lowerIntegerToFloat implements round-to-nearest, ties-to-even for every
// fixed-width Go integer converted to binary32 or binary64.
func (b *backend) lowerIntegerToFloat(register asm.Register, sourceType types.Type, width int) error {
	if width != 32 && width != 64 {
		return FormatError("integer-to-float conversion does not support %d-bit floats", width)
	}
	// Keep the original magnitude while a second copy is reduced to find its
	// leading bit. The six fixed shifts bound verifier work independently of the
	// runtime value.
	scratch, err := b.allocateFloatConvertScratch()
	if err != nil {
		return err
	}
	b.storeFloatConversionSlot(scratch.sign, 0)
	if isSigned(sourceType) {
		positive := b.newLabel("integer_to_float_positive")
		magnitudeReady := b.newLabel("integer_to_float_magnitude_ready")
		b.emit(asm.JSGE.Imm(register, 0, positive),
			asm.Mov.Imm(asm.R1, 0), asm.Sub.Reg(asm.R1, register),
			asm.Mov.Imm(asm.R2, 1), asm.StoreMem(asm.R10, scratch.sign, asm.R2, asm.DWord),
			asm.Mov.Reg(register, asm.R1), asm.Ja.Label(magnitudeReady))
		b.mark(positive)
		b.mark(magnitudeReady)
	}
	b.emit(asm.StoreMem(asm.R10, scratch.raw, register, asm.DWord),
		asm.StoreMem(asm.R10, scratch.significand, register, asm.DWord),
		asm.Mov.Imm(asm.R1, 0), asm.StoreMem(asm.R10, scratch.exponent, asm.R1, asm.DWord))
	for _, shift := range [...]int32{32, 16, 8, 4, 2, 1} {
		skip := b.newLabel("integer_to_float_find_bit")
		b.emit(asm.LoadMem(asm.R0, asm.R10, scratch.significand, asm.DWord),
			asm.LoadImm(asm.R1, int64(uint64(1)<<shift), asm.DWord),
			asm.JLT.Reg(asm.R0, asm.R1, skip),
			asm.RSh.Imm(asm.R0, shift),
			asm.StoreMem(asm.R10, scratch.significand, asm.R0, asm.DWord),
			asm.LoadMem(asm.R0, asm.R10, scratch.exponent, asm.DWord),
			asm.Add.Imm(asm.R0, shift),
			asm.StoreMem(asm.R10, scratch.exponent, asm.R0, asm.DWord))
		b.mark(skip)
	}
	zero := b.newLabel("integer_to_float_zero")
	done := b.newLabel("integer_to_float_done")
	b.emit(asm.LoadMem(asm.R0, asm.R10, scratch.raw, asm.DWord), asm.JEq.Imm(asm.R0, 0, zero))
	fractionBits, bias := 23, 127
	if width == 64 {
		fractionBits, bias = 52, 1023
	}
	useRightShift := b.newLabel("integer_to_float_right_shift")
	packed := b.newLabel("integer_to_float_packed")
	b.emit(asm.LoadMem(asm.R0, asm.R10, scratch.exponent, asm.DWord),
		asm.JGE.Imm(asm.R0, int32(fractionBits), useRightShift),
		asm.Mov.Imm(asm.R1, int32(fractionBits)),
		asm.Sub.Reg(asm.R1, asm.R0),
		asm.LoadMem(asm.R0, asm.R10, scratch.raw, asm.DWord),
		asm.LSh.Reg(asm.R0, asm.R1),
		asm.StoreMem(asm.R10, scratch.rounded, asm.R0, asm.DWord),
		asm.Ja.Label(packed))
	b.mark(useRightShift)
	b.emit(asm.LoadMem(asm.R1, asm.R10, scratch.exponent, asm.DWord),
		asm.Sub.Imm(asm.R1, int32(fractionBits)),
		asm.StoreMem(asm.R10, scratch.shift, asm.R1, asm.DWord),
		asm.LoadMem(asm.R0, asm.R10, scratch.raw, asm.DWord),
		asm.RSh.Reg(asm.R0, asm.R1),
		asm.StoreMem(asm.R10, scratch.rounded, asm.R0, asm.DWord),
		asm.JEq.Imm(asm.R1, 0, packed))
	// Compare discarded bits with exactly half an ulp. Values above halfway
	// round up; ties round up only when the retained significand is odd.
	noRound := b.newLabel("integer_to_float_no_round")
	roundUp := b.newLabel("integer_to_float_round_up")
	b.emit(asm.Mov.Imm(asm.R2, 1), asm.LSh.Reg(asm.R2, asm.R1), asm.Sub.Imm(asm.R2, 1),
		asm.LoadMem(asm.R3, asm.R10, scratch.raw, asm.DWord), asm.And.Reg(asm.R3, asm.R2),
		asm.LoadMem(asm.R1, asm.R10, scratch.shift, asm.DWord), asm.Sub.Imm(asm.R1, 1),
		asm.Mov.Imm(asm.R2, 1), asm.LSh.Reg(asm.R2, asm.R1),
		asm.JGT.Reg(asm.R3, asm.R2, roundUp), asm.JNE.Reg(asm.R3, asm.R2, noRound),
		asm.LoadMem(asm.R4, asm.R10, scratch.rounded, asm.DWord), asm.And.Imm(asm.R4, 1),
		asm.JNE.Imm(asm.R4, 0, roundUp), asm.Ja.Label(noRound))
	b.mark(roundUp)
	b.emit(asm.LoadMem(asm.R0, asm.R10, scratch.rounded, asm.DWord), asm.Add.Imm(asm.R0, 1),
		asm.StoreMem(asm.R10, scratch.rounded, asm.R0, asm.DWord))
	b.mark(noRound)
	b.emit(asm.Ja.Label(packed))
	b.mark(packed)
	carry := b.newLabel("integer_to_float_carry")
	encode := b.newLabel("integer_to_float_encode")
	b.emit(asm.LoadMem(asm.R0, asm.R10, scratch.rounded, asm.DWord),
		asm.Mov.Reg(asm.R1, asm.R0), asm.RSh.Imm(asm.R1, int32(fractionBits+1)),
		asm.JNE.Imm(asm.R1, 0, carry), asm.Ja.Label(encode))
	b.mark(carry)
	b.emit(asm.LoadMem(asm.R0, asm.R10, scratch.rounded, asm.DWord), asm.RSh.Imm(asm.R0, 1),
		asm.StoreMem(asm.R10, scratch.rounded, asm.R0, asm.DWord),
		asm.LoadMem(asm.R0, asm.R10, scratch.exponent, asm.DWord), asm.Add.Imm(asm.R0, 1),
		asm.StoreMem(asm.R10, scratch.exponent, asm.R0, asm.DWord))
	b.mark(encode)
	if width == 32 {
		b.emit(asm.LoadMem(asm.R0, asm.R10, scratch.exponent, asm.DWord), asm.Add.Imm(asm.R0, int32(bias)),
			asm.LSh.Imm(asm.R0, int32(fractionBits)),
			asm.LoadMem(asm.R1, asm.R10, scratch.rounded, asm.DWord), asm.And.Imm(asm.R1, (1<<fractionBits)-1),
			asm.Or.Reg(asm.R0, asm.R1),
			asm.LoadMem(asm.R1, asm.R10, scratch.sign, asm.DWord), asm.LSh.Imm(asm.R1, 31), asm.Or.Reg(asm.R0, asm.R1))
	} else {
		b.emit(asm.LoadMem(asm.R0, asm.R10, scratch.exponent, asm.DWord), asm.Add.Imm(asm.R0, int32(bias)),
			asm.LSh.Imm(asm.R0, int32(fractionBits)),
			asm.LoadMem(asm.R1, asm.R10, scratch.rounded, asm.DWord),
			asm.LoadImm(asm.R2, int64((uint64(1)<<fractionBits)-1), asm.DWord), asm.And.Reg(asm.R1, asm.R2),
			asm.Or.Reg(asm.R0, asm.R1),
			asm.LoadMem(asm.R1, asm.R10, scratch.sign, asm.DWord), asm.LSh.Imm(asm.R1, 63), asm.Or.Reg(asm.R0, asm.R1))
	}
	b.emit(asm.Ja.Label(done))
	// The zero path bypasses exponent construction so integer zero remains the
	// positive IEEE zero.
	b.mark(zero)
	b.emit(asm.Mov.Imm(asm.R0, 0))
	b.mark(done)
	return nil
}

// lowerFloatToInteger truncates toward zero. Go leaves out-of-range and
// non-finite conversions implementation-dependent; ruraq defines those cases
// as zero so the generated program has a deterministic contract.
func (b *backend) lowerFloatToInteger(register asm.Register, width int, target types.Type) error {
	if width != 32 && width != 64 {
		return FormatError("float-to-integer conversion does not support %d-bit floats", width)
	}
	scratch, err := b.allocateFloatConvertScratch()
	if err != nil {
		return err
	}
	fractionBits, exponentBits, bias := 23, 8, 127
	if width == 64 {
		fractionBits, exponentBits, bias = 52, 11, 1023
	}
	targetWidth, signed := scalarWidth(target), isSigned(target)
	if targetWidth != 8 && targetWidth != 16 && targetWidth != 32 && targetWidth != 64 {
		return FormatError("float-to-integer conversion does not support %d-bit integers", targetWidth)
	}
	zero, done := b.newLabel("float_to_integer_zero"), b.newLabel("float_to_integer_done")
	valid := b.newLabel("float_to_integer_valid")
	b.emit(asm.StoreMem(asm.R10, scratch.raw, register, asm.DWord))
	if width == 32 {
		b.emit(asm.Mov.Reg32(asm.R0, register), asm.StoreMem(asm.R10, scratch.raw, asm.R0, asm.DWord))
	}
	b.emit(asm.LoadMem(asm.R0, asm.R10, scratch.raw, asm.DWord), asm.RSh.Imm(asm.R0, int32(width-1)),
		asm.And.Imm(asm.R0, 1), asm.StoreMem(asm.R10, scratch.sign, asm.R0, asm.DWord),
		asm.LoadMem(asm.R0, asm.R10, scratch.raw, asm.DWord), asm.RSh.Imm(asm.R0, int32(fractionBits)),
		asm.And.Imm(asm.R0, int32((1<<exponentBits)-1)), asm.StoreMem(asm.R10, scratch.exponent, asm.R0, asm.DWord),
		asm.LoadMem(asm.R0, asm.R10, scratch.raw, asm.DWord))
	if width == 32 {
		b.emit(asm.And.Imm(asm.R0, (1<<fractionBits)-1))
	} else {
		b.emit(asm.LoadImm(asm.R1, int64((uint64(1)<<fractionBits)-1), asm.DWord), asm.And.Reg(asm.R0, asm.R1))
	}
	b.emit(asm.StoreMem(asm.R10, scratch.fraction, asm.R0, asm.DWord),
		asm.LoadMem(asm.R0, asm.R10, scratch.exponent, asm.DWord),
		asm.JEq.Imm(asm.R0, 0, zero),
		asm.JEq.Imm(asm.R0, int32((1<<exponentBits)-1), zero),
		asm.JLT.Imm(asm.R0, int32(bias), zero),
		asm.Sub.Imm(asm.R0, int32(bias)), asm.StoreMem(asm.R10, scratch.exponent, asm.R0, asm.DWord))
	if signed {
		negative := b.newLabel("float_to_integer_negative")
		b.emit(asm.LoadMem(asm.R0, asm.R10, scratch.sign, asm.DWord), asm.JNE.Imm(asm.R0, 0, negative),
			asm.LoadMem(asm.R0, asm.R10, scratch.exponent, asm.DWord),
			asm.JGE.Imm(asm.R0, int32(targetWidth-1), zero), asm.Ja.Label(valid))
		b.mark(negative)
		b.emit(asm.LoadMem(asm.R0, asm.R10, scratch.exponent, asm.DWord),
			asm.JGT.Imm(asm.R0, int32(targetWidth-1), zero))
	} else {
		b.emit(asm.LoadMem(asm.R0, asm.R10, scratch.sign, asm.DWord), asm.JNE.Imm(asm.R0, 0, zero),
			asm.LoadMem(asm.R0, asm.R10, scratch.exponent, asm.DWord),
			asm.JGE.Imm(asm.R0, int32(targetWidth), zero))
	}
	b.mark(valid)
	// Restore the encoded exponent only as an unbiased value; at this point it
	// is proven to be at most 63, so every dynamic shift remains verifier-safe.
	b.emit(asm.LoadImm(asm.R1, int64(1)<<fractionBits, asm.DWord),
		asm.LoadMem(asm.R2, asm.R10, scratch.fraction, asm.DWord), asm.Or.Reg(asm.R2, asm.R1))
	// Re-read the exponent to choose an integer right or left shift. Values
	// with exponent below the significand width are right-shifted (truncated);
	// the remaining values are left-shifted after the range proof above.
	leftShift := b.newLabel("float_to_integer_shift_left")
	shiftDone := b.newLabel("float_to_integer_shift_done")
	b.emit(asm.LoadMem(asm.R0, asm.R10, scratch.exponent, asm.DWord),
		asm.JGE.Imm(asm.R0, int32(fractionBits), leftShift),
		asm.Mov.Imm(asm.R1, int32(fractionBits)), asm.Sub.Reg(asm.R1, asm.R0),
		asm.Mov.Reg(asm.R0, asm.R2), asm.RSh.Reg(asm.R0, asm.R1),
		asm.StoreMem(asm.R10, scratch.rounded, asm.R0, asm.DWord), asm.Ja.Label(shiftDone))
	b.mark(leftShift)
	b.emit(asm.LoadMem(asm.R1, asm.R10, scratch.exponent, asm.DWord), asm.Sub.Imm(asm.R1, int32(fractionBits)),
		asm.LSh.Reg(asm.R2, asm.R1), asm.StoreMem(asm.R10, scratch.rounded, asm.R2, asm.DWord))
	b.mark(shiftDone)
	if signed {
		// At the signed negative boundary, only the exact minimum value is
		// representable. Larger magnitudes follow the documented zero policy.
		boundary := b.newLabel("float_to_integer_boundary")
		b.emit(asm.LoadMem(asm.R0, asm.R10, scratch.exponent, asm.DWord),
			asm.JNE.Imm(asm.R0, int32(targetWidth-1), boundary),
			asm.LoadMem(asm.R0, asm.R10, scratch.sign, asm.DWord), asm.JEq.Imm(asm.R0, 0, zero),
			asm.LoadMem(asm.R0, asm.R10, scratch.rounded, asm.DWord),
			asm.LoadImm(asm.R1, int64(uint64(1)<<(targetWidth-1)), asm.DWord),
			asm.JNE.Reg(asm.R0, asm.R1, zero))
		b.mark(boundary)
	}
	b.emit(asm.LoadMem(asm.R0, asm.R10, scratch.rounded, asm.DWord),
		asm.LoadMem(asm.R1, asm.R10, scratch.sign, asm.DWord), asm.JEq.Imm(asm.R1, 0, done),
		asm.Mov.Imm(asm.R1, 0), asm.Sub.Reg(asm.R1, asm.R0), asm.Mov.Reg(asm.R0, asm.R1), asm.Ja.Label(done))
	b.mark(zero)
	b.emit(asm.Mov.Imm(asm.R0, 0))
	b.mark(done)
	return nil
}

func (b *backend) storeFloatConversionSlot(offset int16, value int32) {
	b.emit(asm.Mov.Imm(asm.R5, value), asm.StoreMem(asm.R10, offset, asm.R5, asm.DWord))
}

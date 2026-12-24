// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package bpf

import (
	"fmt"
	"go/constant"
	"go/token"
	"go/types"
	"math"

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

type softFloatOperationOverride struct {
	operator   token.Token
	width      int
	finiteOnly bool
	left       softFloatOperandRef
	right      softFloatOperandRef
	result     softFloatResultRef
}

type softFloatOperandRef struct {
	value      ValueID
	component  int
	width      int
	stackValue bool
	stack      int16
}

type softFloatResultRef struct {
	value      ValueID
	component  int
	width      int
	stackValue bool
	stack      int16
}

type complexDivideScratch struct {
	result             [2]softFloatResultRef
	ratio, denominator int16
	product, numerator int16
	sumState           [3]int16
	sumScratch         float64SumScratch
}

func (b *backend) lowerSoftFloatOperation(operation *InstructionIR, operator token.Token, width int, left, right softFloatOperandRef, result softFloatResultRef) error {
	return b.lowerSoftFloatOperationMode(operation, operator, width, left, right, result, false)
}

func (b *backend) lowerSoftFloatOperationMode(operation *InstructionIR, operator token.Token, width int, left, right softFloatOperandRef, result softFloatResultRef, finiteOnly bool) error {
	if b.softFloatOverride != nil {
		return FormatError("nested software floating-point operation plan")
	}
	b.softFloatOverride = &softFloatOperationOverride{
		operator:   operator,
		width:      width,
		finiteOnly: finiteOnly,
		left:       left,
		right:      right,
		result:     result,
	}
	if operation == nil {
		b.softFloatOverride = nil
		return FormatError("complex floating-point operation is missing from module IR")
	}
	err := b.lowerSoftFloatBinary(operation)
	b.softFloatOverride = nil
	return err
}

func (b *backend) loadSoftFloatOperandIR(value ValueID, left bool, register asm.Register) error {
	plan := b.softFloatOverride
	if plan == nil {
		return b.loadIR(value, register)
	}
	operand := plan.right
	if left {
		operand = plan.left
	}
	if operand.stackValue {
		width := operand.width
		if width == 0 {
			width = plan.width
		}
		b.emit(asm.LoadMem(register, asm.R10, operand.stack, asmSize(width/8)))
		if width != plan.width {
			return b.lowerFloatWidthConversion(register, width, plan.width)
		}
		return nil
	}
	if err := b.loadIR(operand.value, register); err != nil {
		return err
	}
	operandValue := b.irValue(operand.value)
	width := operand.width
	if width == 0 {
		if operandValue == nil {
			return FormatError("complex software floating-point operand is missing from IR")
		}
		width = complexComponentWidth(operandValue.Type)
	}
	b.emit(asm.LoadMem(register, register, int16(operand.component*(width/8)), asmSize(width/8)))
	if width != plan.width {
		return b.lowerFloatWidthConversion(register, width, plan.width)
	}
	return nil
}

func (b *backend) storeSoftFloatResultIR(instruction *InstructionIR, register asm.Register) error {
	if instruction == nil || instruction.ID == NoValue {
		return FormatError("software floating-point result has no source instruction")
	}
	plan := b.softFloatOverride
	if plan == nil {
		return b.storeIR(instruction.ID, register)
	}
	if plan.result.stackValue {
		width := plan.result.width
		if width == 0 {
			width = plan.width
		}
		if width != plan.width {
			if err := b.lowerFloatWidthConversion(register, plan.width, width); err != nil {
				return err
			}
		}
		b.emit(asm.StoreMem(asm.R10, plan.result.stack, register, asmSize(width/8)))
		return nil
	}
	width := plan.result.width
	if width == 0 {
		result := b.irValue(plan.result.value)
		if result == nil {
			return FormatError("complex software floating-point result is missing from IR")
		}
		width = complexComponentWidth(result.Type)
	}
	if width != plan.width {
		if err := b.lowerFloatWidthConversion(register, plan.width, width); err != nil {
			return err
		}
	}
	componentOffset := int16(plan.result.component * (width / 8))
	if err := b.loadIR(plan.result.value, asm.R1); err != nil {
		return err
	}
	b.emit(asm.StoreMem(asm.R1, componentOffset, register, asmSize(width/8)))
	return nil
}

// complexSpec parameterizes complex64 and complex128 layout over (real, imag).
type complexSpec struct {
	elem ieee754Spec
	step int16
}

var (
	complex64Spec  = complexSpec{elem: ieee754Binary32, step: 4}
	complex128Spec = complexSpec{elem: ieee754Binary64, step: 8}
)

func complexSpecForWidth(width int) (complexSpec, bool) {
	switch width {
	case 32:
		return complex64Spec, true
	case 64:
		return complex128Spec, true
	default:
		return complexSpec{}, false
	}
}

func (b *backend) loadComplexComponent(value ValueID, component int, register asm.Register) error {
	irValue := b.irValue(value)
	if irValue == nil {
		return FormatError("complex operand is missing from IR")
	}
	spec, ok := complexSpecForWidth(complexComponentWidth(irValue.Type))
	if !ok || component < 0 || component > 1 {
		return FormatError("complex operand has invalid component layout")
	}
	if irValue.Kind == ValConst && irValue.Const != nil {
		complexValue := irValue.Const
		realValue, realOK := constant.Float64Val(constant.Real(complexValue))
		imagValue, imagOK := constant.Float64Val(constant.Imag(complexValue))
		if !realOK || !imagOK {
			return FormatError("cannot lower complex floating-point IR constant %s", complexValue)
		}
		floating := realValue
		if component == 1 {
			floating = imagValue
		}
		if spec.elem.bits == 32 {
			b.emit(asm.Mov.Imm32(register, int32(math.Float32bits(float32(floating)))))
		} else {
			b.emit(asm.LoadImm(register, int64(math.Float64bits(floating)), asm.DWord))
		}
		return nil
	}
	if err := b.loadIR(value, asm.R1); err != nil {
		return err
	}
	b.emit(asm.LoadMem(register, asm.R1, int16(component)*spec.step, spec.elem.size))
	return nil
}

func (b *backend) loadComplexComponentAsWidth(value ValueID, component, width int, register asm.Register) error {
	if err := b.loadComplexComponent(value, component, register); err != nil {
		return err
	}
	irValue := b.irValue(value)
	if irValue == nil {
		return FormatError("complex operand is missing from IR")
	}
	sourceWidth := complexComponentWidth(irValue.Type)
	if sourceWidth != width {
		return b.lowerFloatWidthConversion(register, sourceWidth, width)
	}
	return nil
}

func (b *backend) lowerComplexBuiltin(call *InstructionIR, name string) error {
	if call == nil {
		return FormatError("complex builtin has no call")
	}
	if call.Call == nil {
		return FormatError("complex builtin has no call operands")
	}
	arguments := call.Call.Args
	switch name {
	case "complex":
		if len(arguments) != 2 {
			return FormatError("complex requires two matching float32 or float64 arguments")
		}
		left, right := b.irValue(arguments[0]), b.irValue(arguments[1])
		if left == nil || right == nil || !isFloat(left.Type) || !sameType(left.Type, right.Type) ||
			!isComplex(call.Type) || complexComponentWidth(call.Type) != scalarWidth(left.Type) {
			return FormatError("complex requires two matching float32 or float64 arguments")
		}
		width := complexComponentWidth(call.Type)
		if err := b.loadIR(arguments[0], asm.R0); err != nil {
			return err
		}
		if err := b.loadIR(arguments[1], asm.R1); err != nil {
			return err
		}
		if err := b.loadIR(call.ID, asm.R2); err != nil {
			return err
		}
		b.emit(
			asm.StoreMem(asm.R2, 0, asm.R0, asmSize(width/8)),
			asm.StoreMem(asm.R2, int16(width/8), asm.R1, asmSize(width/8)),
		)
		return nil
	case "real", "imag":
		argument := (*ValueIR)(nil)
		if len(arguments) == 1 {
			argument = b.irValue(arguments[0])
		}
		if argument == nil || !isComplex(argument.Type) || !isFloat(call.Type) ||
			complexComponentWidth(argument.Type) != scalarWidth(call.Type) {
			return FormatError("%s requires one complex64 or complex128 argument", name)
		}
		component := 0
		if name == "imag" {
			component = 1
		}
		if err := b.loadComplexComponent(arguments[0], component, asm.R0); err != nil {
			return err
		}
		return b.storeIR(call.ID, asm.R0)
	default:
		return FormatError("unsupported complex builtin %q", name)
	}
}

func (b *backend) lowerComplexBinary(operation *InstructionIR) error {
	if operation == nil || len(operation.Args) != 2 || !isComplex(b.irOperandType(operation, 0)) ||
		!sameType(b.irOperandType(operation, 0), b.irOperandType(operation, 1)) ||
		!sameType(b.irOperandType(operation, 0), operation.Type) {
		return FormatError("complex arithmetic requires identical complex operand and result types")
	}
	width := complexComponentWidth(operation.Type)
	if width != 32 && width != 64 {
		return FormatError("complex arithmetic requires complex64 or complex128")
	}
	left, right := complexOperandRefs(b.irValue(operation.Args[0])), complexOperandRefs(b.irValue(operation.Args[1]))
	result := complexResultRefs(b.irValue(operation.ID))
	switch operation.Token {
	case token.ADD, token.SUB:
		for component := 0; component < 2; component++ {
			if err := b.lowerSoftFloatOperation(operation, operation.Token, width, left[component], right[component], result[component]); err != nil {
				return WrapError(fmt.Sprintf("lower complex %s component %d", operation.Token, component), err)
			}
		}
		return nil
	case token.MUL:
		return b.lowerComplexMultiply(operation, width, left, right, result)
	case token.QUO:
		// Go computes both complex64 and complex128 quotients with the robust
		// binary64 division algorithm, then rounds complex64 components back.
		divisionWidth := width
		if width == 32 {
			divisionWidth = 64
		}
		return b.lowerComplexDivide(operation, divisionWidth, result)
	default:
		return FormatError("complex operation %s is not supported", operation.Token)
	}
}

func (b *backend) lowerComplexConvert(conversion *InstructionIR, source ValueID) error {
	sourceValue := b.irValue(source)
	if conversion == nil || sourceValue == nil || !isComplex(sourceValue.Type) || !isComplex(conversion.Type) {
		return FormatError("complex conversion requires a complex source and destination")
	}
	sourceWidth, targetWidth := complexComponentWidth(sourceValue.Type), complexComponentWidth(conversion.Type)
	if (sourceWidth != 32 && sourceWidth != 64) || (targetWidth != 32 && targetWidth != 64) {
		return FormatError("complex conversion requires complex64 or complex128")
	}
	if sourceWidth != targetWidth {
		for component := 0; component < 2; component++ {
			if err := b.loadComplexComponent(source, component, asm.R0); err != nil {
				return err
			}
			if err := b.lowerFloatWidthConversion(asm.R0, sourceWidth, targetWidth); err != nil {
				return err
			}
			if err := b.loadIR(conversion.ID, asm.R1); err != nil {
				return err
			}
			b.emit(asm.StoreMem(asm.R1, int16(component*(targetWidth/8)), asm.R0, asmSize(targetWidth/8)))
		}
		return nil
	}
	if err := b.loadIR(source, asm.R1); err != nil {
		return err
	}
	if err := b.loadIR(conversion.ID, asm.R2); err != nil {
		return err
	}
	return b.copyMemory(conversion.Type, asm.R1, asm.R2)
}

func complexOperandRefs(value *ValueIR) [2]softFloatOperandRef {
	if value == nil {
		return [2]softFloatOperandRef{}
	}
	width := complexComponentWidth(value.Type)
	return [2]softFloatOperandRef{
		{value: value.ID, component: 0, width: width},
		{value: value.ID, component: 1, width: width},
	}
}

func complexResultRefs(value *ValueIR) [2]softFloatResultRef {
	if value == nil {
		return [2]softFloatResultRef{}
	}
	width := complexComponentWidth(value.Type)
	return [2]softFloatResultRef{
		{value: value.ID, component: 0, width: width},
		{value: value.ID, component: 1, width: width},
	}
}

func (b *backend) allocateComplexFloatTemporary(width int) (int16, error) {
	size := width / 8
	return b.allocateAligned(size, size)
}

func (b *backend) allocateComplexDivideScratch(width int, repairExceptional bool) (*complexDivideScratch, error) {
	scratch := new(complexDivideScratch)
	for component := range scratch.result {
		offset, err := b.allocateComplexFloatTemporary(64)
		if err != nil {
			return nil, err
		}
		scratch.result[component] = softFloatResultRef{stackValue: true, stack: offset, width: 64}
	}
	var err error
	for _, offset := range []*int16{&scratch.ratio, &scratch.denominator, &scratch.product, &scratch.numerator} {
		*offset, err = b.allocateComplexFloatTemporary(width)
		if err != nil {
			return nil, err
		}
	}
	if repairExceptional {
		for index := range 2 {
			scratch.sumState[index], err = b.allocateComplexFloatTemporary(width)
			if err != nil {
				return nil, err
			}
		}
		scratch.sumState[2] = scratch.sumState[1]
		for _, offset := range []*int16{
			&scratch.sumScratch.leftSign, &scratch.sumScratch.rightSign,
			&scratch.sumScratch.leftAbs, &scratch.sumScratch.rightAbs, &scratch.sumScratch.sameSign,
			&scratch.sumScratch.leftZero, &scratch.sumScratch.rightZero,
			&scratch.sumScratch.leftGreater, &scratch.sumScratch.rightGreater,
		} {
			*offset, err = b.allocateComplexFloatTemporary(64)
			if err != nil {
				return nil, err
			}
		}
	}
	return scratch, nil
}

func (b *backend) lowerComplexMultiply(operation *InstructionIR, width int, left, right [2]softFloatOperandRef, result [2]softFloatResultRef) error {
	productWidth := width
	if width == 32 {
		// Keep the four component products and their sums in float64. Go's
		// complex64 multiplication needs the wider intermediate range when two
		// finite float32 products overflow with opposite signs.
		productWidth = 64
	}
	var product [4]int16
	for index := range product {
		offset, err := b.allocateComplexFloatTemporary(productWidth)
		if err != nil {
			return err
		}
		product[index] = offset
	}
	terms := [][2]int{
		{0, 0}, {1, 1}, {0, 1}, {1, 0},
	}
	for index, term := range terms {
		if err := b.lowerSoftFloatOperation(operation, token.MUL, productWidth, left[term[0]], right[term[1]],
			softFloatResultRef{stackValue: true, stack: product[index], width: productWidth}); err != nil {
			return WrapError(fmt.Sprintf("lower complex product %d", index), err)
		}
	}
	if err := b.lowerSoftFloatOperation(operation, token.SUB, productWidth,
		softFloatOperandRef{stackValue: true, stack: product[0], width: productWidth},
		softFloatOperandRef{stackValue: true, stack: product[1], width: productWidth}, result[0]); err != nil {
		return WrapError("lower complex real component", err)
	}
	if err := b.lowerSoftFloatOperation(operation, token.ADD, productWidth,
		softFloatOperandRef{stackValue: true, stack: product[2], width: productWidth},
		softFloatOperandRef{stackValue: true, stack: product[3], width: productWidth}, result[1]); err != nil {
		return WrapError("lower complex imaginary component", err)
	}
	return nil
}

func (b *backend) lowerComplexDivide(operation *InstructionIR, width int, result [2]softFloatResultRef) error {
	var input [4]int16
	left := [2]softFloatOperandRef{}
	right := [2]softFloatOperandRef{}
	for index := range input {
		offset, err := b.allocateComplexFloatTemporary(64)
		if err != nil {
			return err
		}
		input[index] = offset
		value, component := operation.Args[0], index
		if index >= 2 {
			value, component = operation.Args[1], index-2
		}
		if err := b.loadComplexComponentAsWidth(value, component, 64, asm.R0); err != nil {
			return err
		}
		b.emit(asm.StoreMem(asm.R10, offset, asm.R0, asm.DWord))
		operand := softFloatOperandRef{stackValue: true, stack: offset, width: 64}
		switch index {
		case 0:
			left[0] = operand
		case 1:
			left[1] = operand
		case 2:
			right[0] = operand
		case 3:
			right[1] = operand
		}
	}
	scratch, err := b.allocateComplexDivideScratch(width, true)
	if err != nil {
		return err
	}
	if complexComponentWidth(operation.Type) == 32 {
		exceptional := b.newLabel("complex64_divide_ieee_exceptional")
		done := b.newLabel("complex64_divide_done")
		for _, component := range input {
			b.branchNotFloat64Class(component, floatBitFinite, exceptional)
		}
		nonzeroDenominator := b.newLabel("complex64_divide_nonzero_denominator")
		b.branchNotFloat64Class(input[2], floatBitZero, nonzeroDenominator)
		b.branchFloat64Class(input[3], floatBitZero, exceptional)
		b.mark(nonzeroDenominator)

		wideResult, err := b.lowerComplexDivideCore(operation, width, input, left, right, true, true, false, scratch)
		if err != nil {
			return err
		}
		if err := b.storeComplexDivideResult(wideResult, result); err != nil {
			return err
		}
		b.emit(asm.Ja.Label(done))

		b.mark(exceptional)
		b.lowerComplex64ExceptionalDivision(input, scratch)
		if err := b.storeComplexDivideResult(scratch.result, result); err != nil {
			return err
		}
		b.mark(done)
		return nil
	}
	wideResult, err := b.lowerComplexDivideCore(operation, width, input, left, right, false, false, true, scratch)
	if err != nil {
		return err
	}
	return b.storeComplexDivideResult(wideResult, result)
}

func (b *backend) lowerComplex64ExceptionalDivision(input [4]int16, scratch *complexDivideScratch) {
	for _, result := range scratch.result {
		b.emit(asm.LoadImm(asm.R0, 0x7ff8000000000000, asm.DWord), asm.StoreMem(asm.R10, result.stack, asm.R0, asm.DWord))
	}
	done := b.newLabel("complex64_divide_exceptional_done")
	tryNumeratorInfinity := b.newLabel("complex64_divide_exceptional_try_numerator_infinity")
	tryDenominatorInfinity := b.newLabel("complex64_divide_exceptional_try_denominator_infinity")
	applyZeroDenominator := b.newLabel("complex64_divide_exceptional_zero_denominator")
	zeroDenominatorAIsNaN := b.newLabel("complex64_divide_exceptional_zero_denominator_a_nan")
	applyNumeratorInfinity := b.newLabel("complex64_divide_exceptional_numerator_infinity")
	applyDenominatorInfinity := b.newLabel("complex64_divide_exceptional_denominator_infinity")

	// Match the runtime's C99 repair for a zero denominator. If both numerator
	// components are NaN, the ordinary result remains NaN + NaN i.
	b.branchNotFloat64Class(input[2], floatBitZero, tryNumeratorInfinity)
	b.branchNotFloat64Class(input[3], floatBitZero, tryNumeratorInfinity)
	b.branchFloat64Class(input[0], floatBitNaN, zeroDenominatorAIsNaN)
	b.emit(asm.Ja.Label(applyZeroDenominator))
	b.mark(zeroDenominatorAIsNaN)
	b.branchFloat64Class(input[1], floatBitNaN, tryNumeratorInfinity)
	b.mark(applyZeroDenominator)
	b.storeInfinitySign(input[2], scratch.ratio)
	b.storeSignedInfinityProduct(scratch.ratio, input[0], scratch.result[0].stack)
	b.storeSignedInfinityProduct(scratch.ratio, input[1], scratch.result[1].stack)
	b.emit(asm.Ja.Label(done))

	// Infinite numerators over finite denominators use the C99 limiting form.
	// Its finite sums determine whether each component is an infinity or NaN.
	b.mark(tryNumeratorInfinity)
	b.branchFloat64Class(input[0], floatBitInfinity, applyNumeratorInfinity)
	b.branchFloat64Class(input[1], floatBitInfinity, applyNumeratorInfinity)
	b.emit(asm.Ja.Label(tryDenominatorInfinity))
	b.mark(applyNumeratorInfinity)
	b.branchNotFloat64Class(input[2], floatBitFinite, tryDenominatorInfinity)
	b.branchNotFloat64Class(input[3], floatBitFinite, tryDenominatorInfinity)
	b.storeInfAsOne(input[0], scratch.ratio)
	b.storeInfAsOne(input[1], scratch.denominator)
	b.storeSignedUnitProduct(scratch.ratio, input[2], scratch.product)
	b.storeSignedUnitProduct(scratch.denominator, input[3], scratch.numerator)
	b.storeFloat64SumState(scratch.product, scratch.numerator, false,
		scratch.sumState[0], scratch.sumState[1], scratch.sumState[2], scratch.sumScratch, false)
	b.storeInfinityFromSumState(scratch.sumState[0], scratch.sumState[1], scratch.result[0].stack)
	b.storeSignedUnitProduct(scratch.denominator, input[2], scratch.product)
	b.storeSignedUnitProduct(scratch.ratio, input[3], scratch.numerator)
	b.storeFloat64SumState(scratch.product, scratch.numerator, true,
		scratch.sumState[0], scratch.sumState[1], scratch.sumState[2], scratch.sumScratch, false)
	b.storeInfinityFromSumState(scratch.sumState[0], scratch.sumState[1], scratch.result[1].stack)
	b.emit(asm.Ja.Label(done))

	// Finite numerators over an infinite denominator reduce to signed zero.
	// Normalize each infinite denominator component to its sign, then evaluate
	// the same sums used by the runtime's C99 correction.
	b.mark(tryDenominatorInfinity)
	b.branchFloat64Class(input[2], floatBitInfinity, applyDenominatorInfinity)
	b.branchFloat64Class(input[3], floatBitInfinity, applyDenominatorInfinity)
	b.emit(asm.Ja.Label(done))
	b.mark(applyDenominatorInfinity)
	b.branchNotFloat64Class(input[0], floatBitFinite, done)
	b.branchNotFloat64Class(input[1], floatBitFinite, done)
	b.storeInfAsOne(input[2], scratch.ratio)
	b.storeInfAsOne(input[3], scratch.denominator)
	b.storeSignedUnitProduct(scratch.ratio, input[0], scratch.product)
	b.storeSignedUnitProduct(scratch.denominator, input[1], scratch.numerator)
	b.storeFloat64SumState(scratch.product, scratch.numerator, false,
		scratch.sumState[0], scratch.sumState[1], scratch.sumState[2], scratch.sumScratch, true)
	b.storeZeroFromSumState(scratch.sumState[0], scratch.sumState[2], scratch.result[0].stack)
	b.storeSignedUnitProduct(scratch.ratio, input[1], scratch.product)
	b.storeSignedUnitProduct(scratch.denominator, input[0], scratch.numerator)
	b.storeFloat64SumState(scratch.product, scratch.numerator, true,
		scratch.sumState[0], scratch.sumState[1], scratch.sumState[2], scratch.sumScratch, true)
	b.storeZeroFromSumState(scratch.sumState[0], scratch.sumState[2], scratch.result[1].stack)
	b.mark(done)
}

func (b *backend) lowerComplexDivideCore(operation *InstructionIR, width int, input [4]int16, left, right [2]softFloatOperandRef, finiteOnly, generalFinalQuotients, repairExceptional bool, scratch *complexDivideScratch) ([2]softFloatResultRef, error) {
	wideResult := scratch.result
	ratio, denominator, product, numerator := scratch.ratio, scratch.denominator, scratch.product, scratch.numerator
	leftDominant := b.newLabel("complex_divide_real_dominant")
	done := b.newLabel("complex_divide_done")
	b.emit(asm.LoadMem(asm.R0, asm.R10, input[2], asm.DWord))
	b.clearFloatSign(asm.R0, 64)
	b.emit(asm.LoadMem(asm.R1, asm.R10, input[3], asm.DWord))
	b.clearFloatSign(asm.R1, 64)
	b.emit(asm.JGE.Reg(asm.R0, asm.R1, leftDominant))

	// Smith's complex division algorithm, matching the Go runtime's operation
	// order while avoiding the overflow of the naive squared-magnitude formula.
	if err := b.lowerComplexDivideImaginaryDominant(operation, width, left, right, wideResult, ratio, denominator, product, numerator, finiteOnly, generalFinalQuotients); err != nil {
		return [2]softFloatResultRef{}, err
	}
	b.emit(asm.Ja.Label(done))
	b.mark(leftDominant)
	if err := b.lowerComplexDivideRealDominant(operation, width, left, right, wideResult, ratio, denominator, product, numerator, finiteOnly, generalFinalQuotients); err != nil {
		return [2]softFloatResultRef{}, err
	}
	b.mark(done)
	if repairExceptional {
		if err := b.lowerComplexDivisionC99(operation, input, wideResult, ratio, denominator, product, numerator, scratch.sumState, scratch.sumScratch); err != nil {
			return [2]softFloatResultRef{}, err
		}
	}
	return wideResult, nil
}

func (b *backend) storeComplexDivideResult(source, result [2]softFloatResultRef) error {
	for component := range result {
		b.emit(asm.LoadMem(asm.R0, asm.R10, source[component].stack, asm.DWord))
		if result[component].width != 64 {
			if err := b.lowerFloatWidthConversion(asm.R0, 64, result[component].width); err != nil {
				return err
			}
		}
		if err := b.loadIR(result[component].value, asm.R1); err != nil {
			return err
		}
		b.emit(asm.StoreMem(asm.R1, int16(result[component].component*(result[component].width/8)), asm.R0,
			asmSize(result[component].width/8)))
	}
	return nil
}

func (b *backend) clearFloatSign(register asm.Register, width int) {
	if width == 32 {
		b.emit(asm.And.Imm32(register, 0x7fffffff))
		return
	}
	b.emit(asm.LSh.Imm(register, 1), asm.RSh.Imm(register, 1))
}

func (b *backend) lowerComplexDivideRealDominant(operation *InstructionIR, width int, left, right [2]softFloatOperandRef, result [2]softFloatResultRef, ratio, denominator, product, numerator int16, finiteOnly, generalFinalQuotients bool) error {
	lower := func(operator token.Token, left, right softFloatOperandRef, result softFloatResultRef, finalQuotient bool) error {
		useFiniteOnly := finiteOnly
		if finalQuotient && generalFinalQuotients {
			useFiniteOnly = false
		}
		return b.lowerSoftFloatOperationMode(operation, operator, width, left, right, result, useFiniteOnly)
	}
	if err := lower(token.QUO, right[1], right[0], softFloatResultRef{stackValue: true, stack: ratio}, false); err != nil {
		return err
	}
	if err := lower(token.MUL, softFloatOperandRef{stackValue: true, stack: ratio}, right[1], softFloatResultRef{stackValue: true, stack: product}, false); err != nil {
		return err
	}
	if err := lower(token.ADD, right[0], softFloatOperandRef{stackValue: true, stack: product}, softFloatResultRef{stackValue: true, stack: denominator}, false); err != nil {
		return err
	}
	if err := lower(token.MUL, left[1], softFloatOperandRef{stackValue: true, stack: ratio}, softFloatResultRef{stackValue: true, stack: product}, false); err != nil {
		return err
	}
	if err := lower(token.ADD, left[0], softFloatOperandRef{stackValue: true, stack: product}, softFloatResultRef{stackValue: true, stack: numerator}, false); err != nil {
		return err
	}
	if err := lower(token.QUO, softFloatOperandRef{stackValue: true, stack: numerator}, softFloatOperandRef{stackValue: true, stack: denominator}, result[0], true); err != nil {
		return err
	}
	if err := lower(token.MUL, left[0], softFloatOperandRef{stackValue: true, stack: ratio}, softFloatResultRef{stackValue: true, stack: product}, false); err != nil {
		return err
	}
	if err := lower(token.SUB, left[1], softFloatOperandRef{stackValue: true, stack: product}, softFloatResultRef{stackValue: true, stack: numerator}, false); err != nil {
		return err
	}
	return lower(token.QUO, softFloatOperandRef{stackValue: true, stack: numerator}, softFloatOperandRef{stackValue: true, stack: denominator}, result[1], true)
}

func (b *backend) lowerComplexDivideImaginaryDominant(operation *InstructionIR, width int, left, right [2]softFloatOperandRef, result [2]softFloatResultRef, ratio, denominator, product, numerator int16, finiteOnly, generalFinalQuotients bool) error {
	lower := func(operator token.Token, left, right softFloatOperandRef, result softFloatResultRef, finalQuotient bool) error {
		useFiniteOnly := finiteOnly
		if finalQuotient && generalFinalQuotients {
			useFiniteOnly = false
		}
		return b.lowerSoftFloatOperationMode(operation, operator, width, left, right, result, useFiniteOnly)
	}
	if err := lower(token.QUO, right[0], right[1], softFloatResultRef{stackValue: true, stack: ratio}, false); err != nil {
		return err
	}
	if err := lower(token.MUL, softFloatOperandRef{stackValue: true, stack: ratio}, right[0], softFloatResultRef{stackValue: true, stack: product}, false); err != nil {
		return err
	}
	if err := lower(token.ADD, right[1], softFloatOperandRef{stackValue: true, stack: product}, softFloatResultRef{stackValue: true, stack: denominator}, false); err != nil {
		return err
	}
	if err := lower(token.MUL, left[0], softFloatOperandRef{stackValue: true, stack: ratio}, softFloatResultRef{stackValue: true, stack: product}, false); err != nil {
		return err
	}
	if err := lower(token.ADD, softFloatOperandRef{stackValue: true, stack: product}, left[1], softFloatResultRef{stackValue: true, stack: numerator}, false); err != nil {
		return err
	}
	if err := lower(token.QUO, softFloatOperandRef{stackValue: true, stack: numerator}, softFloatOperandRef{stackValue: true, stack: denominator}, result[0], true); err != nil {
		return err
	}
	if err := lower(token.MUL, left[1], softFloatOperandRef{stackValue: true, stack: ratio}, softFloatResultRef{stackValue: true, stack: product}, false); err != nil {
		return err
	}
	if err := lower(token.SUB, softFloatOperandRef{stackValue: true, stack: product}, left[0], softFloatResultRef{stackValue: true, stack: numerator}, false); err != nil {
		return err
	}
	return lower(token.QUO, softFloatOperandRef{stackValue: true, stack: numerator}, softFloatOperandRef{stackValue: true, stack: denominator}, result[1], true)
}

type floatBitClass uint8

type float64SumScratch struct {
	leftSign, rightSign       int16
	leftAbs, rightAbs         int16
	sameSign                  int16
	leftZero, rightZero       int16
	leftGreater, rightGreater int16
}

const (
	floatBitNaN floatBitClass = iota
	floatBitInfinity
	floatBitFinite
	floatBitZero
)

func (b *backend) branchFloat64Class(offset int16, class floatBitClass, target string) {
	skip := b.newLabel("float64_class_skip")
	switch class {
	case floatBitZero:
		b.emit(asm.LoadMem(asm.R0, asm.R10, offset, asm.DWord),
			asm.LoadImm(asm.R1, 0x7fffffffffffffff, asm.DWord), asm.And.Reg(asm.R0, asm.R1),
			asm.JEq.Imm(asm.R0, 0, target))
		return
	case floatBitFinite:
		b.emit(asm.LoadMem(asm.R0, asm.R10, offset, asm.DWord), asm.RSh.Imm(asm.R0, 52),
			asm.And.Imm(asm.R0, 0x7ff), asm.JNE.Imm(asm.R0, 0x7ff, target))
		return
	case floatBitNaN, floatBitInfinity:
		b.emit(asm.LoadMem(asm.R0, asm.R10, offset, asm.DWord), asm.RSh.Imm(asm.R0, 52),
			asm.And.Imm(asm.R0, 0x7ff), asm.JNE.Imm(asm.R0, 0x7ff, skip))
		b.emit(asm.LoadMem(asm.R0, asm.R10, offset, asm.DWord),
			asm.LoadImm(asm.R1, 0x000fffffffffffff, asm.DWord), asm.And.Reg(asm.R0, asm.R1))
		if class == floatBitNaN {
			b.emit(asm.JNE.Imm(asm.R0, 0, target))
		} else {
			b.emit(asm.JEq.Imm(asm.R0, 0, target))
		}
		b.mark(skip)
	}
}

func (b *backend) branchNotFloat64Class(offset int16, class floatBitClass, target string) {
	switch class {
	case floatBitNaN:
		isNaN := b.newLabel("float64_is_nan")
		b.emit(asm.LoadMem(asm.R0, asm.R10, offset, asm.DWord), asm.RSh.Imm(asm.R0, 52),
			asm.And.Imm(asm.R0, 0x7ff), asm.JEq.Imm(asm.R0, 0x7ff, isNaN), asm.Ja.Label(target))
		b.mark(isNaN)
		b.emit(asm.LoadMem(asm.R0, asm.R10, offset, asm.DWord),
			asm.LoadImm(asm.R1, 0x000fffffffffffff, asm.DWord), asm.And.Reg(asm.R0, asm.R1),
			asm.JEq.Imm(asm.R0, 0, target))
	case floatBitFinite:
		b.emit(asm.LoadMem(asm.R0, asm.R10, offset, asm.DWord), asm.RSh.Imm(asm.R0, 52),
			asm.And.Imm(asm.R0, 0x7ff), asm.JEq.Imm(asm.R0, 0x7ff, target))
	case floatBitZero:
		b.emit(asm.LoadMem(asm.R0, asm.R10, offset, asm.DWord),
			asm.LoadImm(asm.R1, 0x7fffffffffffffff, asm.DWord), asm.And.Reg(asm.R0, asm.R1),
			asm.JNE.Imm(asm.R0, 0, target))
	case floatBitInfinity:
		finiteOrNaN := b.newLabel("float64_not_infinite")
		b.emit(asm.LoadMem(asm.R0, asm.R10, offset, asm.DWord), asm.RSh.Imm(asm.R0, 52),
			asm.And.Imm(asm.R0, 0x7ff), asm.JNE.Imm(asm.R0, 0x7ff, target),
			asm.LoadMem(asm.R0, asm.R10, offset, asm.DWord), asm.LoadImm(asm.R1, 0x000fffffffffffff, asm.DWord),
			asm.And.Reg(asm.R0, asm.R1), asm.JNE.Imm(asm.R0, 0, target), asm.Ja.Label(finiteOrNaN))
		b.mark(finiteOrNaN)
	}
}

func (b *backend) storeInfinitySign(input, output int16) {
	b.emit(asm.LoadMem(asm.R0, asm.R10, input, asm.DWord), asm.LoadImm(asm.R1, -1<<63, asm.DWord),
		asm.And.Reg(asm.R0, asm.R1), asm.LoadImm(asm.R1, 0x7ff0000000000000, asm.DWord),
		asm.Or.Reg(asm.R0, asm.R1), asm.StoreMem(asm.R10, output, asm.R0, asm.DWord))
}

func (b *backend) storeInfAsOne(input, output int16) {
	b.emit(asm.LoadMem(asm.R0, asm.R10, input, asm.DWord),
		asm.Mov.Reg(asm.R1, asm.R0), asm.RSh.Imm(asm.R1, 52), asm.And.Imm(asm.R1, 0x7ff),
		asm.Xor.Imm(asm.R1, 0x7ff), asm.LoadImm(asm.R2, 0x000fffffffffffff, asm.DWord),
		asm.Mov.Reg(asm.R3, asm.R0), asm.And.Reg(asm.R3, asm.R2), asm.Or.Reg(asm.R1, asm.R3))
	b.emitIsZero64(asm.R1, asm.R3, asm.R4)
	b.emit(asm.Mov.Imm(asm.R4, 0), asm.Sub.Reg(asm.R4, asm.R3),
		asm.LoadImm(asm.R1, 0x3ff0000000000000, asm.DWord), asm.And.Reg(asm.R1, asm.R4),
		asm.LoadImm(asm.R2, -1<<63, asm.DWord), asm.And.Reg(asm.R0, asm.R2),
		asm.Or.Reg(asm.R0, asm.R1), asm.StoreMem(asm.R10, output, asm.R0, asm.DWord))
}

func (b *backend) storeSignedUnitProduct(unit, value, output int16) {
	b.emit(asm.LoadMem(asm.R0, asm.R10, unit, asm.DWord),
		asm.LoadMem(asm.R1, asm.R10, value, asm.DWord),
		asm.LoadImm(asm.R2, -1<<63, asm.DWord), asm.Mov.Reg(asm.R3, asm.R0),
		asm.And.Reg(asm.R3, asm.R2), asm.Mov.Reg(asm.R4, asm.R1), asm.And.Reg(asm.R4, asm.R2),
		asm.Xor.Reg(asm.R3, asm.R4), asm.LoadImm(asm.R2, 0x7fffffffffffffff, asm.DWord),
		asm.And.Reg(asm.R0, asm.R2), asm.LoadImm(asm.R2, 0x3ff0000000000000, asm.DWord),
		asm.Xor.Reg(asm.R0, asm.R2))
	b.emitIsZero64(asm.R0, asm.R4, asm.R5)
	b.emit(asm.Mov.Imm(asm.R5, 0), asm.Sub.Reg(asm.R5, asm.R4),
		asm.LoadImm(asm.R2, 0x7fffffffffffffff, asm.DWord), asm.And.Reg(asm.R1, asm.R2),
		asm.And.Reg(asm.R1, asm.R5), asm.Or.Reg(asm.R1, asm.R3),
		asm.StoreMem(asm.R10, output, asm.R1, asm.DWord))
}

func (b *backend) emitIsZero64(value, result, scratch asm.Register) {
	b.emit(asm.Mov.Reg(scratch, value), asm.Mov.Imm(result, 0),
		asm.Sub.Reg(result, value), asm.Or.Reg(scratch, result), asm.RSh.Imm(scratch, 63),
		asm.Mov.Imm(result, 1), asm.Sub.Reg(result, scratch))
}

func (b *backend) storeFloat64SumState(left, right int16, subtract bool, sign, nonzero, overflow int16, scratch float64SumScratch, detectOverflow bool) {
	b.emit(
		asm.LoadMem(asm.R0, asm.R10, left, asm.DWord),
		asm.Mov.Reg(asm.R1, asm.R0), asm.LoadImm(asm.R2, -1<<63, asm.DWord),
		asm.And.Reg(asm.R1, asm.R2), asm.StoreMem(asm.R10, scratch.leftSign, asm.R1, asm.DWord),
		asm.LoadImm(asm.R2, 0x7fffffffffffffff, asm.DWord), asm.And.Reg(asm.R0, asm.R2),
		asm.StoreMem(asm.R10, scratch.leftAbs, asm.R0, asm.DWord),
		asm.LoadMem(asm.R0, asm.R10, right, asm.DWord),
		asm.Mov.Reg(asm.R1, asm.R0), asm.LoadImm(asm.R2, -1<<63, asm.DWord),
		asm.And.Reg(asm.R1, asm.R2),
	)
	if subtract {
		b.emit(asm.Xor.Reg(asm.R1, asm.R2))
	}
	b.emit(
		asm.StoreMem(asm.R10, scratch.rightSign, asm.R1, asm.DWord),
		asm.LoadImm(asm.R2, 0x7fffffffffffffff, asm.DWord), asm.And.Reg(asm.R0, asm.R2),
		asm.StoreMem(asm.R10, scratch.rightAbs, asm.R0, asm.DWord),
		asm.LoadMem(asm.R0, asm.R10, scratch.leftSign, asm.DWord),
		asm.LoadMem(asm.R1, asm.R10, scratch.rightSign, asm.DWord), asm.Xor.Reg(asm.R0, asm.R1),
		asm.RSh.Imm(asm.R0, 63), asm.Xor.Imm(asm.R0, 1),
		asm.StoreMem(asm.R10, scratch.sameSign, asm.R0, asm.DWord),
		asm.LoadMem(asm.R0, asm.R10, scratch.leftAbs, asm.DWord),
	)
	b.emitIsZero64(asm.R0, asm.R1, asm.R2)
	b.emit(asm.StoreMem(asm.R10, scratch.leftZero, asm.R1, asm.DWord),
		asm.LoadMem(asm.R0, asm.R10, scratch.rightAbs, asm.DWord))
	b.emitIsZero64(asm.R0, asm.R1, asm.R2)
	b.emit(asm.StoreMem(asm.R10, scratch.rightZero, asm.R1, asm.DWord),
		asm.LoadMem(asm.R0, asm.R10, scratch.leftAbs, asm.DWord),
		asm.LoadMem(asm.R1, asm.R10, scratch.rightAbs, asm.DWord), asm.Sub.Reg(asm.R0, asm.R1),
		asm.Mov.Reg(asm.R2, asm.R0), asm.RSh.Imm(asm.R2, 63),
		asm.Mov.Imm(asm.R3, 1), asm.Sub.Reg(asm.R3, asm.R2))
	b.emitIsZero64(asm.R0, asm.R4, asm.R5)
	b.emit(
		asm.Mov.Imm(asm.R5, 1), asm.Sub.Reg(asm.R5, asm.R4),
		asm.And.Reg(asm.R3, asm.R5), asm.StoreMem(asm.R10, scratch.leftGreater, asm.R3, asm.DWord),
		asm.Mov.Imm(asm.R5, 1), asm.Sub.Reg(asm.R5, asm.R4),
		asm.And.Reg(asm.R2, asm.R5), asm.StoreMem(asm.R10, scratch.rightGreater, asm.R2, asm.DWord),
		asm.LoadMem(asm.R0, asm.R10, scratch.leftSign, asm.DWord),
		asm.LoadMem(asm.R1, asm.R10, scratch.sameSign, asm.DWord),
		asm.LoadMem(asm.R2, asm.R10, scratch.leftGreater, asm.DWord), asm.Or.Reg(asm.R1, asm.R2),
		asm.Mov.Imm(asm.R3, 0), asm.Sub.Reg(asm.R3, asm.R1), asm.And.Reg(asm.R0, asm.R3),
		asm.LoadMem(asm.R4, asm.R10, scratch.rightSign, asm.DWord),
		asm.LoadMem(asm.R1, asm.R10, scratch.sameSign, asm.DWord), asm.Xor.Imm(asm.R1, 1),
		asm.LoadMem(asm.R2, asm.R10, scratch.rightGreater, asm.DWord), asm.And.Reg(asm.R1, asm.R2),
		asm.Mov.Imm(asm.R3, 0), asm.Sub.Reg(asm.R3, asm.R1), asm.And.Reg(asm.R4, asm.R3),
		asm.Or.Reg(asm.R0, asm.R4), asm.StoreMem(asm.R10, sign, asm.R0, asm.DWord),
		asm.LoadMem(asm.R0, asm.R10, scratch.leftZero, asm.DWord),
		asm.LoadMem(asm.R1, asm.R10, scratch.rightZero, asm.DWord), asm.And.Reg(asm.R0, asm.R1),
		asm.LoadMem(asm.R2, asm.R10, scratch.sameSign, asm.DWord), asm.Xor.Imm(asm.R2, 1),
		asm.LoadMem(asm.R3, asm.R10, scratch.leftGreater, asm.DWord),
		asm.LoadMem(asm.R4, asm.R10, scratch.rightGreater, asm.DWord), asm.Or.Reg(asm.R3, asm.R4),
		asm.Xor.Imm(asm.R3, 1), asm.And.Reg(asm.R2, asm.R3), asm.Or.Reg(asm.R0, asm.R2),
		asm.Mov.Imm(asm.R1, 1), asm.Sub.Reg(asm.R1, asm.R0),
		asm.StoreMem(asm.R10, nonzero, asm.R1, asm.DWord),
	)
	if !detectOverflow {
		return
	}

	// Keep the finite-sum overflow predicate branchless. This repair only uses
	// it to distinguish 0*finite from 0*Inf in Go's C99 special cases.
	b.emit(asm.LoadMem(asm.R0, asm.R10, scratch.leftAbs, asm.DWord),
		asm.RSh.Imm(asm.R0, 52), asm.Xor.Imm(asm.R0, 2046))
	b.emitIsZero64(asm.R0, asm.R1, asm.R2)
	b.emit(asm.StoreMem(asm.R10, scratch.leftZero, asm.R1, asm.DWord),
		asm.LoadMem(asm.R0, asm.R10, scratch.rightAbs, asm.DWord),
		asm.RSh.Imm(asm.R0, 52), asm.Xor.Imm(asm.R0, 2046))
	b.emitIsZero64(asm.R0, asm.R1, asm.R2)
	b.emit(asm.StoreMem(asm.R10, scratch.rightZero, asm.R1, asm.DWord),
		asm.LoadMem(asm.R0, asm.R10, scratch.leftAbs, asm.DWord),
		asm.RSh.Imm(asm.R0, 52), asm.Sub.Imm(asm.R0, 1993),
		asm.RSh.Imm(asm.R0, 63), asm.Mov.Imm(asm.R1, 1), asm.Sub.Reg(asm.R1, asm.R0),
		asm.StoreMem(asm.R10, scratch.leftGreater, asm.R1, asm.DWord),
		asm.LoadMem(asm.R0, asm.R10, scratch.rightAbs, asm.DWord),
		asm.RSh.Imm(asm.R0, 52), asm.Sub.Imm(asm.R0, 1993),
		asm.RSh.Imm(asm.R0, 63), asm.Mov.Imm(asm.R1, 1), asm.Sub.Reg(asm.R1, asm.R0),
		asm.StoreMem(asm.R10, scratch.rightGreater, asm.R1, asm.DWord),
		asm.LoadMem(asm.R0, asm.R10, scratch.leftZero, asm.DWord),
		asm.LoadMem(asm.R1, asm.R10, scratch.rightGreater, asm.DWord), asm.And.Reg(asm.R0, asm.R1),
		asm.LoadMem(asm.R2, asm.R10, scratch.rightZero, asm.DWord),
		asm.LoadMem(asm.R3, asm.R10, scratch.leftGreater, asm.DWord), asm.And.Reg(asm.R2, asm.R3),
		asm.Or.Reg(asm.R0, asm.R2),
		asm.LoadMem(asm.R1, asm.R10, scratch.sameSign, asm.DWord), asm.And.Reg(asm.R0, asm.R1),
		asm.StoreMem(asm.R10, overflow, asm.R0, asm.DWord))
}

func (b *backend) storeInfinityFromSumState(sign, nonzero, output int16) {
	b.emit(asm.LoadMem(asm.R0, asm.R10, nonzero, asm.DWord), asm.Mov.Imm(asm.R1, 0),
		asm.Sub.Reg(asm.R1, asm.R0), asm.Mov.Imm(asm.R2, -1), asm.Xor.Reg(asm.R2, asm.R1),
		asm.LoadMem(asm.R3, asm.R10, sign, asm.DWord),
		asm.LoadImm(asm.R4, 0x7ff0000000000000, asm.DWord), asm.Or.Reg(asm.R3, asm.R4),
		asm.And.Reg(asm.R3, asm.R1), asm.LoadImm(asm.R4, 0x7ff8000000000000, asm.DWord),
		asm.And.Reg(asm.R4, asm.R2), asm.Or.Reg(asm.R3, asm.R4),
		asm.StoreMem(asm.R10, output, asm.R3, asm.DWord))
}

func (b *backend) storeZeroFromSumState(sign, overflow, output int16) {
	b.emit(asm.LoadMem(asm.R0, asm.R10, overflow, asm.DWord), asm.Mov.Imm(asm.R1, 0),
		asm.Sub.Reg(asm.R1, asm.R0), asm.Mov.Imm(asm.R2, -1), asm.Xor.Reg(asm.R2, asm.R1),
		asm.LoadMem(asm.R3, asm.R10, sign, asm.DWord), asm.And.Reg(asm.R3, asm.R2),
		asm.LoadImm(asm.R4, 0x7ff8000000000000, asm.DWord), asm.And.Reg(asm.R4, asm.R1),
		asm.Or.Reg(asm.R3, asm.R4), asm.StoreMem(asm.R10, output, asm.R3, asm.DWord))
}

func (b *backend) storeSignedInfinityProduct(infinity, value, output int16) {
	b.emit(asm.LoadMem(asm.R0, asm.R10, value, asm.DWord),
		asm.Mov.Reg(asm.R1, asm.R0), asm.RSh.Imm(asm.R1, 52), asm.And.Imm(asm.R1, 0x7ff),
		asm.Xor.Imm(asm.R1, 0x7ff))
	b.emitIsZero64(asm.R1, asm.R2, asm.R3)
	b.emit(asm.LoadMem(asm.R1, asm.R10, value, asm.DWord),
		asm.LoadImm(asm.R3, 0x000fffffffffffff, asm.DWord), asm.And.Reg(asm.R1, asm.R3))
	b.emitIsZero64(asm.R1, asm.R4, asm.R5)
	b.emit(asm.Mov.Imm(asm.R3, 1), asm.Sub.Reg(asm.R3, asm.R4), asm.And.Reg(asm.R2, asm.R3),
		asm.LoadMem(asm.R1, asm.R10, value, asm.DWord),
		asm.LoadImm(asm.R3, 0x7fffffffffffffff, asm.DWord), asm.And.Reg(asm.R1, asm.R3))
	b.emitIsZero64(asm.R1, asm.R4, asm.R5)
	b.emit(asm.Or.Reg(asm.R2, asm.R4), asm.Mov.Imm(asm.R3, 1), asm.Sub.Reg(asm.R3, asm.R2),
		asm.Mov.Imm(asm.R4, 0), asm.Sub.Reg(asm.R4, asm.R3),
		asm.Mov.Imm(asm.R5, 0), asm.Sub.Reg(asm.R5, asm.R2),
		asm.LoadMem(asm.R0, asm.R10, value, asm.DWord), asm.LoadImm(asm.R1, -1<<63, asm.DWord),
		asm.And.Reg(asm.R0, asm.R1), asm.LoadMem(asm.R1, asm.R10, infinity, asm.DWord),
		asm.LoadImm(asm.R2, -1<<63, asm.DWord), asm.And.Reg(asm.R1, asm.R2),
		asm.Xor.Reg(asm.R0, asm.R1), asm.LoadImm(asm.R1, 0x7ff0000000000000, asm.DWord),
		asm.Or.Reg(asm.R0, asm.R1), asm.And.Reg(asm.R0, asm.R4),
		asm.LoadImm(asm.R1, 0x7ff8000000000000, asm.DWord), asm.And.Reg(asm.R1, asm.R5),
		asm.Or.Reg(asm.R0, asm.R1), asm.StoreMem(asm.R10, output, asm.R0, asm.DWord))
}

func (b *backend) lowerComplexDivisionC99(operation *InstructionIR, input [4]int16, result [2]softFloatResultRef, ratio, denominator, product, numerator int16, sumState [3]int16, sumScratch float64SumScratch) error {
	done := b.newLabel("complex_divide_c99_done")
	tryNumeratorInfinity := b.newLabel("complex_divide_c99_try_numerator_infinity")
	tryDenominatorInfinity := b.newLabel("complex_divide_c99_try_denominator_infinity")
	applyZeroDenominator := b.newLabel("complex_divide_c99_zero_denominator")
	zeroDenominatorAIsNaN := b.newLabel("complex_divide_c99_zero_denominator_a_nan")
	applyNumeratorInfinity := b.newLabel("complex_divide_c99_numerator_infinity")
	applyDenominatorInfinity := b.newLabel("complex_divide_c99_denominator_infinity")

	// Go's runtime repairs the C99 cases only when both ordinary Smith
	// quotients are NaN.
	for _, component := range result {
		b.branchNotFloat64Class(component.stack, floatBitNaN, done)
	}

	// A zero denominator returns signed infinities for each non-NaN numerator
	// component. A numerator consisting entirely of NaNs is left untouched.
	b.branchNotFloat64Class(input[2], floatBitZero, tryNumeratorInfinity)
	b.branchNotFloat64Class(input[3], floatBitZero, tryNumeratorInfinity)
	b.branchFloat64Class(input[0], floatBitNaN, zeroDenominatorAIsNaN)
	b.emit(asm.Ja.Label(applyZeroDenominator))
	b.mark(zeroDenominatorAIsNaN)
	b.branchFloat64Class(input[1], floatBitNaN, tryNumeratorInfinity)
	b.mark(applyZeroDenominator)
	b.storeInfinitySign(input[2], ratio)
	b.storeSignedInfinityProduct(ratio, input[0], result[0].stack)
	b.storeSignedInfinityProduct(ratio, input[1], result[1].stack)
	b.emit(asm.Ja.Label(done))

	// Infinite numerator divided by finite denominator.
	b.mark(tryNumeratorInfinity)
	b.branchFloat64Class(input[0], floatBitInfinity, applyNumeratorInfinity)
	b.branchFloat64Class(input[1], floatBitInfinity, applyNumeratorInfinity)
	b.emit(asm.Ja.Label(tryDenominatorInfinity))
	b.mark(applyNumeratorInfinity)
	b.branchNotFloat64Class(input[2], floatBitFinite, tryDenominatorInfinity)
	b.branchNotFloat64Class(input[3], floatBitFinite, tryDenominatorInfinity)
	b.storeInfAsOne(input[0], ratio)
	b.storeInfAsOne(input[1], denominator)
	b.storeSignedUnitProduct(ratio, input[2], product)
	b.storeSignedUnitProduct(denominator, input[3], numerator)
	b.storeFloat64SumState(product, numerator, false, sumState[0], sumState[1], sumState[2], sumScratch, false)
	b.storeInfinityFromSumState(sumState[0], sumState[1], result[0].stack)
	b.storeSignedUnitProduct(denominator, input[2], product)
	b.storeSignedUnitProduct(ratio, input[3], numerator)
	b.storeFloat64SumState(product, numerator, true, sumState[0], sumState[1], sumState[2], sumScratch, false)
	b.storeInfinityFromSumState(sumState[0], sumState[1], result[1].stack)
	b.emit(asm.Ja.Label(done))

	// Infinite denominator divided into a finite numerator returns signed
	// zeros computed with the same component operation order as Go.
	b.mark(tryDenominatorInfinity)
	b.branchFloat64Class(input[2], floatBitInfinity, applyDenominatorInfinity)
	b.branchFloat64Class(input[3], floatBitInfinity, applyDenominatorInfinity)
	b.emit(asm.Ja.Label(done))
	b.mark(applyDenominatorInfinity)
	b.branchNotFloat64Class(input[0], floatBitFinite, done)
	b.branchNotFloat64Class(input[1], floatBitFinite, done)
	b.storeInfAsOne(input[2], ratio)
	b.storeInfAsOne(input[3], denominator)
	b.storeSignedUnitProduct(ratio, input[0], product)
	b.storeSignedUnitProduct(denominator, input[1], numerator)
	b.storeFloat64SumState(product, numerator, false, sumState[0], sumState[1], sumState[2], sumScratch, true)
	b.storeZeroFromSumState(sumState[0], sumState[2], result[0].stack)
	b.storeSignedUnitProduct(ratio, input[1], product)
	b.storeSignedUnitProduct(denominator, input[0], numerator)
	b.storeFloat64SumState(product, numerator, true, sumState[0], sumState[1], sumState[2], sumScratch, true)
	b.storeZeroFromSumState(sumState[0], sumState[2], result[1].stack)
	b.mark(done)
	return nil
}


type softFloatScratch struct {
	rawLeft, rawRight                 int16
	signLeft, signRight               int16
	exponentLeft, exponentRight       int16
	fractionLeft, fractionRight       int16
	significandLeft, significandRight int16
	exponent, shift                   int16
	extendedLeft, extendedRight       int16
	significand, rounded              int16
	productHigh, productLow           int16
	product01, product10, product11   int16
	remainder, quotient               int16
}

func (b *backend) allocateSoftFloatScratch() (*softFloatScratch, error) {
	if b.softFloatScratch != nil {
		return b.softFloatScratch, nil
	}
	scratch := new(softFloatScratch)
	for _, offset := range []*int16{
		&scratch.rawLeft, &scratch.rawRight,
		&scratch.signLeft, &scratch.signRight,
		&scratch.exponentLeft, &scratch.exponentRight,
		&scratch.fractionLeft, &scratch.fractionRight,
		&scratch.significandLeft, &scratch.significandRight,
		&scratch.exponent, &scratch.shift,
		&scratch.extendedLeft, &scratch.extendedRight,
		&scratch.significand, &scratch.rounded,
		&scratch.productHigh, &scratch.productLow,
		&scratch.product01, &scratch.product10, &scratch.product11,
		&scratch.remainder, &scratch.quotient,
	} {
		allocated, err := b.allocate(8)
		if err != nil {
			return nil, err
		}
		*offset = allocated
	}
	b.softFloatScratch = scratch
	return scratch, nil
}

func (b *backend) loadSoftFloatSlot(offset int16, register asm.Register) {
	b.loadStack(register, offset, asm.DWord)
}

func (b *backend) storeSoftFloatSlot(offset int16, register asm.Register) {
	b.storeStack(offset, register, asm.DWord)
}

func (b *backend) lowerSoftFloatUnary(operation *InstructionIR) error {
	if operation == nil || len(operation.Args) != 1 {
		return FormatError("floating-point unary operation has invalid IR operands")
	}
	if operation.Token != token.ADD && operation.Token != token.SUB {
		return FormatError("floating-point unary operation %s is not supported", operation.Token)
	}
	width := scalarWidth(operation.Type)
	if width != 32 && width != 64 {
		return FormatError("floating-point unary operation requires float32 or float64, got %s", operation.Type)
	}
	if err := b.loadIR(operation.Args[0], asm.R0); err != nil {
		return err
	}
	if operation.Token == token.SUB {
		if width == 32 {
			b.emit(asm.Xor.Imm32(asm.R0, -1<<31))
		} else {
			b.emit(asm.LoadImm(asm.R1, -1<<63, asm.DWord), asm.Xor.Reg(asm.R0, asm.R1))
		}
	}
	if err := b.storeSoftFloatResultIR(operation, asm.R0); err != nil {
		return err
	}
	return nil
}

// lowerSoftFloatBinary lowers IEEE binary32/binary64 addition and subtraction
// using integer BPF operations. The implementation keeps guard, round, and
// sticky bits through alignment and rounds to nearest, ties to even.
func (b *backend) lowerSoftFloatBinary(operation *InstructionIR) error {
	if operation == nil || len(operation.Args) != 2 {
		return FormatError("software floating-point arithmetic has no operation")
	}
	leftType, rightType := b.irOperandType(operation, 0), b.irOperandType(operation, 1)
	operator := operation.Token
	width := scalarWidth(operation.Type)
	finiteOnly := false
	if override := b.softFloatOverride; override != nil {
		if !isComplex(leftType) || !isComplex(rightType) || !isComplex(operation.Type) ||
			!sameType(leftType, rightType) || !sameType(leftType, operation.Type) ||
			(complexComponentWidth(operation.Type) != override.width &&
				!(complexComponentWidth(operation.Type) == 32 && override.width == 64 &&
					(operation.Token == token.MUL || operation.Token == token.QUO))) {
			return FormatError("complex floating-point operation requires matching complex operands")
		}
		operator = override.operator
		width = override.width
		finiteOnly = override.finiteOnly
	} else if !isFloat(leftType) || !isFloat(rightType) ||
		!sameType(leftType, rightType) || !sameType(leftType, operation.Type) {
		return FormatError("software floating-point arithmetic requires identical float operands and result")
	}
	switch operator {
	case token.MUL:
		return b.lowerSoftFloatMultiply(operation)
	case token.QUO:
		return b.lowerSoftFloatDivide(operation)
	case token.ADD, token.SUB:
	default:
		return FormatError("software floating-point arithmetic does not support %s", operator)
	}
	if width != 32 && width != 64 {
		return FormatError("software floating-point arithmetic does not support %d-bit values", width)
	}
	fractionBits, exponentBits, bias := 23, 8, 127
	if width == 64 {
		fractionBits, exponentBits, bias = 52, 11, 1023
	}
	maxExponent := uint64(1<<exponentBits - 1)
	maxFiniteExponent := int64(maxExponent-1) - int64(bias)
	minNormalExponent := int64(1 - bias)
	hiddenBit := uint64(1) << fractionBits
	quietNaNBit := hiddenBit >> 1
	fractionMask := hiddenBit - 1
	exponentMask := maxExponent << fractionBits
	signMask := uint64(1) << (width - 1)
	scratch, err := b.allocateSoftFloatScratch()
	if err != nil {
		return err
	}

	// Subtraction is addition after changing the right operand's sign. Keep
	// that effective operand in scratch so zero and infinity fast paths agree.
	if err := b.loadSoftFloatOperandIR(operation.Args[0], true, asm.R0); err != nil {
		return err
	}
	if width == 32 {
		b.emit(asm.Mov.Reg32(asm.R0, asm.R0))
	}
	b.storeSoftFloatSlot(scratch.rawLeft, asm.R0)
	if err := b.loadSoftFloatOperandIR(operation.Args[1], false, asm.R0); err != nil {
		return err
	}
	if width == 32 {
		b.emit(asm.Mov.Reg32(asm.R0, asm.R0))
	}
	if operator == token.SUB {
		b.loadFloatMask(asm.R1, signMask, width)
		b.emit(asm.Xor.Reg(asm.R0, asm.R1))
	}
	b.storeSoftFloatSlot(scratch.rawRight, asm.R0)

	extract := func(raw, sign, exponent, fraction int16) {
		b.loadSoftFloatSlot(raw, asm.R0)
		b.loadFloatMask(asm.R1, signMask, width)
		b.emit(asm.And.Reg(asm.R0, asm.R1))
		b.storeSoftFloatSlot(sign, asm.R0)

		b.loadSoftFloatSlot(raw, asm.R0)
		b.emit(asm.RSh.Imm(asm.R0, int32(fractionBits)), asm.And.Imm(asm.R0, int32(maxExponent)))
		b.storeSoftFloatSlot(exponent, asm.R0)

		b.loadSoftFloatSlot(raw, asm.R0)
		b.loadFloatMask(asm.R1, fractionMask, width)
		b.emit(asm.And.Reg(asm.R0, asm.R1))
		b.storeSoftFloatSlot(fraction, asm.R0)
	}
	extract(scratch.rawLeft, scratch.signLeft, scratch.exponentLeft, scratch.fractionLeft)
	extract(scratch.rawRight, scratch.signRight, scratch.exponentRight, scratch.fractionRight)

	label := func(name string) string { return b.newLabel("softfloat_" + name) }
	done := label("done")
	notLeftSpecial := label("not_left_special")
	leftInfinity := label("left_infinity")
	checkRightSpecial := label("check_right_special")
	finite := label("finite")
	notNaN := label("not_nan")
	finiteOperands := label("finite_operands")

	// NaNs produce a quiet NaN; opposite infinities do as well. Payload and
	// sign selection are intentionally unspecified by the Go operation.
	if finiteOnly {
		// The complex64 division fast path proves finite operands. Keep signed
		// zero behavior exact before entering the normal-only arithmetic core.
		leftNonzero := label("finite_left_nonzero")
		rightResult := label("finite_right_result")
		b.loadSoftFloatSlot(scratch.exponentLeft, asm.R0)
		b.emit(asm.JNE.Imm(asm.R0, 0, leftNonzero))
		b.loadSoftFloatSlot(scratch.fractionLeft, asm.R0)
		b.emit(asm.JNE.Imm(asm.R0, 0, leftNonzero))
		b.loadSoftFloatSlot(scratch.exponentRight, asm.R0)
		b.emit(asm.JNE.Imm(asm.R0, 0, rightResult))
		b.loadSoftFloatSlot(scratch.fractionRight, asm.R0)
		b.emit(asm.JNE.Imm(asm.R0, 0, rightResult))
		b.loadSoftFloatSlot(scratch.signLeft, asm.R0)
		b.loadSoftFloatSlot(scratch.signRight, asm.R1)
		b.emit(asm.And.Reg(asm.R0, asm.R1), asm.Ja.Label(done))
		b.mark(rightResult)
		b.loadSoftFloatSlot(scratch.rawRight, asm.R0)
		b.emit(asm.Ja.Label(done))
		b.mark(leftNonzero)
		b.loadSoftFloatSlot(scratch.exponentRight, asm.R0)
		b.emit(asm.JNE.Imm(asm.R0, 0, finiteOperands))
		b.loadSoftFloatSlot(scratch.fractionRight, asm.R0)
		b.emit(asm.JNE.Imm(asm.R0, 0, finiteOperands))
		b.loadSoftFloatSlot(scratch.rawLeft, asm.R0)
		b.emit(asm.Ja.Label(done))
	} else {
		b.loadSoftFloatSlot(scratch.exponentLeft, asm.R0)
		b.emit(asm.JNE.Imm(asm.R0, int32(maxExponent), notLeftSpecial))
		b.loadSoftFloatSlot(scratch.fractionLeft, asm.R0)
		b.emit(asm.JNE.Imm(asm.R0, 0, notNaN))
		b.loadSoftFloatSlot(scratch.exponentRight, asm.R0)
		b.emit(asm.JNE.Imm(asm.R0, int32(maxExponent), leftInfinity))
		b.loadSoftFloatSlot(scratch.fractionRight, asm.R0)
		b.emit(asm.JNE.Imm(asm.R0, 0, notNaN))
		b.loadSoftFloatSlot(scratch.signLeft, asm.R0)
		b.loadSoftFloatSlot(scratch.signRight, asm.R1)
		b.emit(asm.JNE.Reg(asm.R0, asm.R1, notNaN), asm.Ja.Label(leftInfinity))
		b.mark(notLeftSpecial)
		b.emit(asm.Ja.Label(checkRightSpecial))
		b.mark(leftInfinity)
		b.loadSoftFloatSlot(scratch.rawLeft, asm.R0)
		b.emit(asm.Ja.Label(done))
		b.mark(checkRightSpecial)
		b.loadSoftFloatSlot(scratch.exponentRight, asm.R0)
		b.emit(asm.JNE.Imm(asm.R0, int32(maxExponent), finite))
		b.loadSoftFloatSlot(scratch.fractionRight, asm.R0)
		b.emit(asm.JNE.Imm(asm.R0, 0, notNaN))
		b.loadSoftFloatSlot(scratch.rawRight, asm.R0)
		b.emit(asm.Ja.Label(done))
		b.mark(notNaN)
		b.emit(asm.LoadImm(asm.R0, int64(exponentMask|quietNaNBit), asm.DWord), asm.Ja.Label(done))
		b.mark(finite)

		// Preserve the exact nonzero operand when the other operand is zero.
		leftNonzero := label("left_nonzero")
		rightResult := label("right_result")
		zeroResult := label("zero_result")
		b.loadSoftFloatSlot(scratch.exponentLeft, asm.R0)
		b.emit(asm.JNE.Imm(asm.R0, 0, leftNonzero))
		b.loadSoftFloatSlot(scratch.fractionLeft, asm.R0)
		b.emit(asm.JNE.Imm(asm.R0, 0, leftNonzero))
		b.loadSoftFloatSlot(scratch.exponentRight, asm.R0)
		b.emit(asm.JNE.Imm(asm.R0, 0, rightResult))
		b.loadSoftFloatSlot(scratch.fractionRight, asm.R0)
		b.emit(asm.JNE.Imm(asm.R0, 0, rightResult), asm.Ja.Label(zeroResult))
		b.mark(leftNonzero)
		b.loadSoftFloatSlot(scratch.exponentRight, asm.R0)
		b.emit(asm.JNE.Imm(asm.R0, 0, finiteOperands))
		b.loadSoftFloatSlot(scratch.fractionRight, asm.R0)
		b.emit(asm.JNE.Imm(asm.R0, 0, finiteOperands))
		b.loadSoftFloatSlot(scratch.rawLeft, asm.R0)
		b.emit(asm.Ja.Label(done))
		b.mark(rightResult)
		b.loadSoftFloatSlot(scratch.rawRight, asm.R0)
		b.emit(asm.Ja.Label(done))
		b.mark(zeroResult)
		b.loadSoftFloatSlot(scratch.signLeft, asm.R0)
		b.loadSoftFloatSlot(scratch.signRight, asm.R1)
		b.emit(asm.And.Reg(asm.R0, asm.R1), asm.Ja.Label(done))
	}
	b.mark(finiteOperands)

	makeSignificand := func(exponent, fraction, significand int16) {
		if finiteOnly {
			b.loadSoftFloatSlot(fraction, asm.R0)
			b.loadFloatMask(asm.R1, hiddenBit, width)
			b.emit(asm.Or.Reg(asm.R0, asm.R1))
			b.storeSoftFloatSlot(significand, asm.R0)
			return
		}
		withoutHiddenBit := label("without_hidden_bit")
		b.loadSoftFloatSlot(fraction, asm.R0)
		b.loadSoftFloatSlot(exponent, asm.R1)
		b.emit(asm.JEq.Imm(asm.R1, 0, withoutHiddenBit))
		b.loadFloatMask(asm.R2, hiddenBit, width)
		b.emit(asm.Or.Reg(asm.R0, asm.R2))
		b.mark(withoutHiddenBit)
		b.storeSoftFloatSlot(significand, asm.R0)
	}
	makeSignificand(scratch.exponentLeft, scratch.fractionLeft, scratch.significandLeft)
	makeSignificand(scratch.exponentRight, scratch.fractionRight, scratch.significandRight)

	makeUnbiasedExponent := func(exponent int16) {
		if finiteOnly {
			b.loadSoftFloatSlot(exponent, asm.R0)
			b.emit(asm.Sub.Imm(asm.R0, int32(bias)))
			b.storeSoftFloatSlot(exponent, asm.R0)
			return
		}
		normalExponent := label("normal_exponent")
		exponentReady := label("exponent_ready")
		b.loadSoftFloatSlot(exponent, asm.R0)
		b.emit(asm.JNE.Imm(asm.R0, 0, normalExponent), asm.LoadImm(asm.R0, minNormalExponent, asm.DWord), asm.Ja.Label(exponentReady))
		b.mark(normalExponent)
		b.emit(asm.Sub.Imm(asm.R0, int32(bias)))
		b.mark(exponentReady)
		b.storeSoftFloatSlot(exponent, asm.R0)
	}
	makeUnbiasedExponent(scratch.exponentLeft)
	makeUnbiasedExponent(scratch.exponentRight)

	// Align the larger magnitude on the left; this also chooses the sign for
	// cancellation and for an underflowed result.
	leftMagnitude := label("left_magnitude")
	swapMagnitude := label("swap_magnitude")
	sameExponent := label("same_exponent")
	b.loadSoftFloatSlot(scratch.exponentLeft, asm.R0)
	b.loadSoftFloatSlot(scratch.exponentRight, asm.R1)
	b.emit(asm.JSGT.Reg(asm.R0, asm.R1, leftMagnitude), asm.JEq.Reg(asm.R0, asm.R1, sameExponent), asm.Ja.Label(swapMagnitude))
	b.mark(sameExponent)
	b.loadSoftFloatSlot(scratch.significandLeft, asm.R0)
	b.loadSoftFloatSlot(scratch.significandRight, asm.R1)
	b.emit(asm.JGE.Reg(asm.R0, asm.R1, leftMagnitude))
	b.mark(swapMagnitude)
	swap := func(left, right int16) {
		b.loadSoftFloatSlot(left, asm.R0)
		b.loadSoftFloatSlot(right, asm.R1)
		b.storeSoftFloatSlot(left, asm.R1)
		b.storeSoftFloatSlot(right, asm.R0)
	}
	swap(scratch.signLeft, scratch.signRight)
	swap(scratch.exponentLeft, scratch.exponentRight)
	swap(scratch.significandLeft, scratch.significandRight)
	b.mark(leftMagnitude)

	b.loadSoftFloatSlot(scratch.exponentLeft, asm.R0)
	b.loadSoftFloatSlot(scratch.exponentRight, asm.R1)
	b.emit(asm.Sub.Reg(asm.R0, asm.R1))
	b.storeSoftFloatSlot(scratch.shift, asm.R0)
	b.loadSoftFloatSlot(scratch.significandLeft, asm.R0)
	b.emit(asm.LSh.Imm(asm.R0, 3))
	b.storeSoftFloatSlot(scratch.extendedLeft, asm.R0)
	b.loadSoftFloatSlot(scratch.significandRight, asm.R0)
	b.emit(asm.LSh.Imm(asm.R0, 3))
	b.storeSoftFloatSlot(scratch.extendedRight, asm.R0)
	b.loadSoftFloatSlot(scratch.extendedRight, asm.R0)
	b.loadSoftFloatSlot(scratch.shift, asm.R1)
	b.emitSoftFloatShiftRightJam(label)
	b.storeSoftFloatSlot(scratch.extendedRight, asm.R0)

	subtractSignificands := label("subtract_significands")
	addCarry := label("add_carry")
	addDone := label("add_done")
	round := label("round")
	b.loadSoftFloatSlot(scratch.signLeft, asm.R0)
	b.loadSoftFloatSlot(scratch.signRight, asm.R1)
	b.emit(asm.JNE.Reg(asm.R0, asm.R1, subtractSignificands))
	b.loadSoftFloatSlot(scratch.extendedLeft, asm.R0)
	b.loadSoftFloatSlot(scratch.extendedRight, asm.R1)
	b.emit(asm.Add.Reg(asm.R0, asm.R1))
	b.storeSoftFloatSlot(scratch.significand, asm.R0)
	b.loadFloatMask(asm.R1, hiddenBit<<4, width)
	b.emit(asm.JGE.Reg(asm.R0, asm.R1, addCarry), asm.Ja.Label(addDone))
	b.mark(addCarry)
	b.loadSoftFloatSlot(scratch.significand, asm.R0)
	b.emit(asm.Mov.Imm(asm.R1, 1))
	b.emitSoftFloatShiftRightJam(label)
	b.storeSoftFloatSlot(scratch.significand, asm.R0)
	b.loadSoftFloatSlot(scratch.exponentLeft, asm.R0)
	b.emit(asm.Add.Imm(asm.R0, 1))
	b.storeSoftFloatSlot(scratch.exponentLeft, asm.R0)
	b.mark(addDone)
	b.emit(asm.Ja.Label(round))

	// Opposite signs subtract magnitudes. A bounded static normalization
	// sequence avoids an unbounded BPF loop and keeps verifier state finite.
	// The round label is emitted after subtraction so both paths share rounding.
	b.mark(subtractSignificands)
	b.loadSoftFloatSlot(scratch.extendedLeft, asm.R0)
	b.loadSoftFloatSlot(scratch.extendedRight, asm.R1)
	cancellation := label("cancellation")
	b.emit(asm.Sub.Reg(asm.R0, asm.R1), asm.JEq.Imm(asm.R0, 0, cancellation))
	b.storeSoftFloatSlot(scratch.significand, asm.R0)
	normalized := label("normalized")
	targetSignificand := hiddenBit << 3
	if finiteOnly {
		// A complex64 quotient's binary64 intermediate range stays normal. Find
		// the leading bit with a fixed SWAR popcount instead of emitting one
		// verifier branch for every possible cancellation position.
		b.loadSoftFloatSlot(scratch.significand, asm.R0)
		b.emit(asm.Mov.Reg(asm.R1, asm.R0), asm.RSh.Imm(asm.R1, 1), asm.Or.Reg(asm.R0, asm.R1),
			asm.Mov.Reg(asm.R1, asm.R0), asm.RSh.Imm(asm.R1, 2), asm.Or.Reg(asm.R0, asm.R1),
			asm.Mov.Reg(asm.R1, asm.R0), asm.RSh.Imm(asm.R1, 4), asm.Or.Reg(asm.R0, asm.R1),
			asm.Mov.Reg(asm.R1, asm.R0), asm.RSh.Imm(asm.R1, 8), asm.Or.Reg(asm.R0, asm.R1),
			asm.Mov.Reg(asm.R1, asm.R0), asm.RSh.Imm(asm.R1, 16), asm.Or.Reg(asm.R0, asm.R1),
			asm.Mov.Reg(asm.R1, asm.R0), asm.RSh.Imm(asm.R1, 32), asm.Or.Reg(asm.R0, asm.R1))
		b.emit(asm.Mov.Reg(asm.R1, asm.R0), asm.RSh.Imm(asm.R1, 1))
		b.emit(asm.LoadImm(asm.R2, 0x5555555555555555, asm.DWord))
		b.emit(asm.And.Reg(asm.R1, asm.R2), asm.Sub.Reg(asm.R0, asm.R1),
			asm.Mov.Reg(asm.R1, asm.R0))
		b.emit(asm.LoadImm(asm.R2, 0x3333333333333333, asm.DWord), asm.And.Reg(asm.R1, asm.R2),
			asm.Mov.Reg(asm.R2, asm.R0), asm.RSh.Imm(asm.R2, 2))
		b.emit(asm.LoadImm(asm.R3, 0x3333333333333333, asm.DWord), asm.And.Reg(asm.R2, asm.R3),
			asm.Add.Reg(asm.R1, asm.R2),
			asm.Mov.Reg(asm.R0, asm.R1), asm.Mov.Reg(asm.R2, asm.R1), asm.RSh.Imm(asm.R2, 4),
			asm.Add.Reg(asm.R0, asm.R2))
		b.emit(asm.LoadImm(asm.R2, 0x0f0f0f0f0f0f0f0f, asm.DWord), asm.And.Reg(asm.R0, asm.R2),
			asm.LoadImm(asm.R1, 0x0101010101010101, asm.DWord),
			asm.Mul.Reg(asm.R0, asm.R1), asm.RSh.Imm(asm.R0, 56), asm.Mov.Imm(asm.R1, 56),
			asm.Sub.Reg(asm.R1, asm.R0), asm.StoreMem(asm.R10, scratch.shift, asm.R1, asm.DWord),
			asm.LoadMem(asm.R0, asm.R10, scratch.significand, asm.DWord), asm.LSh.Reg(asm.R0, asm.R1))
		b.storeSoftFloatSlot(scratch.significand, asm.R0)
		b.loadSoftFloatSlot(scratch.exponentLeft, asm.R0)
		b.emit(asm.Sub.Reg(asm.R0, asm.R1))
		b.storeSoftFloatSlot(scratch.exponentLeft, asm.R0)
		b.emit(asm.Ja.Label(round))
	} else {
		for range fractionBits + 1 {
			b.loadSoftFloatSlot(scratch.significand, asm.R0)
			b.loadFloatMask(asm.R1, targetSignificand, width)
			b.emit(asm.JGE.Reg(asm.R0, asm.R1, normalized), asm.LSh.Imm(asm.R0, 1))
			b.storeSoftFloatSlot(scratch.significand, asm.R0)
			b.loadSoftFloatSlot(scratch.exponentLeft, asm.R0)
			b.emit(asm.Sub.Imm(asm.R0, 1))
			b.storeSoftFloatSlot(scratch.exponentLeft, asm.R0)
		}
		b.mark(normalized)
		belowNormal := label("below_normal")
		pack := label("pack")
		b.loadSoftFloatSlot(scratch.exponentLeft, asm.R0)
		b.emit(asm.LoadImm(asm.R1, minNormalExponent, asm.DWord), asm.JSLT.Reg(asm.R0, asm.R1, belowNormal), asm.Ja.Label(pack))
		b.mark(belowNormal)
		b.emit(asm.Sub.Reg(asm.R1, asm.R0))
		b.loadSoftFloatSlot(scratch.significand, asm.R0)
		b.emitSoftFloatShiftRightJam(label)
		b.storeSoftFloatSlot(scratch.significand, asm.R0)
		b.emit(asm.LoadImm(asm.R0, minNormalExponent, asm.DWord))
		b.storeSoftFloatSlot(scratch.exponentLeft, asm.R0)
		b.mark(pack)
		b.emit(asm.Ja.Label(round))
	}
	b.mark(cancellation)
	b.emit(asm.Mov.Imm(asm.R0, 0), asm.Ja.Label(done))
	b.mark(round)

	b.loadSoftFloatSlot(scratch.significand, asm.R0)
	b.emit(asm.RSh.Imm(asm.R0, 3))
	b.storeSoftFloatSlot(scratch.rounded, asm.R0)
	b.loadSoftFloatSlot(scratch.significand, asm.R0)
	b.emit(asm.And.Imm(asm.R0, 7), asm.Mov.Imm(asm.R1, 4))
	roundUp := label("round_up")
	roundDone := label("round_done")
	b.emit(asm.JGT.Reg(asm.R0, asm.R1, roundUp), asm.JLT.Reg(asm.R0, asm.R1, roundDone))
	b.loadSoftFloatSlot(scratch.rounded, asm.R0)
	b.emit(asm.And.Imm(asm.R0, 1), asm.JNE.Imm(asm.R0, 0, roundUp), asm.Ja.Label(roundDone))
	b.mark(roundUp)
	b.loadSoftFloatSlot(scratch.rounded, asm.R0)
	b.emit(asm.Add.Imm(asm.R0, 1))
	b.storeSoftFloatSlot(scratch.rounded, asm.R0)
	b.mark(roundDone)

	roundedNormalized := label("rounded_normalized")
	b.loadSoftFloatSlot(scratch.rounded, asm.R0)
	b.loadFloatMask(asm.R1, hiddenBit<<1, width)
	b.emit(asm.JLT.Reg(asm.R0, asm.R1, roundedNormalized), asm.RSh.Imm(asm.R0, 1))
	b.storeSoftFloatSlot(scratch.rounded, asm.R0)
	b.loadSoftFloatSlot(scratch.exponentLeft, asm.R0)
	b.emit(asm.Add.Imm(asm.R0, 1))
	b.storeSoftFloatSlot(scratch.exponentLeft, asm.R0)
	b.mark(roundedNormalized)
	if finiteOnly {
		// The caller's complex64 input bounds rule out binary64 overflow and
		// underflow here. The cancellation edge above already stores +0.
		b.loadSoftFloatSlot(scratch.exponentLeft, asm.R0)
		b.emit(asm.Add.Imm(asm.R0, int32(bias)), asm.LSh.Imm(asm.R0, int32(fractionBits)))
		b.loadSoftFloatSlot(scratch.rounded, asm.R2)
		b.loadFloatMask(asm.R3, fractionMask, width)
		b.emit(asm.And.Reg(asm.R2, asm.R3), asm.Or.Reg(asm.R0, asm.R2))
		b.loadSoftFloatSlot(scratch.signLeft, asm.R1)
		b.emit(asm.Or.Reg(asm.R0, asm.R1))
		b.mark(done)
		return b.storeSoftFloatResultIR(operation, asm.R0)
	}

	overflow := label("overflow")
	notOverflow := label("not_overflow")
	b.loadSoftFloatSlot(scratch.exponentLeft, asm.R0)
	b.emit(asm.JSGT.Imm(asm.R0, int32(maxFiniteExponent), overflow), asm.Ja.Label(notOverflow))
	b.mark(overflow)
	b.loadSoftFloatSlot(scratch.signLeft, asm.R0)
	b.emit(asm.LoadImm(asm.R1, int64(exponentMask), asm.DWord), asm.Or.Reg(asm.R0, asm.R1), asm.Ja.Label(done))
	b.mark(notOverflow)

	zeroRounded := label("zero_rounded")
	subnormal := label("subnormal")
	normal := label("normal")
	b.loadSoftFloatSlot(scratch.rounded, asm.R0)
	b.emit(asm.JEq.Imm(asm.R0, 0, zeroRounded))
	b.loadFloatMask(asm.R1, hiddenBit, width)
	b.emit(asm.JLT.Reg(asm.R0, asm.R1, subnormal), asm.Ja.Label(normal))
	b.mark(zeroRounded)
	b.loadSoftFloatSlot(scratch.signLeft, asm.R0)
	b.emit(asm.Ja.Label(done))
	b.mark(subnormal)
	b.loadSoftFloatSlot(scratch.signLeft, asm.R0)
	b.loadSoftFloatSlot(scratch.rounded, asm.R1)
	b.emit(asm.Or.Reg(asm.R0, asm.R1))
	if width == 32 {
		b.emit(asm.Mov.Reg32(asm.R0, asm.R0))
	}
	b.emit(asm.Ja.Label(done))
	b.mark(normal)
	b.loadSoftFloatSlot(scratch.exponentLeft, asm.R0)
	b.emit(asm.Add.Imm(asm.R0, int32(bias)), asm.LSh.Imm(asm.R0, int32(fractionBits)))
	b.loadSoftFloatSlot(scratch.rounded, asm.R2)
	b.loadFloatMask(asm.R3, fractionMask, width)
	b.emit(asm.And.Reg(asm.R2, asm.R3), asm.Or.Reg(asm.R0, asm.R2))
	b.loadSoftFloatSlot(scratch.signLeft, asm.R1)
	b.emit(asm.Or.Reg(asm.R0, asm.R1))
	if width == 32 {
		b.emit(asm.Mov.Reg32(asm.R0, asm.R0))
	}
	b.mark(done)
	return b.storeSoftFloatResultIR(operation, asm.R0)
}

func (b *backend) emitSoftFloatShiftRightJam(label func(string) string) {
	done := label("jam_done")
	large := label("jam_large")
	zero := label("jam_zero")
	b.emit(asm.Mov.Reg(asm.R2, asm.R0), asm.JEq.Imm(asm.R1, 0, done), asm.JGE.Imm(asm.R1, 64, large))
	b.emit(asm.Mov.Reg(asm.R3, asm.R1), asm.RSh.Reg(asm.R0, asm.R3), asm.Mov.Reg(asm.R4, asm.R0),
		asm.LSh.Reg(asm.R4, asm.R3), asm.Sub.Reg(asm.R2, asm.R4), asm.JEq.Imm(asm.R2, 0, done),
		asm.Or.Imm(asm.R0, 1), asm.Ja.Label(done))
	b.mark(large)
	b.emit(asm.JEq.Imm(asm.R2, 0, zero), asm.Mov.Imm(asm.R0, 1), asm.Ja.Label(done))
	b.mark(zero)
	b.emit(asm.Mov.Imm(asm.R0, 0))
	b.mark(done)
}

func (b *backend) lowerSoftFloatMultiply(operation *InstructionIR) error {
	return b.lowerSoftFloatProductOrQuotient(operation, false)
}

func (b *backend) lowerSoftFloatDivide(operation *InstructionIR) error {
	return b.lowerSoftFloatProductOrQuotient(operation, true)
}

func (b *backend) lowerSoftFloatProductOrQuotient(operation *InstructionIR, divide bool) error {
	if operation == nil || len(operation.Args) != 2 {
		return FormatError("software floating-point arithmetic has no operation")
	}
	leftType, rightType := b.irOperandType(operation, 0), b.irOperandType(operation, 1)
	operator := operation.Token
	width := scalarWidth(operation.Type)
	finiteOnly := false
	if override := b.softFloatOverride; override != nil {
		if !isComplex(leftType) || !isComplex(rightType) || !isComplex(operation.Type) ||
			!sameType(leftType, rightType) || !sameType(leftType, operation.Type) ||
			(complexComponentWidth(operation.Type) != override.width &&
				!(complexComponentWidth(operation.Type) == 32 && override.width == 64 &&
					(operation.Token == token.MUL || operation.Token == token.QUO))) {
			return FormatError("complex floating-point operation requires matching complex operands")
		}
		operator = override.operator
		width = override.width
		finiteOnly = override.finiteOnly
	} else if !isFloat(leftType) || !isFloat(rightType) ||
		!sameType(leftType, rightType) || !sameType(leftType, operation.Type) {
		return FormatError("software floating-point arithmetic requires identical float operands and result")
	}
	expectedOperation := token.MUL
	operationName := "multiplication"
	if divide {
		expectedOperation = token.QUO
		operationName = "division"
	}
	if operator != expectedOperation {
		return FormatError("software floating-point %s received operation %s", operationName, operator)
	}
	if width != 32 && width != 64 {
		return FormatError("software floating-point %s does not support %d-bit values", operationName, width)
	}
	fractionBits, exponentBits, bias := 23, 8, 127
	if width == 64 {
		fractionBits, exponentBits, bias = 52, 11, 1023
	}
	maxExponent := uint64(1<<exponentBits - 1)
	maxFiniteExponent := int64(maxExponent-1) - int64(bias)
	minNormalExponent := int64(1 - bias)
	hiddenBit := uint64(1) << fractionBits
	quietNaNBit := hiddenBit >> 1
	fractionMask := hiddenBit - 1
	exponentMask := maxExponent << fractionBits
	signMask := uint64(1) << (width - 1)
	scratch, err := b.allocateSoftFloatScratch()
	if err != nil {
		return err
	}
	label := func(name string) string { return b.newLabel("softfloat_" + name) }
	done := label("done")

	if err := b.loadSoftFloatOperandIR(operation.Args[0], true, asm.R0); err != nil {
		return err
	}
	if width == 32 {
		b.emit(asm.Mov.Reg32(asm.R0, asm.R0))
	}
	b.storeSoftFloatSlot(scratch.rawLeft, asm.R0)
	if err := b.loadSoftFloatOperandIR(operation.Args[1], false, asm.R0); err != nil {
		return err
	}
	if width == 32 {
		b.emit(asm.Mov.Reg32(asm.R0, asm.R0))
	}
	b.storeSoftFloatSlot(scratch.rawRight, asm.R0)

	decode := func(raw, sign, exponent, fraction int16) {
		b.loadSoftFloatSlot(raw, asm.R0)
		b.loadFloatMask(asm.R1, signMask, width)
		b.emit(asm.And.Reg(asm.R0, asm.R1))
		b.storeSoftFloatSlot(sign, asm.R0)

		b.loadSoftFloatSlot(raw, asm.R0)
		b.emit(asm.RSh.Imm(asm.R0, int32(fractionBits)), asm.And.Imm(asm.R0, int32(maxExponent)))
		b.storeSoftFloatSlot(exponent, asm.R0)

		b.loadSoftFloatSlot(raw, asm.R0)
		b.loadFloatMask(asm.R1, fractionMask, width)
		b.emit(asm.And.Reg(asm.R0, asm.R1))
		b.storeSoftFloatSlot(fraction, asm.R0)
	}
	decode(scratch.rawLeft, scratch.signLeft, scratch.exponentLeft, scratch.fractionLeft)
	decode(scratch.rawRight, scratch.signRight, scratch.exponentRight, scratch.fractionRight)
	b.loadSoftFloatSlot(scratch.signLeft, asm.R0)
	b.loadSoftFloatSlot(scratch.signRight, asm.R1)
	b.emit(asm.Xor.Reg(asm.R0, asm.R1))
	b.storeSoftFloatSlot(scratch.signLeft, asm.R0)
	finiteNonzero := label("finite_nonzero")
	if finiteOnly {
		if divide {
			nonzeroNumerator := label("nonzero_numerator")
			b.loadSoftFloatSlot(scratch.exponentLeft, asm.R0)
			b.emit(asm.JNE.Imm(asm.R0, 0, nonzeroNumerator))
			b.loadSoftFloatSlot(scratch.fractionLeft, asm.R0)
			b.emit(asm.JNE.Imm(asm.R0, 0, nonzeroNumerator))
			b.loadSoftFloatSlot(scratch.signLeft, asm.R0)
			b.emit(asm.Ja.Label(done))
			b.mark(nonzeroNumerator)
		} else {
			nonzeroProductLeft := label("nonzero_product_left")
			nonzeroProductRight := label("nonzero_product_right")
			b.loadSoftFloatSlot(scratch.exponentLeft, asm.R0)
			b.emit(asm.JNE.Imm(asm.R0, 0, nonzeroProductLeft))
			b.loadSoftFloatSlot(scratch.fractionLeft, asm.R0)
			b.emit(asm.JNE.Imm(asm.R0, 0, nonzeroProductLeft))
			b.loadSoftFloatSlot(scratch.signLeft, asm.R0)
			b.emit(asm.Ja.Label(done))
			b.mark(nonzeroProductLeft)
			b.loadSoftFloatSlot(scratch.exponentRight, asm.R0)
			b.emit(asm.JNE.Imm(asm.R0, 0, nonzeroProductRight))
			b.loadSoftFloatSlot(scratch.fractionRight, asm.R0)
			b.emit(asm.JNE.Imm(asm.R0, 0, nonzeroProductRight))
			b.loadSoftFloatSlot(scratch.signLeft, asm.R0)
			b.emit(asm.Ja.Label(done))
			b.mark(nonzeroProductRight)
		}
		b.emit(asm.Ja.Label(finiteNonzero))
	} else {

		notLeftNaN := label("not_left_nan")
		notRightNaN := label("not_right_nan")
		leftInfinity := label("left_infinity")
		checkRightInfinity := label("check_right_infinity")
		finite := label("finite")
		nan := label("nan")
		infinity := label("infinity")
		zero := label("zero")

		b.loadSoftFloatSlot(scratch.exponentLeft, asm.R0)
		b.emit(asm.JNE.Imm(asm.R0, int32(maxExponent), notLeftNaN))
		b.loadSoftFloatSlot(scratch.fractionLeft, asm.R0)
		b.emit(asm.JEq.Imm(asm.R0, 0, notLeftNaN), asm.Ja.Label(nan))
		b.mark(notLeftNaN)
		b.loadSoftFloatSlot(scratch.exponentRight, asm.R0)
		b.emit(asm.JNE.Imm(asm.R0, int32(maxExponent), notRightNaN))
		b.loadSoftFloatSlot(scratch.fractionRight, asm.R0)
		b.emit(asm.JEq.Imm(asm.R0, 0, notRightNaN), asm.Ja.Label(nan))
		b.mark(notRightNaN)

		b.loadSoftFloatSlot(scratch.exponentLeft, asm.R0)
		b.emit(asm.JEq.Imm(asm.R0, int32(maxExponent), leftInfinity), asm.Ja.Label(checkRightInfinity))
		b.mark(leftInfinity)
		if divide {
			b.loadSoftFloatSlot(scratch.exponentRight, asm.R0)
			b.emit(asm.JEq.Imm(asm.R0, int32(maxExponent), nan), asm.Ja.Label(infinity))
		} else {
			nonZeroRight := label("nonzero_right_for_infinite_product")
			b.loadSoftFloatSlot(scratch.exponentRight, asm.R0)
			b.emit(asm.JNE.Imm(asm.R0, 0, nonZeroRight))
			b.loadSoftFloatSlot(scratch.fractionRight, asm.R0)
			b.emit(asm.JEq.Imm(asm.R0, 0, nan))
			b.mark(nonZeroRight)
			b.emit(asm.Ja.Label(infinity))
		}
		b.mark(checkRightInfinity)
		b.loadSoftFloatSlot(scratch.exponentRight, asm.R0)
		rightInfinity := label("right_infinity")
		b.emit(asm.JEq.Imm(asm.R0, int32(maxExponent), rightInfinity), asm.Ja.Label(finite))
		b.mark(rightInfinity)
		if divide {
			b.emit(asm.Ja.Label(zero))
		} else {
			nonZeroLeft := label("nonzero_left_for_infinite_product")
			b.loadSoftFloatSlot(scratch.exponentLeft, asm.R0)
			b.emit(asm.JNE.Imm(asm.R0, 0, nonZeroLeft))
			b.loadSoftFloatSlot(scratch.fractionLeft, asm.R0)
			b.emit(asm.JEq.Imm(asm.R0, 0, nan))
			b.mark(nonZeroLeft)
			b.emit(asm.Ja.Label(infinity))
		}
		b.mark(finite)
		leftNonzero := label("left_nonzero")
		if divide {
			b.loadSoftFloatSlot(scratch.exponentLeft, asm.R0)
			b.emit(asm.JNE.Imm(asm.R0, 0, leftNonzero))
			b.loadSoftFloatSlot(scratch.fractionLeft, asm.R0)
			b.emit(asm.JNE.Imm(asm.R0, 0, leftNonzero))
			b.loadSoftFloatSlot(scratch.exponentRight, asm.R0)
			b.emit(asm.JNE.Imm(asm.R0, 0, zero))
			b.loadSoftFloatSlot(scratch.fractionRight, asm.R0)
			b.emit(asm.JEq.Imm(asm.R0, 0, nan), asm.Ja.Label(zero))
			b.mark(leftNonzero)
			rightNonzero := label("right_nonzero")
			b.loadSoftFloatSlot(scratch.exponentRight, asm.R0)
			b.emit(asm.JNE.Imm(asm.R0, 0, rightNonzero))
			b.loadSoftFloatSlot(scratch.fractionRight, asm.R0)
			b.emit(asm.JEq.Imm(asm.R0, 0, infinity))
			b.mark(rightNonzero)
		} else {
			rightNonzero := label("right_nonzero")
			b.loadSoftFloatSlot(scratch.exponentLeft, asm.R0)
			b.emit(asm.JNE.Imm(asm.R0, 0, leftNonzero))
			b.loadSoftFloatSlot(scratch.fractionLeft, asm.R0)
			b.emit(asm.JNE.Imm(asm.R0, 0, leftNonzero))
			b.emit(asm.Ja.Label(zero))
			b.mark(leftNonzero)
			b.loadSoftFloatSlot(scratch.exponentRight, asm.R0)
			b.emit(asm.JNE.Imm(asm.R0, 0, rightNonzero))
			b.loadSoftFloatSlot(scratch.fractionRight, asm.R0)
			b.emit(asm.JEq.Imm(asm.R0, 0, zero))
			b.mark(rightNonzero)
		}
		b.emit(asm.Ja.Label(finiteNonzero))

		// Special results use the XOR of the operand signs computed above.
		b.mark(nan)
		b.emit(asm.LoadImm(asm.R0, int64(exponentMask|quietNaNBit), asm.DWord), asm.Ja.Label(done))
		b.mark(infinity)
		b.loadSoftFloatSlot(scratch.signLeft, asm.R0)
		b.loadFloatMask(asm.R1, exponentMask, width)
		b.emit(asm.Or.Reg(asm.R0, asm.R1), asm.Ja.Label(done))
		b.mark(zero)
		b.loadSoftFloatSlot(scratch.signLeft, asm.R0)
		b.emit(asm.Ja.Label(done))
	}

	// The normal finite path is emitted after the special exits. The jump above
	// lands here; labels remain unique per operation for verifier-friendly CFGs.
	b.mark(finiteNonzero)
	if finiteOnly {
		b.normalizeNormalSoftFloatOperand(scratch.exponentLeft, scratch.fractionLeft, scratch.significandLeft, fractionBits, bias, hiddenBit)
		b.normalizeNormalSoftFloatOperand(scratch.exponentRight, scratch.fractionRight, scratch.significandRight, fractionBits, bias, hiddenBit)
	} else {
		b.normalizeSoftFloatOperand(scratch.exponentLeft, scratch.fractionLeft, scratch.significandLeft, fractionBits, bias, hiddenBit, minNormalExponent, label)
		b.normalizeSoftFloatOperand(scratch.exponentRight, scratch.fractionRight, scratch.significandRight, fractionBits, bias, hiddenBit, minNormalExponent, label)
	}
	if divide {
		b.emitSoftFloatDivideSignificands(scratch, fractionBits, label)
	} else {
		b.emitSoftFloatMultiplySignificands(scratch, fractionBits, width, label)
	}
	if finiteOnly {
		b.emitSoftFloatRoundPackNormal(scratch, width, fractionBits, bias, hiddenBit, fractionMask, label)
	} else {
		b.emitSoftFloatRoundPack(scratch, width, fractionBits, exponentBits, bias, maxFiniteExponent, minNormalExponent, hiddenBit, fractionMask, exponentMask, label, done)
	}
	b.mark(done)
	if width == 32 {
		b.emit(asm.Mov.Reg32(asm.R0, asm.R0))
	}
	return b.storeSoftFloatResultIR(operation, asm.R0)
}

func (b *backend) normalizeNormalSoftFloatOperand(exponent, fraction, significand int16, fractionBits, bias int, hiddenBit uint64) {
	b.loadSoftFloatSlot(exponent, asm.R0)
	b.emit(asm.Sub.Imm(asm.R0, int32(bias)))
	b.storeSoftFloatSlot(exponent, asm.R0)
	b.loadSoftFloatSlot(fraction, asm.R0)
	b.loadFloatMask(asm.R1, hiddenBit, scalarWidthFromFloatFraction(fractionBits))
	b.emit(asm.Or.Reg(asm.R0, asm.R1))
	b.storeSoftFloatSlot(significand, asm.R0)
}

func (b *backend) normalizeSoftFloatOperand(exponent, fraction, significand int16, fractionBits, bias int, hiddenBit uint64, minNormalExponent int64, label func(string) string) {
	normal := label("operand_is_normal")
	done := label("operand_normalized")
	b.loadSoftFloatSlot(exponent, asm.R0)
	b.emit(asm.JNE.Imm(asm.R0, 0, normal))
	b.loadSoftFloatSlot(fraction, asm.R0)
	b.storeSoftFloatSlot(significand, asm.R0)
	b.emit(asm.LoadImm(asm.R0, minNormalExponent, asm.DWord))
	b.storeSoftFloatSlot(exponent, asm.R0)
	// Normalize in powers of two. The high bit of threshold-significand is a
	// branch-free predicate because both values are nonnegative and below 2^63.
	for shift := highestPowerOfTwo(fractionBits); shift > 0; shift >>= 1 {
		threshold := hiddenBit >> shift
		b.loadSoftFloatSlot(significand, asm.R0)
		b.emit(asm.LoadImm(asm.R1, int64(threshold), asm.DWord), asm.Sub.Reg(asm.R1, asm.R0),
			asm.RSh.Imm(asm.R1, 63), asm.Xor.Imm(asm.R1, 1),
			asm.Mov.Reg(asm.R2, asm.R1), asm.Mul.Imm(asm.R2, int32(shift)),
			asm.LSh.Reg(asm.R0, asm.R2))
		b.storeSoftFloatSlot(significand, asm.R0)
		b.loadSoftFloatSlot(exponent, asm.R0)
		b.emit(asm.Sub.Reg(asm.R0, asm.R2))
		b.storeSoftFloatSlot(exponent, asm.R0)
	}
	b.emit(asm.Ja.Label(done))
	b.mark(normal)
	b.loadSoftFloatSlot(exponent, asm.R0)
	b.emit(asm.Sub.Imm(asm.R0, int32(bias)))
	b.storeSoftFloatSlot(exponent, asm.R0)
	b.loadSoftFloatSlot(fraction, asm.R0)
	b.loadFloatMask(asm.R1, hiddenBit, scalarWidthFromFloatFraction(fractionBits))
	b.emit(asm.Or.Reg(asm.R0, asm.R1))
	b.storeSoftFloatSlot(significand, asm.R0)
	b.mark(done)
}

func highestPowerOfTwo(value int) int {
	result := 1
	for result<<1 <= value {
		result <<= 1
	}
	return result
}

func scalarWidthFromFloatFraction(fractionBits int) int {
	if fractionBits == 23 {
		return 32
	}
	return 64
}

func (b *backend) emitSoftFloatMultiplySignificands(scratch *softFloatScratch, fractionBits, width int, label func(string) string) {
	if width == 32 {
		b.loadSoftFloatSlot(scratch.significandLeft, asm.R0)
		b.loadSoftFloatSlot(scratch.significandRight, asm.R1)
		b.emit(asm.Mul.Reg(asm.R0, asm.R1))
		b.storeSoftFloatSlot(scratch.productLow, asm.R0)
		b.emit(asm.Mov.Imm(asm.R0, 0))
		b.storeSoftFloatSlot(scratch.productHigh, asm.R0)
	} else {
		b.emitSoftFloatMultiply64(scratch, label)
	}

	thresholdBit := fractionBits*2 + 1
	highProduct := label("product_has_high_bit")
	lowProduct := label("product_has_low_bit")
	productAligned := label("product_aligned")
	if thresholdBit < 64 {
		b.loadSoftFloatSlot(scratch.productLow, asm.R0)
		b.emit(asm.LoadImm(asm.R1, int64(uint64(1)<<thresholdBit), asm.DWord))
		b.emit(asm.JGE.Reg(asm.R0, asm.R1, highProduct), asm.Ja.Label(lowProduct))
	} else {
		b.loadSoftFloatSlot(scratch.productHigh, asm.R0)
		b.loadFloatMask(asm.R1, uint64(1)<<(thresholdBit-64), width)
		b.emit(asm.JGE.Reg(asm.R0, asm.R1, highProduct), asm.Ja.Label(lowProduct))
	}
	b.mark(lowProduct)
	// Below 2^(2F+1), the leading product bit is 2F and no exponent
	// adjustment is needed.
	b.loadSoftFloatSlot(scratch.exponentLeft, asm.R0)
	b.loadSoftFloatSlot(scratch.exponentRight, asm.R1)
	b.emit(asm.Add.Reg(asm.R0, asm.R1))
	b.storeSoftFloatSlot(scratch.exponent, asm.R0)
	b.emit(asm.Mov.Imm(asm.R0, int32(fractionBits-3)))
	b.storeSoftFloatSlot(scratch.shift, asm.R0)
	b.emit(asm.Ja.Label(productAligned))
	b.mark(highProduct)
	b.loadSoftFloatSlot(scratch.exponentLeft, asm.R0)
	b.loadSoftFloatSlot(scratch.exponentRight, asm.R1)
	b.emit(asm.Add.Reg(asm.R0, asm.R1), asm.Add.Imm(asm.R0, 1))
	b.storeSoftFloatSlot(scratch.exponent, asm.R0)
	b.emit(asm.Mov.Imm(asm.R0, int32(fractionBits-2)))
	b.storeSoftFloatSlot(scratch.shift, asm.R0)
	b.mark(productAligned)

	// Form product >> shift from its two limbs and jam discarded bits into the
	// least significant bit, which is the sticky bit consumed by RNE rounding.
	b.loadSoftFloatSlot(scratch.productHigh, asm.R0)
	b.loadSoftFloatSlot(scratch.productLow, asm.R1)
	b.loadSoftFloatSlot(scratch.shift, asm.R2)
	b.emit(asm.Mov.Imm(asm.R3, 64), asm.Sub.Reg(asm.R3, asm.R2),
		asm.Mov.Reg(asm.R4, asm.R0), asm.LSh.Reg(asm.R4, asm.R3),
		asm.Mov.Reg(asm.R5, asm.R1), asm.RSh.Reg(asm.R5, asm.R2),
		asm.Or.Reg(asm.R4, asm.R5),
		asm.Mov.Reg(asm.R6, asm.R1), asm.LSh.Reg(asm.R6, asm.R3))
	noSticky := label("product_no_sticky")
	b.emit(asm.JEq.Imm(asm.R6, 0, noSticky), asm.Or.Imm(asm.R4, 1))
	b.mark(noSticky)
	b.storeSoftFloatSlot(scratch.significand, asm.R4)
}

func (b *backend) emitSoftFloatMultiply64(scratch *softFloatScratch, label func(string) string) {
	// A 53x53-bit product is represented as four 32-bit partial products. This
	// keeps every intermediate inside the BPF 64-bit integer ALU.
	b.loadSoftFloatSlot(scratch.significandLeft, asm.R0)
	b.emit(asm.Mov.Reg32(asm.R1, asm.R0), asm.RSh.Imm(asm.R0, 32)) // a0, a1
	b.loadSoftFloatSlot(scratch.significandRight, asm.R2)
	b.emit(asm.Mov.Reg32(asm.R3, asm.R2), asm.RSh.Imm(asm.R2, 32)) // b0, b1

	// p00 = a0*b0, p01 = a0*b1, p10 = a1*b0, p11 = a1*b1.
	b.emit(asm.Mov.Reg(asm.R4, asm.R1), asm.Mul.Reg(asm.R4, asm.R3))
	b.storeSoftFloatSlot(scratch.productLow, asm.R4)
	b.emit(asm.Mov.Reg(asm.R4, asm.R1), asm.Mul.Reg(asm.R4, asm.R2))
	b.storeSoftFloatSlot(scratch.product01, asm.R4)
	b.emit(asm.Mov.Reg(asm.R5, asm.R0), asm.Mul.Reg(asm.R5, asm.R3))
	b.storeSoftFloatSlot(scratch.product10, asm.R5)
	b.emit(asm.Mov.Reg(asm.R6, asm.R0), asm.Mul.Reg(asm.R6, asm.R2))
	b.storeSoftFloatSlot(scratch.product11, asm.R6)

	// The low limb is p00 + (p01<<32) + (p10<<32). Each carry
	// contributes one to the high limb.
	firstCarry := label("product_first_carry")
	firstDone := label("product_first_add_done")
	b.loadSoftFloatSlot(scratch.productLow, asm.R0)
	b.loadSoftFloatSlot(scratch.product01, asm.R1)
	b.emit(asm.Mov.Reg32(asm.R2, asm.R1), asm.LSh.Imm(asm.R2, 32), asm.Add.Reg(asm.R0, asm.R2),
		asm.JLT.Reg(asm.R0, asm.R2, firstCarry), asm.Mov.Imm(asm.R3, 0), asm.Ja.Label(firstDone))
	b.mark(firstCarry)
	b.emit(asm.Mov.Imm(asm.R3, 1))
	b.mark(firstDone)
	b.storeSoftFloatSlot(scratch.shift, asm.R3)

	secondCarry := label("product_second_carry")
	secondDone := label("product_second_add_done")
	b.loadSoftFloatSlot(scratch.product10, asm.R1)
	b.emit(asm.Mov.Reg32(asm.R2, asm.R1), asm.LSh.Imm(asm.R2, 32), asm.Add.Reg(asm.R0, asm.R2),
		asm.JLT.Reg(asm.R0, asm.R2, secondCarry), asm.Mov.Imm(asm.R3, 0), asm.Ja.Label(secondDone))
	b.mark(secondCarry)
	b.emit(asm.Mov.Imm(asm.R3, 1))
	b.mark(secondDone)
	b.storeSoftFloatSlot(scratch.rawLeft, asm.R3)
	b.storeSoftFloatSlot(scratch.productLow, asm.R0)

	// The high limb is p11 + (p01>>32) + (p10>>32) + carries.
	b.loadSoftFloatSlot(scratch.product11, asm.R0)
	b.loadSoftFloatSlot(scratch.product01, asm.R1)
	b.emit(asm.RSh.Imm(asm.R1, 32), asm.Add.Reg(asm.R0, asm.R1))
	b.loadSoftFloatSlot(scratch.product10, asm.R2)
	b.emit(asm.RSh.Imm(asm.R2, 32), asm.Add.Reg(asm.R0, asm.R2))
	b.loadSoftFloatSlot(scratch.shift, asm.R3)
	b.emit(asm.Add.Reg(asm.R0, asm.R3))
	b.loadSoftFloatSlot(scratch.rawLeft, asm.R3)
	b.emit(asm.Add.Reg(asm.R0, asm.R3))
	b.storeSoftFloatSlot(scratch.productHigh, asm.R0)
}

func (b *backend) emitSoftFloatDivideSignificands(scratch *softFloatScratch, fractionBits int, label func(string) string) {
	lessThanOne := label("quotient_less_than_one")
	quotientReady := label("quotient_normalized")
	b.loadSoftFloatSlot(scratch.significandLeft, asm.R0)
	b.loadSoftFloatSlot(scratch.significandRight, asm.R1)
	b.emit(asm.JLT.Reg(asm.R0, asm.R1, lessThanOne))
	b.loadSoftFloatSlot(scratch.exponentLeft, asm.R0)
	b.loadSoftFloatSlot(scratch.exponentRight, asm.R1)
	b.emit(asm.Sub.Reg(asm.R0, asm.R1))
	b.storeSoftFloatSlot(scratch.exponent, asm.R0)
	b.loadSoftFloatSlot(scratch.significandLeft, asm.R0)
	b.storeSoftFloatSlot(scratch.remainder, asm.R0)
	b.emit(asm.Ja.Label(quotientReady))
	b.mark(lessThanOne)
	b.loadSoftFloatSlot(scratch.exponentLeft, asm.R0)
	b.loadSoftFloatSlot(scratch.exponentRight, asm.R1)
	b.emit(asm.Sub.Reg(asm.R0, asm.R1), asm.Sub.Imm(asm.R0, 1))
	b.storeSoftFloatSlot(scratch.exponent, asm.R0)
	b.loadSoftFloatSlot(scratch.significandLeft, asm.R0)
	b.emit(asm.LSh.Imm(asm.R0, 1))
	b.storeSoftFloatSlot(scratch.remainder, asm.R0)
	b.mark(quotientReady)
	b.loadSoftFloatSlot(scratch.remainder, asm.R0)
	b.loadSoftFloatSlot(scratch.significandRight, asm.R1)
	b.emit(asm.Sub.Reg(asm.R0, asm.R1))
	b.storeSoftFloatSlot(scratch.remainder, asm.R0)
	b.emit(asm.Mov.Imm(asm.R0, 1))
	b.storeSoftFloatSlot(scratch.quotient, asm.R0)
	for range fractionBits + 3 {
		b.loadSoftFloatSlot(scratch.remainder, asm.R0)
		b.emit(asm.LSh.Imm(asm.R0, 1), asm.Mov.Reg(asm.R2, asm.R0))
		b.loadSoftFloatSlot(scratch.significandRight, asm.R1)
		b.emit(asm.Sub.Reg(asm.R0, asm.R1), asm.Mov.Reg(asm.R3, asm.R0),
			asm.RSh.Imm(asm.R3, 63), asm.Xor.Imm(asm.R3, 1),
			asm.Mov.Reg(asm.R4, asm.R3), asm.Sub.Imm(asm.R4, 1), asm.Xor.Imm(asm.R4, -1),
			asm.Mov.Reg(asm.R5, asm.R4), asm.Xor.Imm(asm.R5, -1),
			asm.And.Reg(asm.R0, asm.R4), asm.And.Reg(asm.R2, asm.R5), asm.Or.Reg(asm.R0, asm.R2))
		b.storeSoftFloatSlot(scratch.remainder, asm.R0)
		b.loadSoftFloatSlot(scratch.quotient, asm.R0)
		b.emit(asm.LSh.Imm(asm.R0, 1), asm.Or.Reg(asm.R0, asm.R3))
		b.storeSoftFloatSlot(scratch.quotient, asm.R0)
	}
	b.loadSoftFloatSlot(scratch.remainder, asm.R0)
	b.emit(asm.Mov.Imm(asm.R1, 0), asm.Sub.Reg(asm.R1, asm.R0), asm.Or.Reg(asm.R0, asm.R1), asm.RSh.Imm(asm.R0, 63))
	b.loadSoftFloatSlot(scratch.quotient, asm.R1)
	b.emit(asm.Or.Reg(asm.R1, asm.R0))
	b.storeSoftFloatSlot(scratch.quotient, asm.R1)
	b.loadSoftFloatSlot(scratch.quotient, asm.R0)
	b.storeSoftFloatSlot(scratch.significand, asm.R0)
}

func (b *backend) emitSoftFloatRoundPack(scratch *softFloatScratch, width, fractionBits, exponentBits, bias int, maxFiniteExponent, minNormalExponent int64, hiddenBit, fractionMask, exponentMask uint64, label func(string) string, done string) {
	subnormalShift := label("round_subnormal_shift")
	afterSubnormalShift := label("round_after_subnormal_shift")
	b.loadSoftFloatSlot(scratch.exponent, asm.R0)
	b.emit(asm.LoadImm(asm.R1, minNormalExponent, asm.DWord), asm.JSLT.Reg(asm.R0, asm.R1, subnormalShift), asm.Ja.Label(afterSubnormalShift))
	b.mark(subnormalShift)
	b.loadSoftFloatSlot(scratch.exponent, asm.R1)
	b.emit(asm.LoadImm(asm.R0, minNormalExponent, asm.DWord), asm.Sub.Reg(asm.R0, asm.R1))
	b.storeSoftFloatSlot(scratch.shift, asm.R0)
	b.loadSoftFloatSlot(scratch.significand, asm.R0)
	b.loadSoftFloatSlot(scratch.shift, asm.R1)
	b.emitSoftFloatShiftRightJam(label)
	b.storeSoftFloatSlot(scratch.significand, asm.R0)
	b.emit(asm.LoadImm(asm.R0, minNormalExponent, asm.DWord))
	b.storeSoftFloatSlot(scratch.exponent, asm.R0)
	b.mark(afterSubnormalShift)

	b.loadSoftFloatSlot(scratch.significand, asm.R0)
	b.emit(asm.RSh.Imm(asm.R0, 3))
	b.storeSoftFloatSlot(scratch.rounded, asm.R0)
	b.loadSoftFloatSlot(scratch.significand, asm.R0)
	b.emit(asm.And.Imm(asm.R0, 7), asm.Mov.Imm(asm.R1, 4))
	roundUp := label("round_up")
	roundComplete := label("round_complete")
	b.emit(asm.JGT.Reg(asm.R0, asm.R1, roundUp), asm.JLT.Reg(asm.R0, asm.R1, roundComplete))
	b.loadSoftFloatSlot(scratch.rounded, asm.R0)
	b.emit(asm.And.Imm(asm.R0, 1), asm.JNE.Imm(asm.R0, 0, roundUp), asm.Ja.Label(roundComplete))
	b.mark(roundUp)
	b.loadSoftFloatSlot(scratch.rounded, asm.R0)
	b.emit(asm.Add.Imm(asm.R0, 1))
	b.storeSoftFloatSlot(scratch.rounded, asm.R0)
	b.mark(roundComplete)

	normalized := label("rounded_normalized")
	b.loadSoftFloatSlot(scratch.rounded, asm.R0)
	b.loadFloatMask(asm.R1, hiddenBit<<1, width)
	b.emit(asm.JLT.Reg(asm.R0, asm.R1, normalized), asm.RSh.Imm(asm.R0, 1))
	b.storeSoftFloatSlot(scratch.rounded, asm.R0)
	b.loadSoftFloatSlot(scratch.exponent, asm.R0)
	b.emit(asm.Add.Imm(asm.R0, 1))
	b.storeSoftFloatSlot(scratch.exponent, asm.R0)
	b.mark(normalized)

	overflow := label("result_overflow")
	noOverflow := label("result_no_overflow")
	b.loadSoftFloatSlot(scratch.exponent, asm.R0)
	b.emit(asm.JSGT.Imm(asm.R0, int32(maxFiniteExponent), overflow), asm.Ja.Label(noOverflow))
	b.mark(overflow)
	b.loadSoftFloatSlot(scratch.signLeft, asm.R0)
	b.loadFloatMask(asm.R1, exponentMask, width)
	b.emit(asm.Or.Reg(asm.R0, asm.R1), asm.Ja.Label(done))
	b.mark(noOverflow)

	zeroResult := label("rounded_zero")
	subnormalResult := label("rounded_subnormal")
	normalResult := label("rounded_normal")
	b.loadSoftFloatSlot(scratch.rounded, asm.R0)
	b.emit(asm.JEq.Imm(asm.R0, 0, zeroResult))
	b.loadFloatMask(asm.R1, hiddenBit, width)
	b.emit(asm.JLT.Reg(asm.R0, asm.R1, subnormalResult), asm.Ja.Label(normalResult))
	b.mark(zeroResult)
	b.loadSoftFloatSlot(scratch.signLeft, asm.R0)
	b.emit(asm.Ja.Label(done))
	b.mark(subnormalResult)
	b.loadSoftFloatSlot(scratch.signLeft, asm.R0)
	b.loadSoftFloatSlot(scratch.rounded, asm.R1)
	b.emit(asm.Or.Reg(asm.R0, asm.R1))
	if width == 32 {
		b.emit(asm.Mov.Reg32(asm.R0, asm.R0))
	}
	b.emit(asm.Ja.Label(done))
	b.mark(normalResult)
	b.loadSoftFloatSlot(scratch.exponent, asm.R0)
	b.emit(asm.Add.Imm(asm.R0, int32(bias)), asm.LSh.Imm(asm.R0, int32(fractionBits)))
	b.loadSoftFloatSlot(scratch.rounded, asm.R2)
	b.loadFloatMask(asm.R3, fractionMask, width)
	b.emit(asm.And.Reg(asm.R2, asm.R3), asm.Or.Reg(asm.R0, asm.R2))
	b.loadSoftFloatSlot(scratch.signLeft, asm.R1)
	b.emit(asm.Or.Reg(asm.R0, asm.R1))
	if width == 32 {
		b.emit(asm.Mov.Reg32(asm.R0, asm.R0))
	}
}

func (b *backend) emitSoftFloatRoundPackNormal(scratch *softFloatScratch, width, fractionBits, bias int, hiddenBit, fractionMask uint64, label func(string) string) {
	b.loadSoftFloatSlot(scratch.significand, asm.R0)
	b.emit(asm.RSh.Imm(asm.R0, 3))
	b.storeSoftFloatSlot(scratch.rounded, asm.R0)
	b.loadSoftFloatSlot(scratch.significand, asm.R0)
	b.emit(asm.And.Imm(asm.R0, 7), asm.Mov.Imm(asm.R1, 4))
	roundUp := label("round_up")
	roundComplete := label("round_complete")
	b.emit(asm.JGT.Reg(asm.R0, asm.R1, roundUp), asm.JLT.Reg(asm.R0, asm.R1, roundComplete))
	b.loadSoftFloatSlot(scratch.rounded, asm.R0)
	b.emit(asm.And.Imm(asm.R0, 1), asm.JNE.Imm(asm.R0, 0, roundUp), asm.Ja.Label(roundComplete))
	b.mark(roundUp)
	b.loadSoftFloatSlot(scratch.rounded, asm.R0)
	b.emit(asm.Add.Imm(asm.R0, 1))
	b.storeSoftFloatSlot(scratch.rounded, asm.R0)
	b.mark(roundComplete)

	normalized := label("rounded_normalized")
	b.loadSoftFloatSlot(scratch.rounded, asm.R0)
	b.loadFloatMask(asm.R1, hiddenBit<<1, width)
	b.emit(asm.JLT.Reg(asm.R0, asm.R1, normalized), asm.RSh.Imm(asm.R0, 1))
	b.storeSoftFloatSlot(scratch.rounded, asm.R0)
	b.loadSoftFloatSlot(scratch.exponent, asm.R0)
	b.emit(asm.Add.Imm(asm.R0, 1))
	b.storeSoftFloatSlot(scratch.exponent, asm.R0)
	b.mark(normalized)

	b.loadSoftFloatSlot(scratch.exponent, asm.R0)
	b.emit(asm.Add.Imm(asm.R0, int32(bias)), asm.LSh.Imm(asm.R0, int32(fractionBits)))
	b.loadSoftFloatSlot(scratch.rounded, asm.R2)
	b.loadFloatMask(asm.R3, fractionMask, width)
	b.emit(asm.And.Reg(asm.R2, asm.R3), asm.Or.Reg(asm.R0, asm.R2))
	b.loadSoftFloatSlot(scratch.signLeft, asm.R1)
	b.emit(asm.Or.Reg(asm.R0, asm.R1))
}

type softFloatLowerer struct{}

func (l *softFloatLowerer) reservedRegs(_ *FunctionIR) []asm.Register { return nil }

func (l *softFloatLowerer) reserveStack(_ *backend) error { return nil }

func (l *softFloatLowerer) lower(_ *backend, _ *BlockIR, _ *InstructionIR) (bool, error) {
	return false, nil
}

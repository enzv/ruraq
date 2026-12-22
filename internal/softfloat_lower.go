// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package internal

import (
	"go/token"

	"github.com/cilium/ebpf/asm"
)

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

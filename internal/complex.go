// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package internal

import (
	"fmt"
	"go/constant"
	"go/token"
	"math"

	"github.com/cilium/ebpf/asm"
)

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

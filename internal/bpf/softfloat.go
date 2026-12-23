// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package bpf

import "math/bits"

const (
	softFloat32ExponentBits = 8
	softFloat32FractionBits = 23
	softFloat32Bias         = 127
	softFloat64ExponentBits = 11
	softFloat64FractionBits = 52
	softFloat64Bias         = 1023
)

// SoftFloatAdd32 computes binary32 addition using integer operations only.
// It is the semantic reference used while constructing the BPF lowering; NaN
// payload selection is intentionally unspecified, as it is in Go.
func SoftFloatAdd32(left, right uint32) uint32 {
	return uint32(softFloatAdd(uint64(left), uint64(right), softFloat32ExponentBits, softFloat32FractionBits, softFloat32Bias))
}

// SoftFloatSub32 computes binary32 subtraction using integer operations only.
func SoftFloatSub32(left, right uint32) uint32 {
	return SoftFloatAdd32(left, right^(uint32(1)<<31))
}

// SoftFloatAdd64 computes binary64 addition using integer operations only.
func SoftFloatAdd64(left, right uint64) uint64 {
	return softFloatAdd(left, right, softFloat64ExponentBits, softFloat64FractionBits, softFloat64Bias)
}

// SoftFloatSub64 computes binary64 subtraction using integer operations only.
func SoftFloatSub64(left, right uint64) uint64 {
	return SoftFloatAdd64(left, right^(uint64(1)<<63))
}

// SoftFloatMul32 computes binary32 multiplication using integer operations only.
func SoftFloatMul32(left, right uint32) uint32 {
	return uint32(softFloatMultiply(uint64(left), uint64(right), softFloat32ExponentBits, softFloat32FractionBits, softFloat32Bias))
}

// SoftFloatMul64 computes binary64 multiplication using integer operations only.
func SoftFloatMul64(left, right uint64) uint64 {
	return softFloatMultiply(left, right, softFloat64ExponentBits, softFloat64FractionBits, softFloat64Bias)
}

// SoftFloatDiv32 computes binary32 division using integer operations only.
func SoftFloatDiv32(left, right uint32) uint32 {
	return uint32(softFloatDivide(uint64(left), uint64(right), softFloat32ExponentBits, softFloat32FractionBits, softFloat32Bias))
}

// SoftFloatDiv64 computes binary64 division using integer operations only.
func SoftFloatDiv64(left, right uint64) uint64 {
	return softFloatDivide(left, right, softFloat64ExponentBits, softFloat64FractionBits, softFloat64Bias)
}

func softFloatMultiply(left, right uint64, exponentBits, fractionBits, bias int) uint64 {
	totalBits := 1 + exponentBits + fractionBits
	widthMask := uint64(1)<<totalBits - 1
	left &= widthMask
	right &= widthMask
	signMask := uint64(1) << (totalBits - 1)
	fractionMask := uint64(1)<<fractionBits - 1
	exponentMask := uint64(1)<<exponentBits - 1
	maxExponent := exponentMask
	quietBit := uint64(1) << (fractionBits - 1)
	sign := (left ^ right) & signMask
	leftExponent := (left >> fractionBits) & exponentMask
	rightExponent := (right >> fractionBits) & exponentMask
	leftFraction, rightFraction := left&fractionMask, right&fractionMask
	leftSpecial := leftExponent == maxExponent
	rightSpecial := rightExponent == maxExponent
	leftNaN := leftSpecial && leftFraction != 0
	rightNaN := rightSpecial && rightFraction != 0
	leftZero := leftExponent == 0 && leftFraction == 0
	rightZero := rightExponent == 0 && rightFraction == 0
	switch {
	case leftNaN:
		return quietNaN(left, quietBit)
	case rightNaN:
		return quietNaN(right, quietBit)
	case leftSpecial && rightZero || rightSpecial && leftZero:
		return maxExponent<<fractionBits | quietBit
	case leftSpecial || rightSpecial:
		return sign | maxExponent<<fractionBits
	case leftZero || rightZero:
		return sign
	}

	leftSignificand, leftUnbiased := normalizeSoftFloatFinite(leftExponent, leftFraction, fractionBits, bias)
	rightSignificand, rightUnbiased := normalizeSoftFloatFinite(rightExponent, rightFraction, fractionBits, bias)
	hi, lo := bits.Mul64(leftSignificand, rightSignificand)
	topBit := 64 + bits.Len64(hi) - 1
	if hi == 0 {
		topBit = bits.Len64(lo) - 1
	}
	shift := topBit - fractionBits - 3
	extended := shiftRightJam128(hi, lo, uint(shift))
	exponent := leftUnbiased + rightUnbiased + topBit - fractionBits*2
	return packSoftFloat(sign, exponent, extended, exponentBits, fractionBits, bias)
}

func softFloatDivide(left, right uint64, exponentBits, fractionBits, bias int) uint64 {
	totalBits := 1 + exponentBits + fractionBits
	widthMask := uint64(1)<<totalBits - 1
	left &= widthMask
	right &= widthMask
	signMask := uint64(1) << (totalBits - 1)
	fractionMask := uint64(1)<<fractionBits - 1
	exponentMask := uint64(1)<<exponentBits - 1
	maxExponent := exponentMask
	quietBit := uint64(1) << (fractionBits - 1)
	sign := (left ^ right) & signMask
	leftExponent := (left >> fractionBits) & exponentMask
	rightExponent := (right >> fractionBits) & exponentMask
	leftFraction, rightFraction := left&fractionMask, right&fractionMask
	leftSpecial := leftExponent == maxExponent
	rightSpecial := rightExponent == maxExponent
	leftNaN := leftSpecial && leftFraction != 0
	rightNaN := rightSpecial && rightFraction != 0
	leftZero := leftExponent == 0 && leftFraction == 0
	rightZero := rightExponent == 0 && rightFraction == 0
	switch {
	case leftNaN:
		return quietNaN(left, quietBit)
	case rightNaN:
		return quietNaN(right, quietBit)
	case leftSpecial && rightSpecial:
		return maxExponent<<fractionBits | quietBit
	case leftSpecial:
		return sign | maxExponent<<fractionBits
	case rightSpecial:
		return sign
	case leftZero && rightZero:
		return maxExponent<<fractionBits | quietBit
	case rightZero:
		return sign | maxExponent<<fractionBits
	case leftZero:
		return sign
	}

	numerator, leftUnbiased := normalizeSoftFloatFinite(leftExponent, leftFraction, fractionBits, bias)
	denominator, rightUnbiased := normalizeSoftFloatFinite(rightExponent, rightFraction, fractionBits, bias)
	exponent := leftUnbiased - rightUnbiased
	if numerator < denominator {
		numerator <<= 1
		exponent--
	}
	remainder := numerator - denominator
	quotient := uint64(1)
	for range fractionBits + 3 {
		remainder <<= 1
		quotient <<= 1
		if remainder >= denominator {
			remainder -= denominator
			quotient |= 1
		}
	}
	if remainder != 0 {
		quotient |= 1
	}
	return packSoftFloat(sign, exponent, quotient, exponentBits, fractionBits, bias)
}

func normalizeSoftFloatFinite(exponent, fraction uint64, fractionBits, bias int) (uint64, int) {
	hiddenBit := uint64(1) << fractionBits
	if exponent != 0 {
		return hiddenBit | fraction, int(exponent) - bias
	}
	unbiased := 1 - bias
	for fraction < hiddenBit {
		fraction <<= 1
		unbiased--
	}
	return fraction, unbiased
}

func packSoftFloat(sign uint64, exponent int, significand uint64, exponentBits, fractionBits, bias int) uint64 {
	maxExponent := uint64(1)<<exponentBits - 1
	maxFiniteExponent := int(maxExponent) - 1 - bias
	minNormalExponent := 1 - bias
	hiddenBit := uint64(1) << fractionBits
	fractionMask := hiddenBit - 1
	if exponent < minNormalExponent {
		significand = shiftRightJam(significand, uint(minNormalExponent-exponent))
		exponent = minNormalExponent
	}
	rounded := significand >> 3
	roundBits := significand & 7
	if roundBits > 4 || roundBits == 4 && rounded&1 != 0 {
		rounded++
	}
	if rounded >= hiddenBit<<1 {
		rounded >>= 1
		exponent++
	}
	if exponent > maxFiniteExponent {
		return sign | maxExponent<<fractionBits
	}
	if rounded == 0 {
		return sign
	}
	if rounded < hiddenBit {
		return sign | rounded
	}
	return sign | uint64(exponent+bias)<<fractionBits | rounded&fractionMask
}

func shiftRightJam128(high, low uint64, distance uint) uint64 {
	var shifted uint64
	var discarded bool
	switch {
	case distance == 0:
		return low
	case distance < 64:
		shifted = high<<(64-distance) | low>>distance
		discarded = low<<(64-distance) != 0
	case distance == 64:
		shifted = high
		discarded = low != 0
	case distance < 128:
		shifted = high >> (distance - 64)
		discarded = low != 0 || high<<(128-distance) != 0
	default:
		discarded = high != 0 || low != 0
	}
	if discarded {
		shifted |= 1
	}
	return shifted
}

func softFloatAdd(left, right uint64, exponentBits, fractionBits, bias int) uint64 {
	totalBits := 1 + exponentBits + fractionBits
	widthMask := uint64(1)<<totalBits - 1
	left &= widthMask
	right &= widthMask
	signMask := uint64(1) << (totalBits - 1)
	fractionMask := uint64(1)<<fractionBits - 1
	exponentMask := uint64(1)<<exponentBits - 1
	maxExponent := exponentMask
	maxFiniteExponent := int(maxExponent) - 1 - bias
	minNormalExponent := 1 - bias
	hiddenBit := uint64(1) << fractionBits
	quietNaNBit := uint64(1) << (fractionBits - 1)

	leftSign := left & signMask
	rightSign := right & signMask
	leftExponent := (left >> fractionBits) & exponentMask
	rightExponent := (right >> fractionBits) & exponentMask
	leftFraction := left & fractionMask
	rightFraction := right & fractionMask

	leftSpecial := leftExponent == maxExponent
	rightSpecial := rightExponent == maxExponent
	leftNaN := leftSpecial && leftFraction != 0
	rightNaN := rightSpecial && rightFraction != 0
	switch {
	case leftNaN:
		return quietNaN(left, quietNaNBit)
	case rightNaN:
		return quietNaN(right, quietNaNBit)
	case leftSpecial && rightSpecial && leftSign != rightSign:
		return maxExponent<<fractionBits | quietNaNBit
	case leftSpecial:
		return left
	case rightSpecial:
		return right
	}

	leftZero := leftExponent == 0 && leftFraction == 0
	rightZero := rightExponent == 0 && rightFraction == 0
	switch {
	case leftZero && rightZero:
		// Under round-to-nearest, unlike signs cancel to positive zero.
		return leftSign & rightSign
	case leftZero:
		return right
	case rightZero:
		return left
	}

	leftUnbiased := int(leftExponent) - bias
	rightUnbiased := int(rightExponent) - bias
	leftSignificand := leftFraction
	if leftExponent != 0 {
		leftSignificand |= hiddenBit
	} else {
		leftUnbiased = minNormalExponent
	}
	rightSignificand := rightFraction
	if rightExponent != 0 {
		rightSignificand |= hiddenBit
	} else {
		rightUnbiased = minNormalExponent
	}

	// For subtraction, select the larger magnitude before alignment so the
	// result sign is known and unsigned significand subtraction cannot wrap.
	if leftSign != rightSign && (leftUnbiased < rightUnbiased ||
		leftUnbiased == rightUnbiased && leftSignificand < rightSignificand) {
		leftSign, rightSign = rightSign, leftSign
		leftUnbiased, rightUnbiased = rightUnbiased, leftUnbiased
		leftSignificand, rightSignificand = rightSignificand, leftSignificand
	}

	if leftUnbiased < rightUnbiased {
		leftSign, rightSign = rightSign, leftSign
		leftUnbiased, rightUnbiased = rightUnbiased, leftUnbiased
		leftSignificand, rightSignificand = rightSignificand, leftSignificand
	}
	exponent := leftUnbiased
	leftExtended := leftSignificand << 3
	rightExtended := shiftRightJam(rightSignificand<<3, uint(leftUnbiased-rightUnbiased))

	var significand uint64
	if leftSign == rightSign {
		significand = leftExtended + rightExtended
		if significand&(hiddenBit<<4) != 0 {
			significand = shiftRightJam(significand, 1)
			exponent++
		}
	} else {
		significand = leftExtended - rightExtended
		if significand == 0 {
			return 0
		}
		topBit := bits.Len64(significand) - 1
		targetBit := fractionBits + 3
		if topBit < targetBit {
			shift := targetBit - topBit
			significand <<= shift
			exponent -= shift
		}
	}

	if exponent < minNormalExponent {
		significand = shiftRightJam(significand, uint(minNormalExponent-exponent))
		exponent = minNormalExponent
	}

	rounded := significand >> 3
	roundBits := significand & 7
	if roundBits > 4 || roundBits == 4 && rounded&1 != 0 {
		rounded++
	}
	if rounded >= hiddenBit<<1 {
		rounded >>= 1
		exponent++
	}

	if exponent > maxFiniteExponent {
		return leftSign | maxExponent<<fractionBits
	}
	if rounded == 0 {
		return leftSign
	}
	if rounded < hiddenBit {
		return leftSign | rounded
	}
	encodedExponent := uint64(exponent + bias)
	return leftSign | encodedExponent<<fractionBits | (rounded & fractionMask)
}

func shiftRightJam(value uint64, distance uint) uint64 {
	if distance == 0 {
		return value
	}
	if distance >= 64 {
		if value == 0 {
			return 0
		}
		return 1
	}
	mask := uint64(1)<<distance - 1
	sticky := uint64(0)
	if value&mask != 0 {
		sticky = 1
	}
	return value>>distance | sticky
}

func quietNaN(value, quietBit uint64) uint64 {
	return value | quietBit
}

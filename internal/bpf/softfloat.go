// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package bpf

import (
	_ "embed"
	"go/ast"
	"go/constant"
	"go/parser"
	"go/token"
	"go/types"
	"math"
	"math/bits"
	"strconv"
	"sync"

	"github.com/cilium/ebpf/asm"
	"github.com/cilium/ebpf/btf"

	"ruraq.dev/internal/mir"
)

//go:embed softfloat.go
var softFloatSource string

const (
	softFloat32ExponentBits = 8
	softFloat32FractionBits = 23
	softFloat32Bias         = 127
	softFloat64ExponentBits = 11
	softFloat64FractionBits = 52
	softFloat64Bias         = 1023

	f32SignMask = 0x80000000
	f32AbsMask  = 0x7fffffff
	f32ExpMask  = 0x7f800000
	f32QuietNaN = 0x7fc00000

	f64SignMask = 0x8000000000000000
	f64AbsMask  = 0x7fffffffffffffff
	f64ExpMask  = 0x7ff0000000000000
	f64QuietNaN = 0x7ff8000000000000
	f64One      = 0x3ff0000000000000
)

// SoftFloatAdd32 computes binary32 addition using integer operations only.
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

// SoftFloatEq32 reports IEEE-754 binary32 equality (-0.0 == +0.0, NaN unordered).
func SoftFloatEq32(left, right uint32) bool {
	return softFloatEq(uint64(left), uint64(right), f32AbsMask, f32ExpMask)
}

// SoftFloatLt32 reports IEEE-754 binary32 less-than (-0.0 < +0.0 is false, NaN unordered).
func SoftFloatLt32(left, right uint32) bool {
	return softFloatLt(uint64(left), uint64(right), f32SignMask, f32AbsMask, f32ExpMask)
}

// SoftFloatLe32 reports IEEE-754 binary32 less-or-equal (-0.0 <= +0.0 is true, NaN unordered).
func SoftFloatLe32(left, right uint32) bool {
	return softFloatLe(uint64(left), uint64(right), f32SignMask, f32AbsMask, f32ExpMask)
}

// SoftFloatEq64 reports IEEE-754 binary64 equality (-0.0 == +0.0, NaN unordered).
func SoftFloatEq64(left, right uint64) bool {
	return softFloatEq(left, right, f64AbsMask, f64ExpMask)
}

// SoftFloatLt64 reports IEEE-754 binary64 less-than (-0.0 < +0.0 is false, NaN unordered).
func SoftFloatLt64(left, right uint64) bool {
	return softFloatLt(left, right, f64SignMask, f64AbsMask, f64ExpMask)
}

// SoftFloatLe64 reports IEEE-754 binary64 less-or-equal (-0.0 <= +0.0 is true, NaN unordered).
func SoftFloatLe64(left, right uint64) bool {
	return softFloatLe(left, right, f64SignMask, f64AbsMask, f64ExpMask)
}

// SoftFloatMin32 computes Go's built-in min for binary32 values.
func SoftFloatMin32(left, right uint32) uint32 {
	return uint32(softFloatMin(uint64(left), uint64(right), f32SignMask, f32AbsMask, f32ExpMask, f32QuietNaN))
}

// SoftFloatMax32 computes Go's built-in max for binary32 values.
func SoftFloatMax32(left, right uint32) uint32 {
	return uint32(softFloatMax(uint64(left), uint64(right), f32SignMask, f32AbsMask, f32ExpMask, f32QuietNaN))
}

// SoftFloatMin64 computes Go's built-in min for binary64 values.
func SoftFloatMin64(left, right uint64) uint64 {
	return softFloatMin(left, right, f64SignMask, f64AbsMask, f64ExpMask, f64QuietNaN)
}

// SoftFloatMax64 computes Go's built-in max for binary64 values.
func SoftFloatMax64(left, right uint64) uint64 {
	return softFloatMax(left, right, f64SignMask, f64AbsMask, f64ExpMask, f64QuietNaN)
}

// SoftFloatFromInt6432 converts a signed 64-bit integer to binary32.
func SoftFloatFromInt6432(value int64) uint32 {
	return uint32(softFloatFromInt64(value, softFloat32ExponentBits, softFloat32FractionBits, softFloat32Bias))
}

// SoftFloatFromUint6432 converts an unsigned 64-bit integer to binary32.
func SoftFloatFromUint6432(value uint64) uint32 {
	return uint32(softFloatFromUint64(value, softFloat32ExponentBits, softFloat32FractionBits, softFloat32Bias))
}

// SoftFloatFromInt6464 converts a signed 64-bit integer to binary64.
func SoftFloatFromInt6464(value int64) uint64 {
	return softFloatFromInt64(value, softFloat64ExponentBits, softFloat64FractionBits, softFloat64Bias)
}

// SoftFloatFromUint6464 converts an unsigned 64-bit integer to binary64.
func SoftFloatFromUint6464(value uint64) uint64 {
	return softFloatFromUint64(value, softFloat64ExponentBits, softFloat64FractionBits, softFloat64Bias)
}

// SoftFloatToInt6432 converts a binary32 value to int64, truncating toward zero (out-of-range/NaN -> 0).
func SoftFloatToInt6432(value uint32) int64 {
	return int64(softFloatToInt(uint64(value), softFloat32ExponentBits, softFloat32FractionBits, softFloat32Bias, 64, 1))
}

// SoftFloatToUint6432 converts a binary32 value to uint64, truncating toward zero (out-of-range/NaN -> 0).
func SoftFloatToUint6432(value uint32) uint64 {
	return softFloatToInt(uint64(value), softFloat32ExponentBits, softFloat32FractionBits, softFloat32Bias, 64, 0)
}

// SoftFloatToInt6464 converts a binary64 value to int64, truncating toward zero (out-of-range/NaN -> 0).
func SoftFloatToInt6464(value uint64) int64 {
	return int64(softFloatToInt(value, softFloat64ExponentBits, softFloat64FractionBits, softFloat64Bias, 64, 1))
}

// SoftFloatToUint6464 converts a binary64 value to uint64, truncating toward zero (out-of-range/NaN -> 0).
func SoftFloatToUint6464(value uint64) uint64 {
	return softFloatToInt(value, softFloat64ExponentBits, softFloat64FractionBits, softFloat64Bias, 64, 0)
}

// SoftFloatExt32To64 widens a binary32 value to binary64.
func SoftFloatExt32To64(value uint32) uint64 {
	v := uint64(value)
	sign := (v >> 31) << 63
	exp := (v >> 23) & 0xff
	frac := v & 0x7fffff
	if exp == 0xff {
		if frac != 0 {
			return sign | f64QuietNaN | (frac << 29)
		}
		return sign | f64ExpMask
	}
	if exp == 0 {
		if frac == 0 {
			return sign
		}
		shift := 23 - (bits.Len64(frac) - 1)
		normFrac := (frac << uint(shift)) & 0x7fffff
		newExp := uint64(1023 - 126 - shift)
		return sign | (newExp << 52) | (normFrac << 29)
	}
	return sign | ((exp + 896) << 52) | (frac << 29)
}

// SoftFloatTrunc64To32 narrows a binary64 value to binary32 with round-to-nearest-even.
func SoftFloatTrunc64To32(value uint64) uint32 {
	sign := (value >> 63) << 31
	exp := (value >> 52) & 0x7ff
	frac := value & 0xfffffffffffff
	if exp == 0x7ff {
		if frac != 0 {
			return uint32(sign | f32QuietNaN | (frac >> 29))
		}
		return uint32(sign | f32ExpMask)
	}
	if exp == 0 {
		return uint32(sign)
	}
	unbiased := int(exp) - softFloat64Bias
	sig := (uint64(1) << 52) | frac
	extended := shiftRightJam(sig, 26)
	return uint32(packSoftFloat(sign, unbiased, extended, softFloat32ExponentBits, softFloat32FractionBits, softFloat32Bias))
}

// SoftComplexMul64 computes complex64 multiplication using integer operations only.
func SoftComplexMul64(ar, ai, br, bi uint32) (uint32, uint32) {
	re := SoftFloatSub32(SoftFloatMul32(ar, br), SoftFloatMul32(ai, bi))
	im := SoftFloatAdd32(SoftFloatMul32(ar, bi), SoftFloatMul32(ai, br))
	return re, im
}

// SoftComplexMul128 computes complex128 multiplication using integer operations only.
func SoftComplexMul128(ar, ai, br, bi uint64) (uint64, uint64) {
	re := SoftFloatSub64(SoftFloatMul64(ar, br), SoftFloatMul64(ai, bi))
	im := SoftFloatAdd64(SoftFloatMul64(ar, bi), SoftFloatMul64(ai, br))
	return re, im
}

// SoftComplexDiv64 computes complex64 division using Smith scaling in binary64.
func SoftComplexDiv64(ar, ai, br, bi uint32) (uint32, uint32) {
	re, im := SoftComplexDiv128(
		SoftFloatExt32To64(ar), SoftFloatExt32To64(ai),
		SoftFloatExt32To64(br), SoftFloatExt32To64(bi),
	)
	return SoftFloatTrunc64To32(re), SoftFloatTrunc64To32(im)
}

// SoftComplexDiv128 computes complex128 division using Smith's Algorithm 116
// with C99 Annex G.5.1 exceptional recovery, matching Go's runtime.complex128div.
func SoftComplexDiv128(ar, ai, br, bi uint64) (uint64, uint64) {
	if (br&f64AbsMask) == 0 && (bi&f64AbsMask) == 0 {
		if !isNaN64(ar) || !isNaN64(ai) {
			s := br & f64SignMask
			return softFloatMulByInf64(s, ar), softFloatMulByInf64(s, ai)
		}
		return f64QuietNaN, f64QuietNaN
	}
	if (isInf64(ar) || isInf64(ai)) && isFinite64(br) && isFinite64(bi) {
		e := softFloatMulByInf64(0, SoftFloatAdd64(softFloatMulInfOne64(ar, br), softFloatMulInfOne64(ai, bi)))
		f := softFloatMulByInf64(0, SoftFloatSub64(softFloatMulInfOne64(ai, br), softFloatMulInfOne64(ar, bi)))
		return e, f
	}
	if (isInf64(br) || isInf64(bi)) && isFinite64(ar) && isFinite64(ai) {
		e, f := softComplexDivInfDenom64(ar, ai, br, bi)
		return e, f
	}
	swapped := uint64(0)
	if (bi & f64AbsMask) > (br & f64AbsMask) {
		swapped = 1
		br, bi = bi, br
		ar, ai = ai, ar
	}
	ratio := SoftFloatDiv64(bi, br)
	denom := SoftFloatAdd64(br, SoftFloatMul64(ratio, bi))
	e := SoftFloatDiv64(SoftFloatAdd64(ar, SoftFloatMul64(ai, ratio)), denom)
	f := SoftFloatMul64(ar, ratio)
	if swapped != 0 {
		f = SoftFloatSub64(f, ai)
	} else {
		f = SoftFloatSub64(ai, f)
	}
	f = SoftFloatDiv64(f, denom)
	return e, f
}

func softFloatMulByInf64(infSign, x uint64) uint64 {
	if isNaN64(x) || (x&f64AbsMask) == 0 {
		return f64QuietNaN
	}
	return (infSign ^ (x & f64SignMask)) | f64ExpMask
}

func softFloatMulByZero64(x uint64) uint64 {
	if isNaN64(x) || isInf64(x) {
		return f64QuietNaN
	}
	return x & f64SignMask
}

func softFloatMulInfOne64(infOrFinite, finite uint64) uint64 {
	sign := (infOrFinite ^ finite) & f64SignMask
	if isInf64(infOrFinite) {
		return sign | (finite & f64AbsMask)
	}
	return sign
}

func softComplexDivInfDenom64(ar, ai, br, bi uint64) (uint64, uint64) {
	if isInf64(br) && isInf64(bi) {
		ar = softFloatMulByZero64(SoftFloatAdd64(softFloatMulInfOne64(br, ar), softFloatMulInfOne64(bi, ai)))
		ai = softFloatMulByZero64(SoftFloatSub64(softFloatMulInfOne64(br, ai), softFloatMulInfOne64(bi, ar)))
		return ar, ai
	}
	if isInf64(br) {
		bi = (bi ^ br) & f64SignMask
		br &= f64SignMask
		es := ar & f64SignMask
		if (ar & f64AbsMask) == 0 {
			es = (ar & (ai ^ bi)) & f64SignMask
		}
		if (ai & f64AbsMask) == 0 {
			ai = (ai & (ar ^ bi ^ f64SignMask)) & f64SignMask
		} else {
			ai &= f64SignMask
		}
		return es ^ br, ai ^ br
	}
	br = (br ^ bi) & f64SignMask
	bi &= f64SignMask
	es := ai & f64SignMask
	if (ai & f64AbsMask) == 0 {
		es = (ai & (ar ^ br)) & f64SignMask
	}
	if (ar & f64AbsMask) == 0 {
		ar = ((ai ^ br) & (ar ^ f64SignMask)) & f64SignMask
	} else {
		ar = (ar ^ f64SignMask) & f64SignMask
	}
	return es ^ bi, ar ^ bi
}

func isNaN64(x uint64) bool {
	return (x & f64AbsMask) > f64ExpMask
}

func isInf64(x uint64) bool {
	return (x & f64AbsMask) == f64ExpMask
}

func isFinite64(x uint64) bool {
	return (x & f64AbsMask) < f64ExpMask
}

func softFloatEq(left, right, absMask, expMask uint64) bool {
	if (left&absMask) > expMask || (right&absMask) > expMask {
		return false
	}
	if left == right {
		return true
	}
	return ((left | right) & absMask) == 0
}

func softFloatLt(left, right, signMask, absMask, expMask uint64) bool {
	if (left&absMask) > expMask || (right&absMask) > expMask {
		return false
	}
	if ((left | right) & absMask) == 0 {
		return false
	}
	leftNeg := (left & signMask) != 0
	rightNeg := (right & signMask) != 0
	if leftNeg != rightNeg {
		return leftNeg
	}
	if leftNeg {
		return left > right
	}
	return left < right
}

func softFloatLe(left, right, signMask, absMask, expMask uint64) bool {
	if (left&absMask) > expMask || (right&absMask) > expMask {
		return false
	}
	if ((left | right) & absMask) == 0 {
		return true
	}
	leftNeg := (left & signMask) != 0
	rightNeg := (right & signMask) != 0
	if leftNeg != rightNeg {
		return leftNeg
	}
	if leftNeg {
		return left >= right
	}
	return left <= right
}

func softFloatMin(left, right, signMask, absMask, expMask, quietNaNVal uint64) uint64 {
	if (left&absMask) > expMask || (right&absMask) > expMask {
		return quietNaNVal
	}
	if ((left | right) & absMask) == 0 {
		return left | right
	}
	if softFloatLt(left, right, signMask, absMask, expMask) {
		return left
	}
	return right
}

func softFloatMax(left, right, signMask, absMask, expMask, quietNaNVal uint64) uint64 {
	if (left&absMask) > expMask || (right&absMask) > expMask {
		return quietNaNVal
	}
	if ((left | right) & absMask) == 0 {
		return left & right
	}
	if softFloatLt(right, left, signMask, absMask, expMask) {
		return left
	}
	return right
}

func softFloatFromUint64(value uint64, exponentBits, fractionBits, bias int) uint64 {
	if value == 0 {
		return 0
	}
	top := bits.Len64(value) - 1
	targetBit := fractionBits + 3
	var sig uint64
	if top <= targetBit {
		sig = value << uint(targetBit-top)
	} else {
		sig = shiftRightJam(value, uint(top-targetBit))
	}
	return packSoftFloat(0, top, sig, exponentBits, fractionBits, bias)
}

func softFloatFromInt64(value int64, exponentBits, fractionBits, bias int) uint64 {
	if value == 0 {
		return 0
	}
	sign := uint64(0)
	mag := uint64(value)
	if value < 0 {
		sign = uint64(1) << uint(exponentBits+fractionBits)
		mag = uint64(-value)
	}
	top := bits.Len64(mag) - 1
	targetBit := fractionBits + 3
	var sig uint64
	if top <= targetBit {
		sig = mag << uint(targetBit-top)
	} else {
		sig = shiftRightJam(mag, uint(top-targetBit))
	}
	return packSoftFloat(sign, top, sig, exponentBits, fractionBits, bias)
}

func softFloatToInt(value uint64, exponentBits, fractionBits, bias, targetWidth, signed int) uint64 {
	totalBits := 1 + exponentBits + fractionBits
	signMask := uint64(1) << uint(totalBits-1)
	fractionMask := uint64(1)<<uint(fractionBits) - 1
	exponentMask := uint64(1)<<uint(exponentBits) - 1
	sign := value & signMask
	exp := (value >> uint(fractionBits)) & exponentMask
	frac := value & fractionMask
	if exp == exponentMask {
		return 0
	}
	unbiased := int(exp) - bias
	if unbiased < 0 {
		return 0
	}
	if signed == 0 {
		if sign != 0 || unbiased >= targetWidth {
			return 0
		}
		sig := (uint64(1) << uint(fractionBits)) | frac
		if unbiased >= fractionBits {
			return sig << uint(unbiased-fractionBits)
		}
		return sig >> uint(fractionBits-unbiased)
	}
	if unbiased >= targetWidth {
		return 0
	}
	sig := (uint64(1) << uint(fractionBits)) | frac
	var mag uint64
	if unbiased >= fractionBits {
		mag = sig << uint(unbiased-fractionBits)
	} else {
		mag = sig >> uint(fractionBits-unbiased)
	}
	if unbiased == targetWidth-1 {
		if sign != 0 && mag == uint64(1)<<uint(targetWidth-1) {
			return uint64(-int64(mag))
		}
		return 0
	}
	if sign != 0 {
		return uint64(-int64(mag))
	}
	return mag
}

func softFloatMultiply(left, right uint64, exponentBits, fractionBits, bias int) uint64 {
	totalBits := 1 + exponentBits + fractionBits
	widthMask := ^uint64(0) >> uint(64-totalBits)
	left &= widthMask
	right &= widthMask
	signMask := uint64(1) << uint(totalBits-1)
	fractionMask := uint64(1)<<uint(fractionBits) - 1
	exponentMask := uint64(1)<<uint(exponentBits) - 1
	maxExponent := exponentMask
	quietBit := uint64(1) << uint(fractionBits-1)
	sign := (left ^ right) & signMask
	leftExponent := (left >> uint(fractionBits)) & exponentMask
	rightExponent := (right >> uint(fractionBits)) & exponentMask
	left &= fractionMask
	right &= fractionMask
	switch {
	case leftExponent == maxExponent && left != 0:
		return quietNaN(sign|maxExponent<<uint(fractionBits)|left, quietBit)
	case rightExponent == maxExponent && right != 0:
		return quietNaN(sign|maxExponent<<uint(fractionBits)|right, quietBit)
	case leftExponent == maxExponent && rightExponent == 0 && right == 0 ||
		rightExponent == maxExponent && leftExponent == 0 && left == 0:
		return maxExponent<<uint(fractionBits) | quietBit
	case leftExponent == maxExponent || rightExponent == maxExponent:
		return sign | maxExponent<<uint(fractionBits)
	case leftExponent == 0 && left == 0 || rightExponent == 0 && right == 0:
		return sign
	}

	leftSignificand, leftUnbiased := normalizeSoftFloatFinite(leftExponent, left, fractionBits, bias)
	rightSignificand, rightUnbiased := normalizeSoftFloatFinite(rightExponent, right, fractionBits, bias)
	hi, lo := bits.Mul64(leftSignificand, rightSignificand)
	leftUnbiased += rightUnbiased - fractionBits*2
	rightUnbiased = 64 + bits.Len64(hi) - 1
	if hi == 0 {
		rightUnbiased = bits.Len64(lo) - 1
	}
	leftSignificand = shiftRightJam128(hi, lo, uint(rightUnbiased-fractionBits-3))
	return packSoftFloat(sign, leftUnbiased+rightUnbiased, leftSignificand, exponentBits, fractionBits, bias)
}

func softFloatDivide(left, right uint64, exponentBits, fractionBits, bias int) uint64 {
	totalBits := 1 + exponentBits + fractionBits
	widthMask := ^uint64(0) >> uint(64-totalBits)
	left &= widthMask
	right &= widthMask
	signMask := uint64(1) << uint(totalBits-1)
	fractionMask := uint64(1)<<uint(fractionBits) - 1
	exponentMask := uint64(1)<<uint(exponentBits) - 1
	maxExponent := exponentMask
	quietBit := uint64(1) << uint(fractionBits-1)
	sign := (left ^ right) & signMask
	leftExponent := (left >> uint(fractionBits)) & exponentMask
	rightExponent := (right >> uint(fractionBits)) & exponentMask
	switch {
	case leftExponent == maxExponent && left&fractionMask != 0:
		return quietNaN(left, quietBit)
	case rightExponent == maxExponent && right&fractionMask != 0:
		return quietNaN(right, quietBit)
	case leftExponent == maxExponent && rightExponent == maxExponent:
		return maxExponent<<uint(fractionBits) | quietBit
	case leftExponent == maxExponent:
		return sign | maxExponent<<uint(fractionBits)
	case rightExponent == maxExponent:
		return sign
	case leftExponent == 0 && left&fractionMask == 0 && rightExponent == 0 && right&fractionMask == 0:
		return maxExponent<<uint(fractionBits) | quietBit
	case rightExponent == 0 && right&fractionMask == 0:
		return sign | maxExponent<<uint(fractionBits)
	case leftExponent == 0 && left&fractionMask == 0:
		return sign
	}

	leftSignificand, leftUnbiased := normalizeSoftFloatFinite(leftExponent, left&fractionMask, fractionBits, bias)
	rightSignificand, rightUnbiased := normalizeSoftFloatFinite(rightExponent, right&fractionMask, fractionBits, bias)
	leftUnbiased -= rightUnbiased
	if leftSignificand < rightSignificand {
		leftSignificand <<= 1
		leftUnbiased--
	}
	leftSignificand -= rightSignificand
	quotient := uint64(1)
	if fractionBits == softFloat32FractionBits {
		leftSignificand <<= 26
		digit := leftSignificand / rightSignificand
		leftSignificand -= digit * rightSignificand
		quotient = (quotient << 26) | digit
	} else {
		leftSignificand <<= 11
		digit := leftSignificand / rightSignificand
		leftSignificand -= digit * rightSignificand
		quotient = (quotient << 11) | digit
		leftSignificand <<= 11
		digit = leftSignificand / rightSignificand
		leftSignificand -= digit * rightSignificand
		quotient = (quotient << 11) | digit
		leftSignificand <<= 11
		digit = leftSignificand / rightSignificand
		leftSignificand -= digit * rightSignificand
		quotient = (quotient << 11) | digit
		leftSignificand <<= 11
		digit = leftSignificand / rightSignificand
		leftSignificand -= digit * rightSignificand
		quotient = (quotient << 11) | digit
		leftSignificand <<= 11
		digit = leftSignificand / rightSignificand
		leftSignificand -= digit * rightSignificand
		quotient = (quotient << 11) | digit
	}
	if leftSignificand != 0 {
		quotient |= 1
	}
	return packSoftFloat(sign, leftUnbiased, quotient, exponentBits, fractionBits, bias)
}

func normalizeSoftFloatFinite(exponent, fraction uint64, fractionBits, bias int) (uint64, int) {
	hiddenBit := uint64(1) << uint(fractionBits)
	if exponent != 0 {
		return hiddenBit | fraction, int(exponent) - bias
	}
	shift := fractionBits - (bits.Len64(fraction) - 1)
	return fraction << uint(shift), 1 - bias - shift
}

func packSoftFloat(sign uint64, exponent int, significand uint64, exponentBits, fractionBits, bias int) uint64 {
	maxExponent := uint64(1)<<uint(exponentBits) - 1
	maxFiniteExponent := int(maxExponent) - 1 - bias
	minNormalExponent := 1 - bias
	hiddenBit := uint64(1) << uint(fractionBits)
	fractionMask := hiddenBit - 1
	if exponent < minNormalExponent {
		significand = shiftRightJam(significand, uint(minNormalExponent-exponent))
		exponent = minNormalExponent
	}
	rounded := significand >> 3
	roundBits := significand & 7
	rounded += (roundBits + (rounded & 1) + 3) >> 3
	carry := rounded >> uint(fractionBits+1)
	rounded >>= carry
	exponent += int(carry)
	if exponent > maxFiniteExponent {
		return sign | maxExponent<<uint(fractionBits)
	}
	if rounded == 0 {
		return sign
	}
	if rounded < hiddenBit {
		return sign | rounded
	}
	return sign | uint64(exponent+bias)<<uint(fractionBits) | rounded&fractionMask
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
	widthMask := ^uint64(0) >> uint(64-totalBits)
	left &= widthMask
	right &= widthMask
	signMask := uint64(1) << uint(totalBits-1)
	fractionMask := uint64(1)<<uint(fractionBits) - 1
	exponentMask := uint64(1)<<uint(exponentBits) - 1
	maxExponent := exponentMask
	minNormalExponent := 1 - bias
	hiddenBit := uint64(1) << uint(fractionBits)
	quietNaNBit := uint64(1) << uint(fractionBits-1)

	leftSign := left & signMask
	rightSign := right & signMask
	leftExponent := (left >> uint(fractionBits)) & exponentMask
	rightExponent := (right >> uint(fractionBits)) & exponentMask
	leftFraction := left & fractionMask
	rightFraction := right & fractionMask

	switch {
	case leftExponent == maxExponent && leftFraction != 0:
		return quietNaN(left, quietNaNBit)
	case rightExponent == maxExponent && rightFraction != 0:
		return quietNaN(right, quietNaNBit)
	case leftExponent == maxExponent && rightExponent == maxExponent && leftSign != rightSign:
		return maxExponent<<uint(fractionBits) | quietNaNBit
	case leftExponent == maxExponent:
		return left
	case rightExponent == maxExponent:
		return right
	case leftExponent == 0 && leftFraction == 0 && rightExponent == 0 && rightFraction == 0:
		return leftSign & rightSign
	case leftExponent == 0 && leftFraction == 0:
		return right
	case rightExponent == 0 && rightFraction == 0:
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
	leftSignificand <<= 3
	rightSignificand = shiftRightJam(rightSignificand<<3, uint(leftUnbiased-rightUnbiased))

	if leftSign == rightSign {
		leftSignificand += rightSignificand
		if leftSignificand&(hiddenBit<<4) != 0 {
			leftSignificand = shiftRightJam(leftSignificand, 1)
			leftUnbiased++
		}
	} else {
		leftSignificand -= rightSignificand
		if leftSignificand == 0 {
			return 0
		}
		rightUnbiased = bits.Len64(leftSignificand) - 1
		if rightUnbiased < fractionBits+3 {
			leftSignificand <<= uint(fractionBits + 3 - rightUnbiased)
			leftUnbiased -= fractionBits + 3 - rightUnbiased
		}
	}

	return packSoftFloat(leftSign, leftUnbiased, leftSignificand, exponentBits, fractionBits, bias)
}

func shiftRightJam(value uint64, distance uint) uint64 {
	if distance == 0 {
		return value
	}
	if distance >= 64 {
		return (value | -value) >> 63
	}
	shifted := value >> distance
	discarded := value << (64 - distance)
	return shifted | ((discarded | -discarded) >> 63)
}

func quietNaN(value, quietBit uint64) uint64 {
	return value | quietBit
}

// -----------------------------------------------------------------------------
// Self-hosted Go AST -> BPF compiler for the pure-Go routines above.
// -----------------------------------------------------------------------------

type sfType uint8

const (
	sfUint64 sfType = iota
	sfUint32
	sfInt64
	sfBool
)

type sfProgram struct {
	funcs  map[string]*ast.FuncDecl
	consts map[string]uint64
}

var (
	sfProgramOnce sync.Once
	sfParsed      *sfProgram
	sfParseErr    error
)

func loadSoftFloatProgram() (*sfProgram, error) {
	sfProgramOnce.Do(func() {
		fset := token.NewFileSet()
		file, err := parser.ParseFile(fset, "softfloat.go", softFloatSource, 0)
		if err != nil {
			sfParseErr = WrapError("parse embedded softfloat.go", err)
			return
		}
		prog := &sfProgram{
			funcs:  make(map[string]*ast.FuncDecl),
			consts: make(map[string]uint64),
		}
		for _, decl := range file.Decls {
			switch d := decl.(type) {
			case *ast.GenDecl:
				if d.Tok != token.CONST {
					continue
				}
				for _, spec := range d.Specs {
					vs, ok := spec.(*ast.ValueSpec)
					if !ok {
						continue
					}
					for i, name := range vs.Names {
						if i < len(vs.Values) {
							if v, ok := sfEvalConstExpr(vs.Values[i], prog.consts); ok {
								prog.consts[name.Name] = v
							}
						}
					}
				}
			case *ast.FuncDecl:
				if d.Recv == nil && d.Body != nil {
					prog.funcs[d.Name.Name] = d
				}
			}
		}
		sfParsed = prog
	})
	return sfParsed, sfParseErr
}

func sfEvalConstExpr(expr ast.Expr, consts map[string]uint64) (uint64, bool) {
	switch e := expr.(type) {
	case *ast.BasicLit:
		if e.Kind != token.INT {
			return 0, false
		}
		v, err := strconv.ParseUint(e.Value, 0, 64)
		return v, err == nil
	case *ast.Ident:
		v, ok := consts[e.Name]
		return v, ok
	case *ast.ParenExpr:
		return sfEvalConstExpr(e.X, consts)
	case *ast.UnaryExpr:
		v, ok := sfEvalConstExpr(e.X, consts)
		if !ok {
			return 0, false
		}
		switch e.Op {
		case token.SUB:
			return uint64(-int64(v)), true
		case token.XOR:
			return ^v, true
		}
	case *ast.BinaryExpr:
		l, lok := sfEvalConstExpr(e.X, consts)
		r, rok := sfEvalConstExpr(e.Y, consts)
		if !lok || !rok {
			return 0, false
		}
		switch e.Op {
		case token.ADD:
			return l + r, true
		case token.SUB:
			return l - r, true
		case token.MUL:
			return l * r, true
		case token.SHL:
			return l << r, true
		case token.SHR:
			return l >> r, true
		case token.OR:
			return l | r, true
		case token.AND:
			return l & r, true
		case token.XOR:
			return l ^ r, true
		}
	}
	return 0, false
}

type sfBinding struct {
	slot     int16
	typ      sfType
	isConst  bool
	constVal uint64
}

type sfCompiler struct {
	b              *backend
	prog           *sfProgram
	sp             int
	useSubprograms bool
}

type sfScope struct {
	parent   *sfScope
	vars     map[string]sfBinding
	mutated  map[string]bool
	retSlots []int16
	retTypes []sfType
	retLabel string
}

func (s *sfScope) lookup(name string) (sfBinding, bool) {
	for cur := s; cur != nil; cur = cur.parent {
		if v, ok := cur.vars[name]; ok {
			return v, true
		}
	}
	return sfBinding{}, false
}

func (c *sfCompiler) allocSlot() (int16, error) {
	if c.sp < len(c.b.softFloatPool) {
		slot := c.b.softFloatPool[c.sp]
		c.sp++
		return slot, nil
	}
	slot, err := c.b.frame.alloc(8, 8)
	if err != nil {
		return 0, err
	}
	c.b.softFloatPool = append(c.b.softFloatPool, slot)
	c.sp++
	return slot, nil
}

func (c *sfCompiler) emitConst(reg asm.Register, val uint64) {
	if int64(val) >= math.MinInt32 && int64(val) <= math.MaxInt32 {
		c.b.emit(asm.Mov.Imm(reg, int32(val)))
		return
	}
	c.b.emit(asm.LoadImm(reg, int64(val), asm.DWord))
}

func sfTypeFromAST(expr ast.Expr) sfType {
	if id, ok := expr.(*ast.Ident); ok {
		switch id.Name {
		case "uint32":
			return sfUint32
		case "int", "int64":
			return sfInt64
		case "bool":
			return sfBool
		}
	}
	return sfUint64
}

func sfCollectMutated(body *ast.BlockStmt) map[string]bool {
	mut := make(map[string]bool)
	ast.Inspect(body, func(n ast.Node) bool {
		switch s := n.(type) {
		case *ast.AssignStmt:
			if s.Tok != token.DEFINE {
				for _, lhs := range s.Lhs {
					if id, ok := lhs.(*ast.Ident); ok {
						mut[id.Name] = true
					}
				}
			}
		case *ast.IncDecStmt:
			if id, ok := s.X.(*ast.Ident); ok {
				mut[id.Name] = true
			}
		case *ast.ValueSpec:
			for _, name := range s.Names {
				mut[name.Name] = true
			}
		}
		return true
	})
	return mut
}

func (c *sfCompiler) callFunc(name string, args []sfBinding, retSlots []int16) ([]sfType, error) {
	decl, ok := c.prog.funcs[name]
	if !ok {
		return nil, FormatError("softfloat function %s not found in embedded softfloat.go", name)
	}
	savedSP := c.sp
	defer func() { c.sp = savedSP }()

	var retTypes []sfType
	if decl.Type.Results != nil {
		for _, f := range decl.Type.Results.List {
			t := sfTypeFromAST(f.Type)
			count := len(f.Names)
			if count == 0 {
				count = 1
			}
			for range count {
				retTypes = append(retTypes, t)
			}
		}
	}
	mutated := sfCollectMutated(decl.Body)
	scope := &sfScope{
		vars:     make(map[string]sfBinding),
		mutated:  mutated,
		retSlots: retSlots,
		retTypes: retTypes,
		retLabel: c.b.newLabel("sf_ret_" + name),
	}

	argIdx := 0
	if decl.Type.Params != nil {
		for _, field := range decl.Type.Params.List {
			pt := sfTypeFromAST(field.Type)
			for _, pname := range field.Names {
				a := args[argIdx]
				argIdx++
				if !mutated[pname.Name] && (a.isConst || pt != sfUint32 || a.typ == sfUint32) {
					scope.vars[pname.Name] = sfBinding{slot: a.slot, typ: pt, isConst: a.isConst, constVal: a.constVal}
					continue
				}
				slot, err := c.allocSlot()
				if err != nil {
					return nil, err
				}
				if a.isConst {
					c.emitConst(asm.R0, a.constVal)
				} else {
					c.b.emit(asm.LoadMem(asm.R0, asm.R10, a.slot, asm.DWord))
				}
				if pt == sfUint32 {
					c.b.emit(asm.Mov.Reg32(asm.R0, asm.R0))
				}
				c.b.emit(asm.StoreMem(asm.R10, slot, asm.R0, asm.DWord))
				scope.vars[pname.Name] = sfBinding{slot: slot, typ: pt}
			}
		}
	}

	if err := c.compileBlock(decl.Body, scope); err != nil {
		return nil, err
	}
	c.b.mark(scope.retLabel)
	return retTypes, nil
}

func (c *sfCompiler) compileBlock(block *ast.BlockStmt, parent *sfScope) error {
	scope := &sfScope{
		parent:   parent,
		vars:     make(map[string]sfBinding),
		mutated:  parent.mutated,
		retSlots: parent.retSlots,
		retTypes: parent.retTypes,
		retLabel: parent.retLabel,
	}
	for _, stmt := range block.List {
		if err := c.compileStmt(stmt, scope); err != nil {
			return err
		}
	}
	return nil
}

func (c *sfCompiler) compileStmt(stmt ast.Stmt, scope *sfScope) error {
	switch s := stmt.(type) {
	case *ast.DeclStmt:
		gd, ok := s.Decl.(*ast.GenDecl)
		if !ok || gd.Tok != token.VAR {
			return FormatError("unsupported softfloat declaration")
		}
		for _, spec := range gd.Specs {
			vs, ok := spec.(*ast.ValueSpec)
			if !ok {
				return FormatError("unsupported softfloat var spec %T", spec)
			}
			t := sfTypeFromAST(vs.Type)
			for _, name := range vs.Names {
				slot, err := c.allocSlot()
				if err != nil {
					return err
				}
				c.b.emit(asm.Mov.Imm(asm.R0, 0))
				c.b.storeStack(slot, asm.R0, asm.DWord)
				scope.vars[name.Name] = sfBinding{slot: slot, typ: t}
			}
		}
		return nil

	case *ast.AssignStmt:
		return c.compileAssign(s, scope)

	case *ast.IncDecStmt:
		id, ok := s.X.(*ast.Ident)
		if !ok {
			return FormatError("softfloat inc/dec requires identifier")
		}
		v, ok := scope.lookup(id.Name)
		if !ok || v.isConst {
			return FormatError("softfloat inc/dec target %s not mutable", id.Name)
		}
		c.b.emit(asm.LoadMem(asm.R0, asm.R10, v.slot, asm.DWord))
		if s.Tok == token.INC {
			c.b.emit(asm.Add.Imm(asm.R0, 1))
		} else {
			c.b.emit(asm.Sub.Imm(asm.R0, 1))
		}
		if v.typ == sfUint32 {
			c.b.emit(asm.Mov.Reg32(asm.R0, asm.R0))
		}
		c.b.emit(asm.StoreMem(asm.R10, v.slot, asm.R0, asm.DWord))
		return nil

	case *ast.IfStmt:
		elseLabel := c.b.newLabel("sf_else")
		endLabel := c.b.newLabel("sf_endif")
		if err := c.compileCondJump(s.Cond, scope, elseLabel, false); err != nil {
			return err
		}
		if err := c.compileBlock(s.Body, scope); err != nil {
			return err
		}
		if s.Else != nil && !sfEndsWithReturn(s.Body.List) {
			c.b.emit(asm.Ja.Label(endLabel))
		}
		c.b.mark(elseLabel)
		if s.Else != nil {
			switch e := s.Else.(type) {
			case *ast.BlockStmt:
				if err := c.compileBlock(e, scope); err != nil {
					return err
				}
			case *ast.IfStmt:
				if err := c.compileStmt(e, scope); err != nil {
					return err
				}
			default:
				return FormatError("unsupported softfloat else branch")
			}
			if !sfEndsWithReturn(s.Body.List) {
				c.b.mark(endLabel)
			}
		}
		return nil

	case *ast.SwitchStmt:
		endLabel := c.b.newLabel("sf_endsw")
		needEnd := false
		for _, clauseNode := range s.Body.List {
			cc, ok := clauseNode.(*ast.CaseClause)
			if !ok {
				return FormatError("unsupported softfloat switch clause %T", clauseNode)
			}
			if len(cc.List) == 0 {
				for _, bs := range cc.Body {
					if err := c.compileStmt(bs, scope); err != nil {
						return err
					}
				}
				continue
			}
			nextCase := c.b.newLabel("sf_case")
			if err := c.compileCondJump(cc.List[0], scope, nextCase, false); err != nil {
				return err
			}
			for _, bs := range cc.Body {
				if err := c.compileStmt(bs, scope); err != nil {
					return err
				}
			}
			if !sfEndsWithReturn(cc.Body) {
				needEnd = true
				c.b.emit(asm.Ja.Label(endLabel))
			}
			c.b.mark(nextCase)
		}
		if needEnd {
			c.b.mark(endLabel)
		}
		return nil

	case *ast.ForStmt:
		loopScope := &sfScope{
			parent:   scope,
			vars:     make(map[string]sfBinding),
			mutated:  scope.mutated,
			retSlots: scope.retSlots,
			retTypes: scope.retTypes,
			retLabel: scope.retLabel,
		}
		if s.Init != nil {
			if err := c.compileStmt(s.Init, loopScope); err != nil {
				return err
			}
		}
		loopHead := c.b.newLabel("sf_for")
		loopDone := c.b.newLabel("sf_endfor")
		c.b.mark(loopHead)
		if s.Cond != nil {
			if err := c.compileCondJump(s.Cond, loopScope, loopDone, false); err != nil {
				return err
			}
		}
		if err := c.compileBlock(s.Body, loopScope); err != nil {
			return err
		}
		if s.Post != nil {
			if err := c.compileStmt(s.Post, loopScope); err != nil {
				return err
			}
		}
		c.b.emit(asm.Ja.Label(loopHead))
		c.b.mark(loopDone)
		return nil

	case *ast.ReturnStmt:
		for i, expr := range s.Results {
			if _, err := c.compileExprToReg(expr, scope, asm.R0); err != nil {
				return err
			}
			if i < len(scope.retTypes) && scope.retTypes[i] == sfUint32 {
				c.b.emit(asm.Mov.Reg32(asm.R0, asm.R0))
			}
			c.b.emit(asm.StoreMem(asm.R10, scope.retSlots[i], asm.R0, asm.DWord))
		}
		c.b.emit(asm.Ja.Label(scope.retLabel))
		return nil

	default:
		return FormatError("unsupported softfloat statement %T", stmt)
	}
}

func (c *sfCompiler) compileAssign(s *ast.AssignStmt, scope *sfScope) error {
	// Multi-return function call: a, b := fn(...) or a, b = fn(...)
	if len(s.Lhs) > 1 && len(s.Rhs) == 1 {
		call, ok := s.Rhs[0].(*ast.CallExpr)
		if !ok {
			return FormatError("softfloat multi-assign requires call expression")
		}
		savedSP := c.sp
		tmpSlots := make([]int16, len(s.Lhs))
		for i := range s.Lhs {
			slot, err := c.allocSlot()
			if err != nil {
				return err
			}
			tmpSlots[i] = slot
		}
		retTypes, err := c.compileMultiCall(call, scope, tmpSlots)
		if err != nil {
			return err
		}
		if s.Tok == token.DEFINE {
			// Keep tmpSlots directly as the new variable slots.
			for i, lhs := range s.Lhs {
				id, ok := lhs.(*ast.Ident)
				if !ok {
					return FormatError("softfloat multi-assign target must be identifier")
				}
				scope.vars[id.Name] = sfBinding{slot: tmpSlots[i], typ: retTypes[i]}
			}
			return nil
		}
		for i, lhs := range s.Lhs {
			id, ok := lhs.(*ast.Ident)
			if !ok {
				return FormatError("softfloat multi-assign target must be identifier")
			}
			dst, ok := scope.lookup(id.Name)
			if !ok {
				return FormatError("undefined softfloat variable %s", id.Name)
			}
			c.b.loadStack(asm.R0, tmpSlots[i], asm.DWord)
			c.b.storeStack(dst.slot, asm.R0, asm.DWord)
		}
		c.sp = savedSP
		return nil
	}

	// Parallel assignment: a, b = b, a or a, b := e1, e2
	if len(s.Lhs) > 1 && len(s.Rhs) == len(s.Lhs) {
		savedSP := c.sp
		tmpSlots := make([]int16, len(s.Rhs))
		tmpTypes := make([]sfType, len(s.Rhs))
		for i, rhs := range s.Rhs {
			slot, err := c.allocSlot()
			if err != nil {
				return err
			}
			t, err := c.compileExprToReg(rhs, scope, asm.R0)
			if err != nil {
				return err
			}
			c.b.storeStack(slot, asm.R0, asm.DWord)
			tmpSlots[i] = slot
			tmpTypes[i] = t
		}
		if s.Tok == token.DEFINE {
			for i, lhs := range s.Lhs {
				id, ok := lhs.(*ast.Ident)
				if !ok {
					return FormatError("softfloat parallel assign target must be identifier")
				}
				scope.vars[id.Name] = sfBinding{slot: tmpSlots[i], typ: tmpTypes[i]}
			}
			return nil
		}
		for i, lhs := range s.Lhs {
			id, ok := lhs.(*ast.Ident)
			if !ok {
				return FormatError("softfloat parallel assign target must be identifier")
			}
			dst, ok := scope.lookup(id.Name)
			if !ok {
				return FormatError("undefined softfloat variable %s", id.Name)
			}
			c.b.loadStack(asm.R0, tmpSlots[i], asm.DWord)
			c.b.storeStack(dst.slot, asm.R0, asm.DWord)
		}
		c.sp = savedSP
		return nil
	}

	// Single assignment or compound assignment.
	id, ok := s.Lhs[0].(*ast.Ident)
	if !ok {
		return FormatError("softfloat assign target must be identifier")
	}
	if s.Tok == token.DEFINE {
		if val, t, ok := c.tryEvalConst(s.Rhs[0], scope); ok && !scope.mutated[id.Name] {
			scope.vars[id.Name] = sfBinding{typ: t, isConst: true, constVal: val}
			return nil
		}
		t, err := c.compileExprToReg(s.Rhs[0], scope, asm.R0)
		if err != nil {
			return err
		}
		slot, err := c.allocSlot()
		if err != nil {
			return err
		}
		if t == sfUint32 {
			c.b.emit(asm.Mov.Reg32(asm.R0, asm.R0))
		}
		c.b.emit(asm.StoreMem(asm.R10, slot, asm.R0, asm.DWord))
		scope.vars[id.Name] = sfBinding{slot: slot, typ: t}
		return nil
	}

	dst, ok := scope.lookup(id.Name)
	if !ok || dst.isConst {
		return FormatError("softfloat assign target %s not mutable", id.Name)
	}
	if s.Tok == token.ASSIGN {
		if _, err := c.compileExprToReg(s.Rhs[0], scope, asm.R0); err != nil {
			return err
		}
		if dst.typ == sfUint32 {
			c.b.emit(asm.Mov.Reg32(asm.R0, asm.R0))
		}
		c.b.emit(asm.StoreMem(asm.R10, dst.slot, asm.R0, asm.DWord))
		return nil
	}

	// Compound assignment: +=, -=, |=, &=, <<=, >>=
	if _, err := c.compileExprToReg(s.Rhs[0], scope, asm.R1); err != nil {
		return err
	}
	c.b.emit(asm.LoadMem(asm.R0, asm.R10, dst.slot, asm.DWord))
	switch s.Tok {
	case token.ADD_ASSIGN:
		c.b.emit(asm.Add.Reg(asm.R0, asm.R1))
	case token.SUB_ASSIGN:
		c.b.emit(asm.Sub.Reg(asm.R0, asm.R1))
	case token.OR_ASSIGN:
		c.b.emit(asm.Or.Reg(asm.R0, asm.R1))
	case token.AND_ASSIGN:
		c.b.emit(asm.And.Reg(asm.R0, asm.R1))
	case token.SHL_ASSIGN:
		c.b.emit(asm.LSh.Reg(asm.R0, asm.R1))
	case token.SHR_ASSIGN:
		if dst.typ == sfInt64 {
			c.b.emit(asm.ArSh.Reg(asm.R0, asm.R1))
		} else {
			c.b.emit(asm.RSh.Reg(asm.R0, asm.R1))
		}
	default:
		return FormatError("unsupported softfloat compound assign %s", s.Tok)
	}
	if dst.typ == sfUint32 {
		c.b.emit(asm.Mov.Reg32(asm.R0, asm.R0))
	}
	c.b.emit(asm.StoreMem(asm.R10, dst.slot, asm.R0, asm.DWord))
	return nil
}

func (c *sfCompiler) tryEvalConst(expr ast.Expr, scope *sfScope) (uint64, sfType, bool) {
	switch e := expr.(type) {
	case *ast.BasicLit:
		if e.Kind != token.INT {
			return 0, sfUint64, false
		}
		v, err := strconv.ParseUint(e.Value, 0, 64)
		return v, sfInt64, err == nil
	case *ast.Ident:
		if e.Name == "true" {
			return 1, sfBool, true
		}
		if e.Name == "false" {
			return 0, sfBool, true
		}
		if v, ok := scope.lookup(e.Name); ok && v.isConst {
			return v.constVal, v.typ, true
		}
		if v, ok := c.prog.consts[e.Name]; ok {
			return v, sfUint64, true
		}
		return 0, sfUint64, false
	case *ast.ParenExpr:
		return c.tryEvalConst(e.X, scope)
	case *ast.UnaryExpr:
		v, t, ok := c.tryEvalConst(e.X, scope)
		if !ok {
			return 0, sfUint64, false
		}
		switch e.Op {
		case token.SUB:
			return uint64(-int64(v)), t, true
		case token.XOR:
			return ^v, t, true
		case token.NOT:
			if v == 0 {
				return 1, sfBool, true
			}
			return 0, sfBool, true
		}
	case *ast.CallExpr:
		if id, ok := e.Fun.(*ast.Ident); ok && len(e.Args) == 1 {
			switch id.Name {
			case "uint64", "uint":
				if v, _, ok := c.tryEvalConst(e.Args[0], scope); ok {
					return v, sfUint64, true
				}
			case "uint32":
				if v, _, ok := c.tryEvalConst(e.Args[0], scope); ok {
					return uint64(uint32(v)), sfUint32, true
				}
			case "int64", "int":
				if v, _, ok := c.tryEvalConst(e.Args[0], scope); ok {
					return v, sfInt64, true
				}
			}
		}
	case *ast.BinaryExpr:
		lv, lt, lok := c.tryEvalConst(e.X, scope)
		rv, rt, rok := c.tryEvalConst(e.Y, scope)
		if !lok || !rok {
			return 0, sfUint64, false
		}
		resType := lt
		if rt == sfUint64 {
			resType = sfUint64
		}
		switch e.Op {
		case token.ADD:
			return lv + rv, resType, true
		case token.SUB:
			return lv - rv, resType, true
		case token.MUL:
			return lv * rv, resType, true
		case token.OR:
			return lv | rv, resType, true
		case token.AND:
			return lv & rv, resType, true
		case token.XOR:
			return lv ^ rv, resType, true
		case token.SHL:
			return lv << rv, lt, true
		case token.SHR:
			if lt == sfInt64 {
				return uint64(int64(lv) >> rv), lt, true
			}
			return lv >> rv, lt, true
		}
	}
	return 0, sfUint64, false
}

func (c *sfCompiler) compileExprToReg(expr ast.Expr, scope *sfScope, dst asm.Register) (sfType, error) {
	if val, t, ok := c.tryEvalConst(expr, scope); ok {
		c.emitConst(dst, val)
		return t, nil
	}
	switch e := expr.(type) {
	case *ast.Ident:
		v, ok := scope.lookup(e.Name)
		if !ok {
			return sfUint64, FormatError("undefined softfloat identifier %s", e.Name)
		}
		c.b.emit(asm.LoadMem(dst, asm.R10, v.slot, asm.DWord))
		return v.typ, nil

	case *ast.ParenExpr:
		return c.compileExprToReg(e.X, scope, dst)

	case *ast.UnaryExpr:
		t, err := c.compileExprToReg(e.X, scope, dst)
		if err != nil {
			return sfUint64, err
		}
		switch e.Op {
		case token.SUB:
			c.b.emit(asm.Neg.Imm(dst, 0))
		case token.XOR:
			c.b.emit(asm.Xor.Imm(dst, -1))
		case token.NOT:
			c.b.emit(asm.Xor.Imm(dst, 1))
			t = sfBool
		default:
			return sfUint64, FormatError("unsupported softfloat unary op %s", e.Op)
		}
		if t == sfUint32 {
			c.b.emit(asm.Mov.Reg32(dst, dst))
		}
		return t, nil

	case *ast.CallExpr:
		// Type conversions: uint64(x), uint32(x), int64(x), int(x), uint(x)
		if id, ok := e.Fun.(*ast.Ident); ok && len(e.Args) == 1 {
			switch id.Name {
			case "uint64", "uint":
				_, err := c.compileExprToReg(e.Args[0], scope, dst)
				return sfUint64, err
			case "uint32":
				_, err := c.compileExprToReg(e.Args[0], scope, dst)
				c.b.emit(asm.Mov.Reg32(dst, dst))
				return sfUint32, err
			case "int64", "int":
				_, err := c.compileExprToReg(e.Args[0], scope, dst)
				return sfInt64, err
			}
		}
		// bits.Len64(x)
		if sel, ok := e.Fun.(*ast.SelectorExpr); ok {
			if pkg, ok := sel.X.(*ast.Ident); ok && pkg.Name == "bits" && sel.Sel.Name == "Len64" {
				if _, err := c.compileExprToReg(e.Args[0], scope, asm.R1); err != nil {
					return sfInt64, err
				}
				c.emitBitsLen64(asm.R1, dst)
				return sfInt64, nil
			}
		}
		// Single-return softfloat function call.
		savedSP := c.sp
		retSlot, err := c.allocSlot()
		if err != nil {
			return sfUint64, err
		}
		retTypes, err := c.compileMultiCall(e, scope, []int16{retSlot})
		if err != nil {
			return sfUint64, err
		}
		c.b.emit(asm.LoadMem(dst, asm.R10, retSlot, asm.DWord))
		c.sp = savedSP
		return retTypes[0], nil

	case *ast.BinaryExpr:
		if e.Op == token.LAND || e.Op == token.LOR ||
			e.Op == token.EQL || e.Op == token.NEQ ||
			e.Op == token.LSS || e.Op == token.LEQ ||
			e.Op == token.GTR || e.Op == token.GEQ {
			trueLabel := c.b.newLabel("sf_true")
			doneLabel := c.b.newLabel("sf_cmpdone")
			if err := c.compileCondJump(e, scope, trueLabel, true); err != nil {
				return sfBool, err
			}
			c.b.emit(
				asm.Mov.Imm(dst, 0),
				asm.Ja.Label(doneLabel),
			)
			c.b.mark(trueLabel)
			c.b.emit(asm.Mov.Imm(dst, 1))
			c.b.mark(doneLabel)
			return sfBool, nil
		}

		savedSP := c.sp
		lt, err := c.compileExprToReg(e.X, scope, asm.R0)
		if err != nil {
			return sfUint64, err
		}
		// Evaluate RHS; spill LHS to temp slot if RHS is not a simple leaf.
		var rt sfType
		if rv, rct, ok := c.tryEvalConst(e.Y, scope); ok {
			rt = rct
			c.emitConst(asm.R1, rv)
		} else if rid, ok := e.Y.(*ast.Ident); ok {
			v, vok := scope.lookup(rid.Name)
			if !vok {
				return sfUint64, FormatError("undefined softfloat identifier %s", rid.Name)
			}
			rt = v.typ
			c.b.emit(asm.LoadMem(asm.R1, asm.R10, v.slot, asm.DWord))
		} else {
			tmpSlot, err := c.allocSlot()
			if err != nil {
				return sfUint64, err
			}
			c.b.emit(asm.StoreMem(asm.R10, tmpSlot, asm.R0, asm.DWord))
			rt, err = c.compileExprToReg(e.Y, scope, asm.R1)
			if err != nil {
				return sfUint64, err
			}
			c.b.emit(asm.LoadMem(asm.R0, asm.R10, tmpSlot, asm.DWord))
			c.sp = savedSP
		}

		resType := lt
		if e.Op != token.SHL && e.Op != token.SHR && rt == sfUint64 {
			resType = sfUint64
		}
		switch e.Op {
		case token.ADD:
			c.b.emit(asm.Add.Reg(asm.R0, asm.R1))
		case token.SUB:
			c.b.emit(asm.Sub.Reg(asm.R0, asm.R1))
		case token.MUL:
			c.b.emit(asm.Mul.Reg(asm.R0, asm.R1))
		case token.QUO:
			c.b.emit(asm.Div.Reg(asm.R0, asm.R1))
		case token.AND:
			c.b.emit(asm.And.Reg(asm.R0, asm.R1))
		case token.OR:
			c.b.emit(asm.Or.Reg(asm.R0, asm.R1))
		case token.XOR:
			c.b.emit(asm.Xor.Reg(asm.R0, asm.R1))
		case token.SHL:
			c.b.emit(asm.LSh.Reg(asm.R0, asm.R1))
		case token.SHR:
			if lt == sfInt64 {
				c.b.emit(asm.ArSh.Reg(asm.R0, asm.R1))
			} else {
				c.b.emit(asm.RSh.Reg(asm.R0, asm.R1))
			}
		default:
			return sfUint64, FormatError("unsupported softfloat binary op %s", e.Op)
		}
		if resType == sfUint32 {
			c.b.emit(asm.Mov.Reg32(asm.R0, asm.R0))
		}
		if dst != asm.R0 {
			c.b.emit(asm.Mov.Reg(dst, asm.R0))
		}
		return resType, nil
	}
	return sfUint64, FormatError("unsupported softfloat expression %T", expr)
}

func (c *sfCompiler) compileCondJump(expr ast.Expr, scope *sfScope, target string, jumpIfTrue bool) error {
	switch e := expr.(type) {
	case *ast.ParenExpr:
		return c.compileCondJump(e.X, scope, target, jumpIfTrue)
	case *ast.UnaryExpr:
		if e.Op == token.NOT {
			return c.compileCondJump(e.X, scope, target, !jumpIfTrue)
		}
	case *ast.BinaryExpr:
		if e.Op == token.LAND {
			if !jumpIfTrue {
				if err := c.compileCondJump(e.X, scope, target, false); err != nil {
					return err
				}
				return c.compileCondJump(e.Y, scope, target, false)
			}
			skip := c.b.newLabel("sf_andskip")
			if err := c.compileCondJump(e.X, scope, skip, false); err != nil {
				return err
			}
			if err := c.compileCondJump(e.Y, scope, target, true); err != nil {
				return err
			}
			c.b.mark(skip)
			return nil
		}
		if e.Op == token.LOR {
			if jumpIfTrue {
				if err := c.compileCondJump(e.X, scope, target, true); err != nil {
					return err
				}
				return c.compileCondJump(e.Y, scope, target, true)
			}
			skip := c.b.newLabel("sf_orskip")
			if err := c.compileCondJump(e.X, scope, skip, true); err != nil {
				return err
			}
			if err := c.compileCondJump(e.Y, scope, target, false); err != nil {
				return err
			}
			c.b.mark(skip)
			return nil
		}
		if e.Op == token.EQL || e.Op == token.NEQ ||
			e.Op == token.LSS || e.Op == token.LEQ ||
			e.Op == token.GTR || e.Op == token.GEQ {
			savedSP := c.sp
			lt, err := c.compileExprToReg(e.X, scope, asm.R0)
			if err != nil {
				return err
			}
			op := e.Op
			if !jumpIfTrue {
				op = sfInvertCmp(op)
			}
			if rv, _, ok := c.tryEvalConst(e.Y, scope); ok && int64(rv) >= math.MinInt32 && int64(rv) <= math.MaxInt32 {
				signed := lt == sfInt64
				c.emitCmpImm(op, signed, asm.R0, int32(rv), target)
				return nil
			}
			var rt sfType
			if rv, rct, ok := c.tryEvalConst(e.Y, scope); ok {
				rt = rct
				c.emitConst(asm.R1, rv)
			} else if rid, ok := e.Y.(*ast.Ident); ok {
				v, vok := scope.lookup(rid.Name)
				if !vok {
					return FormatError("undefined softfloat identifier %s", rid.Name)
				}
				rt = v.typ
				c.b.emit(asm.LoadMem(asm.R1, asm.R10, v.slot, asm.DWord))
			} else {
				tmpSlot, err := c.allocSlot()
				if err != nil {
					return err
				}
				c.b.emit(asm.StoreMem(asm.R10, tmpSlot, asm.R0, asm.DWord))
				rt, err = c.compileExprToReg(e.Y, scope, asm.R1)
				if err != nil {
					return err
				}
				c.b.emit(asm.LoadMem(asm.R0, asm.R10, tmpSlot, asm.DWord))
				c.sp = savedSP
			}
			signed := lt == sfInt64 && rt == sfInt64
			c.emitCmpReg(op, signed, asm.R0, asm.R1, target)
			return nil
		}
	}
	// Fallback: evaluate boolean expression into R0 and test against 0.
	if _, err := c.compileExprToReg(expr, scope, asm.R0); err != nil {
		return err
	}
	if jumpIfTrue {
		c.b.emit(asm.JNE.Imm(asm.R0, 0, target))
	} else {
		c.b.emit(asm.JEq.Imm(asm.R0, 0, target))
	}
	return nil
}

func sfEndsWithReturn(stmts []ast.Stmt) bool {
	if len(stmts) == 0 {
		return false
	}
	_, ok := stmts[len(stmts)-1].(*ast.ReturnStmt)
	return ok
}

func sfInvertCmp(op token.Token) token.Token {
	switch op {
	case token.EQL:
		return token.NEQ
	case token.NEQ:
		return token.EQL
	case token.LSS:
		return token.GEQ
	case token.LEQ:
		return token.GTR
	case token.GTR:
		return token.LEQ
	case token.GEQ:
		return token.LSS
	default:
		return op
	}
}

func (c *sfCompiler) emitCmpImm(op token.Token, signed bool, reg asm.Register, imm int32, target string) {
	switch op {
	case token.EQL:
		c.b.emit(asm.JEq.Imm(reg, imm, target))
	case token.NEQ:
		c.b.emit(asm.JNE.Imm(reg, imm, target))
	case token.LSS:
		if signed {
			c.b.emit(asm.JSLT.Imm(reg, imm, target))
		} else {
			c.b.emit(asm.JLT.Imm(reg, imm, target))
		}
	case token.LEQ:
		if signed {
			c.b.emit(asm.JSLE.Imm(reg, imm, target))
		} else {
			c.b.emit(asm.JLE.Imm(reg, imm, target))
		}
	case token.GTR:
		if signed {
			c.b.emit(asm.JSGT.Imm(reg, imm, target))
		} else {
			c.b.emit(asm.JGT.Imm(reg, imm, target))
		}
	case token.GEQ:
		if signed {
			c.b.emit(asm.JSGE.Imm(reg, imm, target))
		} else {
			c.b.emit(asm.JGE.Imm(reg, imm, target))
		}
	}
}

func (c *sfCompiler) emitCmpReg(op token.Token, signed bool, left, right asm.Register, target string) {
	switch op {
	case token.EQL:
		c.b.emit(asm.JEq.Reg(left, right, target))
	case token.NEQ:
		c.b.emit(asm.JNE.Reg(left, right, target))
	case token.LSS:
		if signed {
			c.b.emit(asm.JSLT.Reg(left, right, target))
		} else {
			c.b.emit(asm.JLT.Reg(left, right, target))
		}
	case token.LEQ:
		if signed {
			c.b.emit(asm.JSLE.Reg(left, right, target))
		} else {
			c.b.emit(asm.JLE.Reg(left, right, target))
		}
	case token.GTR:
		if signed {
			c.b.emit(asm.JSGT.Reg(left, right, target))
		} else {
			c.b.emit(asm.JGT.Reg(left, right, target))
		}
	case token.GEQ:
		if signed {
			c.b.emit(asm.JSGE.Reg(left, right, target))
		} else {
			c.b.emit(asm.JGE.Reg(left, right, target))
		}
	}
}

func (c *sfCompiler) compileMultiCall(call *ast.CallExpr, scope *sfScope, retSlots []int16) ([]sfType, error) {
	// bits.Mul64(x, y) -> (hi, lo)
	if sel, ok := call.Fun.(*ast.SelectorExpr); ok {
		if pkg, ok := sel.X.(*ast.Ident); ok && pkg.Name == "bits" && sel.Sel.Name == "Mul64" {
			if len(retSlots) < 2 {
				return nil, FormatError("bits.Mul64 requires two return slots")
			}
			savedSP := c.sp
			xSlot, err := c.allocSlot()
			if err != nil {
				return nil, err
			}
			ySlot, err := c.allocSlot()
			if err != nil {
				return nil, err
			}
			if _, err := c.compileExprToReg(call.Args[0], scope, asm.R0); err != nil {
				return nil, err
			}
			c.b.emit(asm.StoreMem(asm.R10, xSlot, asm.R0, asm.DWord))
			if _, err := c.compileExprToReg(call.Args[1], scope, asm.R0); err != nil {
				return nil, err
			}
			c.b.emit(asm.StoreMem(asm.R10, ySlot, asm.R0, asm.DWord))
			c.emitBitsMul64(xSlot, ySlot, retSlots[0], retSlots[1])
			c.sp = savedSP
			return []sfType{sfUint64, sfUint64}, nil
		}
	}
	id, ok := call.Fun.(*ast.Ident)
	if !ok {
		return nil, FormatError("unsupported softfloat callee %T", call.Fun)
	}
	savedSP := c.sp
	args := make([]sfBinding, len(call.Args))
	for i, a := range call.Args {
		if val, t, ok := c.tryEvalConst(a, scope); ok {
			args[i] = sfBinding{typ: t, isConst: true, constVal: val}
			continue
		}
		if aid, ok := a.(*ast.Ident); ok {
			if v, vok := scope.lookup(aid.Name); vok {
				args[i] = v
				continue
			}
		}
		slot, err := c.allocSlot()
		if err != nil {
			return nil, err
		}
		t, err := c.compileExprToReg(a, scope, asm.R0)
		if err != nil {
			return nil, err
		}
		c.b.emit(asm.StoreMem(asm.R10, slot, asm.R0, asm.DWord))
		args[i] = sfBinding{slot: slot, typ: t}
	}
	if c.useSubprograms && len(args) == 2 && len(retSlots) == 1 {
		var sym string
		negateRight := false
		switch id.Name {
		case "SoftFloatAdd64":
			sym = "__ruraq_sf_add64"
		case "SoftFloatSub64":
			sym = "__ruraq_sf_add64"
			negateRight = true
		case "SoftFloatMul64":
			sym = "__ruraq_sf_mul64"
		case "SoftFloatDiv64":
			sym = "__ruraq_sf_div64"
		}
		if sym != "" {
			if c.b.softFloatSubprograms == nil {
				c.b.softFloatSubprograms = make(map[string]bool)
			}
			c.b.softFloatSubprograms[sym] = true
			if args[0].isConst {
				c.b.emit(asm.LoadImm(asm.R1, int64(args[0].constVal), asm.DWord))
			} else {
				c.b.emit(asm.LoadMem(asm.R1, asm.R10, args[0].slot, asm.DWord))
			}
			if args[1].isConst {
				v := args[1].constVal
				if negateRight {
					v ^= f64SignMask
				}
				c.b.emit(asm.LoadImm(asm.R2, int64(v), asm.DWord))
			} else {
				c.b.emit(asm.LoadMem(asm.R2, asm.R10, args[1].slot, asm.DWord))
				if negateRight {
					c.b.emit(
						asm.LoadImm(asm.R3, math.MinInt64, asm.DWord),
						asm.Xor.Reg(asm.R2, asm.R3),
					)
				}
			}
			c.b.emit(
				asm.Call.Label(sym),
				asm.StoreMem(asm.R10, retSlots[0], asm.R0, asm.DWord),
			)
			c.sp = savedSP
			return []sfType{sfUint64}, nil
		}
	}
	retTypes, err := c.callFunc(id.Name, args, retSlots)
	c.sp = savedSP
	return retTypes, err
}

// emitBitsLen64 computes bits.Len64(src) into dst branchlessly using R2 and R3 as scratch.
func (c *sfCompiler) emitBitsLen64(src, dst asm.Register) {
	if src != asm.R1 {
		c.b.emit(asm.Mov.Reg(asm.R1, src))
	}
	c.b.emit(asm.Mov.Imm(asm.R0, 0))
	for _, step := range []struct {
		shift int32
		log2  int32
	}{{32, 5}, {16, 4}, {8, 3}, {4, 2}, {2, 1}, {1, 0}} {
		c.b.emit(
			asm.Mov.Reg(asm.R2, asm.R1),
			asm.RSh.Imm(asm.R2, step.shift),
			asm.Mov.Reg(asm.R3, asm.R2),
			asm.Neg.Imm(asm.R3, 0),
			asm.Or.Reg(asm.R3, asm.R2),
			asm.RSh.Imm(asm.R3, 63),
		)
		if step.log2 > 0 {
			c.b.emit(asm.LSh.Imm(asm.R3, step.log2))
		}
		c.b.emit(
			asm.Add.Reg(asm.R0, asm.R3),
			asm.RSh.Reg(asm.R1, asm.R3),
		)
	}
	c.b.emit(asm.Add.Reg(asm.R0, asm.R1))
	if dst != asm.R0 {
		c.b.emit(asm.Mov.Reg(dst, asm.R0))
	}
}

// emitBitsMul64 computes (hi, lo) = bits.Mul64(*xSlot, *ySlot) into hiSlot, loSlot.
func (c *sfCompiler) emitBitsMul64(xSlot, ySlot, hiSlot, loSlot int16) {
	// R0=xLo, R1=xHi, R2=yLo, R3=yHi, R4/R5=scratch
	c.b.emit(
		asm.LoadMem(asm.R0, asm.R10, xSlot, asm.DWord),
		asm.Mov.Reg(asm.R1, asm.R0),
		asm.RSh.Imm(asm.R1, 32),
		asm.Mov.Reg32(asm.R0, asm.R0),

		asm.LoadMem(asm.R2, asm.R10, ySlot, asm.DWord),
		asm.Mov.Reg(asm.R3, asm.R2),
		asm.RSh.Imm(asm.R3, 32),
		asm.Mov.Reg32(asm.R2, asm.R2),

		// p0 = xLo * yLo -> R4
		asm.Mov.Reg(asm.R4, asm.R0),
		asm.Mul.Reg(asm.R4, asm.R2),
		// p0_lo stored in loSlot temporarily; R5 = p0 >> 32 (mid accumulator)
		asm.Mov.Reg32(asm.R5, asm.R4),
		asm.StoreMem(asm.R10, loSlot, asm.R5, asm.DWord),
		asm.Mov.Reg(asm.R5, asm.R4),
		asm.RSh.Imm(asm.R5, 32),

		// p1 = xLo * yHi -> R4; mid += p1_lo; hi = p1 >> 32 (stored in hiSlot)
		asm.Mov.Reg(asm.R4, asm.R0),
		asm.Mul.Reg(asm.R4, asm.R3),
		asm.Mov.Reg32(asm.R0, asm.R4),
		asm.Add.Reg(asm.R5, asm.R0),
		asm.RSh.Imm(asm.R4, 32),
		asm.StoreMem(asm.R10, hiSlot, asm.R4, asm.DWord),

		// p2 = xHi * yLo -> R4; mid += p2_lo; hi += p2 >> 32
		asm.Mov.Reg(asm.R4, asm.R1),
		asm.Mul.Reg(asm.R4, asm.R2),
		asm.Mov.Reg32(asm.R0, asm.R4),
		asm.Add.Reg(asm.R5, asm.R0),
		asm.RSh.Imm(asm.R4, 32),
		asm.LoadMem(asm.R0, asm.R10, hiSlot, asm.DWord),
		asm.Add.Reg(asm.R0, asm.R4),

		// p3 = xHi * yHi -> R1; hi += p3 + (mid >> 32)
		asm.Mul.Reg(asm.R1, asm.R3),
		asm.Add.Reg(asm.R0, asm.R1),
		asm.Mov.Reg(asm.R4, asm.R5),
		asm.RSh.Imm(asm.R4, 32),
		asm.Add.Reg(asm.R0, asm.R4),
		asm.StoreMem(asm.R10, hiSlot, asm.R0, asm.DWord),

		// lo = p0_lo | (mid << 32)
		asm.LSh.Imm(asm.R5, 32),
		asm.LoadMem(asm.R0, asm.R10, loSlot, asm.DWord),
		asm.Or.Reg(asm.R0, asm.R5),
		asm.StoreMem(asm.R10, loSlot, asm.R0, asm.DWord),
	)
}

func (b *backend) emitSoftFloatCall(name string, args []sfBinding, retSlots []int16) error {
	prog, err := loadSoftFloatProgram()
	if err != nil {
		return err
	}
	comp := &sfCompiler{
		b:              b,
		prog:           prog,
		useSubprograms: name == "SoftComplexDiv64" || name == "SoftComplexDiv128",
	}
	// Start sp past any caller-allocated slots in b.softFloatPool.
	// Callers pass args/retSlots that may be at the front of softFloatPool,
	// so compute the first unused pool index.
	used := make(map[int16]bool, len(args)+len(retSlots))
	for _, a := range args {
		if !a.isConst {
			used[a.slot] = true
		}
	}
	for _, s := range retSlots {
		used[s] = true
	}
	for i, slot := range b.softFloatPool {
		if used[slot] && i+1 > comp.sp {
			comp.sp = i + 1
		}
	}
	_, err = comp.callFunc(name, args, retSlots)
	return err
}

func (b *backend) allocSoftFloatPoolSlots(n int) ([]int16, error) {
	for len(b.softFloatPool) < n {
		slot, err := b.frame.alloc(8, 8)
		if err != nil {
			return nil, err
		}
		b.softFloatPool = append(b.softFloatPool, slot)
	}
	return b.softFloatPool[:n], nil
}

// LowerSoftFloatSubprogram emits a standalone BTF_FUNC_GLOBAL BPF subprogram
// for a shared binary64 software floating-point helper (R1, R2 -> R0).
func LowerSoftFloatSubprogram(sym string) (asm.Instructions, *btf.Func, error) {
	var goName string
	switch sym {
	case "__ruraq_sf_add64":
		goName = "softFloatAdd"
	case "__ruraq_sf_mul64":
		goName = "softFloatMultiply"
	case "__ruraq_sf_div64":
		goName = "softFloatDivide"
	default:
		return nil, nil, FormatError("unknown softfloat subprogram %q", sym)
	}
	b := &backend{frame: stackFrame{limit: maxStackBytes}}
	b.functionSym = sym
	b.symbolAliases = make(map[string]string)
	slots, err := b.allocSoftFloatPoolSlots(2)
	if err != nil {
		return nil, nil, err
	}
	b.emit(
		asm.StoreMem(asm.R10, slots[0], asm.R1, asm.DWord),
		asm.StoreMem(asm.R10, slots[1], asm.R2, asm.DWord),
	)
	bindings := []sfBinding{
		{slot: slots[0], typ: sfUint64},
		{slot: slots[1], typ: sfUint64},
		{typ: sfInt64, isConst: true, constVal: softFloat64ExponentBits},
		{typ: sfInt64, isConst: true, constVal: softFloat64FractionBits},
		{typ: sfInt64, isConst: true, constVal: softFloat64Bias},
	}
	if err := b.emitSoftFloatCall(goName, bindings, []int16{slots[0]}); err != nil {
		return nil, nil, err
	}
	b.emit(
		asm.LoadMem(asm.R0, asm.R10, slots[0], asm.DWord),
		asm.Return(),
	)
	if err := b.resolveSymbolAliases(); err != nil {
		return nil, nil, err
	}
	b.code[0] = b.code[0].WithSymbol(sym)
	u64 := &btf.Int{Name: "u64", Size: 8, Encoding: btf.Unsigned}
	meta := &btf.Func{
		Name:    sym,
		Linkage: btf.GlobalFunc,
		Type: &btf.FuncProto{
			Return: u64,
			Params: []btf.FuncParam{
				{Name: "a", Type: u64},
				{Name: "b", Type: u64},
			},
		},
	}
	return b.code, meta, nil
}

// -----------------------------------------------------------------------------
// Backend lowering entry points (replacing internal/bpf/float.go).
// -----------------------------------------------------------------------------

type floatBitsOperation uint8

const (
	floatBitsInvalid floatBitsOperation = iota
	float32BitsOp
	float32FromBitsOp
	float64BitsOp
	float64FromBitsOp
)

type softFloatLowerer struct{}

func (l *softFloatLowerer) reservedRegs(_ *FunctionIR) []asm.Register { return nil }

func (*softFloatLowerer) reserveStack(_ *backend) error { return nil }

func (l *softFloatLowerer) lower(_ *backend, _ *BlockIR, _ *InstructionIR) (bool, error) {
	return false, nil
}

func (b *backend) loadFloatMask(register asm.Register, mask uint64, width int) {
	if width <= 32 {
		b.emit(asm.Mov.Imm32(register, int32(mask)))
		return
	}
	b.emit(asm.LoadImm(register, int64(mask), asm.DWord))
}

func resolveFloatBitsOperation(object types.Object) (floatBitsOperation, bool) {
	fn, ok := object.(*types.Func)
	if !ok || fn == nil || fn.Pkg() == nil || fn.Pkg().Path() != "math" {
		return floatBitsInvalid, false
	}
	switch fn.Name() {
	case "Float32bits":
		return float32BitsOp, true
	case "Float32frombits":
		return float32FromBitsOp, true
	case "Float64bits":
		return float64BitsOp, true
	case "Float64frombits":
		return float64FromBitsOp, true
	default:
		return floatBitsInvalid, false
	}
}

func isMathFloatBitsFunction(object types.Object) bool {
	_, ok := resolveFloatBitsOperation(object)
	return ok
}

func validateFloatBitsCall(callee types.Object, arguments []types.Type, result types.Type) error {
	op, ok := resolveFloatBitsOperation(callee)
	if !ok {
		return FormatError("unsupported math float bits call")
	}
	if len(arguments) != 1 || result == nil {
		return FormatError("math.%s requires one argument and one result", callee.Name())
	}
	argBasic, aok := types.Unalias(arguments[0]).Underlying().(*types.Basic)
	resBasic, rok := types.Unalias(result).Underlying().(*types.Basic)
	if !aok || !rok {
		return FormatError("math.%s requires scalar float/integer types", callee.Name())
	}
	switch op {
	case float32BitsOp:
		if argBasic.Kind() != types.Float32 || resBasic.Kind() != types.Uint32 {
			return FormatError("math.Float32bits requires float32 -> uint32")
		}
	case float32FromBitsOp:
		if argBasic.Kind() != types.Uint32 || resBasic.Kind() != types.Float32 {
			return FormatError("math.Float32frombits requires uint32 -> float32")
		}
	case float64BitsOp:
		if argBasic.Kind() != types.Float64 || resBasic.Kind() != types.Uint64 {
			return FormatError("math.Float64bits requires float64 -> uint64")
		}
	case float64FromBitsOp:
		if argBasic.Kind() != types.Uint64 || resBasic.Kind() != types.Float64 {
			return FormatError("math.Float64frombits requires uint64 -> float64")
		}
	}
	return nil
}

func (b *backend) lowerFloatBitsCall(instruction *InstructionIR) error {
	if instruction == nil || instruction.Call == nil || len(instruction.Call.Args) != 1 {
		return FormatError("math float bits call has invalid arguments")
	}
	if err := b.loadIR(instruction.Call.Args[0], asm.R0); err != nil {
		return err
	}
	if scalarWidth(instruction.Type) <= 32 {
		b.emit(asm.Mov.Reg32(asm.R0, asm.R0))
	}
	return b.storeIR(instruction.ID, asm.R0)
}

func (b *backend) lowerSoftFloatUnary(operation *InstructionIR) error {
	if operation == nil || len(operation.Args) != 1 {
		return FormatError("floating-point unary operation is missing operand")
	}
	if err := b.loadIR(operation.Args[0], asm.R0); err != nil {
		return err
	}
	width := scalarWidth(operation.Type)
	switch operation.Token {
	case token.ADD:
	case token.SUB:
		if width == 32 {
			b.emit(asm.Xor.Imm32(asm.R0, -0x80000000))
		} else {
			b.emit(
				asm.LoadImm(asm.R1, -0x8000000000000000, asm.DWord),
				asm.Xor.Reg(asm.R0, asm.R1),
			)
		}
	default:
		return FormatError("unsupported floating-point unary operator %s", operation.Token)
	}
	return b.storeIR(operation.ID, asm.R0)
}

func (b *backend) lowerFloatComparison(operation *InstructionIR) error {
	if operation == nil || len(operation.Args) != 2 {
		return FormatError("floating-point comparison is missing operands")
	}
	leftType := b.irOperandType(operation, 0)
	if leftType == nil {
		return FormatError("floating-point comparison operand is missing")
	}
	width := scalarWidth(leftType)
	leftID, rightID := operation.Args[0], operation.Args[1]
	invert := false
	var fnName string
	switch operation.Token {
	case token.EQL:
		fnName = "SoftFloatEq64"
		if width == 32 {
			fnName = "SoftFloatEq32"
		}
	case token.NEQ:
		invert = true
		fnName = "SoftFloatEq64"
		if width == 32 {
			fnName = "SoftFloatEq32"
		}
	case token.LSS:
		fnName = "SoftFloatLt64"
		if width == 32 {
			fnName = "SoftFloatLt32"
		}
	case token.LEQ:
		fnName = "SoftFloatLe64"
		if width == 32 {
			fnName = "SoftFloatLe32"
		}
	case token.GTR:
		leftID, rightID = rightID, leftID
		fnName = "SoftFloatLt64"
		if width == 32 {
			fnName = "SoftFloatLt32"
		}
	case token.GEQ:
		leftID, rightID = rightID, leftID
		fnName = "SoftFloatLe64"
		if width == 32 {
			fnName = "SoftFloatLe32"
		}
	default:
		return FormatError("unsupported floating-point comparison %s", operation.Token)
	}
	slots, err := b.allocSoftFloatPoolSlots(3)
	if err != nil {
		return err
	}
	if err := b.loadIR(leftID, asm.R0); err != nil {
		return err
	}
	b.emit(asm.StoreMem(asm.R10, slots[0], asm.R0, asm.DWord))
	if err := b.loadIR(rightID, asm.R0); err != nil {
		return err
	}
	b.emit(asm.StoreMem(asm.R10, slots[1], asm.R0, asm.DWord))
	argType := sfUint64
	if width == 32 {
		argType = sfUint32
	}
	if err := b.emitSoftFloatCall(fnName, []sfBinding{
		{slot: slots[0], typ: argType},
		{slot: slots[1], typ: argType},
	}, []int16{slots[2]}); err != nil {
		return err
	}
	b.emit(asm.LoadMem(asm.R0, asm.R10, slots[2], asm.DWord))
	if invert {
		b.emit(asm.Xor.Imm(asm.R0, 1))
	}
	return b.storeIR(operation.ID, asm.R0)
}

func (b *backend) lowerSoftFloatBinary(operation *InstructionIR) error {
	if operation == nil || len(operation.Args) != 2 {
		return FormatError("floating-point binary operation is missing operands")
	}
	width := scalarWidth(operation.Type)
	var fnName string
	switch operation.Token {
	case token.ADD:
		fnName = "SoftFloatAdd64"
		if width == 32 {
			fnName = "SoftFloatAdd32"
		}
	case token.SUB:
		fnName = "SoftFloatSub64"
		if width == 32 {
			fnName = "SoftFloatSub32"
		}
	case token.MUL:
		fnName = "SoftFloatMul64"
		if width == 32 {
			fnName = "SoftFloatMul32"
		}
	case token.QUO:
		fnName = "SoftFloatDiv64"
		if width == 32 {
			fnName = "SoftFloatDiv32"
		}
	default:
		return FormatError("unsupported floating-point operator %s", operation.Token)
	}
	slots, err := b.allocSoftFloatPoolSlots(3)
	if err != nil {
		return err
	}
	if err := b.loadIR(operation.Args[0], asm.R0); err != nil {
		return err
	}
	b.emit(asm.StoreMem(asm.R10, slots[0], asm.R0, asm.DWord))
	if err := b.loadIR(operation.Args[1], asm.R0); err != nil {
		return err
	}
	b.emit(asm.StoreMem(asm.R10, slots[1], asm.R0, asm.DWord))
	argType := sfUint64
	if width == 32 {
		argType = sfUint32
	}
	if err := b.emitSoftFloatCall(fnName, []sfBinding{
		{slot: slots[0], typ: argType},
		{slot: slots[1], typ: argType},
	}, []int16{slots[2]}); err != nil {
		return err
	}
	b.emit(asm.LoadMem(asm.R0, asm.R10, slots[2], asm.DWord))
	return b.storeIR(operation.ID, asm.R0)
}

func (b *backend) lowerBuiltinMinMaxFloat(call *InstructionIR, name string) error {
	if call == nil || call.Call == nil || len(call.Call.Args) == 0 {
		return FormatError("built-in %s has no arguments", name)
	}
	width := scalarWidth(call.Type)
	fnName := "SoftFloatMin64"
	if name == "max" {
		fnName = "SoftFloatMax64"
		if width == 32 {
			fnName = "SoftFloatMax32"
		}
	} else if width == 32 {
		fnName = "SoftFloatMin32"
	}
	argType := sfUint64
	if width == 32 {
		argType = sfUint32
	}
	slots, err := b.allocSoftFloatPoolSlots(3)
	if err != nil {
		return err
	}
	if err := b.loadIR(call.Call.Args[0], asm.R0); err != nil {
		return err
	}
	b.emit(asm.StoreMem(asm.R10, slots[0], asm.R0, asm.DWord))
	for _, argID := range call.Call.Args[1:] {
		if err := b.loadIR(argID, asm.R0); err != nil {
			return err
		}
		b.emit(asm.StoreMem(asm.R10, slots[1], asm.R0, asm.DWord))
		if err := b.emitSoftFloatCall(fnName, []sfBinding{
			{slot: slots[0], typ: argType},
			{slot: slots[1], typ: argType},
		}, []int16{slots[2]}); err != nil {
			return err
		}
		b.emit(
			asm.LoadMem(asm.R0, asm.R10, slots[2], asm.DWord),
			asm.StoreMem(asm.R10, slots[0], asm.R0, asm.DWord),
		)
	}
	b.emit(asm.LoadMem(asm.R0, asm.R10, slots[0], asm.DWord))
	return b.storeIR(call.ID, asm.R0)
}

func (b *backend) lowerNumericConversion(result, source ValueID) error {
	resVal := b.irFunction.Value(result)
	srcVal := b.irFunction.Value(source)
	if resVal == nil || srcVal == nil {
		return FormatError("numeric conversion has missing IR value")
	}
	if err := b.loadIR(source, asm.R0); err != nil {
		return err
	}
	srcFloat := isFloat(srcVal.Type)
	resFloat := isFloat(resVal.Type)

	// Float -> Float
	if srcFloat && resFloat {
		srcW := scalarWidth(srcVal.Type)
		resW := scalarWidth(resVal.Type)
		if srcW == resW || sameType(srcVal.Type, resVal.Type) {
			return b.storeIR(result, asm.R0)
		}
		slots, err := b.allocSoftFloatPoolSlots(2)
		if err != nil {
			return err
		}
		b.emit(asm.StoreMem(asm.R10, slots[0], asm.R0, asm.DWord))
		fnName := "SoftFloatExt32To64"
		argType := sfUint32
		if srcW == 64 && resW == 32 {
			fnName = "SoftFloatTrunc64To32"
			argType = sfUint64
		}
		if err := b.emitSoftFloatCall(fnName, []sfBinding{{slot: slots[0], typ: argType}}, []int16{slots[1]}); err != nil {
			return err
		}
		b.emit(asm.LoadMem(asm.R0, asm.R10, slots[1], asm.DWord))
		return b.storeIR(result, asm.R0)
	}

	// Integer -> Float
	if !srcFloat && resFloat {
		srcW := scalarWidth(srcVal.Type)
		signed := isSigned(srcVal.Type)
		if signed && srcW < 64 {
			shift := int32(64 - srcW)
			b.emit(asm.LSh.Imm(asm.R0, shift), asm.ArSh.Imm(asm.R0, shift))
		} else if !signed && srcW < 64 {
			switch srcW {
			case 8:
				b.emit(asm.And.Imm(asm.R0, 0xff))
			case 16:
				b.emit(asm.And.Imm(asm.R0, 0xffff))
			case 32:
				b.emit(asm.Mov.Reg32(asm.R0, asm.R0))
			}
		}
		slots, err := b.allocSoftFloatPoolSlots(2)
		if err != nil {
			return err
		}
		b.emit(asm.StoreMem(asm.R10, slots[0], asm.R0, asm.DWord))
		resW := scalarWidth(resVal.Type)
		var fnName string
		var argType sfType
		if signed {
			argType = sfInt64
			fnName = "SoftFloatFromInt6464"
			if resW == 32 {
				fnName = "SoftFloatFromInt6432"
			}
		} else {
			argType = sfUint64
			fnName = "SoftFloatFromUint6464"
			if resW == 32 {
				fnName = "SoftFloatFromUint6432"
			}
		}
		if err := b.emitSoftFloatCall(fnName, []sfBinding{{slot: slots[0], typ: argType}}, []int16{slots[1]}); err != nil {
			return err
		}
		b.emit(asm.LoadMem(asm.R0, asm.R10, slots[1], asm.DWord))
		return b.storeIR(result, asm.R0)
	}

	// Float -> Integer
	if srcFloat && !resFloat {
		srcW := scalarWidth(srcVal.Type)
		targetW := scalarWidth(resVal.Type)
		signedVal := uint64(0)
		if isSigned(resVal.Type) {
			signedVal = 1
		}
		expBits, fracBits, bias := uint64(softFloat64ExponentBits), uint64(softFloat64FractionBits), uint64(softFloat64Bias)
		if srcW == 32 {
			expBits, fracBits, bias = softFloat32ExponentBits, softFloat32FractionBits, softFloat32Bias
		}
		slots, err := b.allocSoftFloatPoolSlots(2)
		if err != nil {
			return err
		}
		b.emit(asm.StoreMem(asm.R10, slots[0], asm.R0, asm.DWord))
		if err := b.emitSoftFloatCall("softFloatToInt", []sfBinding{
			{slot: slots[0], typ: sfUint64},
			{typ: sfInt64, isConst: true, constVal: expBits},
			{typ: sfInt64, isConst: true, constVal: fracBits},
			{typ: sfInt64, isConst: true, constVal: bias},
			{typ: sfInt64, isConst: true, constVal: uint64(targetW)},
			{typ: sfInt64, isConst: true, constVal: signedVal},
		}, []int16{slots[1]}); err != nil {
			return err
		}
		b.emit(asm.LoadMem(asm.R0, asm.R10, slots[1], asm.DWord))
		b.normalize(asm.R0, resVal.Type)
		return b.storeIR(result, asm.R0)
	}

	return FormatError("unsupported numeric conversion from %s to %s", srcVal.Type, resVal.Type)
}

func (b *backend) loadComplexComponent(value ValueID, component int, register asm.Register) error {
	val := b.irFunction.Value(value)
	if val == nil {
		return FormatError("complex operand %d is missing from module IR", value)
	}
	width := complexComponentWidth(val.Type)
	if width == 0 {
		return FormatError("value %d has non-complex type %s", value, val.Type)
	}
	if val.Kind == mir.ValConst {
		var part constant.Value
		if val.Const != nil {
			if component == 0 {
				part = constant.Real(val.Const)
			} else {
				part = constant.Imag(val.Const)
			}
		}
		if part == nil {
			b.emit(asm.Mov.Imm(register, 0))
			return nil
		}
		f, ok := constant.Float64Val(part)
		if !ok {
			return FormatError("cannot lower complex constant %s", val.Const)
		}
		if width == 32 {
			b.emit(asm.Mov.Imm32(register, int32(math.Float32bits(float32(f)))))
		} else {
			b.emit(asm.LoadImm(register, int64(math.Float64bits(f)), asm.DWord))
		}
		return nil
	}
	compOffset := int16(component * (width / 8))
	size := asm.DWord
	if width == 32 {
		size = asm.Word
	}
	if agg, ok := b.aggregatesIR[value]; ok {
		b.emit(asm.LoadMem(register, asm.R10, agg.offset+compOffset, size))
		return nil
	}
	if err := b.loadIR(value, asm.R5); err != nil {
		return err
	}
	b.emit(asm.LoadMem(register, asm.R5, compOffset, size))
	return nil
}

func (b *backend) storeComplexComponents(target ValueID, reSlot, imSlot int16) error {
	val := b.irFunction.Value(target)
	if val == nil {
		return FormatError("complex result %d is missing from module IR", target)
	}
	agg, ok := b.aggregatesIR[target]
	if !ok {
		return FormatError("complex result %d has no aggregate stack storage", target)
	}
	width := complexComponentWidth(val.Type)
	compBytes := int16(width / 8)
	size := asm.DWord
	if width == 32 {
		size = asm.Word
	}
	b.emit(
		asm.LoadMem(asm.R0, asm.R10, reSlot, asm.DWord),
		asm.StoreMem(asm.R10, agg.offset, asm.R0, size),
		asm.LoadMem(asm.R0, asm.R10, imSlot, asm.DWord),
		asm.StoreMem(asm.R10, agg.offset+compBytes, asm.R0, size),
	)
	return nil
}

func (b *backend) lowerComplexBuiltin(call *InstructionIR, name string) error {
	if call == nil || call.Call == nil {
		return FormatError("complex built-in %s is missing call data", name)
	}
	switch name {
	case "complex":
		if len(call.Call.Args) != 2 {
			return FormatError("built-in complex requires two arguments")
		}
		agg, ok := b.aggregatesIR[call.ID]
		if !ok {
			return FormatError("complex result has no aggregate stack storage")
		}
		width := complexComponentWidth(call.Type)
		size := asm.DWord
		if width == 32 {
			size = asm.Word
		}
		if err := b.loadIR(call.Call.Args[0], asm.R0); err != nil {
			return err
		}
		b.emit(asm.StoreMem(asm.R10, agg.offset, asm.R0, size))
		if err := b.loadIR(call.Call.Args[1], asm.R0); err != nil {
			return err
		}
		b.emit(asm.StoreMem(asm.R10, agg.offset+int16(width/8), asm.R0, size))
		return nil
	case "real":
		if len(call.Call.Args) != 1 {
			return FormatError("built-in real requires one argument")
		}
		if err := b.loadComplexComponent(call.Call.Args[0], 0, asm.R0); err != nil {
			return err
		}
		return b.storeIR(call.ID, asm.R0)
	case "imag":
		if len(call.Call.Args) != 1 {
			return FormatError("built-in imag requires one argument")
		}
		if err := b.loadComplexComponent(call.Call.Args[0], 1, asm.R0); err != nil {
			return err
		}
		return b.storeIR(call.ID, asm.R0)
	default:
		return FormatError("unsupported complex built-in %s", name)
	}
}

func (b *backend) lowerComplexConvert(conversion *InstructionIR, source ValueID) error {
	srcVal := b.irFunction.Value(source)
	if srcVal == nil || !isComplex(srcVal.Type) || !isComplex(conversion.Type) {
		return FormatError("complex conversion requires complex source and target types")
	}
	srcW := complexComponentWidth(srcVal.Type)
	dstW := complexComponentWidth(conversion.Type)
	slots, err := b.allocSoftFloatPoolSlots(4)
	if err != nil {
		return err
	}
	if err := b.loadComplexComponent(source, 0, asm.R0); err != nil {
		return err
	}
	b.emit(asm.StoreMem(asm.R10, slots[0], asm.R0, asm.DWord))
	if err := b.loadComplexComponent(source, 1, asm.R0); err != nil {
		return err
	}
	b.emit(asm.StoreMem(asm.R10, slots[1], asm.R0, asm.DWord))
	if srcW == dstW {
		return b.storeComplexComponents(conversion.ID, slots[0], slots[1])
	}
	fnName := "SoftFloatExt32To64"
	argType := sfUint32
	if srcW == 64 && dstW == 32 {
		fnName = "SoftFloatTrunc64To32"
		argType = sfUint64
	}
	if err := b.emitSoftFloatCall(fnName, []sfBinding{{slot: slots[0], typ: argType}}, []int16{slots[2]}); err != nil {
		return err
	}
	if err := b.emitSoftFloatCall(fnName, []sfBinding{{slot: slots[1], typ: argType}}, []int16{slots[3]}); err != nil {
		return err
	}
	return b.storeComplexComponents(conversion.ID, slots[2], slots[3])
}

func (b *backend) lowerComplexBinary(operation *InstructionIR) error {
	if operation == nil || len(operation.Args) != 2 {
		return FormatError("complex binary operation is missing operands")
	}
	left := b.irFunction.Value(operation.Args[0])
	right := b.irFunction.Value(operation.Args[1])
	if left == nil || right == nil || !isComplex(left.Type) || !isComplex(right.Type) {
		return FormatError("complex binary operation requires complex operands")
	}
	width := complexComponentWidth(left.Type)
	argType := sfUint64
	if width == 32 {
		argType = sfUint32
	}
	slots, err := b.allocSoftFloatPoolSlots(6)
	if err != nil {
		return err
	}
	for i, ref := range []struct {
		id   ValueID
		comp int
	}{
		{operation.Args[0], 0},
		{operation.Args[0], 1},
		{operation.Args[1], 0},
		{operation.Args[1], 1},
	} {
		if err := b.loadComplexComponent(ref.id, ref.comp, asm.R0); err != nil {
			return err
		}
		b.emit(asm.StoreMem(asm.R10, slots[i], asm.R0, asm.DWord))
	}

	switch operation.Token {
	case token.EQL, token.NEQ:
		eqFn := "SoftFloatEq64"
		if width == 32 {
			eqFn = "SoftFloatEq32"
		}
		if err := b.emitSoftFloatCall(eqFn, []sfBinding{
			{slot: slots[0], typ: argType},
			{slot: slots[2], typ: argType},
		}, []int16{slots[4]}); err != nil {
			return err
		}
		if err := b.emitSoftFloatCall(eqFn, []sfBinding{
			{slot: slots[1], typ: argType},
			{slot: slots[3], typ: argType},
		}, []int16{slots[5]}); err != nil {
			return err
		}
		b.emit(
			asm.LoadMem(asm.R0, asm.R10, slots[4], asm.DWord),
			asm.LoadMem(asm.R1, asm.R10, slots[5], asm.DWord),
			asm.And.Reg(asm.R0, asm.R1),
		)
		if operation.Token == token.NEQ {
			b.emit(asm.Xor.Imm(asm.R0, 1))
		}
		return b.storeIR(operation.ID, asm.R0)

	case token.ADD, token.SUB:
		fnName := "SoftFloatAdd64"
		if operation.Token == token.SUB {
			fnName = "SoftFloatSub64"
			if width == 32 {
				fnName = "SoftFloatSub32"
			}
		} else if width == 32 {
			fnName = "SoftFloatAdd32"
		}
		if err := b.emitSoftFloatCall(fnName, []sfBinding{
			{slot: slots[0], typ: argType},
			{slot: slots[2], typ: argType},
		}, []int16{slots[4]}); err != nil {
			return err
		}
		if err := b.emitSoftFloatCall(fnName, []sfBinding{
			{slot: slots[1], typ: argType},
			{slot: slots[3], typ: argType},
		}, []int16{slots[5]}); err != nil {
			return err
		}
		return b.storeComplexComponents(operation.ID, slots[4], slots[5])

	case token.MUL, token.QUO:
		fnName := "SoftComplexMul128"
		if operation.Token == token.QUO {
			fnName = "SoftComplexDiv128"
			if width == 32 {
				fnName = "SoftComplexDiv64"
			}
		} else if width == 32 {
			fnName = "SoftComplexMul64"
		}
		if err := b.emitSoftFloatCall(fnName, []sfBinding{
			{slot: slots[0], typ: argType},
			{slot: slots[1], typ: argType},
			{slot: slots[2], typ: argType},
			{slot: slots[3], typ: argType},
		}, []int16{slots[4], slots[5]}); err != nil {
			return err
		}
		return b.storeComplexComponents(operation.ID, slots[4], slots[5])

	default:
		return FormatError("unsupported complex binary operator %s", operation.Token)
	}
}

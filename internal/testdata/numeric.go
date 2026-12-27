// SPDX-License-Identifier: (GPL-2.0-only OR BSD-2-Clause)
// Copyright Authors of Ruraq

package fixtures
import (
	"encoding/binary"
	"os"
	"ruraq.dev"
	"math"
)

func DivideUnsigned(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	dividend := binary.LittleEndian.Uint32(pkt[0:4])
	divisor := binary.LittleEndian.Uint32(pkt[4:8])
	if divisor == 0 {
		binary.LittleEndian.PutUint32(pkt[0:4], 0)
		return ruraq.Pass
	}
	binary.LittleEndian.PutUint32(pkt[0:4], dividend/divisor)
	return ruraq.Pass
}

func RemainderUnsigned(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	dividend := binary.LittleEndian.Uint32(pkt[0:4])
	divisor := binary.LittleEndian.Uint32(pkt[4:8])
	if divisor == 0 {
		binary.LittleEndian.PutUint32(pkt[0:4], 0)
		return ruraq.Pass
	}
	binary.LittleEndian.PutUint32(pkt[0:4], dividend%divisor)
	return ruraq.Pass
}

func DivideSigned(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	dividend := int32(binary.LittleEndian.Uint32(pkt[0:4]))
	divisor := int32(binary.LittleEndian.Uint32(pkt[4:8]))
	if divisor == 0 {
		binary.LittleEndian.PutUint32(pkt[0:4], 0)
		return ruraq.Pass
	}
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(dividend/divisor))
	return ruraq.Pass
}

func RemainderSigned(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	dividend := int32(binary.LittleEndian.Uint32(pkt[0:4]))
	divisor := int32(binary.LittleEndian.Uint32(pkt[4:8]))
	if divisor == 0 {
		binary.LittleEndian.PutUint32(pkt[0:4], 0)
		return ruraq.Pass
	}
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(dividend%divisor))
	return ruraq.Pass
}

func DivideWithoutProof(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	_ = binary.LittleEndian.Uint32(pkt[0:4]) / binary.LittleEndian.Uint32(pkt[4:8])
	return ruraq.Pass
}

func IntegerBitwiseMask(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 12 {
		return ruraq.Drop
	}

	left := binary.LittleEndian.Uint32(pkt[4:8])
	right := binary.LittleEndian.Uint32(pkt[8:12])
	packetResult := (left << 3) | (right & 0x0f) ^ (left &^ right)
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.Pass
}

func ShortCircuitAnd(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 16 {
		return ruraq.Drop
	}

	values := [2]uint32{binary.LittleEndian.Uint32(pkt[8:12]), binary.LittleEndian.Uint32(pkt[12:16])}
	index := binary.LittleEndian.Uint32(pkt[4:8])
	var packetResult uint32
	accepted := index < uint32(len(values)) && values[index] != 0
	if accepted {
		packetResult = 1
	}
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.Pass
}

func ShortCircuitOr(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 16 {
		return ruraq.Drop
	}

	values := [2]uint32{binary.LittleEndian.Uint32(pkt[8:12]), binary.LittleEndian.Uint32(pkt[12:16])}
	index := binary.LittleEndian.Uint32(pkt[4:8])
	accepted := index >= uint32(len(values)) || values[index] == 0
	var packetResult uint32
	if accepted {
		packetResult = 1
	}
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.Pass
}

func ShiftVariable(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 12 {
		return ruraq.Drop
	}

	value := binary.LittleEndian.Uint32(pkt[4:8])
	count := binary.LittleEndian.Uint32(pkt[8:12])
	packetResult := value << count
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.Pass
}

func SignedShift(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 12 {
		return ruraq.Drop
	}

	value := int32(binary.LittleEndian.Uint32(pkt[4:8]))
	count := binary.LittleEndian.Uint32(pkt[8:12])
	packetResult := uint32(value >> count)
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.Pass
}

func SignedShiftCount(ctx *ruraq.Tracepoint) {
	value := uint32(1)
	count := int32(os.Getpid())
	_ = int32(value << count)
}

func ScalarBoundaries(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 20 {
		return ruraq.Drop
	}

	u8 := uint8(binary.LittleEndian.Uint32(pkt[4:8]))
	i8 := int8(binary.LittleEndian.Uint32(pkt[8:12]))
	u16 := uint16(binary.LittleEndian.Uint32(pkt[12:16]))
	i32 := int32(binary.LittleEndian.Uint32(pkt[16:20]))
	u8++
	i8++
	u16++
	var packetResult uint32
	if u8 == 0 {
		packetResult |= 1
	}
	if i8 == -128 {
		packetResult |= 2
	}
	if u16 == 0 {
		packetResult |= 4
	}
	if i32 < 0 {
		packetResult |= 8
	}
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.Pass
}

func UnaryIntegerOperators(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	value := uint32(binary.LittleEndian.Uint32(pkt[0:4]))
	negative := -int32(value)
	complement := ^uint16(value)
	positive := +uint8(value)
	packetResult := uint32(negative) ^ uint32(complement) ^ uint32(positive)
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.Pass
}

func BitClear32(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	packetResult := binary.LittleEndian.Uint32(pkt[0:4]) &^ binary.LittleEndian.Uint32(pkt[4:8])
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.Pass
}

func BitClear64(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 16 {
		return ruraq.Drop
	}

	left := uint64(binary.LittleEndian.Uint32(pkt[0:4]))<<32 | uint64(binary.LittleEndian.Uint32(pkt[4:8]))
	mask := uint64(binary.LittleEndian.Uint32(pkt[8:12]))<<32 | uint64(binary.LittleEndian.Uint32(pkt[12:16]))
	packetResult := uint32(left &^ mask)
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.Pass
}

type FloatPair struct {
	Small float32
	Wide  float64
}

func floatComparisonResult(result bool) uint32 {
	var value uint32
	if result {
		value = 1
	}
	return value
}

func compareFloat32Less(left, right float32) bool {
	return left < right
}

func compareFloat64Less(left, right float64) bool {
	return left < right
}

func returnFloatResults(small float32, wide float64) (float32, float64) {
	return small, wide
}

func returnFloatPair(small float32, wide float64) FloatPair {
	return FloatPair{Small: small, Wide: wide}
}

func Float32Equal(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 12 {
		return ruraq.Drop
	}

	left := math.Float32frombits(binary.LittleEndian.Uint32(pkt[4:8]))
	right := math.Float32frombits(binary.LittleEndian.Uint32(pkt[8:12]))
	binary.LittleEndian.PutUint32(pkt[0:4], floatComparisonResult(left == right))
	return ruraq.Pass
}

func Float32NotEqual(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 12 {
		return ruraq.Drop
	}

	left := math.Float32frombits(binary.LittleEndian.Uint32(pkt[4:8]))
	right := math.Float32frombits(binary.LittleEndian.Uint32(pkt[8:12]))
	binary.LittleEndian.PutUint32(pkt[0:4], floatComparisonResult(left != right))
	return ruraq.Pass
}

func Float32Less(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 12 {
		return ruraq.Drop
	}

	left := math.Float32frombits(binary.LittleEndian.Uint32(pkt[4:8]))
	right := math.Float32frombits(binary.LittleEndian.Uint32(pkt[8:12]))
	binary.LittleEndian.PutUint32(pkt[0:4], floatComparisonResult(compareFloat32Less(left, right)))
	return ruraq.Pass
}

func Float32LessEqual(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 12 {
		return ruraq.Drop
	}

	left := math.Float32frombits(binary.LittleEndian.Uint32(pkt[4:8]))
	right := math.Float32frombits(binary.LittleEndian.Uint32(pkt[8:12]))
	binary.LittleEndian.PutUint32(pkt[0:4], floatComparisonResult(left <= right))
	return ruraq.Pass
}

func Float32Greater(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 12 {
		return ruraq.Drop
	}

	left := math.Float32frombits(binary.LittleEndian.Uint32(pkt[4:8]))
	right := math.Float32frombits(binary.LittleEndian.Uint32(pkt[8:12]))
	binary.LittleEndian.PutUint32(pkt[0:4], floatComparisonResult(left > right))
	return ruraq.Pass
}

func Float32GreaterEqual(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 12 {
		return ruraq.Drop
	}

	left := math.Float32frombits(binary.LittleEndian.Uint32(pkt[4:8]))
	right := math.Float32frombits(binary.LittleEndian.Uint32(pkt[8:12]))
	binary.LittleEndian.PutUint32(pkt[0:4], floatComparisonResult(left >= right))
	return ruraq.Pass
}

func Float32RoundTripBits(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	value := math.Float32frombits(binary.LittleEndian.Uint32(pkt[4:8]))
	binary.LittleEndian.PutUint32(pkt[0:4], math.Float32bits(value))
	return ruraq.Pass
}

func FloatMultipleResults(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 32 {
		return ruraq.Drop
	}

	smallBits := binary.LittleEndian.Uint32(pkt[16:20])
	wideBits := binary.LittleEndian.Uint64(pkt[24:32])
	small, wide := returnFloatResults(math.Float32frombits(smallBits), math.Float64frombits(wideBits))
	binary.LittleEndian.PutUint32(pkt[0:4], math.Float32bits(small))
	binary.LittleEndian.PutUint64(pkt[8:16], math.Float64bits(wide))
	return ruraq.Pass
}

func FloatAggregateResult(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 32 {
		return ruraq.Drop
	}

	smallBits := binary.LittleEndian.Uint32(pkt[16:20])
	wideBits := binary.LittleEndian.Uint64(pkt[24:32])
	pair := returnFloatPair(math.Float32frombits(smallBits), math.Float64frombits(wideBits))
	binary.LittleEndian.PutUint32(pkt[0:4], math.Float32bits(pair.Small))
	binary.LittleEndian.PutUint64(pkt[8:16], math.Float64bits(pair.Wide))
	return ruraq.Pass
}

func Float64Equal(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 24 {
		return ruraq.Drop
	}

	left := math.Float64frombits(binary.LittleEndian.Uint64(pkt[8:16]))
	right := math.Float64frombits(binary.LittleEndian.Uint64(pkt[16:24]))
	binary.LittleEndian.PutUint32(pkt[0:4], floatComparisonResult(left == right))
	return ruraq.Pass
}

func Float64NotEqual(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 24 {
		return ruraq.Drop
	}

	left := math.Float64frombits(binary.LittleEndian.Uint64(pkt[8:16]))
	right := math.Float64frombits(binary.LittleEndian.Uint64(pkt[16:24]))
	binary.LittleEndian.PutUint32(pkt[0:4], floatComparisonResult(left != right))
	return ruraq.Pass
}

func Float64Less(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 24 {
		return ruraq.Drop
	}

	left := math.Float64frombits(binary.LittleEndian.Uint64(pkt[8:16]))
	right := math.Float64frombits(binary.LittleEndian.Uint64(pkt[16:24]))
	binary.LittleEndian.PutUint32(pkt[0:4], floatComparisonResult(compareFloat64Less(left, right)))
	return ruraq.Pass
}

func Float64LessEqual(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 24 {
		return ruraq.Drop
	}

	left := math.Float64frombits(binary.LittleEndian.Uint64(pkt[8:16]))
	right := math.Float64frombits(binary.LittleEndian.Uint64(pkt[16:24]))
	binary.LittleEndian.PutUint32(pkt[0:4], floatComparisonResult(left <= right))
	return ruraq.Pass
}

func Float64Greater(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 24 {
		return ruraq.Drop
	}

	left := math.Float64frombits(binary.LittleEndian.Uint64(pkt[8:16]))
	right := math.Float64frombits(binary.LittleEndian.Uint64(pkt[16:24]))
	binary.LittleEndian.PutUint32(pkt[0:4], floatComparisonResult(left > right))
	return ruraq.Pass
}

func Float64GreaterEqual(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 24 {
		return ruraq.Drop
	}

	left := math.Float64frombits(binary.LittleEndian.Uint64(pkt[8:16]))
	right := math.Float64frombits(binary.LittleEndian.Uint64(pkt[16:24]))
	binary.LittleEndian.PutUint32(pkt[0:4], floatComparisonResult(left >= right))
	return ruraq.Pass
}

func Float64RoundTripBits(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 16 {
		return ruraq.Drop
	}

	value := math.Float64frombits(binary.LittleEndian.Uint64(pkt[8:16]))
	binary.LittleEndian.PutUint64(pkt[0:8], math.Float64bits(value))
	return ruraq.Pass
}

func Float32Negate(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	value := math.Float32frombits(binary.LittleEndian.Uint32(pkt[4:8]))
	binary.LittleEndian.PutUint32(pkt[0:4], math.Float32bits(-value))
	return ruraq.Pass
}

func Float64Negate(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 16 {
		return ruraq.Drop
	}

	value := math.Float64frombits(binary.LittleEndian.Uint64(pkt[8:16]))
	binary.LittleEndian.PutUint64(pkt[0:8], math.Float64bits(-value))
	return ruraq.Pass
}

func Float32Min(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 12 {
		return ruraq.Drop
	}

	left := math.Float32frombits(binary.LittleEndian.Uint32(pkt[4:8]))
	right := math.Float32frombits(binary.LittleEndian.Uint32(pkt[8:12]))
	binary.LittleEndian.PutUint32(pkt[0:4], math.Float32bits(min(left, right)))
	return ruraq.Pass
}

func Float32Max(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 12 {
		return ruraq.Drop
	}

	left := math.Float32frombits(binary.LittleEndian.Uint32(pkt[4:8]))
	right := math.Float32frombits(binary.LittleEndian.Uint32(pkt[8:12]))
	binary.LittleEndian.PutUint32(pkt[0:4], math.Float32bits(max(left, right)))
	return ruraq.Pass
}

func Float64Min(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 24 {
		return ruraq.Drop
	}

	left := math.Float64frombits(binary.LittleEndian.Uint64(pkt[8:16]))
	right := math.Float64frombits(binary.LittleEndian.Uint64(pkt[16:24]))
	binary.LittleEndian.PutUint64(pkt[0:8], math.Float64bits(min(left, right)))
	return ruraq.Pass
}

func Float64Max(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 24 {
		return ruraq.Drop
	}

	left := math.Float64frombits(binary.LittleEndian.Uint64(pkt[8:16]))
	right := math.Float64frombits(binary.LittleEndian.Uint64(pkt[16:24]))
	binary.LittleEndian.PutUint64(pkt[0:8], math.Float64bits(max(left, right)))
	return ruraq.Pass
}

func Float32Add(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 12 {
		return ruraq.Drop
	}

	left := math.Float32frombits(binary.LittleEndian.Uint32(pkt[4:8]))
	right := math.Float32frombits(binary.LittleEndian.Uint32(pkt[8:12]))
	binary.LittleEndian.PutUint32(pkt[0:4], math.Float32bits(left+right))
	return ruraq.Pass
}

func Float32Subtract(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 12 {
		return ruraq.Drop
	}

	left := math.Float32frombits(binary.LittleEndian.Uint32(pkt[4:8]))
	right := math.Float32frombits(binary.LittleEndian.Uint32(pkt[8:12]))
	binary.LittleEndian.PutUint32(pkt[0:4], math.Float32bits(left-right))
	return ruraq.Pass
}

func Float32Multiply(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 12 {
		return ruraq.Drop
	}

	left := math.Float32frombits(binary.LittleEndian.Uint32(pkt[4:8]))
	right := math.Float32frombits(binary.LittleEndian.Uint32(pkt[8:12]))
	binary.LittleEndian.PutUint32(pkt[0:4], math.Float32bits(left*right))
	return ruraq.Pass
}

func Float32Divide(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 12 {
		return ruraq.Drop
	}

	left := math.Float32frombits(binary.LittleEndian.Uint32(pkt[4:8]))
	right := math.Float32frombits(binary.LittleEndian.Uint32(pkt[8:12]))
	binary.LittleEndian.PutUint32(pkt[0:4], math.Float32bits(left/right))
	return ruraq.Pass
}

func Float64Add(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 24 {
		return ruraq.Drop
	}

	left := math.Float64frombits(binary.LittleEndian.Uint64(pkt[8:16]))
	right := math.Float64frombits(binary.LittleEndian.Uint64(pkt[16:24]))
	binary.LittleEndian.PutUint64(pkt[0:8], math.Float64bits(left+right))
	return ruraq.Pass
}

func Float64Subtract(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 24 {
		return ruraq.Drop
	}

	left := math.Float64frombits(binary.LittleEndian.Uint64(pkt[8:16]))
	right := math.Float64frombits(binary.LittleEndian.Uint64(pkt[16:24]))
	binary.LittleEndian.PutUint64(pkt[0:8], math.Float64bits(left-right))
	return ruraq.Pass
}

func Float64Multiply(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 24 {
		return ruraq.Drop
	}

	left := math.Float64frombits(binary.LittleEndian.Uint64(pkt[8:16]))
	right := math.Float64frombits(binary.LittleEndian.Uint64(pkt[16:24]))
	binary.LittleEndian.PutUint64(pkt[0:8], math.Float64bits(left*right))
	return ruraq.Pass
}

func Float64Divide(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 24 {
		return ruraq.Drop
	}

	left := math.Float64frombits(binary.LittleEndian.Uint64(pkt[8:16]))
	right := math.Float64frombits(binary.LittleEndian.Uint64(pkt[16:24]))
	binary.LittleEndian.PutUint64(pkt[0:8], math.Float64bits(left/right))
	return ruraq.Pass
}

func Float32ToInt32(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	value := math.Float32frombits(binary.LittleEndian.Uint32(pkt[4:8]))
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(int32(value)))
	return ruraq.Pass
}

func Float32ToUint32(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	value := math.Float32frombits(binary.LittleEndian.Uint32(pkt[4:8]))
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(value))
	return ruraq.Pass
}

func Float32ToInt64(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	value := math.Float32frombits(binary.LittleEndian.Uint32(pkt[4:8]))
	binary.LittleEndian.PutUint64(pkt[0:8], uint64(int64(value)))
	return ruraq.Pass
}

func Float32ToUint64(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	value := math.Float32frombits(binary.LittleEndian.Uint32(pkt[4:8]))
	binary.LittleEndian.PutUint64(pkt[0:8], uint64(value))
	return ruraq.Pass
}

func Float64ToInt32(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 16 {
		return ruraq.Drop
	}

	value := math.Float64frombits(binary.LittleEndian.Uint64(pkt[8:16]))
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(int32(value)))
	return ruraq.Pass
}

func Float64ToUint32(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 16 {
		return ruraq.Drop
	}

	value := math.Float64frombits(binary.LittleEndian.Uint64(pkt[8:16]))
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(value))
	return ruraq.Pass
}

func Float64ToInt64(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 16 {
		return ruraq.Drop
	}

	value := math.Float64frombits(binary.LittleEndian.Uint64(pkt[8:16]))
	binary.LittleEndian.PutUint64(pkt[0:8], uint64(int64(value)))
	return ruraq.Pass
}

func Float64ToUint64(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 16 {
		return ruraq.Drop
	}

	value := math.Float64frombits(binary.LittleEndian.Uint64(pkt[8:16]))
	binary.LittleEndian.PutUint64(pkt[0:8], uint64(value))
	return ruraq.Pass
}

func Int32ToFloat32(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	value := int32(binary.LittleEndian.Uint32(pkt[4:8]))
	binary.LittleEndian.PutUint32(pkt[0:4], math.Float32bits(float32(value)))
	return ruraq.Pass
}

func Uint32ToFloat32(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	value := binary.LittleEndian.Uint32(pkt[4:8])
	binary.LittleEndian.PutUint32(pkt[0:4], math.Float32bits(float32(value)))
	return ruraq.Pass
}

func Int64ToFloat32(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 16 {
		return ruraq.Drop
	}

	value := int64(binary.LittleEndian.Uint64(pkt[8:16]))
	binary.LittleEndian.PutUint32(pkt[0:4], math.Float32bits(float32(value)))
	return ruraq.Pass
}

func Uint64ToFloat32(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 16 {
		return ruraq.Drop
	}

	value := binary.LittleEndian.Uint64(pkt[8:16])
	binary.LittleEndian.PutUint32(pkt[0:4], math.Float32bits(float32(value)))
	return ruraq.Pass
}

func Int32ToFloat64(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	value := int32(binary.LittleEndian.Uint32(pkt[4:8]))
	binary.LittleEndian.PutUint64(pkt[0:8], math.Float64bits(float64(value)))
	return ruraq.Pass
}

func Uint32ToFloat64(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	value := binary.LittleEndian.Uint32(pkt[4:8])
	binary.LittleEndian.PutUint64(pkt[0:8], math.Float64bits(float64(value)))
	return ruraq.Pass
}

func Int64ToFloat64(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 16 {
		return ruraq.Drop
	}

	value := int64(binary.LittleEndian.Uint64(pkt[8:16]))
	binary.LittleEndian.PutUint64(pkt[0:8], math.Float64bits(float64(value)))
	return ruraq.Pass
}

func Uint64ToFloat64(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 16 {
		return ruraq.Drop
	}

	value := binary.LittleEndian.Uint64(pkt[8:16])
	binary.LittleEndian.PutUint64(pkt[0:8], math.Float64bits(float64(value)))
	return ruraq.Pass
}

func Float32ToInt8(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	value := math.Float32frombits(binary.LittleEndian.Uint32(pkt[4:8]))
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(int32(int8(value))))
	return ruraq.Pass
}

func Float32ToUint8(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	value := math.Float32frombits(binary.LittleEndian.Uint32(pkt[4:8]))
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(uint8(value)))
	return ruraq.Pass
}

func Float32ToInt16(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	value := math.Float32frombits(binary.LittleEndian.Uint32(pkt[4:8]))
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(int32(int16(value))))
	return ruraq.Pass
}

func Float32ToUint16(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	value := math.Float32frombits(binary.LittleEndian.Uint32(pkt[4:8]))
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(uint16(value)))
	return ruraq.Pass
}

func Float64ToInt8(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 16 {
		return ruraq.Drop
	}

	value := math.Float64frombits(binary.LittleEndian.Uint64(pkt[8:16]))
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(int32(int8(value))))
	return ruraq.Pass
}

func Float64ToUint8(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 16 {
		return ruraq.Drop
	}

	value := math.Float64frombits(binary.LittleEndian.Uint64(pkt[8:16]))
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(uint8(value)))
	return ruraq.Pass
}

func Float64ToInt16(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 16 {
		return ruraq.Drop
	}

	value := math.Float64frombits(binary.LittleEndian.Uint64(pkt[8:16]))
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(int32(int16(value))))
	return ruraq.Pass
}

func Float64ToUint16(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 16 {
		return ruraq.Drop
	}

	value := math.Float64frombits(binary.LittleEndian.Uint64(pkt[8:16]))
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(uint16(value)))
	return ruraq.Pass
}

func Int8ToFloat32(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	value := int8(binary.LittleEndian.Uint32(pkt[4:8]))
	binary.LittleEndian.PutUint32(pkt[0:4], math.Float32bits(float32(value)))
	return ruraq.Pass
}

func Uint8ToFloat32(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	value := uint8(binary.LittleEndian.Uint32(pkt[4:8]))
	binary.LittleEndian.PutUint32(pkt[0:4], math.Float32bits(float32(value)))
	return ruraq.Pass
}

func Int16ToFloat32(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	value := int16(binary.LittleEndian.Uint32(pkt[4:8]))
	binary.LittleEndian.PutUint32(pkt[0:4], math.Float32bits(float32(value)))
	return ruraq.Pass
}

func Uint16ToFloat32(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	value := uint16(binary.LittleEndian.Uint32(pkt[4:8]))
	binary.LittleEndian.PutUint32(pkt[0:4], math.Float32bits(float32(value)))
	return ruraq.Pass
}

func Int8ToFloat64(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	value := int8(binary.LittleEndian.Uint32(pkt[4:8]))
	binary.LittleEndian.PutUint64(pkt[0:8], math.Float64bits(float64(value)))
	return ruraq.Pass
}

func Uint8ToFloat64(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	value := uint8(binary.LittleEndian.Uint32(pkt[4:8]))
	binary.LittleEndian.PutUint64(pkt[0:8], math.Float64bits(float64(value)))
	return ruraq.Pass
}

func Int16ToFloat64(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	value := int16(binary.LittleEndian.Uint32(pkt[4:8]))
	binary.LittleEndian.PutUint64(pkt[0:8], math.Float64bits(float64(value)))
	return ruraq.Pass
}

func Uint16ToFloat64(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	value := uint16(binary.LittleEndian.Uint32(pkt[4:8]))
	binary.LittleEndian.PutUint64(pkt[0:8], math.Float64bits(float64(value)))
	return ruraq.Pass
}

func Complex64Add(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 24 {
		return ruraq.Drop
	}

	left := complex(math.Float32frombits(binary.LittleEndian.Uint32(pkt[8:12])), math.Float32frombits(binary.LittleEndian.Uint32(pkt[12:16])))
	right := complex(math.Float32frombits(binary.LittleEndian.Uint32(pkt[16:20])), math.Float32frombits(binary.LittleEndian.Uint32(pkt[20:24])))
	result := left + right
	binary.LittleEndian.PutUint32(pkt[0:4], math.Float32bits(real(result)))
	binary.LittleEndian.PutUint32(pkt[4:8], math.Float32bits(imag(result)))
	return ruraq.Pass
}

func Complex64Subtract(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 24 {
		return ruraq.Drop
	}

	left := complex(math.Float32frombits(binary.LittleEndian.Uint32(pkt[8:12])), math.Float32frombits(binary.LittleEndian.Uint32(pkt[12:16])))
	right := complex(math.Float32frombits(binary.LittleEndian.Uint32(pkt[16:20])), math.Float32frombits(binary.LittleEndian.Uint32(pkt[20:24])))
	result := left - right
	binary.LittleEndian.PutUint32(pkt[0:4], math.Float32bits(real(result)))
	binary.LittleEndian.PutUint32(pkt[4:8], math.Float32bits(imag(result)))
	return ruraq.Pass
}

func Complex64Multiply(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 24 {
		return ruraq.Drop
	}

	left := complex(math.Float32frombits(binary.LittleEndian.Uint32(pkt[8:12])), math.Float32frombits(binary.LittleEndian.Uint32(pkt[12:16])))
	right := complex(math.Float32frombits(binary.LittleEndian.Uint32(pkt[16:20])), math.Float32frombits(binary.LittleEndian.Uint32(pkt[20:24])))
	result := left * right
	binary.LittleEndian.PutUint32(pkt[0:4], math.Float32bits(real(result)))
	binary.LittleEndian.PutUint32(pkt[4:8], math.Float32bits(imag(result)))
	return ruraq.Pass
}

func Complex64Divide(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 24 {
		return ruraq.Drop
	}

	left := complex(math.Float32frombits(binary.LittleEndian.Uint32(pkt[8:12])), math.Float32frombits(binary.LittleEndian.Uint32(pkt[12:16])))
	right := complex(math.Float32frombits(binary.LittleEndian.Uint32(pkt[16:20])), math.Float32frombits(binary.LittleEndian.Uint32(pkt[20:24])))
	result := left / right
	binary.LittleEndian.PutUint32(pkt[0:4], math.Float32bits(real(result)))
	binary.LittleEndian.PutUint32(pkt[4:8], math.Float32bits(imag(result)))
	return ruraq.Pass
}

func Complex128Add(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 40 {
		return ruraq.Drop
	}

	left := complex(math.Float64frombits(binary.LittleEndian.Uint64(pkt[8:16])), math.Float64frombits(binary.LittleEndian.Uint64(pkt[16:24])))
	right := complex(math.Float64frombits(binary.LittleEndian.Uint64(pkt[24:32])), math.Float64frombits(binary.LittleEndian.Uint64(pkt[32:40])))
	result := left + right
	binary.LittleEndian.PutUint64(pkt[0:8], math.Float64bits(real(result)))
	binary.LittleEndian.PutUint64(pkt[8:16], math.Float64bits(imag(result)))
	return ruraq.Pass
}

func Complex128Subtract(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 40 {
		return ruraq.Drop
	}

	left := complex(math.Float64frombits(binary.LittleEndian.Uint64(pkt[8:16])), math.Float64frombits(binary.LittleEndian.Uint64(pkt[16:24])))
	right := complex(math.Float64frombits(binary.LittleEndian.Uint64(pkt[24:32])), math.Float64frombits(binary.LittleEndian.Uint64(pkt[32:40])))
	result := left - right
	binary.LittleEndian.PutUint64(pkt[0:8], math.Float64bits(real(result)))
	binary.LittleEndian.PutUint64(pkt[8:16], math.Float64bits(imag(result)))
	return ruraq.Pass
}

func Complex128Multiply(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 40 {
		return ruraq.Drop
	}

	left := complex(math.Float64frombits(binary.LittleEndian.Uint64(pkt[8:16])), math.Float64frombits(binary.LittleEndian.Uint64(pkt[16:24])))
	right := complex(math.Float64frombits(binary.LittleEndian.Uint64(pkt[24:32])), math.Float64frombits(binary.LittleEndian.Uint64(pkt[32:40])))
	result := left * right
	binary.LittleEndian.PutUint64(pkt[0:8], math.Float64bits(real(result)))
	binary.LittleEndian.PutUint64(pkt[8:16], math.Float64bits(imag(result)))
	return ruraq.Pass
}

func Complex128Divide(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 40 {
		return ruraq.Drop
	}

	left := complex(math.Float64frombits(binary.LittleEndian.Uint64(pkt[8:16])), math.Float64frombits(binary.LittleEndian.Uint64(pkt[16:24])))
	right := complex(math.Float64frombits(binary.LittleEndian.Uint64(pkt[24:32])), math.Float64frombits(binary.LittleEndian.Uint64(pkt[32:40])))
	result := left / right
	binary.LittleEndian.PutUint64(pkt[0:8], math.Float64bits(real(result)))
	binary.LittleEndian.PutUint64(pkt[8:16], math.Float64bits(imag(result)))
	return ruraq.Pass
}

func Complex64To128(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 24 {
		return ruraq.Drop
	}

	value := complex(math.Float32frombits(binary.LittleEndian.Uint32(pkt[16:20])), math.Float32frombits(binary.LittleEndian.Uint32(pkt[20:24])))
	converted := complex128(value)
	binary.LittleEndian.PutUint64(pkt[0:8], math.Float64bits(real(converted)))
	binary.LittleEndian.PutUint64(pkt[8:16], math.Float64bits(imag(converted)))
	return ruraq.Pass
}

func Complex128To64(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 32 {
		return ruraq.Drop
	}

	value := complex(math.Float64frombits(binary.LittleEndian.Uint64(pkt[16:24])), math.Float64frombits(binary.LittleEndian.Uint64(pkt[24:32])))
	converted := complex64(value)
	binary.LittleEndian.PutUint32(pkt[0:4], math.Float32bits(real(converted)))
	binary.LittleEndian.PutUint32(pkt[4:8], math.Float32bits(imag(converted)))
	return ruraq.Pass
}

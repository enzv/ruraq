// SPDX-License-Identifier: (GPL-2.0-only OR BSD-2-Clause)
// Copyright Authors of Ruraq

package fixtures

import (
	"encoding/binary"
	"math"

	"ruraq.dev"
)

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

func Float32Equal(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 12 {
		return ruraq.XDPDrop
	}

	left := math.Float32frombits(binary.LittleEndian.Uint32(pkt[4:8]))
	right := math.Float32frombits(binary.LittleEndian.Uint32(pkt[8:12]))
	binary.LittleEndian.PutUint32(pkt[0:4], floatComparisonResult(left == right))
	return ruraq.XDPPass
}

func Float32NotEqual(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 12 {
		return ruraq.XDPDrop
	}

	left := math.Float32frombits(binary.LittleEndian.Uint32(pkt[4:8]))
	right := math.Float32frombits(binary.LittleEndian.Uint32(pkt[8:12]))
	binary.LittleEndian.PutUint32(pkt[0:4], floatComparisonResult(left != right))
	return ruraq.XDPPass
}

func Float32Less(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 12 {
		return ruraq.XDPDrop
	}

	left := math.Float32frombits(binary.LittleEndian.Uint32(pkt[4:8]))
	right := math.Float32frombits(binary.LittleEndian.Uint32(pkt[8:12]))
	binary.LittleEndian.PutUint32(pkt[0:4], floatComparisonResult(compareFloat32Less(left, right)))
	return ruraq.XDPPass
}

func Float32LessEqual(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 12 {
		return ruraq.XDPDrop
	}

	left := math.Float32frombits(binary.LittleEndian.Uint32(pkt[4:8]))
	right := math.Float32frombits(binary.LittleEndian.Uint32(pkt[8:12]))
	binary.LittleEndian.PutUint32(pkt[0:4], floatComparisonResult(left <= right))
	return ruraq.XDPPass
}

func Float32Greater(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 12 {
		return ruraq.XDPDrop
	}

	left := math.Float32frombits(binary.LittleEndian.Uint32(pkt[4:8]))
	right := math.Float32frombits(binary.LittleEndian.Uint32(pkt[8:12]))
	binary.LittleEndian.PutUint32(pkt[0:4], floatComparisonResult(left > right))
	return ruraq.XDPPass
}

func Float32GreaterEqual(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 12 {
		return ruraq.XDPDrop
	}

	left := math.Float32frombits(binary.LittleEndian.Uint32(pkt[4:8]))
	right := math.Float32frombits(binary.LittleEndian.Uint32(pkt[8:12]))
	binary.LittleEndian.PutUint32(pkt[0:4], floatComparisonResult(left >= right))
	return ruraq.XDPPass
}

func Float32RoundTripBits(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.XDPDrop
	}

	value := math.Float32frombits(binary.LittleEndian.Uint32(pkt[4:8]))
	binary.LittleEndian.PutUint32(pkt[0:4], math.Float32bits(value))
	return ruraq.XDPPass
}

func FloatMultipleResults(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 32 {
		return ruraq.XDPDrop
	}

	smallBits := binary.LittleEndian.Uint32(pkt[16:20])
	wideBits := binary.LittleEndian.Uint64(pkt[24:32])
	small, wide := returnFloatResults(math.Float32frombits(smallBits), math.Float64frombits(wideBits))
	binary.LittleEndian.PutUint32(pkt[0:4], math.Float32bits(small))
	binary.LittleEndian.PutUint64(pkt[8:16], math.Float64bits(wide))
	return ruraq.XDPPass
}

func FloatAggregateResult(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 32 {
		return ruraq.XDPDrop
	}

	smallBits := binary.LittleEndian.Uint32(pkt[16:20])
	wideBits := binary.LittleEndian.Uint64(pkt[24:32])
	pair := returnFloatPair(math.Float32frombits(smallBits), math.Float64frombits(wideBits))
	binary.LittleEndian.PutUint32(pkt[0:4], math.Float32bits(pair.Small))
	binary.LittleEndian.PutUint64(pkt[8:16], math.Float64bits(pair.Wide))
	return ruraq.XDPPass
}

func Float64Equal(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 24 {
		return ruraq.XDPDrop
	}

	left := math.Float64frombits(binary.LittleEndian.Uint64(pkt[8:16]))
	right := math.Float64frombits(binary.LittleEndian.Uint64(pkt[16:24]))
	binary.LittleEndian.PutUint32(pkt[0:4], floatComparisonResult(left == right))
	return ruraq.XDPPass
}

func Float64NotEqual(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 24 {
		return ruraq.XDPDrop
	}

	left := math.Float64frombits(binary.LittleEndian.Uint64(pkt[8:16]))
	right := math.Float64frombits(binary.LittleEndian.Uint64(pkt[16:24]))
	binary.LittleEndian.PutUint32(pkt[0:4], floatComparisonResult(left != right))
	return ruraq.XDPPass
}

func Float64Less(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 24 {
		return ruraq.XDPDrop
	}

	left := math.Float64frombits(binary.LittleEndian.Uint64(pkt[8:16]))
	right := math.Float64frombits(binary.LittleEndian.Uint64(pkt[16:24]))
	binary.LittleEndian.PutUint32(pkt[0:4], floatComparisonResult(compareFloat64Less(left, right)))
	return ruraq.XDPPass
}

func Float64LessEqual(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 24 {
		return ruraq.XDPDrop
	}

	left := math.Float64frombits(binary.LittleEndian.Uint64(pkt[8:16]))
	right := math.Float64frombits(binary.LittleEndian.Uint64(pkt[16:24]))
	binary.LittleEndian.PutUint32(pkt[0:4], floatComparisonResult(left <= right))
	return ruraq.XDPPass
}

func Float64Greater(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 24 {
		return ruraq.XDPDrop
	}

	left := math.Float64frombits(binary.LittleEndian.Uint64(pkt[8:16]))
	right := math.Float64frombits(binary.LittleEndian.Uint64(pkt[16:24]))
	binary.LittleEndian.PutUint32(pkt[0:4], floatComparisonResult(left > right))
	return ruraq.XDPPass
}

func Float64GreaterEqual(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 24 {
		return ruraq.XDPDrop
	}

	left := math.Float64frombits(binary.LittleEndian.Uint64(pkt[8:16]))
	right := math.Float64frombits(binary.LittleEndian.Uint64(pkt[16:24]))
	binary.LittleEndian.PutUint32(pkt[0:4], floatComparisonResult(left >= right))
	return ruraq.XDPPass
}

func Float64RoundTripBits(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 16 {
		return ruraq.XDPDrop
	}

	value := math.Float64frombits(binary.LittleEndian.Uint64(pkt[8:16]))
	binary.LittleEndian.PutUint64(pkt[0:8], math.Float64bits(value))
	return ruraq.XDPPass
}

func Float32Negate(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.XDPDrop
	}

	value := math.Float32frombits(binary.LittleEndian.Uint32(pkt[4:8]))
	binary.LittleEndian.PutUint32(pkt[0:4], math.Float32bits(-value))
	return ruraq.XDPPass
}

func Float64Negate(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 16 {
		return ruraq.XDPDrop
	}

	value := math.Float64frombits(binary.LittleEndian.Uint64(pkt[8:16]))
	binary.LittleEndian.PutUint64(pkt[0:8], math.Float64bits(-value))
	return ruraq.XDPPass
}

func Float32Min(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 12 {
		return ruraq.XDPDrop
	}

	left := math.Float32frombits(binary.LittleEndian.Uint32(pkt[4:8]))
	right := math.Float32frombits(binary.LittleEndian.Uint32(pkt[8:12]))
	binary.LittleEndian.PutUint32(pkt[0:4], math.Float32bits(min(left, right)))
	return ruraq.XDPPass
}

func Float32Max(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 12 {
		return ruraq.XDPDrop
	}

	left := math.Float32frombits(binary.LittleEndian.Uint32(pkt[4:8]))
	right := math.Float32frombits(binary.LittleEndian.Uint32(pkt[8:12]))
	binary.LittleEndian.PutUint32(pkt[0:4], math.Float32bits(max(left, right)))
	return ruraq.XDPPass
}

func Float64Min(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 24 {
		return ruraq.XDPDrop
	}

	left := math.Float64frombits(binary.LittleEndian.Uint64(pkt[8:16]))
	right := math.Float64frombits(binary.LittleEndian.Uint64(pkt[16:24]))
	binary.LittleEndian.PutUint64(pkt[0:8], math.Float64bits(min(left, right)))
	return ruraq.XDPPass
}

func Float64Max(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 24 {
		return ruraq.XDPDrop
	}

	left := math.Float64frombits(binary.LittleEndian.Uint64(pkt[8:16]))
	right := math.Float64frombits(binary.LittleEndian.Uint64(pkt[16:24]))
	binary.LittleEndian.PutUint64(pkt[0:8], math.Float64bits(max(left, right)))
	return ruraq.XDPPass
}

func Float32Add(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 12 {
		return ruraq.XDPDrop
	}

	left := math.Float32frombits(binary.LittleEndian.Uint32(pkt[4:8]))
	right := math.Float32frombits(binary.LittleEndian.Uint32(pkt[8:12]))
	binary.LittleEndian.PutUint32(pkt[0:4], math.Float32bits(left+right))
	return ruraq.XDPPass
}

func Float32Subtract(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 12 {
		return ruraq.XDPDrop
	}

	left := math.Float32frombits(binary.LittleEndian.Uint32(pkt[4:8]))
	right := math.Float32frombits(binary.LittleEndian.Uint32(pkt[8:12]))
	binary.LittleEndian.PutUint32(pkt[0:4], math.Float32bits(left-right))
	return ruraq.XDPPass
}

func Float32Multiply(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 12 {
		return ruraq.XDPDrop
	}

	left := math.Float32frombits(binary.LittleEndian.Uint32(pkt[4:8]))
	right := math.Float32frombits(binary.LittleEndian.Uint32(pkt[8:12]))
	binary.LittleEndian.PutUint32(pkt[0:4], math.Float32bits(left*right))
	return ruraq.XDPPass
}

func Float32Divide(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 12 {
		return ruraq.XDPDrop
	}

	left := math.Float32frombits(binary.LittleEndian.Uint32(pkt[4:8]))
	right := math.Float32frombits(binary.LittleEndian.Uint32(pkt[8:12]))
	binary.LittleEndian.PutUint32(pkt[0:4], math.Float32bits(left/right))
	return ruraq.XDPPass
}

func Float64Add(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 24 {
		return ruraq.XDPDrop
	}

	left := math.Float64frombits(binary.LittleEndian.Uint64(pkt[8:16]))
	right := math.Float64frombits(binary.LittleEndian.Uint64(pkt[16:24]))
	binary.LittleEndian.PutUint64(pkt[0:8], math.Float64bits(left+right))
	return ruraq.XDPPass
}

func Float64Subtract(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 24 {
		return ruraq.XDPDrop
	}

	left := math.Float64frombits(binary.LittleEndian.Uint64(pkt[8:16]))
	right := math.Float64frombits(binary.LittleEndian.Uint64(pkt[16:24]))
	binary.LittleEndian.PutUint64(pkt[0:8], math.Float64bits(left-right))
	return ruraq.XDPPass
}

func Float64Multiply(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 24 {
		return ruraq.XDPDrop
	}

	left := math.Float64frombits(binary.LittleEndian.Uint64(pkt[8:16]))
	right := math.Float64frombits(binary.LittleEndian.Uint64(pkt[16:24]))
	binary.LittleEndian.PutUint64(pkt[0:8], math.Float64bits(left*right))
	return ruraq.XDPPass
}

func Float64Divide(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 24 {
		return ruraq.XDPDrop
	}

	left := math.Float64frombits(binary.LittleEndian.Uint64(pkt[8:16]))
	right := math.Float64frombits(binary.LittleEndian.Uint64(pkt[16:24]))
	binary.LittleEndian.PutUint64(pkt[0:8], math.Float64bits(left/right))
	return ruraq.XDPPass
}

func Float32ToInt32(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.XDPDrop
	}

	value := math.Float32frombits(binary.LittleEndian.Uint32(pkt[4:8]))
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(int32(value)))
	return ruraq.XDPPass
}

func Float32ToUint32(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.XDPDrop
	}

	value := math.Float32frombits(binary.LittleEndian.Uint32(pkt[4:8]))
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(value))
	return ruraq.XDPPass
}

func Float32ToInt64(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.XDPDrop
	}

	value := math.Float32frombits(binary.LittleEndian.Uint32(pkt[4:8]))
	binary.LittleEndian.PutUint64(pkt[0:8], uint64(int64(value)))
	return ruraq.XDPPass
}

func Float32ToUint64(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.XDPDrop
	}

	value := math.Float32frombits(binary.LittleEndian.Uint32(pkt[4:8]))
	binary.LittleEndian.PutUint64(pkt[0:8], uint64(value))
	return ruraq.XDPPass
}

func Float64ToInt32(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 16 {
		return ruraq.XDPDrop
	}

	value := math.Float64frombits(binary.LittleEndian.Uint64(pkt[8:16]))
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(int32(value)))
	return ruraq.XDPPass
}

func Float64ToUint32(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 16 {
		return ruraq.XDPDrop
	}

	value := math.Float64frombits(binary.LittleEndian.Uint64(pkt[8:16]))
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(value))
	return ruraq.XDPPass
}

func Float64ToInt64(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 16 {
		return ruraq.XDPDrop
	}

	value := math.Float64frombits(binary.LittleEndian.Uint64(pkt[8:16]))
	binary.LittleEndian.PutUint64(pkt[0:8], uint64(int64(value)))
	return ruraq.XDPPass
}

func Float64ToUint64(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 16 {
		return ruraq.XDPDrop
	}

	value := math.Float64frombits(binary.LittleEndian.Uint64(pkt[8:16]))
	binary.LittleEndian.PutUint64(pkt[0:8], uint64(value))
	return ruraq.XDPPass
}

func Int32ToFloat32(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.XDPDrop
	}

	value := int32(binary.LittleEndian.Uint32(pkt[4:8]))
	binary.LittleEndian.PutUint32(pkt[0:4], math.Float32bits(float32(value)))
	return ruraq.XDPPass
}

func Uint32ToFloat32(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.XDPDrop
	}

	value := binary.LittleEndian.Uint32(pkt[4:8])
	binary.LittleEndian.PutUint32(pkt[0:4], math.Float32bits(float32(value)))
	return ruraq.XDPPass
}

func Int64ToFloat32(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 16 {
		return ruraq.XDPDrop
	}

	value := int64(binary.LittleEndian.Uint64(pkt[8:16]))
	binary.LittleEndian.PutUint32(pkt[0:4], math.Float32bits(float32(value)))
	return ruraq.XDPPass
}

func Uint64ToFloat32(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 16 {
		return ruraq.XDPDrop
	}

	value := binary.LittleEndian.Uint64(pkt[8:16])
	binary.LittleEndian.PutUint32(pkt[0:4], math.Float32bits(float32(value)))
	return ruraq.XDPPass
}

func Int32ToFloat64(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.XDPDrop
	}

	value := int32(binary.LittleEndian.Uint32(pkt[4:8]))
	binary.LittleEndian.PutUint64(pkt[0:8], math.Float64bits(float64(value)))
	return ruraq.XDPPass
}

func Uint32ToFloat64(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.XDPDrop
	}

	value := binary.LittleEndian.Uint32(pkt[4:8])
	binary.LittleEndian.PutUint64(pkt[0:8], math.Float64bits(float64(value)))
	return ruraq.XDPPass
}

func Int64ToFloat64(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 16 {
		return ruraq.XDPDrop
	}

	value := int64(binary.LittleEndian.Uint64(pkt[8:16]))
	binary.LittleEndian.PutUint64(pkt[0:8], math.Float64bits(float64(value)))
	return ruraq.XDPPass
}

func Uint64ToFloat64(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 16 {
		return ruraq.XDPDrop
	}

	value := binary.LittleEndian.Uint64(pkt[8:16])
	binary.LittleEndian.PutUint64(pkt[0:8], math.Float64bits(float64(value)))
	return ruraq.XDPPass
}

func Float32ToInt8(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.XDPDrop
	}

	value := math.Float32frombits(binary.LittleEndian.Uint32(pkt[4:8]))
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(int32(int8(value))))
	return ruraq.XDPPass
}

func Float32ToUint8(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.XDPDrop
	}

	value := math.Float32frombits(binary.LittleEndian.Uint32(pkt[4:8]))
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(uint8(value)))
	return ruraq.XDPPass
}

func Float32ToInt16(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.XDPDrop
	}

	value := math.Float32frombits(binary.LittleEndian.Uint32(pkt[4:8]))
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(int32(int16(value))))
	return ruraq.XDPPass
}

func Float32ToUint16(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.XDPDrop
	}

	value := math.Float32frombits(binary.LittleEndian.Uint32(pkt[4:8]))
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(uint16(value)))
	return ruraq.XDPPass
}

func Float64ToInt8(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 16 {
		return ruraq.XDPDrop
	}

	value := math.Float64frombits(binary.LittleEndian.Uint64(pkt[8:16]))
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(int32(int8(value))))
	return ruraq.XDPPass
}

func Float64ToUint8(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 16 {
		return ruraq.XDPDrop
	}

	value := math.Float64frombits(binary.LittleEndian.Uint64(pkt[8:16]))
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(uint8(value)))
	return ruraq.XDPPass
}

func Float64ToInt16(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 16 {
		return ruraq.XDPDrop
	}

	value := math.Float64frombits(binary.LittleEndian.Uint64(pkt[8:16]))
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(int32(int16(value))))
	return ruraq.XDPPass
}

func Float64ToUint16(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 16 {
		return ruraq.XDPDrop
	}

	value := math.Float64frombits(binary.LittleEndian.Uint64(pkt[8:16]))
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(uint16(value)))
	return ruraq.XDPPass
}

func Int8ToFloat32(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.XDPDrop
	}

	value := int8(binary.LittleEndian.Uint32(pkt[4:8]))
	binary.LittleEndian.PutUint32(pkt[0:4], math.Float32bits(float32(value)))
	return ruraq.XDPPass
}

func Uint8ToFloat32(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.XDPDrop
	}

	value := uint8(binary.LittleEndian.Uint32(pkt[4:8]))
	binary.LittleEndian.PutUint32(pkt[0:4], math.Float32bits(float32(value)))
	return ruraq.XDPPass
}

func Int16ToFloat32(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.XDPDrop
	}

	value := int16(binary.LittleEndian.Uint32(pkt[4:8]))
	binary.LittleEndian.PutUint32(pkt[0:4], math.Float32bits(float32(value)))
	return ruraq.XDPPass
}

func Uint16ToFloat32(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.XDPDrop
	}

	value := uint16(binary.LittleEndian.Uint32(pkt[4:8]))
	binary.LittleEndian.PutUint32(pkt[0:4], math.Float32bits(float32(value)))
	return ruraq.XDPPass
}

func Int8ToFloat64(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.XDPDrop
	}

	value := int8(binary.LittleEndian.Uint32(pkt[4:8]))
	binary.LittleEndian.PutUint64(pkt[0:8], math.Float64bits(float64(value)))
	return ruraq.XDPPass
}

func Uint8ToFloat64(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.XDPDrop
	}

	value := uint8(binary.LittleEndian.Uint32(pkt[4:8]))
	binary.LittleEndian.PutUint64(pkt[0:8], math.Float64bits(float64(value)))
	return ruraq.XDPPass
}

func Int16ToFloat64(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.XDPDrop
	}

	value := int16(binary.LittleEndian.Uint32(pkt[4:8]))
	binary.LittleEndian.PutUint64(pkt[0:8], math.Float64bits(float64(value)))
	return ruraq.XDPPass
}

func Uint16ToFloat64(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.XDPDrop
	}

	value := uint16(binary.LittleEndian.Uint32(pkt[4:8]))
	binary.LittleEndian.PutUint64(pkt[0:8], math.Float64bits(float64(value)))
	return ruraq.XDPPass
}

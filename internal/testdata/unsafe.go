// SPDX-License-Identifier: (GPL-2.0-only OR BSD-2-Clause)
// Copyright Authors of Ruraq

package fixtures

import (
	"encoding/binary"
	"unsafe"

	"ruraq.dev"
)

type alignedWord uint64

type alignedWordAlias = alignedWord

type alignedCell[T any] struct {
	Value T
}

func StaticAlignofScalar(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	result := uint32(unsafe.Alignof(uint64(0)))
	binary.LittleEndian.PutUint32(pkt[0:4], result)
	return ruraq.Pass
}

func StaticAlignofArray(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	result := uint32(unsafe.Alignof([3]uint16{}))
	binary.LittleEndian.PutUint32(pkt[0:4], result)
	return ruraq.Pass
}

func StaticAlignofStruct(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	type padded struct {
		Byte  uint8
		Value uint32
	}
	result := uint32(unsafe.Alignof(padded{}))
	binary.LittleEndian.PutUint32(pkt[0:4], result)
	return ruraq.Pass
}

func StaticAlignofNamedAlias(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	result := uint32(unsafe.Alignof(alignedWordAlias(0)))
	binary.LittleEndian.PutUint32(pkt[0:4], result)
	return ruraq.Pass
}

func StaticAlignofGenericInstance(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	result := uint32(unsafe.Alignof(alignedCell[uint64]{}))
	binary.LittleEndian.PutUint32(pkt[0:4], result)
	return ruraq.Pass
}

func StaticAlignofOperandNotEvaluated(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	calls := uint32(0)
	observe := func() uint32 {
		calls++
		return 0
	}
	result := uint32(unsafe.Alignof(observe())) + calls
	binary.LittleEndian.PutUint32(pkt[0:4], result)
	return ruraq.Pass
}

func UnsafeSliceDataOffset(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	backing := [4]uint32{3, 5, 7, 11}
	slice := backing[1:3]
	first := unsafe.SliceData(slice)
	*first += binary.LittleEndian.Uint32(pkt[0:4])
	binary.LittleEndian.PutUint32(pkt[4:8], backing[1])
	return ruraq.Pass
}

func UnsafeSliceDataZeroLengthWithCapacity(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	backing := [2]uint32{17, 29}
	empty := backing[:0]
	first := unsafe.SliceData(empty)
	*first += 3
	binary.LittleEndian.PutUint32(pkt[4:8], backing[0])
	return ruraq.Pass
}

func UnsafeSliceDataMakeZeroLengthWithCapacity(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	backing := make([]uint32, 0, 2)
	first := unsafe.SliceData(backing)
	*first = binary.LittleEndian.Uint32(pkt[0:4]) + 1
	binary.LittleEndian.PutUint32(pkt[4:8], *first)
	return ruraq.Pass
}

func UnsafeSliceDataNil(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	var empty []uint32
	data := unsafe.SliceData(empty)
	result := uint32(0)
	if data == nil {
		result = 1
	}
	binary.LittleEndian.PutUint32(pkt[4:8], result)
	return ruraq.Pass
}

func UnsafeSliceDataCapZeroRejected(ctx *ruraq.XDP) ruraq.Verdict {
	backing := [2]uint32{17, 29}
	noCapacity := backing[:0:0]
	if unsafe.SliceData(noCapacity) == nil {
		return ruraq.Drop
	}
	return ruraq.Pass
}

func UnsafeAddPositiveOffset(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	backing := [3]uint32{3, 5, 7}
	base := unsafe.Pointer(unsafe.SliceData(backing[:]))
	second := (*uint32)(unsafe.Add(base, uintptr(unsafe.Sizeof(backing[0]))))
	*second += binary.LittleEndian.Uint32(pkt[0:4])
	binary.LittleEndian.PutUint32(pkt[4:8], backing[1])
	return ruraq.Pass
}

func UnsafeAddNegativeOffset(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	backing := [3]uint32{3, 5, 7}
	base := unsafe.Pointer(&backing[1])
	first := (*uint32)(unsafe.Add(base, -4))
	*first += binary.LittleEndian.Uint32(pkt[0:4])
	binary.LittleEndian.PutUint32(pkt[4:8], backing[0])
	return ruraq.Pass
}

func UnsafeAddDynamicOffsetRejected(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	backing := [2]uint32{3, 5}
	base := unsafe.Pointer(&backing[0])
	data := (*uint32)(unsafe.Add(base, uintptr(binary.LittleEndian.Uint32(pkt[0:4]))))
	*data = 9
	return ruraq.Pass
}

func UnsafeAddOutsideAllocationRejected(ctx *ruraq.XDP) ruraq.Verdict {
	backing := [2]uint32{3, 5}
	base := unsafe.Pointer(&backing[0])
	data := (*uint32)(unsafe.Add(base, uintptr(12)))
	*data = 9
	return ruraq.Pass
}

func UnsafeSliceLocalPrefix(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	backing := [4]uint32{2, 3, 5, 7}
	values := unsafe.Slice(&backing[1], 2)
	values[1] += binary.LittleEndian.Uint32(pkt[0:4])
	result := backing[2]
	if len(values) != 2 || cap(values) != 2 {
		result = 0
	}
	binary.LittleEndian.PutUint32(pkt[4:8], result)
	return ruraq.Pass
}

func UnsafeSliceNilZero(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	values := unsafe.Slice((*uint32)(nil), 0)
	result := uint32(0)
	if values == nil && len(values) == 0 && cap(values) == 0 {
		result = 1
	}
	binary.LittleEndian.PutUint32(pkt[4:8], result)
	return ruraq.Pass
}

func UnsafeSliceZeroLengthNonNil(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	backing := [1]uint32{11}
	values := unsafe.Slice(&backing[0], 0)
	result := uint32(0)
	if values != nil && len(values) == 0 && cap(values) == 0 {
		result = 1
	}
	binary.LittleEndian.PutUint32(pkt[4:8], result)
	return ruraq.Pass
}

func UnsafeSliceDynamicLengthRejected(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	backing := [2]uint32{3, 5}
	values := unsafe.Slice(&backing[0], int(binary.LittleEndian.Uint32(pkt[0:4])))
	if len(values) == 0 {
		return ruraq.Pass
	}
	return ruraq.Drop
}

func UnsafeSlicePastAllocationRejected(ctx *ruraq.XDP) ruraq.Verdict {
	backing := [2]uint32{3, 5}
	values := unsafe.Slice(&backing[1], 2)
	values[1] = 9
	return ruraq.Pass
}

func UnsafeSliceNilPositiveRejected(ctx *ruraq.XDP) ruraq.Verdict {
	values := unsafe.Slice((*uint32)(nil), 1)
	values[0] = 9
	return ruraq.Pass
}

func StaticUnsafeLayout(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	type layout struct {
		first  uint8
		second uint32
	}
	packetResult := uint32(unsafe.Sizeof(layout{})) + uint32(unsafe.Offsetof(layout{}.second))
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.Pass
}

func WriteRodataString(_ *ruraq.XDP) ruraq.Verdict {
	s := "hello"
	b := unsafe.Slice(unsafe.StringData(s), len(s))
	b[0] = 'X'
	return ruraq.Pass
}

func ForgeUintptr(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}
	p := (*uint32)(unsafe.Pointer(uintptr(pkt[0]) + 1))
	if *p == 0 {
		return ruraq.Drop
	}
	return ruraq.Pass
}

// SPDX-License-Identifier: (GPL-2.0-only OR BSD-2-Clause)
// Copyright Authors of Ruraq

package fixtures

import "encoding/binary"
import "ruraq.dev"

func GenericMaxSigned(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 12 {
		return ruraq.Drop
	}

	left := int32(binary.LittleEndian.Uint32(pkt[4:8]))
	right := int32(binary.LittleEndian.Uint32(pkt[8:12]))
	packetResult := uint32(maxValue[int32](left, right))
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.Pass
}

func GenericMaxUnsigned(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 12 {
		return ruraq.Drop
	}

	left := binary.LittleEndian.Uint32(pkt[4:8])
	right := binary.LittleEndian.Uint32(pkt[8:12])
	packetResult := maxValue[uint32](left, right)
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.Pass
}

func maxValue[T ~int32 | ~uint32](left, right T) T {
	if left > right {
		return left
	}
	return right
}

type genericBox[T ~uint32] struct {
	Value T
}

func (box genericBox[T]) Add[U ~uint32](value U) U {
	return value + U(box.Value)
}

func GenericMethod(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	box := genericBox[uint32]{Value: 7}
	binary.LittleEndian.PutUint32(pkt[4:8], box.Add(binary.LittleEndian.Uint32(pkt[0:4])))
	return ruraq.Pass
}

type genericNamedUint32 uint32

func GenericMethodDistinctTypeArgs(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 12 {
		return ruraq.Drop
	}

	box := genericBox[uint32]{Value: 7}
	plain := box.Add(binary.LittleEndian.Uint32(pkt[0:4]))
	named := box.Add(genericNamedUint32(binary.LittleEndian.Uint32(pkt[4:8])))
	binary.LittleEndian.PutUint32(pkt[8:12], plain+uint32(named))
	return ruraq.Pass
}

func genericIdentity[T any](value T) T {
	return value
}

func GenericFunctionAssignment(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	var identity func(uint32) uint32 = genericIdentity
	binary.LittleEndian.PutUint32(pkt[4:8], identity(binary.LittleEndian.Uint32(pkt[0:4])))
	return ruraq.Pass
}

type genericSliceAlias[T any] = []T

func GenericAlias(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	var values genericSliceAlias[uint32] = []uint32{binary.LittleEndian.Uint32(pkt[0:4])}
	binary.LittleEndian.PutUint32(pkt[4:8], values[0])
	return ruraq.Pass
}

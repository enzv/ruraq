// SPDX-License-Identifier: (GPL-2.0-only OR BSD-2-Clause)
// Copyright Authors of Ruraq

package fixtures

import (
	"encoding/binary"
	"os"

	"ruraq.dev"
)

func DivideUnsigned(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.XDPDrop
	}

	dividend := binary.LittleEndian.Uint32(pkt[0:4])
	divisor := binary.LittleEndian.Uint32(pkt[4:8])
	if divisor == 0 {
		binary.LittleEndian.PutUint32(pkt[0:4], 0)
		return ruraq.XDPPass
	}
	binary.LittleEndian.PutUint32(pkt[0:4], dividend/divisor)
	return ruraq.XDPPass
}

func RemainderUnsigned(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.XDPDrop
	}

	dividend := binary.LittleEndian.Uint32(pkt[0:4])
	divisor := binary.LittleEndian.Uint32(pkt[4:8])
	if divisor == 0 {
		binary.LittleEndian.PutUint32(pkt[0:4], 0)
		return ruraq.XDPPass
	}
	binary.LittleEndian.PutUint32(pkt[0:4], dividend%divisor)
	return ruraq.XDPPass
}

func DivideSigned(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.XDPDrop
	}

	dividend := int32(binary.LittleEndian.Uint32(pkt[0:4]))
	divisor := int32(binary.LittleEndian.Uint32(pkt[4:8]))
	if divisor == 0 {
		binary.LittleEndian.PutUint32(pkt[0:4], 0)
		return ruraq.XDPPass
	}
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(dividend/divisor))
	return ruraq.XDPPass
}

func RemainderSigned(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.XDPDrop
	}

	dividend := int32(binary.LittleEndian.Uint32(pkt[0:4]))
	divisor := int32(binary.LittleEndian.Uint32(pkt[4:8]))
	if divisor == 0 {
		binary.LittleEndian.PutUint32(pkt[0:4], 0)
		return ruraq.XDPPass
	}
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(dividend%divisor))
	return ruraq.XDPPass
}

func DivideWithoutProof(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.XDPDrop
	}

	return ruraq.XDPAction(binary.LittleEndian.Uint32(pkt[0:4]) / binary.LittleEndian.Uint32(pkt[4:8]))
}

func IntegerBitwiseMask(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 12 {
		return ruraq.XDPDrop
	}

	left := binary.LittleEndian.Uint32(pkt[4:8])
	right := binary.LittleEndian.Uint32(pkt[8:12])
	packetResult := (left << 3) | (right & 0x0f) ^ (left &^ right)
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.XDPPass
}

func ShortCircuitAnd(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 16 {
		return ruraq.XDPDrop
	}

	values := [2]uint32{binary.LittleEndian.Uint32(pkt[8:12]), binary.LittleEndian.Uint32(pkt[12:16])}
	index := binary.LittleEndian.Uint32(pkt[4:8])
	var packetResult uint32
	accepted := index < uint32(len(values)) && values[index] != 0
	if accepted {
		packetResult = 1
	}
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.XDPPass
}

func ShortCircuitOr(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 16 {
		return ruraq.XDPDrop
	}

	values := [2]uint32{binary.LittleEndian.Uint32(pkt[8:12]), binary.LittleEndian.Uint32(pkt[12:16])}
	index := binary.LittleEndian.Uint32(pkt[4:8])
	accepted := index >= uint32(len(values)) || values[index] == 0
	var packetResult uint32
	if accepted {
		packetResult = 1
	}
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.XDPPass
}

func ShiftVariable(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 12 {
		return ruraq.XDPDrop
	}

	value := binary.LittleEndian.Uint32(pkt[4:8])
	count := binary.LittleEndian.Uint32(pkt[8:12])
	packetResult := value << count
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.XDPPass
}

func SignedShift(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 12 {
		return ruraq.XDPDrop
	}

	value := int32(binary.LittleEndian.Uint32(pkt[4:8]))
	count := binary.LittleEndian.Uint32(pkt[8:12])
	packetResult := uint32(value >> count)
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.XDPPass
}

func SignedShiftCount(ctx *ruraq.Tracepoint) {
	value := uint32(1)
	count := int32(os.Getpid())
	_ = int32(value << count)
}

func ScalarBoundaries(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 20 {
		return ruraq.XDPDrop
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
	return ruraq.XDPPass
}

func UnaryIntegerOperators(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	value := uint32(binary.LittleEndian.Uint32(pkt[0:4]))
	negative := -int32(value)
	complement := ^uint16(value)
	positive := +uint8(value)
	packetResult := uint32(negative) ^ uint32(complement) ^ uint32(positive)
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.XDPPass
}

func BitClear32(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.XDPDrop
	}

	packetResult := binary.LittleEndian.Uint32(pkt[0:4]) &^ binary.LittleEndian.Uint32(pkt[4:8])
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.XDPPass
}

func BitClear64(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 16 {
		return ruraq.XDPDrop
	}

	left := uint64(binary.LittleEndian.Uint32(pkt[0:4]))<<32 | uint64(binary.LittleEndian.Uint32(pkt[4:8]))
	mask := uint64(binary.LittleEndian.Uint32(pkt[8:12]))<<32 | uint64(binary.LittleEndian.Uint32(pkt[12:16]))
	packetResult := uint32(left &^ mask)
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.XDPPass
}

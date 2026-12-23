// SPDX-License-Identifier: (GPL-2.0-only OR BSD-2-Clause)
// Copyright Authors of Ruraq

package fixtures

import (
	"encoding/binary"
	"os"

	"ruraq.dev"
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

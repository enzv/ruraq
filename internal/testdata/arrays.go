// SPDX-License-Identifier: (GPL-2.0-only OR BSD-2-Clause)
// Copyright Authors of Ruraq

package fixtures

import (
	"encoding/binary"
	"os"

	"ruraq.dev"
)

type DynamicArrayFields struct {
	Tag    uint8
	Values [2]uint64
}

func GuardedSignedIndex(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.XDPDrop
	}

	values := [2]uint32{3, 4}
	index := int32(binary.LittleEndian.Uint32(pkt[4:8]))
	var packetResult uint32
	if index >= 0 && index < int32(len(values)) {
		packetResult = values[index]
	}
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.XDPPass
}

func GuardedOrIndex(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.XDPDrop
	}

	values := [2]uint32{3, 4}
	index := int32(binary.LittleEndian.Uint32(pkt[4:8]))
	var packetResult uint32
	if index < 0 || index >= int32(len(values)) {
		packetResult = 0
	} else {
		packetResult = values[index]
	}
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.XDPPass
}

func GuardedUnsignedIndex(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.XDPDrop
	}

	values := [2]uint32{3, 4}
	index := binary.LittleEndian.Uint32(pkt[4:8])
	var packetResult uint32
	if index < uint32(len(values)) {
		packetResult = values[index]
	}
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.XDPPass
}

func JoinedIndex(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.XDPDrop
	}

	values := [2]uint32{3, 4}
	var index uint32
	if binary.LittleEndian.Uint32(pkt[4:8]) == 0 {
		index = 0
	} else {
		index = 1
	}
	binary.LittleEndian.PutUint32(pkt[0:4], values[index])
	return ruraq.XDPPass
}

func BoundedLoopIndex(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 20 {
		return ruraq.XDPDrop
	}

	values := [4]uint32{
		binary.LittleEndian.Uint32(pkt[4:8]),
		binary.LittleEndian.Uint32(pkt[8:12]),
		binary.LittleEndian.Uint32(pkt[12:16]),
		binary.LittleEndian.Uint32(pkt[16:20]),
	}
	var total uint32
	for index := int32(0); index < int32(len(values)); index++ {
		total += values[index]
	}
	binary.LittleEndian.PutUint32(pkt[0:4], total)
	return ruraq.XDPPass
}

func GuardedStructArrayIndex(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 16 {
		return ruraq.XDPDrop
	}

	container := DynamicArrayFields{
		Values: [2]uint64{uint64(binary.LittleEndian.Uint32(pkt[4:8])), uint64(binary.LittleEndian.Uint32(pkt[8:12]))},
	}
	index := binary.LittleEndian.Uint32(pkt[12:16])
	var packetResult uint32
	if index < uint32(len(container.Values)) {
		packetResult = uint32(container.Values[index])
	}
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.XDPPass
}

func UnsafeDynamicIndex(ctx *ruraq.Tracepoint) {
	values := [2]uint32{3, 4}
	index := uint32(os.Getpid())
	_ = int32(values[index])
}

func UnsafeSignedIndex(ctx *ruraq.Tracepoint) {
	values := [2]uint32{3, 4}
	index := int32(os.Getpid())
	_ = int32(values[index])
}

func UnsafeEqualLengthIndex(ctx *ruraq.Tracepoint) {
	values := [2]uint32{3, 4}
	index := uint32(os.Getpid())
	if index <= uint32(len(values)) {
		_ = int32(values[index])
		return
	}
}

func UnsafeJoinIndex(ctx *ruraq.Tracepoint) {
	values := [2]uint32{3, 4}
	var index uint32
	if os.Getpid() == 0 {
		index = 0
	} else {
		index = 2
	}
	_ = int32(values[index])
}

func UnsafeWrappingConversion(ctx *ruraq.Tracepoint) {
	values := [4]uint32{1, 2, 3, 4}
	wide := uint32(os.Getpid())
	if wide < 300 {
		index := uint8(wide)
		_ = int32(values[index])
		return
	}
}

func ArrayCopy(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 16 {
		return ruraq.XDPDrop
	}

	source := [2]uint32{binary.LittleEndian.Uint32(pkt[4:8]), binary.LittleEndian.Uint32(pkt[8:12])}
	copy := source
	source[0] = binary.LittleEndian.Uint32(pkt[12:16])
	packetResult := copy[0]*10 + copy[1]
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.XDPPass
}

func ArrayArgument(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 16 {
		return ruraq.XDPDrop
	}

	source := [2]uint32{binary.LittleEndian.Uint32(pkt[4:8]), binary.LittleEndian.Uint32(pkt[8:12])}
	result := adjustArray(source, binary.LittleEndian.Uint32(pkt[12:16]))
	packetResult := result + source[0]
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.XDPPass
}

func adjustArray(values [2]uint32, replacement uint32) uint32 {
	values[0] = replacement
	return values[0]*10 + values[1]
}

func ArrayResult(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 12 {
		return ruraq.XDPDrop
	}

	values := makeArray(binary.LittleEndian.Uint32(pkt[4:8]), binary.LittleEndian.Uint32(pkt[8:12]))
	packetResult := values[0]*10 + values[1]
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.XDPPass
}

func makeArray(first, second uint32) [2]uint32 {
	return [2]uint32{first, second}
}

func ArrayStructValueIndex(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 24 {
		return ruraq.XDPDrop
	}

	values := [2]RangePair{
		{X: uint8(binary.LittleEndian.Uint32(pkt[4:8])), Y: binary.LittleEndian.Uint32(pkt[8:12])},
		{X: uint8(binary.LittleEndian.Uint32(pkt[12:16])), Y: binary.LittleEndian.Uint32(pkt[16:20])},
	}
	pair := values[1]
	values[1].X = uint8(binary.LittleEndian.Uint32(pkt[20:24]))
	packetResult := uint32(pair.X)*100 + uint32(values[1].X) + pair.Y
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.XDPPass
}

func DynamicArrayIndex(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 16 {
		return ruraq.XDPDrop
	}

	values := [2]uint32{binary.LittleEndian.Uint32(pkt[8:12]), binary.LittleEndian.Uint32(pkt[12:16])}
	index := binary.LittleEndian.Uint32(pkt[4:8]) & 1
	binary.LittleEndian.PutUint32(pkt[0:4], values[index])
	return ruraq.XDPPass
}

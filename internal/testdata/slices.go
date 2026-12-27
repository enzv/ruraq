// SPDX-License-Identifier: (GPL-2.0-only OR BSD-2-Clause)
// Copyright Authors of Ruraq

package fixtures

import (
	_ "embed"
	"encoding/binary"
	"os"
	"ruraq.dev"
)

type DynamicArrayFields struct {
	Tag    uint8
	Values [2]uint64
}

func GuardedSignedIndex(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	values := [2]uint32{3, 4}
	index := int32(binary.LittleEndian.Uint32(pkt[4:8]))
	var packetResult uint32
	if index >= 0 && index < int32(len(values)) {
		packetResult = values[index]
	}
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.Pass
}

func GuardedOrIndex(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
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
	return ruraq.Pass
}

func GuardedUnsignedIndex(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	values := [2]uint32{3, 4}
	index := binary.LittleEndian.Uint32(pkt[4:8])
	var packetResult uint32
	if index < uint32(len(values)) {
		packetResult = values[index]
	}
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.Pass
}

func JoinedIndex(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	values := [2]uint32{3, 4}
	var index uint32
	if binary.LittleEndian.Uint32(pkt[4:8]) == 0 {
		index = 0
	} else {
		index = 1
	}
	binary.LittleEndian.PutUint32(pkt[0:4], values[index])
	return ruraq.Pass
}

func BoundedLoopIndex(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 20 {
		return ruraq.Drop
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
	return ruraq.Pass
}

func GuardedStructArrayIndex(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 16 {
		return ruraq.Drop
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
	return ruraq.Pass
}

func UnsafeDynamicIndex(ctx *ruraq.Tracepoint) {
	values := [2]uint32{3, 4}
	index := uint32(os.Getpid())
	if values[index] == 0 {
		return
	}
}

func UnsafeSignedIndex(ctx *ruraq.Tracepoint) {
	values := [2]uint32{3, 4}
	index := int32(os.Getpid())
	if values[index] == 0 {
		return
	}
}

func UnsafeEqualLengthIndex(ctx *ruraq.Tracepoint) {
	values := [2]uint32{3, 4}
	index := uint32(os.Getpid())
	if index <= uint32(len(values)) {
		if values[index] == 0 {
			return
		}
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
	if values[index] == 0 {
		return
	}
}

func UnsafeWrappingConversion(ctx *ruraq.Tracepoint) {
	values := [4]uint32{1, 2, 3, 4}
	wide := uint32(os.Getpid())
	if wide < 300 {
		index := uint8(wide)
		if values[index] == 0 {
			return
		}
		return
	}
}

func ArrayCopy(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 16 {
		return ruraq.Drop
	}

	source := [2]uint32{binary.LittleEndian.Uint32(pkt[4:8]), binary.LittleEndian.Uint32(pkt[8:12])}
	copy := source
	source[0] = binary.LittleEndian.Uint32(pkt[12:16])
	packetResult := copy[0]*10 + copy[1]
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.Pass
}

func ArrayArgument(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 16 {
		return ruraq.Drop
	}

	source := [2]uint32{binary.LittleEndian.Uint32(pkt[4:8]), binary.LittleEndian.Uint32(pkt[8:12])}
	result := adjustArray(source, binary.LittleEndian.Uint32(pkt[12:16]))
	packetResult := result + source[0]
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.Pass
}

func adjustArray(values [2]uint32, replacement uint32) uint32 {
	values[0] = replacement
	return values[0]*10 + values[1]
}

func ArrayResult(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 12 {
		return ruraq.Drop
	}

	values := makeArray(binary.LittleEndian.Uint32(pkt[4:8]), binary.LittleEndian.Uint32(pkt[8:12]))
	packetResult := values[0]*10 + values[1]
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.Pass
}

func makeArray(first, second uint32) [2]uint32 {
	return [2]uint32{first, second}
}

func ArrayStructValueIndex(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 24 {
		return ruraq.Drop
	}

	values := [2]RangePair{
		{X: uint8(binary.LittleEndian.Uint32(pkt[4:8])), Y: binary.LittleEndian.Uint32(pkt[8:12])},
		{X: uint8(binary.LittleEndian.Uint32(pkt[12:16])), Y: binary.LittleEndian.Uint32(pkt[16:20])},
	}
	pair := values[1]
	values[1].X = uint8(binary.LittleEndian.Uint32(pkt[20:24]))
	packetResult := uint32(pair.X)*100 + uint32(values[1].X) + pair.Y
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.Pass
}

func DynamicArrayIndex(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 16 {
		return ruraq.Drop
	}

	values := [2]uint32{binary.LittleEndian.Uint32(pkt[8:12]), binary.LittleEndian.Uint32(pkt[12:16])}
	index := binary.LittleEndian.Uint32(pkt[4:8]) & 1
	binary.LittleEndian.PutUint32(pkt[0:4], values[index])
	return ruraq.Pass
}

func StaticSlice(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	values := make([]uint32, 4)
	values[0] = 3
	values[1] = 5
	packetResult := values[0] + values[1]
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.Pass
}

func SliceLiteralAlias(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	values := []uint32{3, 5}
	other := values
	other[0] = 9
	packetResult := values[0] + values[1]
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.Pass
}

func SliceRange(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	values := []uint32{3, 5, 7}
	var total uint32
	for index, value := range values {
		total += uint32(index) + value
	}
	packetResult := total
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.Pass
}

func SliceReslice(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	values := [4]uint32{2, 3, 5, 7}
	view := values[1:3]
	packetResult := view[0]*10 + view[1]
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.Pass
}

func SliceLengthCapacity(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	values := make([]uint32, 2)
	packetResult := uint32(len(values)*10 + cap(values))
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.Pass
}

func DynamicSliceMake(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 1 {
		return ruraq.Drop
	}

	length := uint32(uint32(pkt[0]))
	values := make([]uint32, length)
	if len(values) == 0 {
		return 0
	}
	return ruraq.Verdict(values[0])
}

func BoundedDynamicByteSlice(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	length := uint8(uint32(pkt[0]))
	if length > 5 {
		packetResult := uint32(0)
		binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
		return ruraq.Pass
	}
	values := make([]uint8, length, 5)
	if len(values) == 0 {
		packetResult := uint32(cap(values))
		binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
		return ruraq.Pass
	}
	values[0] = length
	packetResult := uint32(len(values)*10+cap(values)) + uint32(values[0])
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.Pass
}

func BoundedDynamicMakeSlice(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	length := uint8(uint32(pkt[0]))
	values := make([]uint8, length)
	if len(values) == 0 {
		packetResult := uint32(cap(values))
		binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
		return ruraq.Pass
	}
	values[0] = length
	packetResult := uint32(len(values)*10+cap(values)) + uint32(values[0])
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.Pass
}

func DynamicResliceLowOffset(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 1 {
		return ruraq.Drop
	}

	values := [8]uint8{10, 20, 30, 40, 50, 60, 70, 80}
	low := uint8(uint32(pkt[0]))
	if low > 4 {
		return 0
	}
	view := values[low:8]
	if uint32(len(view)*10+cap(view))+uint32(view[0]) == 0 {
		return ruraq.Drop
	}
	return ruraq.Pass
}

func DynamicMakeSliceReslice(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	length := uint8(uint32(pkt[0]))
	values := make([]uint8, length)
	view := values[:length]
	if len(view) == 0 {
		packetResult := uint32(0)
		binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
		return ruraq.Pass
	}
	view[0] = length
	packetResult := uint32(len(view)+cap(view)) + uint32(view[0])
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.Pass
}

func DynamicMakeSliceResliceFromOne(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	length := uint8(uint32(pkt[0]))
	if length < 2 || length > 5 {
		packetResult := uint32(0)
		binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
		return ruraq.Pass
	}
	values := make([]uint8, length, 5)
	view := values[1:]
	view[0] = length
	packetResult := uint32(len(view)*10+cap(view)) + uint32(values[1])
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.Pass
}

func DynamicAppendNoGrowth(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	length := int(uint32(pkt[0]))
	if length < 0 || length > 4 {
		packetResult := uint32(0)
		binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
		return ruraq.Pass
	}
	values := make([]uint8, length, 5)
	values = append(values, 9)
	if length < len(values) {
		packetResult := uint32(len(values)*10+cap(values)) + uint32(values[length])
		binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
		return ruraq.Pass
	}
	packetResult := uint32(0)
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.Pass
}

func DynamicAppendMayGrow(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 1 {
		return ruraq.Drop
	}

	length := uint8(uint32(pkt[0]))
	values := make([]uint8, length)
	values = append(values, 9)
	return ruraq.Verdict(uint32(len(values)))
}

func SliceDescriptorPhi(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	values := [4]uint8{10, 20, 30, 40}
	var view []uint8
	if uint32(pkt[0]) == 0 {
		view = values[:2]
	} else {
		view = values[:3]
	}
	packetResult := uint32(len(view)*10+cap(view)) + uint32(view[0])
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.Pass
}

func SliceDescriptorDifferentBackingPhi(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 1 {
		return ruraq.Drop
	}

	first := [2]uint8{10, 20}
	second := [2]uint8{30, 40}
	var view []uint8
	if uint32(pkt[0]) == 0 {
		view = first[:]
	} else {
		view = second[:]
	}
	return ruraq.Verdict(uint32(len(view)) + uint32(view[0]))
}

func sliceLengthCapacity(values []uint8, multiplier uint32) uint32 {
	return uint32(len(values))*multiplier + uint32(cap(values))
}

type sliceMetrics struct {
	length uint32
	cap    uint32
}

func sliceMetricsOf(values []uint8, multiplier uint32) sliceMetrics {
	return sliceMetrics{
		length: uint32(len(values)) * multiplier,
		cap:    uint32(cap(values)),
	}
}

func SliceDescriptorSubprogramCall(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	values := [4]uint8{10, 20, 30, 40}
	view := values[1:3]
	packetResult := sliceLengthCapacity(view, 10) + uint32(view[0])
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.Pass
}

func SliceDescriptorAggregateResultCall(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	values := [4]uint8{10, 20, 30, 40}
	view := values[1:3]
	metrics := sliceMetricsOf(view, 10)
	packetResult := metrics.length + metrics.cap + uint32(view[0])
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.Pass
}

func SliceDescriptorDynamicSubprogramCall(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	length := uint8(uint32(pkt[0]))
	if length > 4 {
		packetResult := uint32(0)
		binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
		return ruraq.Pass
	}
	values := make([]uint8, length, 5)
	if len(values) == 0 {
		packetResult := sliceLengthCapacity(values, 10)
		binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
		return ruraq.Pass
	}
	values[0] = length
	packetResult := sliceLengthCapacity(values, 10) + uint32(values[0])
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.Pass
}

func sliceIndex(values []uint8) uint32 {
	return uint32(values[0])
}

func SliceIndexSubprogramCall(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	values := [4]uint8{10, 20, 30, 40}
	result := sliceIndex(values[:])
	binary.LittleEndian.PutUint32(pkt[0:4], result)
	if result == 10 {
		return ruraq.Pass
	}
	return ruraq.Drop
}

func DynamicMakeSliceRange(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	length := uint8(uint32(pkt[0]))
	values := make([]uint8, length)
	var total uint32
	for index, value := range values {
		total += uint32(index) + uint32(value)
	}
	packetResult := total
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.Pass
}

func DynamicSliceIndexWithoutLengthProof(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 1 {
		return ruraq.Drop
	}

	length := uint8(uint32(pkt[0]))
	values := make([]uint8, length)
	return ruraq.Verdict(uint32(values[0]))
}

func DynamicSliceMakePossiblyNegative(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 1 {
		return ruraq.Drop
	}

	length := int8(uint8(uint32(pkt[0])))
	values := make([]uint8, length)
	if len(values) == 0 {
		return ruraq.Drop
	}
	return ruraq.Pass
}

func DynamicSliceMakeLengthExceedsCapacity(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 1 {
		return ruraq.Drop
	}

	length := uint8(uint32(pkt[0]))
	values := make([]uint8, length, 0)
	pkt[0] = uint8(len(values))
	return ruraq.Pass
}

func SliceAppendNoGrowth(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	values := make([]uint32, 1, 2)
	values[0] = 3
	values = append(values, 5)
	packetResult := uint32(len(values)*10+cap(values)) + values[0] + values[1]
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.Pass
}

func SliceAppendOverlap(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	values := [4]uint32{2, 3, 5, 7}
	destination := values[:1:4]
	source := values[:2]
	destination = append(destination, source...)
	packetResult := values[0]*100 + values[1]*10 + values[2] + uint32(len(destination))
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.Pass
}

func SliceAppendFromOtherBacking(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	values := make([]uint32, 1, 3)
	values[0] = 2
	source := [2]uint32{3, 5}
	values = append(values, source[:]...)
	packetResult := values[0]*100 + values[1]*10 + values[2] + uint32(len(values))
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.Pass
}

const (
	byteSpectrum0 = "\x00\x01\x02\x03\x04\x05\x06\x07\x08\x09\x0a\x0b\x0c\x0d\x0e\x0f\x10\x11\x12\x13\x14\x15\x16\x17\x18\x19\x1a\x1b\x1c\x1d\x1e\x1f\x20\x21\x22\x23\x24\x25\x26\x27\x28\x29\x2a\x2b\x2c\x2d\x2e\x2f\x30\x31\x32\x33\x34\x35\x36\x37\x38\x39\x3a\x3b\x3c\x3d\x3e\x3f"
	byteSpectrum1 = "\x40\x41\x42\x43\x44\x45\x46\x47\x48\x49\x4a\x4b\x4c\x4d\x4e\x4f\x50\x51\x52\x53\x54\x55\x56\x57\x58\x59\x5a\x5b\x5c\x5d\x5e\x5f\x60\x61\x62\x63\x64\x65\x66\x67\x68\x69\x6a\x6b\x6c\x6d\x6e\x6f\x70\x71\x72\x73\x74\x75\x76\x77\x78\x79\x7a\x7b\x7c\x7d\x7e\x7f"
	byteSpectrum2 = "\x80\x81\x82\x83\x84\x85\x86\x87\x88\x89\x8a\x8b\x8c\x8d\x8e\x8f\x90\x91\x92\x93\x94\x95\x96\x97\x98\x99\x9a\x9b\x9c\x9d\x9e\x9f\xa0\xa1\xa2\xa3\xa4\xa5\xa6\xa7\xa8\xa9\xaa\xab\xac\xad\xae\xaf\xb0\xb1\xb2\xb3\xb4\xb5\xb6\xb7\xb8\xb9\xba\xbb\xbc\xbd\xbe\xbf"
	byteSpectrum3 = "\xc0\xc1\xc2\xc3\xc4\xc5\xc6\xc7\xc8\xc9\xca\xcb\xcc\xcd\xce\xcf\xd0\xd1\xd2\xd3\xd4\xd5\xd6\xd7\xd8\xd9\xda\xdb\xdc\xdd\xde\xdf\xe0\xe1\xe2\xe3\xe4\xe5\xe6\xe7\xe8\xe9\xea\xeb\xec\xed\xee\xef\xf0\xf1\xf2\xf3\xf4\xf5\xf6\xf7\xf8\xf9\xfa\xfb\xfc\xfd\xfe\xff"
)

func stringByteDigest(value string) uint32 {
	hash := uint32(2166136261)
	for index := 0; index < len(value); index++ {
		hash ^= uint32(value[index])
		hash *= 16777619
	}
	return hash
}

func stringBoundary32Fingerprint(value string) uint32 {
	fingerprint := uint32(len(value))
	if len(value) > 31 {
		fingerprint = fingerprint*33 + uint32(value[31])
	}
	return fingerprint
}

func stringBoundary64Fingerprint(value string) uint32 {
	fingerprint := uint32(len(value))
	if len(value) > 31 {
		fingerprint = fingerprint*33 + uint32(value[31])
	}
	if len(value) > 32 {
		fingerprint = fingerprint*33 + uint32(value[32])
	}
	if len(value) > 63 {
		fingerprint = fingerprint*33 + uint32(value[63])
	}
	return fingerprint
}

func stringBoundary128Fingerprint(value string) uint32 {
	fingerprint := uint32(len(value))
	if len(value) > 31 {
		fingerprint = fingerprint*33 + uint32(value[31])
	}
	if len(value) > 32 {
		fingerprint = fingerprint*33 + uint32(value[32])
	}
	if len(value) > 63 {
		fingerprint = fingerprint*33 + uint32(value[63])
	}
	if len(value) > 64 {
		fingerprint = fingerprint*33 + uint32(value[64])
	}
	if len(value) > 127 {
		fingerprint = fingerprint*33 + uint32(value[127])
	}
	return fingerprint
}

func stringIdentity(value string) string {
	return value
}

func StringLiteralLength(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	value := "a\x00é"
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(len(value)))
	return ruraq.Pass
}

func StringBytesConversionCopies(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	bytes := []byte{0x61, 0x00, 0xc3, 0xa9}
	value := string(bytes)
	bytes[0] = 'z'
	result := uint32(value[0])*100 + uint32(len(value))
	binary.LittleEndian.PutUint32(pkt[0:4], result)
	return ruraq.Pass
}

func StringRangeInvalidUTF8(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	value := string([]byte{0x61, 0xff, 0xc3, 0xa9})
	var result uint32
	for index, character := range value {
		result += uint32(index+1) * uint32(character)
	}
	binary.LittleEndian.PutUint32(pkt[0:4], result)
	return ruraq.Pass
}

func StringConcatAndCompare(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	left := "go\x00"
	right := "lang"
	joined := left + right
	var result uint32
	if joined == "go\x00lang" {
		result = uint32(len(joined))
	}
	binary.LittleEndian.PutUint32(pkt[0:4], result)
	return ruraq.Pass
}

func StringIndexAndSlice(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	value := "Aé\x00Z"
	part := value[1:3]
	result := uint32(value[1])<<24 | uint32(value[2])<<16 | uint32(len(part))<<8
	if part == "é" {
		result |= 1
	}
	binary.LittleEndian.PutUint32(pkt[0:4], result)
	return ruraq.Pass
}

func StringRangeUTF8Widths(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	value := "A¢€🌍"
	var result uint32
	for index, character := range value {
		result += uint32(index+1) * uint32(character)
	}
	binary.LittleEndian.PutUint32(pkt[0:4], result)
	return ruraq.Pass
}

func StringRuneToUTF8(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	value := string(rune(0x1f30d))
	bytes := []byte(value)
	result := uint32(bytes[0])<<24 | uint32(bytes[1])<<16 | uint32(bytes[2])<<8 | uint32(bytes[3])
	binary.LittleEndian.PutUint32(pkt[0:4], result)
	return ruraq.Pass
}

func StringInvalidRuneReplacement(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	negative := string(rune(-1))
	tooLarge := string(rune(0x110000))
	var result uint32
	if negative == "�" && tooLarge == "�" && len(negative) == 3 && len(tooLarge) == 3 {
		result = uint32(negative[0])<<24 | uint32(negative[1])<<16 | uint32(negative[2])<<8 | uint32(tooLarge[2])
	}
	binary.LittleEndian.PutUint32(pkt[0:4], result)
	return ruraq.Pass
}

func StringToBytesCopies(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	source := "A\x00é"
	mutable := []byte(source)
	mutable[0] = 'Z'
	result := uint32(0)
	if source[0] == 'A' && mutable[0] == 'Z' && mutable[1] == 0 &&
		mutable[2] == 0xc3 && mutable[3] == 0xa9 {
		result = uint32(len(mutable))*10000 + uint32(source[0])*100 + uint32(mutable[0])
	}
	binary.LittleEndian.PutUint32(pkt[0:4], result)
	return ruraq.Pass
}

func StringCopyFromString(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 12 {
		return ruraq.Drop
	}

	source := "A\x00é"
	destination := [6]byte{0, 0, 0, 0, 0x55, 0x66}
	count := copy(destination[:], source)
	first := uint32(destination[0])<<24 | uint32(destination[1])<<16 |
		uint32(destination[2])<<8 | uint32(destination[3])
	tail := uint32(destination[4])<<8 | uint32(destination[5])
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(count))
	binary.LittleEndian.PutUint32(pkt[4:8], first)
	binary.LittleEndian.PutUint32(pkt[8:12], tail)
	return ruraq.Pass
}

func StringCopyTruncatesToDestination(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	source := "A\x00é"
	destination := [2]byte{0xff, 0xff}
	count := copy(destination[:], source)
	result := uint32(count)<<16 | uint32(destination[0])<<8 | uint32(destination[1])
	binary.LittleEndian.PutUint32(pkt[0:4], result)
	return ruraq.Pass
}

func StringLexicographicMinMax(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	high := "\xff"
	low := "\x00x"
	result := uint32(0)
	if min(high, low) == low && max(high, low) == high {
		result = 1
	}
	binary.LittleEndian.PutUint32(pkt[0:4], result)
	return ruraq.Pass
}

func StringCallAndPhi(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	selected := "left"
	if binary.LittleEndian.Uint32(pkt[4:8]) != 0 {
		selected = "right\x00"
	}
	forwarded := stringIdentity(selected)
	result := uint32(0)
	if len(forwarded) > 3 {
		result = uint32(len(forwarded))<<24 | uint32(forwarded[0])<<16
		if len(forwarded) == 4 {
			result |= uint32(forwarded[3]) << 8
		} else if len(forwarded) > 5 {
			result |= uint32(forwarded[5]) << 8
		}
	}
	if forwarded == selected {
		result |= 1
	}
	binary.LittleEndian.PutUint32(pkt[0:4], result)
	return ruraq.Pass
}

func StringBoundary32(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	var backing [32]byte
	for index := 0; index < len(backing); index++ {
		backing[index] = byte(index*7 + 3)
	}
	value := string(backing[:])
	binary.LittleEndian.PutUint32(pkt[0:4], stringBoundary32Fingerprint(value))
	return ruraq.Pass
}

func StringBoundary64(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	var backing [64]byte
	for index := 0; index < len(backing); index++ {
		backing[index] = byte(index*7 + 3)
	}
	value := string(backing[:])
	binary.LittleEndian.PutUint32(pkt[0:4], stringBoundary64Fingerprint(value))
	return ruraq.Pass
}

func StringBoundary128(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	var backing [128]byte
	for index := 0; index < len(backing); index++ {
		backing[index] = byte(index*7 + 3)
	}
	value := string(backing[:])
	binary.LittleEndian.PutUint32(pkt[0:4], stringBoundary128Fingerprint(value))
	return ruraq.Pass
}

func StringByteSpectrum0(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	binary.LittleEndian.PutUint32(pkt[0:4], stringByteDigest(byteSpectrum0))
	return ruraq.Pass
}

func StringByteSpectrum1(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	binary.LittleEndian.PutUint32(pkt[0:4], stringByteDigest(byteSpectrum1))
	return ruraq.Pass
}

func StringByteSpectrum2(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	binary.LittleEndian.PutUint32(pkt[0:4], stringByteDigest(byteSpectrum2))
	return ruraq.Pass
}

func StringByteSpectrum3(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	binary.LittleEndian.PutUint32(pkt[0:4], stringByteDigest(byteSpectrum3))
	return ruraq.Pass
}

func StringOutOfBoundsIndexRejected(ctx *ruraq.XDP) ruraq.Verdict {
	value := "x"
	return ruraq.Verdict(uint32(value[1]))
}

func StringUnprovenIndexRejected(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	value := "bounded"
	if value[binary.LittleEndian.Uint32(pkt[4:8])] == 0 {
		return ruraq.Drop
	}
	return ruraq.Pass
}

func stringReturnLocalBacking() string {
	backing := [3]byte{'o', 'b', 'p'}
	return string(backing[:])
}

func StringReturnLocalBackingRejected(ctx *ruraq.XDP) ruraq.Verdict {
	if len(stringReturnLocalBacking()) == 0 {
		return ruraq.Drop
	}
	return ruraq.Pass
}

func StaticStringLength(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	text := "λ"
	packetResult := uint32(len(text))
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.Pass
}

func StaticStringComparison(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	var packetResult uint32
	if "a" < "b" {
		packetResult = 1
	}
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.Pass
}

//go:embed slices.go
var EmbedSelfString string

//go:embed slices.go
var EmbedSelfBytes []byte

func FilterEmbed(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 8 {
		return ruraq.Pass
	}
	if len(EmbedSelfBytes) > 16 && pkt[0] == EmbedSelfBytes[0] && EmbedSelfString[0] == '/' && EmbedSelfString[3] == 'S' {
		return ruraq.Drop
	}
	return ruraq.Pass
}

func StringsAndSlicesParity(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 32 {
		return ruraq.Drop
	}
	var buf [16]byte
	copy(buf[:], pkt[:16])
	head := buf[0:4]
	tail := buf[4:16]

	var tag uint32
	if string(head) == "GET " {
		tag = 1
	} else if string(head) == "POST" {
		tag = 2
	} else if string(head) == "HTTP" {
		tag = 3
	}

	var rev [12]byte
	var sum uint32
	for i := 0; i < len(tail); i++ {
		sum += uint32(tail[i]) * uint32(i+1)
		rev[i] = tail[len(tail)-1-i]
	}
	copy(pkt[16:28], rev[:])
	binary.LittleEndian.PutUint32(pkt[28:32], sum^(tag<<24))
	return ruraq.Pass
}

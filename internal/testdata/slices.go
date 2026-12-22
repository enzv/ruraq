// SPDX-License-Identifier: (GPL-2.0-only OR BSD-2-Clause)
// Copyright Authors of Ruraq

package fixtures

import "encoding/binary"
import "ruraq.dev"

func StaticSlice(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	values := make([]uint32, 4)
	values[0] = 3
	values[1] = 5
	packetResult := values[0] + values[1]
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.XDPPass
}

func SliceLiteralAlias(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	values := []uint32{3, 5}
	other := values
	other[0] = 9
	packetResult := values[0] + values[1]
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.XDPPass
}

func SliceRange(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	values := []uint32{3, 5, 7}
	var total uint32
	for index, value := range values {
		total += uint32(index) + value
	}
	packetResult := total
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.XDPPass
}

func SliceReslice(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	values := [4]uint32{2, 3, 5, 7}
	view := values[1:3]
	packetResult := view[0]*10 + view[1]
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.XDPPass
}

func SliceLengthCapacity(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	values := make([]uint32, 2)
	packetResult := uint32(len(values)*10 + cap(values))
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.XDPPass
}

func DynamicSliceMake(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 1 {
		return ruraq.XDPDrop
	}

	length := uint32(uint32(pkt[0]))
	values := make([]uint32, length)
	if len(values) == 0 {
		return 0
	}
	return ruraq.XDPAction(values[0])
}

func BoundedDynamicByteSlice(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	length := uint8(uint32(pkt[0]))
	if length > 5 {
		packetResult := uint32(0)
		binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
		return ruraq.XDPPass
	}
	values := make([]uint8, length, 5)
	if len(values) == 0 {
		packetResult := uint32(cap(values))
		binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
		return ruraq.XDPPass
	}
	values[0] = length
	packetResult := uint32(len(values)*10+cap(values)) + uint32(values[0])
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.XDPPass
}

func BoundedDynamicMakeSlice(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	length := uint8(uint32(pkt[0]))
	values := make([]uint8, length)
	if len(values) == 0 {
		packetResult := uint32(cap(values))
		binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
		return ruraq.XDPPass
	}
	values[0] = length
	packetResult := uint32(len(values)*10+cap(values)) + uint32(values[0])
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.XDPPass
}

func DynamicResliceLowOffset(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 1 {
		return ruraq.XDPDrop
	}

	values := [8]uint8{10, 20, 30, 40, 50, 60, 70, 80}
	low := uint8(uint32(pkt[0]))
	if low > 4 {
		return 0
	}
	view := values[low:8]
	return ruraq.XDPAction(uint32(len(view)*10+cap(view)) + uint32(view[0]))
}

func DynamicMakeSliceReslice(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	length := uint8(uint32(pkt[0]))
	values := make([]uint8, length)
	view := values[:length]
	if len(view) == 0 {
		packetResult := uint32(0)
		binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
		return ruraq.XDPPass
	}
	view[0] = length
	packetResult := uint32(len(view)+cap(view)) + uint32(view[0])
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.XDPPass
}

func DynamicMakeSliceResliceFromOne(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	length := uint8(uint32(pkt[0]))
	if length < 2 || length > 5 {
		packetResult := uint32(0)
		binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
		return ruraq.XDPPass
	}
	values := make([]uint8, length, 5)
	view := values[1:]
	view[0] = length
	packetResult := uint32(len(view)*10+cap(view)) + uint32(values[1])
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.XDPPass
}

func DynamicAppendNoGrowth(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	length := int(uint32(pkt[0]))
	if length < 0 || length > 4 {
		packetResult := uint32(0)
		binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
		return ruraq.XDPPass
	}
	values := make([]uint8, length, 5)
	values = append(values, 9)
	if length < len(values) {
		packetResult := uint32(len(values)*10+cap(values)) + uint32(values[length])
		binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
		return ruraq.XDPPass
	}
	packetResult := uint32(0)
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.XDPPass
}

func DynamicAppendMayGrow(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 1 {
		return ruraq.XDPDrop
	}

	length := uint8(uint32(pkt[0]))
	values := make([]uint8, length)
	values = append(values, 9)
	return ruraq.XDPAction(uint32(len(values)))
}

func SliceDescriptorPhi(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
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
	return ruraq.XDPPass
}

func SliceDescriptorDifferentBackingPhi(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 1 {
		return ruraq.XDPDrop
	}

	first := [2]uint8{10, 20}
	second := [2]uint8{30, 40}
	var view []uint8
	if uint32(pkt[0]) == 0 {
		view = first[:]
	} else {
		view = second[:]
	}
	return ruraq.XDPAction(uint32(len(view)) + uint32(view[0]))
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

func SliceDescriptorSubprogramCall(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	values := [4]uint8{10, 20, 30, 40}
	view := values[1:3]
	packetResult := sliceLengthCapacity(view, 10) + uint32(view[0])
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.XDPPass
}

func SliceDescriptorAggregateResultCall(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	values := [4]uint8{10, 20, 30, 40}
	view := values[1:3]
	metrics := sliceMetricsOf(view, 10)
	packetResult := metrics.length + metrics.cap + uint32(view[0])
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.XDPPass
}

func SliceDescriptorDynamicSubprogramCall(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	length := uint8(uint32(pkt[0]))
	if length > 4 {
		packetResult := uint32(0)
		binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
		return ruraq.XDPPass
	}
	values := make([]uint8, length, 5)
	if len(values) == 0 {
		packetResult := sliceLengthCapacity(values, 10)
		binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
		return ruraq.XDPPass
	}
	values[0] = length
	packetResult := sliceLengthCapacity(values, 10) + uint32(values[0])
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.XDPPass
}

func sliceIndex(values []uint8) uint32 {
	return uint32(values[0])
}

func SliceIndexSubprogramCall(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	values := [4]uint8{10, 20, 30, 40}
	result := sliceIndex(values[:])
	binary.LittleEndian.PutUint32(pkt[0:4], result)
	if result == 10 {
		return ruraq.XDPPass
	}
	return ruraq.XDPDrop
}

func DynamicMakeSliceRange(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	length := uint8(uint32(pkt[0]))
	values := make([]uint8, length)
	var total uint32
	for index, value := range values {
		total += uint32(index) + uint32(value)
	}
	packetResult := total
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.XDPPass
}

func DynamicSliceIndexWithoutLengthProof(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 1 {
		return ruraq.XDPDrop
	}

	length := uint8(uint32(pkt[0]))
	values := make([]uint8, length)
	return ruraq.XDPAction(uint32(values[0]))
}

func DynamicSliceMakePossiblyNegative(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 1 {
		return ruraq.XDPDrop
	}

	length := int8(uint8(uint32(pkt[0])))
	values := make([]uint8, length)
	return ruraq.XDPAction(uint32(len(values)))
}

func DynamicSliceMakeLengthExceedsCapacity(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 1 {
		return ruraq.XDPDrop
	}

	length := uint8(uint32(pkt[0]))
	values := make([]uint8, length, 0)
	return ruraq.XDPAction(uint32(len(values)))
}

func SliceAppendNoGrowth(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	values := make([]uint32, 1, 2)
	values[0] = 3
	values = append(values, 5)
	packetResult := uint32(len(values)*10+cap(values)) + values[0] + values[1]
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.XDPPass
}

func SliceAppendOverlap(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	values := [4]uint32{2, 3, 5, 7}
	destination := values[:1:4]
	source := values[:2]
	destination = append(destination, source...)
	packetResult := values[0]*100 + values[1]*10 + values[2] + uint32(len(destination))
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.XDPPass
}

func SliceAppendFromOtherBacking(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	values := make([]uint32, 1, 3)
	values[0] = 2
	source := [2]uint32{3, 5}
	values = append(values, source[:]...)
	packetResult := values[0]*100 + values[1]*10 + values[2] + uint32(len(values))
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.XDPPass
}

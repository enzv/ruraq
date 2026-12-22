// SPDX-License-Identifier: (GPL-2.0-only OR BSD-2-Clause)
// Copyright Authors of Ruraq

package fixtures

import "encoding/binary"
import "ruraq.dev"

type builtinRecord struct {
	Value uint32
	Kind  uint16
}

func CopyOverlappingRight(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 20 {
		return ruraq.XDPDrop
	}

	values := [4]uint32{1, 2, 3, 4}
	copied := copy(values[1:], values[:3])
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(copied))
	binary.LittleEndian.PutUint32(pkt[4:8], values[0])
	binary.LittleEndian.PutUint32(pkt[8:12], values[1])
	binary.LittleEndian.PutUint32(pkt[12:16], values[2])
	binary.LittleEndian.PutUint32(pkt[16:20], values[3])
	return ruraq.XDPPass
}

func CopyOverlappingLeft(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 20 {
		return ruraq.XDPDrop
	}

	values := [4]uint32{1, 2, 3, 4}
	copied := copy(values[:3], values[1:])
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(copied))
	binary.LittleEndian.PutUint32(pkt[4:8], values[0])
	binary.LittleEndian.PutUint32(pkt[8:12], values[1])
	binary.LittleEndian.PutUint32(pkt[12:16], values[2])
	binary.LittleEndian.PutUint32(pkt[16:20], values[3])
	return ruraq.XDPPass
}

func CopyOverlapAllRanges(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 56 {
		return ruraq.XDPDrop
	}

	arrayLength := binary.LittleEndian.Uint32(pkt[0:4])
	destinationStart := binary.LittleEndian.Uint32(pkt[4:8])
	destinationEnd := binary.LittleEndian.Uint32(pkt[8:12])
	sourceStart := binary.LittleEndian.Uint32(pkt[12:16])
	sourceEnd := binary.LittleEndian.Uint32(pkt[16:20])
	if arrayLength > 8 || destinationStart > destinationEnd || destinationEnd > arrayLength ||
		sourceStart > sourceEnd || sourceEnd > arrayLength {
		return ruraq.XDPDrop
	}

	values := [8]uint32{3, 20, 37, 54, 71, 88, 105, 122}
	backing := values[:arrayLength]
	copied := copy(
		backing[destinationStart:destinationEnd],
		backing[sourceStart:sourceEnd],
	)
	binary.LittleEndian.PutUint32(pkt[20:24], uint32(copied))
	binary.LittleEndian.PutUint32(pkt[24:28], values[0])
	binary.LittleEndian.PutUint32(pkt[28:32], values[1])
	binary.LittleEndian.PutUint32(pkt[32:36], values[2])
	binary.LittleEndian.PutUint32(pkt[36:40], values[3])
	binary.LittleEndian.PutUint32(pkt[40:44], values[4])
	binary.LittleEndian.PutUint32(pkt[44:48], values[5])
	binary.LittleEndian.PutUint32(pkt[48:52], values[6])
	binary.LittleEndian.PutUint32(pkt[52:56], values[7])
	return ruraq.XDPPass
}

func CopyBoundedDynamicLength(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 12 {
		return ruraq.XDPDrop
	}

	length := uint32(pkt[0])
	if length > 3 {
		return ruraq.XDPDrop
	}
	destination := make([]uint32, length, 3)
	source := []uint32{11, 22, 33}
	copied := copy(destination, source)
	var first, second uint32
	if length > 0 {
		first = destination[0]
	}
	if length > 1 {
		second = destination[1]
	}
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(copied))
	binary.LittleEndian.PutUint32(pkt[4:8], first)
	binary.LittleEndian.PutUint32(pkt[8:12], second)
	return ruraq.XDPPass
}

func CopyAggregateElements(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 20 {
		return ruraq.XDPDrop
	}

	source := [2]builtinRecord{{Value: 0x12345678, Kind: 0x3456}, {Value: 0xabcdef01, Kind: 0x2345}}
	destination := [2]builtinRecord{}
	copied := copy(destination[:], source[:])
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(copied))
	binary.LittleEndian.PutUint32(pkt[4:8], destination[0].Value)
	binary.LittleEndian.PutUint32(pkt[8:12], uint32(destination[0].Kind))
	binary.LittleEndian.PutUint32(pkt[12:16], destination[1].Value)
	binary.LittleEndian.PutUint32(pkt[16:20], uint32(destination[1].Kind))
	return ruraq.XDPPass
}

func CopyZeroSizedElements(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	destination := [3]struct{}{}
	source := [2]struct{}{}
	copied := copy(destination[:], source[:])
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(copied))
	return ruraq.XDPPass
}

func CopyNilSource(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 12 {
		return ruraq.XDPDrop
	}

	var source []uint32
	destination := [2]uint32{7, 11}
	copied := copy(destination[:], source)
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(copied))
	binary.LittleEndian.PutUint32(pkt[4:8], destination[0])
	binary.LittleEndian.PutUint32(pkt[8:12], destination[1])
	return ruraq.XDPPass
}

func CopyNilDestination(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	var destination []uint32
	source := [2]uint32{7, 11}
	copied := copy(destination, source[:])
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(copied))
	return ruraq.XDPPass
}

func CopyBothNil(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	var destination, source []uint32
	copied := copy(destination, source)
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(copied))
	return ruraq.XDPPass
}

func ClearNilMapNoop(ctx *ruraq.XDP) ruraq.XDPAction {
	clear(map[uint32]uint32(nil))
	return ruraq.XDPPass
}

func ClearOnlySliceLength(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 16 {
		return ruraq.XDPDrop
	}

	values := [4]uint32{11, 22, 33, 44}
	clear(values[:2])
	binary.LittleEndian.PutUint32(pkt[0:4], values[0])
	binary.LittleEndian.PutUint32(pkt[4:8], values[1])
	binary.LittleEndian.PutUint32(pkt[8:12], values[2])
	binary.LittleEndian.PutUint32(pkt[12:16], values[3])
	return ruraq.XDPPass
}

func ClearBoundedDynamicLength(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 20 {
		return ruraq.XDPDrop
	}

	length := uint32(pkt[0])
	if length > 4 {
		return ruraq.XDPDrop
	}
	values := [4]uint32{11, 22, 33, 44}
	clear(values[:length])
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(length))
	binary.LittleEndian.PutUint32(pkt[4:8], values[0])
	binary.LittleEndian.PutUint32(pkt[8:12], values[1])
	binary.LittleEndian.PutUint32(pkt[12:16], values[2])
	binary.LittleEndian.PutUint32(pkt[16:20], values[3])
	return ruraq.XDPPass
}

func ClearAggregateElements(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 16 {
		return ruraq.XDPDrop
	}

	values := [2]builtinRecord{{Value: 0x12345678, Kind: 0x3456}, {Value: 0xabcdef01, Kind: 0x2345}}
	clear(values[:1])
	binary.LittleEndian.PutUint32(pkt[0:4], values[0].Value)
	binary.LittleEndian.PutUint32(pkt[4:8], uint32(values[0].Kind))
	binary.LittleEndian.PutUint32(pkt[8:12], values[1].Value)
	binary.LittleEndian.PutUint32(pkt[12:16], uint32(values[1].Kind))
	return ruraq.XDPPass
}

type signedScore int32

func MinSignedValues(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 16 {
		return ruraq.XDPDrop
	}

	first := int32(binary.LittleEndian.Uint32(pkt[0:4]))
	second := int32(binary.LittleEndian.Uint32(pkt[4:8]))
	third := int32(binary.LittleEndian.Uint32(pkt[8:12]))
	result := min(first, second, third)
	binary.LittleEndian.PutUint32(pkt[12:16], uint32(result))
	return ruraq.XDPPass
}

func MaxSignedValues(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 16 {
		return ruraq.XDPDrop
	}

	first := int32(binary.LittleEndian.Uint32(pkt[0:4]))
	second := int32(binary.LittleEndian.Uint32(pkt[4:8]))
	third := int32(binary.LittleEndian.Uint32(pkt[8:12]))
	result := max(first, second, third)
	binary.LittleEndian.PutUint32(pkt[12:16], uint32(result))
	return ruraq.XDPPass
}

func MinUnsignedValues(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 16 {
		return ruraq.XDPDrop
	}

	first := binary.LittleEndian.Uint32(pkt[0:4])
	second := binary.LittleEndian.Uint32(pkt[4:8])
	third := binary.LittleEndian.Uint32(pkt[8:12])
	result := min(first, second, third)
	binary.LittleEndian.PutUint32(pkt[12:16], result)
	return ruraq.XDPPass
}

func MaxUnsignedValues(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 16 {
		return ruraq.XDPDrop
	}

	first := binary.LittleEndian.Uint32(pkt[0:4])
	second := binary.LittleEndian.Uint32(pkt[4:8])
	third := binary.LittleEndian.Uint32(pkt[8:12])
	result := max(first, second, third)
	binary.LittleEndian.PutUint32(pkt[12:16], result)
	return ruraq.XDPPass
}

func MinNamedSignedValue(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 12 {
		return ruraq.XDPDrop
	}

	first := signedScore(int32(binary.LittleEndian.Uint32(pkt[0:4])))
	second := signedScore(int32(binary.LittleEndian.Uint32(pkt[4:8])))
	result := min(first, second)
	binary.LittleEndian.PutUint32(pkt[8:12], uint32(result))
	return ruraq.XDPPass
}

func MaxSingleValue(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.XDPDrop
	}

	value := binary.LittleEndian.Uint32(pkt[0:4])
	result := max(value)
	binary.LittleEndian.PutUint32(pkt[4:8], result)
	return ruraq.XDPPass
}

func MinArgumentsEvaluatedOnceInOrder(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	sequence := uint32(0)
	record := func(tag uint32) uint32 {
		sequence = sequence*10 + tag
		return sequence
	}
	result := max(record(1), record(2), record(3))
	binary.LittleEndian.PutUint32(pkt[0:4], result)
	return ruraq.XDPPass
}

func StaticMinMixedConstants(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	result := min(int32(5), 2, int32(-3))
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(result))
	return ruraq.XDPPass
}

func StaticMaxIotaConstants(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	const (
		first = iota
		second
		third
	)
	const result = max(first, second, third)
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(result))
	return ruraq.XDPPass
}

type initializedRecord struct {
	Count  uint32
	Detail struct {
		Kind  uint8
		Flags [2]uint16
	}
}

func NewScalarZero(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	value := new(uint32)
	binary.LittleEndian.PutUint32(pkt[0:4], *value)
	return ruraq.XDPPass
}

func NewScalarAliasMutation(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.XDPDrop
	}

	original := new(uint32)
	alias := original
	*alias = binary.LittleEndian.Uint32(pkt[0:4])
	result := *original + *alias
	binary.LittleEndian.PutUint32(pkt[4:8], result)
	return ruraq.XDPPass
}

func NewAggregateZero(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	record := new(initializedRecord)
	result := record.Count + uint32(record.Detail.Kind) +
		uint32(record.Detail.Flags[0]) + uint32(record.Detail.Flags[1])
	binary.LittleEndian.PutUint32(pkt[0:4], result)
	return ruraq.XDPPass
}

func NewArrayIndex(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.XDPDrop
	}

	values := new([3]uint32)
	values[2] = binary.LittleEndian.Uint32(pkt[0:4])
	result := values[0] + values[1] + values[2]
	binary.LittleEndian.PutUint32(pkt[4:8], result)
	return ruraq.XDPPass
}

func NewExpressionSnapshot(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.XDPDrop
	}

	seed := binary.LittleEndian.Uint32(pkt[0:4])
	value := new(seed + 1)
	seed = 0
	*value += 5
	binary.LittleEndian.PutUint32(pkt[4:8], *value)
	return ruraq.XDPPass
}

func NewAggregateExpressionSnapshot(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.XDPDrop
	}

	seed := binary.LittleEndian.Uint32(pkt[0:4])
	record := new(initializedRecord{
		Count: seed,
		Detail: struct {
			Kind  uint8
			Flags [2]uint16
		}{
			Kind:  uint8(seed),
			Flags: [2]uint16{uint16(seed + 1), uint16(seed + 2)},
		},
	})
	seed = 0
	record.Detail.Flags[1]++
	result := record.Count + uint32(record.Detail.Kind) +
		uint32(record.Detail.Flags[0]) + uint32(record.Detail.Flags[1])
	binary.LittleEndian.PutUint32(pkt[4:8], result)
	return ruraq.XDPPass
}

//go:noinline
func newExpressionValue(evaluations *uint32, seed uint32) uint32 {
	(*evaluations)++
	return seed + *evaluations
}

func NewExpressionEvaluatedOnce(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.XDPDrop
	}

	seed := binary.LittleEndian.Uint32(pkt[0:4])
	var evaluations uint32
	value := new(newExpressionValue(&evaluations, seed))
	seed = 0
	*value += 5
	result := *value + evaluations*100
	binary.LittleEndian.PutUint32(pkt[4:8], result)
	return ruraq.XDPPass
}

func NewPointerArgumentNilUnsupported(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	return ruraq.XDPAction(newExpressionValue(nil, binary.LittleEndian.Uint32(pkt[0:4])))
}

func NewLoopAllocationReset(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	var sum uint32
	for index := range 3 {
		value := new(uint32)
		*value = uint32(index) + 1
		sum += *value
	}
	binary.LittleEndian.PutUint32(pkt[0:4], sum)
	return ruraq.XDPPass
}

func returnNewScalar() *uint32 {
	return new(uint32)
}

func NewEscapingPointerUnsupported(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	value := returnNewScalar()
	binary.LittleEndian.PutUint32(pkt[0:4], *value)
	return ruraq.XDPPass
}

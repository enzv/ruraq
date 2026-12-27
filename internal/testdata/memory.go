// SPDX-License-Identifier: (GPL-2.0-only OR BSD-2-Clause)
// Copyright Authors of Ruraq

package fixtures

import (
	"encoding/binary"
	"io"
	"ruraq.dev"
	syncatomic "sync/atomic"
	"syscall"
	"unsafe"
)

type builtinRecord struct {
	Value uint32
	Kind  uint16
}

func CopyOverlappingRight(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 20 {
		return ruraq.Drop
	}

	values := [4]uint32{1, 2, 3, 4}
	copied := copy(values[1:], values[:3])
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(copied))
	binary.LittleEndian.PutUint32(pkt[4:8], values[0])
	binary.LittleEndian.PutUint32(pkt[8:12], values[1])
	binary.LittleEndian.PutUint32(pkt[12:16], values[2])
	binary.LittleEndian.PutUint32(pkt[16:20], values[3])
	return ruraq.Pass
}

func CopyOverlappingLeft(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 20 {
		return ruraq.Drop
	}

	values := [4]uint32{1, 2, 3, 4}
	copied := copy(values[:3], values[1:])
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(copied))
	binary.LittleEndian.PutUint32(pkt[4:8], values[0])
	binary.LittleEndian.PutUint32(pkt[8:12], values[1])
	binary.LittleEndian.PutUint32(pkt[12:16], values[2])
	binary.LittleEndian.PutUint32(pkt[16:20], values[3])
	return ruraq.Pass
}

func CopyOverlapAllRanges(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 56 {
		return ruraq.Drop
	}

	arrayLength := binary.LittleEndian.Uint32(pkt[0:4])
	destinationStart := binary.LittleEndian.Uint32(pkt[4:8])
	destinationEnd := binary.LittleEndian.Uint32(pkt[8:12])
	sourceStart := binary.LittleEndian.Uint32(pkt[12:16])
	sourceEnd := binary.LittleEndian.Uint32(pkt[16:20])
	if arrayLength > 8 || destinationStart > destinationEnd || destinationEnd > arrayLength ||
		sourceStart > sourceEnd || sourceEnd > arrayLength {
		return ruraq.Drop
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
	return ruraq.Pass
}

func CopyBoundedDynamicLength(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 12 {
		return ruraq.Drop
	}

	length := uint32(pkt[0])
	if length > 3 {
		return ruraq.Drop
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
	return ruraq.Pass
}

func CopyAggregateElements(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 20 {
		return ruraq.Drop
	}

	source := [2]builtinRecord{{Value: 0x12345678, Kind: 0x3456}, {Value: 0xabcdef01, Kind: 0x2345}}
	destination := [2]builtinRecord{}
	copied := copy(destination[:], source[:])
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(copied))
	binary.LittleEndian.PutUint32(pkt[4:8], destination[0].Value)
	binary.LittleEndian.PutUint32(pkt[8:12], uint32(destination[0].Kind))
	binary.LittleEndian.PutUint32(pkt[12:16], destination[1].Value)
	binary.LittleEndian.PutUint32(pkt[16:20], uint32(destination[1].Kind))
	return ruraq.Pass
}

func CopyZeroSizedElements(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	destination := [3]struct{}{}
	source := [2]struct{}{}
	copied := copy(destination[:], source[:])
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(copied))
	return ruraq.Pass
}

func CopyNilSource(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 12 {
		return ruraq.Drop
	}

	var source []uint32
	destination := [2]uint32{7, 11}
	copied := copy(destination[:], source)
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(copied))
	binary.LittleEndian.PutUint32(pkt[4:8], destination[0])
	binary.LittleEndian.PutUint32(pkt[8:12], destination[1])
	return ruraq.Pass
}

func CopyNilDestination(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	var destination []uint32
	source := [2]uint32{7, 11}
	copied := copy(destination, source[:])
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(copied))
	return ruraq.Pass
}

func CopyBothNil(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	var destination, source []uint32
	copied := copy(destination, source)
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(copied))
	return ruraq.Pass
}

func ClearNilMapNoop(ctx *ruraq.XDP) ruraq.Verdict {
	clear(map[uint32]uint32(nil))
	return ruraq.Pass
}

func ClearOnlySliceLength(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 16 {
		return ruraq.Drop
	}

	values := [4]uint32{11, 22, 33, 44}
	clear(values[:2])
	binary.LittleEndian.PutUint32(pkt[0:4], values[0])
	binary.LittleEndian.PutUint32(pkt[4:8], values[1])
	binary.LittleEndian.PutUint32(pkt[8:12], values[2])
	binary.LittleEndian.PutUint32(pkt[12:16], values[3])
	return ruraq.Pass
}

func ClearBoundedDynamicLength(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 20 {
		return ruraq.Drop
	}

	length := uint32(pkt[0])
	if length > 4 {
		return ruraq.Drop
	}
	values := [4]uint32{11, 22, 33, 44}
	clear(values[:length])
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(length))
	binary.LittleEndian.PutUint32(pkt[4:8], values[0])
	binary.LittleEndian.PutUint32(pkt[8:12], values[1])
	binary.LittleEndian.PutUint32(pkt[12:16], values[2])
	binary.LittleEndian.PutUint32(pkt[16:20], values[3])
	return ruraq.Pass
}

func ClearAggregateElements(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 16 {
		return ruraq.Drop
	}

	values := [2]builtinRecord{{Value: 0x12345678, Kind: 0x3456}, {Value: 0xabcdef01, Kind: 0x2345}}
	clear(values[:1])
	binary.LittleEndian.PutUint32(pkt[0:4], values[0].Value)
	binary.LittleEndian.PutUint32(pkt[4:8], uint32(values[0].Kind))
	binary.LittleEndian.PutUint32(pkt[8:12], values[1].Value)
	binary.LittleEndian.PutUint32(pkt[12:16], uint32(values[1].Kind))
	return ruraq.Pass
}

type signedScore int32

func MinSignedValues(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 16 {
		return ruraq.Drop
	}

	first := int32(binary.LittleEndian.Uint32(pkt[0:4]))
	second := int32(binary.LittleEndian.Uint32(pkt[4:8]))
	third := int32(binary.LittleEndian.Uint32(pkt[8:12]))
	result := min(first, second, third)
	binary.LittleEndian.PutUint32(pkt[12:16], uint32(result))
	return ruraq.Pass
}

func MaxSignedValues(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 16 {
		return ruraq.Drop
	}

	first := int32(binary.LittleEndian.Uint32(pkt[0:4]))
	second := int32(binary.LittleEndian.Uint32(pkt[4:8]))
	third := int32(binary.LittleEndian.Uint32(pkt[8:12]))
	result := max(first, second, third)
	binary.LittleEndian.PutUint32(pkt[12:16], uint32(result))
	return ruraq.Pass
}

func MinUnsignedValues(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 16 {
		return ruraq.Drop
	}

	first := binary.LittleEndian.Uint32(pkt[0:4])
	second := binary.LittleEndian.Uint32(pkt[4:8])
	third := binary.LittleEndian.Uint32(pkt[8:12])
	result := min(first, second, third)
	binary.LittleEndian.PutUint32(pkt[12:16], result)
	return ruraq.Pass
}

func MaxUnsignedValues(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 16 {
		return ruraq.Drop
	}

	first := binary.LittleEndian.Uint32(pkt[0:4])
	second := binary.LittleEndian.Uint32(pkt[4:8])
	third := binary.LittleEndian.Uint32(pkt[8:12])
	result := max(first, second, third)
	binary.LittleEndian.PutUint32(pkt[12:16], result)
	return ruraq.Pass
}

func MinNamedSignedValue(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 12 {
		return ruraq.Drop
	}

	first := signedScore(int32(binary.LittleEndian.Uint32(pkt[0:4])))
	second := signedScore(int32(binary.LittleEndian.Uint32(pkt[4:8])))
	result := min(first, second)
	binary.LittleEndian.PutUint32(pkt[8:12], uint32(result))
	return ruraq.Pass
}

func MaxSingleValue(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	value := binary.LittleEndian.Uint32(pkt[0:4])
	result := max(value)
	binary.LittleEndian.PutUint32(pkt[4:8], result)
	return ruraq.Pass
}

func MinArgumentsEvaluatedOnceInOrder(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	sequence := uint32(0)
	record := func(tag uint32) uint32 {
		sequence = sequence*10 + tag
		return sequence
	}
	result := max(record(1), record(2), record(3))
	binary.LittleEndian.PutUint32(pkt[0:4], result)
	return ruraq.Pass
}

func StaticMinMixedConstants(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	result := min(int32(5), 2, int32(-3))
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(result))
	return ruraq.Pass
}

func StaticMaxIotaConstants(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	const (
		first = iota
		second
		third
	)
	const result = max(first, second, third)
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(result))
	return ruraq.Pass
}

type initializedRecord struct {
	Count  uint32
	Detail struct {
		Kind  uint8
		Flags [2]uint16
	}
}

func NewScalarZero(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	value := new(uint32)
	binary.LittleEndian.PutUint32(pkt[0:4], *value)
	return ruraq.Pass
}

func NewScalarAliasMutation(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	original := new(uint32)
	alias := original
	*alias = binary.LittleEndian.Uint32(pkt[0:4])
	result := *original + *alias
	binary.LittleEndian.PutUint32(pkt[4:8], result)
	return ruraq.Pass
}

func NewAggregateZero(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	record := new(initializedRecord)
	result := record.Count + uint32(record.Detail.Kind) +
		uint32(record.Detail.Flags[0]) + uint32(record.Detail.Flags[1])
	binary.LittleEndian.PutUint32(pkt[0:4], result)
	return ruraq.Pass
}

func NewArrayIndex(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	values := new([3]uint32)
	values[2] = binary.LittleEndian.Uint32(pkt[0:4])
	result := values[0] + values[1] + values[2]
	binary.LittleEndian.PutUint32(pkt[4:8], result)
	return ruraq.Pass
}

func NewExpressionSnapshot(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	seed := binary.LittleEndian.Uint32(pkt[0:4])
	value := new(seed + 1)
	seed = 0
	*value += 5
	binary.LittleEndian.PutUint32(pkt[4:8], *value)
	return ruraq.Pass
}

func NewAggregateExpressionSnapshot(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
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
	return ruraq.Pass
}

//go:noinline
func newExpressionValue(evaluations *uint32, seed uint32) uint32 {
	(*evaluations)++
	return seed + *evaluations
}

func NewExpressionEvaluatedOnce(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	seed := binary.LittleEndian.Uint32(pkt[0:4])
	var evaluations uint32
	value := new(newExpressionValue(&evaluations, seed))
	seed = 0
	*value += 5
	result := *value + evaluations*100
	binary.LittleEndian.PutUint32(pkt[4:8], result)
	return ruraq.Pass
}

func NewPointerArgumentNilUnsupported(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	return ruraq.Verdict(newExpressionValue(nil, binary.LittleEndian.Uint32(pkt[0:4])))
}

func NewLoopAllocationReset(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	var sum uint32
	for index := range 3 {
		value := new(uint32)
		*value = uint32(index) + 1
		sum += *value
	}
	binary.LittleEndian.PutUint32(pkt[0:4], sum)
	return ruraq.Pass
}

func returnNewScalar() *uint32 {
	return new(uint32)
}

func NewEscapingPointerUnsupported(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	value := returnNewScalar()
	binary.LittleEndian.PutUint32(pkt[0:4], *value)
	return ruraq.Pass
}

type ScratchpadLargeEvent struct {
	Payload [1024]byte
	Value   uint64
}

var scratchpadEscapeSink *ScratchpadLargeEvent

func scratchpadEventValue(event *ScratchpadLargeEvent) uint64 {
	return event.Value
}

func LargeLocalScratchpad(ctx *ruraq.XDP) ruraq.Verdict {
	event := new(ScratchpadLargeEvent)
	event.Payload[0] = 7
	event.Value = 9
	pkt := ctx.Bytes()
	if len(pkt) < 1 {
		return ruraq.Drop
	}
	pkt[0] = event.Payload[0] + byte(scratchpadEventValue(event))
	return ruraq.Pass
}

func LargeLocalScratchpadGlobalEscape(ctx *ruraq.XDP) ruraq.Verdict {
	event := new(ScratchpadLargeEvent)
	scratchpadEscapeSink = event
	return ruraq.Pass
}

func largeScratchpadReturned() *ScratchpadLargeEvent {
	return new(ScratchpadLargeEvent)
}

func LargeLocalScratchpadReturnEscape(ctx *ruraq.XDP) ruraq.Verdict {
	if largeScratchpadReturned() == nil {
		return ruraq.Drop
	}
	return ruraq.Pass
}

func CombinedLocalScratchpad(ctx *ruraq.XDP) ruraq.Verdict {
	var left [300]byte
	var right [250]byte
	left[0] = 11
	right[0] = 13
	pkt := ctx.Bytes()
	if len(pkt) < 1 {
		return ruraq.Drop
	}
	pkt[0] = left[0] + right[0]
	return ruraq.Pass
}

var (
	DynamicIndexMap = make(map[uint32]*uint32, 8)
	OtherIdxMap     = make(map[uint32]uint32, 8)
)

func updateDynamicIndexMap() {
	v := uint32(1)
	DynamicIndexMap[0] = &v
}

func updateUnrelatedDynamicIndexMap() uint32 {
	OtherIdxMap[0] = 1
	return 1
}

func UnsafeStaleMapValue(ctx *ruraq.Tracepoint) {
	value := DynamicIndexMap[0]
	if value == nil {
		return
	}
	updateDynamicIndexMap()
	HelperOutputs[0] = uint64(*value)
}

func SafeMapValueAfterUnrelatedWrite(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	value := DynamicIndexMap[binary.LittleEndian.Uint32(pkt[4:8])]
	if value == nil {
		return ruraq.Drop
	}
	if updateUnrelatedDynamicIndexMap() != 1 {
		return ruraq.Drop
	}
	binary.LittleEndian.PutUint32(pkt[0:4], *value)
	return ruraq.Pass
}

func effectsClearTail(values []uint32) {
	clear(values[1:])
}

func effectsForwardTail(values []uint32) {
	effectsClearTail(values)
}

func effectsCopyTail(destination, source []uint32) {
	copy(destination[1:], source[:1])
}

func EffectsClearTailEntry(ctx *ruraq.XDP) ruraq.Verdict {
	values := [4]uint32{11, 22, 33, 44}
	effectsForwardTail(values[:])
	if values[0] == 11 && values[1] == 0 && values[2] == 0 && values[3] == 0 {
		return ruraq.Pass
	}
	return ruraq.Drop
}

func CopyThenClearAliasedSlice(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	values := [4]uint32{11, 22, 33, 44}
	effectsCopyTail(values[:], values[:])
	copied := values[1]
	effectsClearTail(values[:])
	if values[0] == 11 && values[1] == 0 && values[2] == 0 && values[3] == 0 {
		binary.LittleEndian.PutUint32(pkt[0:4], copied)

		return ruraq.Pass

	}
	return ruraq.Drop
}

func effectsReadWriteAliases(left, right []uint32) {
	left[0] += right[0]
	right[0] = left[0] + 1
}

func EffectsAliasSameBackingEntry(ctx *ruraq.XDP) ruraq.Verdict {
	values := [2]uint32{4, 0}
	effectsReadWriteAliases(values[:], values[:])
	if values[0] == 9 {
		return ruraq.Pass
	}
	return ruraq.Drop
}

var escapeSink *uint32

func escapeReadOnly(value *uint32) uint32 {
	return *value
}

func escapeLeaf(value *uint32) {
	escapeSink = value
}

func escapeMiddle(value *uint32) {
	escapeLeaf(value)
}

func escapeReturn(value *uint32) *uint32 {
	return value
}

func escapeReturnMiddle(value *uint32) *uint32 {
	return escapeReturn(value)
}

// EscapeNoEscapeEntry passes stack storage through a read-only helper chain.
func EscapeNoEscapeEntry(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	value := uint32(41)
	binary.LittleEndian.PutUint32(pkt[0:4], escapeReadOnly(&value))
	return ruraq.Pass
}

// EscapeTransitiveStoreEntry stores a stack reference through two callees.
func EscapeTransitiveStoreEntry(ctx *ruraq.XDP) ruraq.Verdict {
	value := uint32(41)
	escapeMiddle(&value)
	return 0
}

// EscapeReturnedAliasStoreEntry stores a pointer returned through two callees.
func EscapeReturnedAliasStoreEntry(ctx *ruraq.XDP) ruraq.Verdict {
	value := uint32(41)
	escapeSink = escapeReturnMiddle(&value)
	return 0
}

func irWritePointer(value *uint32) {
	*value = 9
}

func irForwardPointer(value *uint32) {
	irWritePointer(value)
}

func IRRegionEntry(ctx *ruraq.XDP) ruraq.Verdict {
	var value uint32
	irForwardPointer(&value)
	if value == 9 {
		return ruraq.Pass
	}
	return ruraq.Drop
}

func IRClosureEntry(ctx *ruraq.XDP) ruraq.Verdict {
	var value uint32
	update := func() {
		value = 41
	}
	update()
	return ruraq.Verdict(value)
}

func irClearTail(values []uint32) {
	clear(values[1:])
}

func irForwardClear(values []uint32) {
	irClearTail(values)
}

func IRSliceMutationEntry(ctx *ruraq.XDP) ruraq.Verdict {
	values := [3]uint32{11, 22, 33}
	irForwardClear(values[:])
	if values[0] != 11 || values[1] != 0 || values[2] != 0 {
		return ruraq.Drop
	}
	return ruraq.Pass
}

func RegionDistinctPhiEntry(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	left := [2]uint32{11, 22}
	right := [2]uint32{33, 44}
	var selected *[2]uint32
	if binary.LittleEndian.Uint32(pkt[0:4]) == 0 {
		selected = &left
	} else {
		selected = &right
	}
	if selected[0] == 11 || selected[0] == 33 {
		return ruraq.Pass
	}
	return ruraq.Drop
}

func RegionSharedBackingPhiEntry(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	backing := [4]uint32{11, 22, 33, 44}
	left := backing[:1]
	right := backing[2:]
	var selected []uint32
	if binary.LittleEndian.Uint32(pkt[0:4]) == 0 {
		selected = left
	} else {
		selected = right
	}
	selected[0]++
	if backing[0] == 12 || backing[2] == 34 {
		return ruraq.Pass
	}
	return ruraq.Drop
}

func RegionUnsafeRoundTripEntry(ctx *ruraq.XDP) ruraq.Verdict {
	var value uint32
	integer := uintptr(unsafe.Pointer(&value))
	reconstructed := (*uint32)(unsafe.Pointer(integer))
	*reconstructed = 41
	if value == 41 {
		return ruraq.Pass
	}
	return ruraq.Drop
}

func RegionZeroLengthSliceEntry(ctx *ruraq.XDP) ruraq.Verdict {
	backing := [4]uint32{11, 22, 33, 44}
	empty := backing[2:2]
	clear(empty)
	if backing[0] == 11 && backing[1] == 22 && backing[2] == 33 && backing[3] == 44 {
		return ruraq.Pass
	}
	return ruraq.Drop
}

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

type effectsCounter struct {
	n uint32
}

func (c *effectsCounter) bump(delta uint32) uint32 {
	c.n += delta
	return c.n
}

func effectsWriteDeferred(dst *[4]byte, v uint32) {
	binary.LittleEndian.PutUint32(dst[:], v)
}

func EffectsDeferredMutation(p *ruraq.XDP) ruraq.Verdict {
	pkt := p.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}
	var c effectsCounter
	var out [4]byte
	first := c.bump(1)
	defer effectsWriteDeferred(&out, first)
	second := c.bump(uint32(len(pkt)))
	binary.LittleEndian.PutUint32(pkt[0:4], first)
	binary.LittleEndian.PutUint32(pkt[4:8], second)
	return ruraq.Pass
}

var escapeLeaked []byte

type escapeSafeWriter struct{ total int }

func (w *escapeSafeWriter) Write(p []byte) (int, error) {
	w.total += len(p)
	return len(p), nil
}

type escapeRetainingWriter struct{}

func (w *escapeRetainingWriter) Write(p []byte) (int, error) {
	escapeLeaked = p
	return len(p), nil
}

func escapeWriteThrough(w io.Writer) int {
	var buf [4]byte
	buf[0] = 1
	n, _ := w.Write(buf[:])
	return n
}

func EscapeSafeWriter(p *ruraq.XDP) ruraq.Verdict {
	var w escapeSafeWriter
	if escapeWriteThrough(&w) == 4 && w.total == 4 {
		return ruraq.Pass
	}
	return ruraq.Drop
}

func EscapeRetainingWriter(p *ruraq.XDP) ruraq.Verdict {
	var w escapeRetainingWriter
	if escapeWriteThrough(&w) == 4 {
		return ruraq.Pass
	}
	return ruraq.Drop
}

func EscapeMixedWriter(p *ruraq.XDP) ruraq.Verdict {
	var safe escapeSafeWriter
	var retain escapeRetainingWriter
	var w io.Writer = &safe
	if len(p.Bytes()) > 64 {
		w = &retain
	}
	var buf [4]byte
	buf[0] = 1
	if n, _ := w.Write(buf[:]); n == 4 {
		return ruraq.Pass
	}
	return ruraq.Drop
}

func UnprovableStringSliceBounds(p *ruraq.XDP) ruraq.Verdict {
	pkt := p.Bytes()
	if len(pkt) < 16 {
		return ruraq.Drop
	}
	buf := [8]byte{pkt[0], pkt[1], pkt[2], pkt[3], pkt[4], pkt[5], pkt[6], pkt[7]}
	s := string(buf[:])
	n := int(pkt[8])
	sub := s[n:]
	if len(sub) > 0 {
		return ruraq.Pass
	}
	return ruraq.Drop
}

func BorrowedValidView(p *ruraq.XDP) ruraq.Verdict {
	pkt := p.Bytes()
	if len(pkt) < 14 {
		return ruraq.Drop
	}
	if pkt[0] == 0x45 {
		return ruraq.Pass
	}
	return ruraq.Drop
}

func BorrowedInvalidatedView(p *ruraq.XDP) ruraq.Verdict {
	pkt := p.Bytes()
	if len(pkt) < 14 {
		return ruraq.Drop
	}
	if err := p.AdjustHead(2); err != nil {
		return ruraq.Drop
	}
	if pkt[0] == 0x45 {
		return ruraq.Pass
	}
	return ruraq.Drop
}

type ArenaSignedCell struct {
	S8  int8
	S16 int16
	S32 int32
	Val syncatomic.Uint64
}

var ArenaMemPool = ruraq.Arena{MaxPages: 8, MapExtra: 0x1_0000_0000}

func ArenaReservePages(_ *ruraq.Syscall) error {
	if err := ArenaMemPool.Reserve(nil, 1); err != nil {
		return syscall.EIO
	}
	return nil
}

func ArenaSignedLoads(_ *ruraq.Syscall) error {
	cell := ArenaMemPool.Alloc[ArenaSignedCell]()
	if cell == nil {
		return syscall.ENOMEM
	}
	cell.S8 = -7
	cell.S16 = -1000
	cell.S32 = -123456
	sum := int64(cell.S8) + int64(cell.S16) + int64(cell.S32)
	ArenaMemPool.Free(cell)
	if sum != -124463 {
		return syscall.EIO
	}
	return nil
}

func ArenaAcquireRelease(_ *ruraq.Syscall) error {
	cell := ArenaMemPool.Alloc[ArenaSignedCell]()
	if cell == nil {
		return syscall.ENOMEM
	}
	cell.Val.Store(42)
	got := cell.Val.Load()
	ArenaMemPool.Free(cell)
	if got != 42 {
		return syscall.EIO
	}
	return nil
}

type UptrState struct {
	Generation uint64
	Flags      uint32
	Pad        uint32
}

var uptrStates = make(map[uint32]UptrState, 8)

func UptrMapValue(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 12 {
		return ruraq.Drop
	}
	key := binary.LittleEndian.Uint32(pkt[0:4])
	gen := binary.LittleEndian.Uint64(pkt[4:12])
	uptrStates[key] = UptrState{Generation: gen, Flags: 1}
	got := uptrStates[key]
	binary.LittleEndian.PutUint64(pkt[4:12], got.Generation^uint64(got.Flags))
	return ruraq.Pass
}

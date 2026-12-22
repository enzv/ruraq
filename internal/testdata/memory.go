// SPDX-License-Identifier: (GPL-2.0-only OR BSD-2-Clause)
// Copyright Authors of Ruraq

package fixtures

import (
	"encoding/binary"
	"unsafe"

	"ruraq.dev"
)

type ScratchpadLargeEvent struct {
	Payload [1024]byte
	Value   uint64
}

var scratchpadEscapeSink *ScratchpadLargeEvent

func scratchpadEventValue(event *ScratchpadLargeEvent) uint64 {
	return event.Value
}

func LargeLocalScratchpad(ctx *ruraq.XDP) ruraq.XDPAction {
	event := new(ScratchpadLargeEvent)
	event.Payload[0] = 7
	event.Value = 9
	pkt := ctx.Bytes()
	if len(pkt) < 1 {
		return ruraq.XDPDrop
	}
	pkt[0] = event.Payload[0] + byte(scratchpadEventValue(event))
	return ruraq.XDPPass
}

func LargeLocalScratchpadGlobalEscape(ctx *ruraq.XDP) ruraq.XDPAction {
	event := new(ScratchpadLargeEvent)
	scratchpadEscapeSink = event
	return ruraq.XDPPass
}

func largeScratchpadReturned() *ScratchpadLargeEvent {
	return new(ScratchpadLargeEvent)
}

func LargeLocalScratchpadReturnEscape(ctx *ruraq.XDP) ruraq.XDPAction {
	_ = largeScratchpadReturned()
	return ruraq.XDPPass
}

func CombinedLocalScratchpad(ctx *ruraq.XDP) ruraq.XDPAction {
	var left [300]byte
	var right [250]byte
	left[0] = 11
	right[0] = 13
	pkt := ctx.Bytes()
	if len(pkt) < 1 {
		return ruraq.XDPDrop
	}
	pkt[0] = left[0] + right[0]
	return ruraq.XDPPass
}

var (
	DynamicIndexMap = make(ruraq.HashMap[uint32, uint32], 8)
	OtherIdxMap     = make(ruraq.HashMap[uint32, uint32], 8)
)

func updateDynamicIndexMap() {
	DynamicIndexMap.Update(0, 1)
}

func updateUnrelatedDynamicIndexMap() uint32 {
	OtherIdxMap.Update(0, 1)
	return 1
}

func UnsafeStaleMapValue(ctx *ruraq.Tracepoint) {
	value := DynamicIndexMap.Lookup(0)
	if value == nil {
		return
	}
	updateDynamicIndexMap()
	_ = int32(*value)
}

func SafeMapValueAfterUnrelatedWrite(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.XDPDrop
	}

	value := DynamicIndexMap.Lookup(binary.LittleEndian.Uint32(pkt[4:8]))
	if value == nil {
		return ruraq.XDPDrop
	}
	if updateUnrelatedDynamicIndexMap() != 1 {
		return ruraq.XDPDrop
	}
	binary.LittleEndian.PutUint32(pkt[0:4], *value)
	return ruraq.XDPPass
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

func EffectsClearTailEntry(ctx *ruraq.XDP) ruraq.XDPAction {
	values := [4]uint32{11, 22, 33, 44}
	effectsForwardTail(values[:])
	if values[0] == 11 && values[1] == 0 && values[2] == 0 && values[3] == 0 {
		return ruraq.XDPPass
	}
	return ruraq.XDPDrop
}

func CopyThenClearAliasedSlice(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	values := [4]uint32{11, 22, 33, 44}
	effectsCopyTail(values[:], values[:])
	copied := values[1]
	effectsClearTail(values[:])
	if values[0] == 11 && values[1] == 0 && values[2] == 0 && values[3] == 0 {
		binary.LittleEndian.PutUint32(pkt[0:4], copied)

		return ruraq.XDPPass

	}
	return ruraq.XDPDrop
}

func effectsReadWriteAliases(left, right []uint32) {
	left[0] += right[0]
	right[0] = left[0] + 1
}

func EffectsAliasSameBackingEntry(ctx *ruraq.XDP) ruraq.XDPAction {
	values := [2]uint32{4, 0}
	effectsReadWriteAliases(values[:], values[:])
	if values[0] == 9 {
		return ruraq.XDPPass
	}
	return ruraq.XDPDrop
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
func EscapeNoEscapeEntry(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	value := uint32(41)
	binary.LittleEndian.PutUint32(pkt[0:4], escapeReadOnly(&value))
	return ruraq.XDPPass
}

// EscapeTransitiveStoreEntry stores a stack reference through two callees.
func EscapeTransitiveStoreEntry(ctx *ruraq.XDP) ruraq.XDPAction {
	value := uint32(41)
	escapeMiddle(&value)
	return 0
}

// EscapeReturnedAliasStoreEntry stores a pointer returned through two callees.
func EscapeReturnedAliasStoreEntry(ctx *ruraq.XDP) ruraq.XDPAction {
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

func IRRegionEntry(ctx *ruraq.XDP) ruraq.XDPAction {
	var value uint32
	irForwardPointer(&value)
	if value == 9 {
		return ruraq.XDPPass
	}
	return ruraq.XDPDrop
}

func IRClosureEntry(ctx *ruraq.XDP) ruraq.XDPAction {
	var value uint32
	update := func() {
		value = 41
	}
	update()
	return ruraq.XDPAction(value)
}

func irClearTail(values []uint32) {
	clear(values[1:])
}

func irForwardClear(values []uint32) {
	irClearTail(values)
}

func IRSliceMutationEntry(ctx *ruraq.XDP) ruraq.XDPAction {
	values := [3]uint32{11, 22, 33}
	irForwardClear(values[:])
	if values[0] != 11 || values[1] != 0 || values[2] != 0 {
		return ruraq.XDPDrop
	}
	return ruraq.XDPPass
}

func RegionDistinctPhiEntry(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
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
		return ruraq.XDPPass
	}
	return ruraq.XDPDrop
}

func RegionSharedBackingPhiEntry(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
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
		return ruraq.XDPPass
	}
	return ruraq.XDPDrop
}

func RegionUnsafeRoundTripEntry(ctx *ruraq.XDP) ruraq.XDPAction {
	var value uint32
	integer := uintptr(unsafe.Pointer(&value))
	reconstructed := (*uint32)(unsafe.Pointer(integer))
	*reconstructed = 41
	if value == 41 {
		return ruraq.XDPPass
	}
	return ruraq.XDPDrop
}

func RegionZeroLengthSliceEntry(ctx *ruraq.XDP) ruraq.XDPAction {
	backing := [4]uint32{11, 22, 33, 44}
	empty := backing[2:2]
	clear(empty)
	if backing[0] == 11 && backing[1] == 22 && backing[2] == 33 && backing[3] == 44 {
		return ruraq.XDPPass
	}
	return ruraq.XDPDrop
}

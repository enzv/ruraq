// SPDX-License-Identifier: (GPL-2.0-only OR BSD-2-Clause)
// Copyright Authors of Ruraq

package fixtures

import (
	"encoding/binary"
	"math"
	"ruraq.dev"
	"structs"
)

type RangePair struct {
	X uint8
	Y uint32
}

func StructCopy(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 16 {
		return ruraq.Drop
	}

	source := RangePair{X: uint8(binary.LittleEndian.Uint32(pkt[4:8])), Y: binary.LittleEndian.Uint32(pkt[8:12])}
	copy := source
	source.X = uint8(binary.LittleEndian.Uint32(pkt[12:16]))
	packetResult := uint32(copy.X)*10 + copy.Y
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.Pass
}

func StructArgument(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 16 {
		return ruraq.Drop
	}

	source := RangePair{X: uint8(binary.LittleEndian.Uint32(pkt[4:8])), Y: binary.LittleEndian.Uint32(pkt[8:12])}
	result := adjustRangePair(source, uint8(binary.LittleEndian.Uint32(pkt[12:16])))
	packetResult := result + uint32(source.X)
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.Pass
}

func adjustRangePair(value RangePair, replacement uint8) uint32 {
	value.X = replacement
	return uint32(value.X)*10 + value.Y
}

func StructResult(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 12 {
		return ruraq.Drop
	}

	value := makeRangePair(uint8(binary.LittleEndian.Uint32(pkt[4:8])), binary.LittleEndian.Uint32(pkt[8:12]))
	packetResult := uint32(value.X)*10 + value.Y
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.Pass
}

func makeRangePair(first uint8, second uint32) RangePair {
	return RangePair{X: first, Y: second}
}

type selectorLeaf struct {
	Value uint32
}

type selectorMiddle struct {
	selectorLeaf
	Version uint32
}

type selectorRoot struct {
	selectorMiddle
	Extra uint32
}

type selectorShadowRoot struct {
	selectorLeaf
	Value uint32
}

func PromotedSelectorNestedValue(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 16 {
		return ruraq.Drop
	}

	var record selectorRoot
	record.selectorMiddle.selectorLeaf.Value = binary.LittleEndian.Uint32(pkt[0:4])
	record.selectorMiddle.Version = binary.LittleEndian.Uint32(pkt[4:8])
	record.Extra = binary.LittleEndian.Uint32(pkt[8:12])
	result := record.Value*10000 + record.Version*100 + record.Extra
	binary.LittleEndian.PutUint32(pkt[12:16], result)
	return ruraq.Pass
}

func PromotedSelectorShallowShadow(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 12 {
		return ruraq.Drop
	}

	var record selectorShadowRoot
	record.selectorLeaf.Value = binary.LittleEndian.Uint32(pkt[0:4])
	record.Value = binary.LittleEndian.Uint32(pkt[4:8])
	result := record.selectorLeaf.Value + record.Value
	binary.LittleEndian.PutUint32(pkt[8:12], result)
	return ruraq.Pass
}

type keyedFieldLeaf struct {
	Value uint32
}

type keyedFieldOuter struct {
	keyedFieldLeaf
}

func PromotedFieldKey(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	value := keyedFieldOuter{Value: binary.LittleEndian.Uint32(pkt[0:4])}
	binary.LittleEndian.PutUint32(pkt[4:8], value.Value)
	return ruraq.Pass
}

type keyedFieldMiddle struct {
	keyedFieldLeaf
}

type keyedFieldRoot struct {
	keyedFieldMiddle
}

func PromotedFieldKeyNested(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	value := keyedFieldRoot{Value: binary.LittleEndian.Uint32(pkt[0:4])}
	binary.LittleEndian.PutUint32(pkt[4:8], value.Value)
	return ruraq.Pass
}

type HostLayoutWireEvent struct {
	_   structs.HostLayout
	_   [0]func()
	Src uint32
	Dst uint32
}

type HostLayoutBadWireEvent struct {
	_   structs.HostLayout
	Ptr *uint32
}

var (
	HostEvents    = make(map[uint32]HostLayoutWireEvent, 8)
	HostBadEvents = make(map[uint32]HostLayoutBadWireEvent, 8)
)

func HostLayoutGood(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}
	HostEvents[1] = HostLayoutWireEvent{Src: uint32(pkt[0]), Dst: uint32(pkt[1])}
	return ruraq.Pass
}

func HostLayoutBad(_ *ruraq.XDP) ruraq.Verdict {
	var v uint32
	HostBadEvents[1] = HostLayoutBadWireEvent{Ptr: &v}
	return ruraq.Pass
}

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

type NativePaddedKey struct {
	Prefix uint8
	Value  uint32
	Suffix int16
}

type NativeArrayMapKey [2]uint16

func NativeGoMapLookup(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 12 {
		return ruraq.Drop
	}

	values := make(map[uint32]uint32, 1)
	values[11] = binary.LittleEndian.Uint32(pkt[0:4])
	values[22] = binary.LittleEndian.Uint32(pkt[4:8])
	value, ok := values[22]
	if !ok {
		return ruraq.Pass
	}
	binary.LittleEndian.PutUint32(pkt[8:12], value)
	return ruraq.Pass
}

func NativeGoMapPaddedStructKey(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	values := make(map[NativePaddedKey]uint32, 1)
	first := NativePaddedKey{Prefix: 3, Value: 0x11223344, Suffix: -7}
	values[first] = 11
	second := NativePaddedKey{}
	second.Suffix = -7
	second.Value = 0x11223344
	second.Prefix = 3
	values[second] = 22
	lookup := NativePaddedKey{Prefix: 3, Value: 0x11223344, Suffix: -7}
	value, present := values[lookup]
	if !present || len(values) != 1 {
		return ruraq.Drop
	}
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(len(values)))
	binary.LittleEndian.PutUint32(pkt[4:8], value)
	return ruraq.Pass
}

func NativeGoMapPaddedStructKeyRange(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	values := make(map[NativePaddedKey]uint32, 1)
	values[NativePaddedKey{Prefix: 3, Value: 7, Suffix: 2}] = 11
	var sum uint32
	for key, value := range values {
		sum += uint32(key.Prefix) + key.Value + uint32(key.Suffix) + value
	}
	binary.LittleEndian.PutUint32(pkt[0:4], sum)
	return ruraq.Pass
}

func NativeGoMapArrayKey(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 16 {
		return ruraq.Drop
	}

	values := make(map[NativeArrayMapKey]uint32, 1)
	key := NativeArrayMapKey{3, 7}
	values[key] = 11
	alias := values
	key[0] = 99
	alias[NativeArrayMapKey{3, 7}] = 22
	value, present := values[NativeArrayMapKey{3, 7}]
	_, mutatedKeyPresent := values[key]
	if !present || mutatedKeyPresent || len(values) != 1 {
		return ruraq.Drop
	}
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(len(values)))
	binary.LittleEndian.PutUint32(pkt[4:8], value)
	binary.LittleEndian.PutUint32(pkt[8:12], boolAsUint32(present))
	binary.LittleEndian.PutUint32(pkt[12:16], boolAsUint32(mutatedKeyPresent))
	return ruraq.Pass
}

func NativeGoMapFloatSignedZero(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 12 {
		return ruraq.Drop
	}

	values := make(map[float32]uint32, 1)
	positiveZero := math.Float32frombits(0)
	negativeZero := math.Float32frombits(0x80000000)
	values[positiveZero] = 11
	values[negativeZero] = 22
	value, present := values[positiveZero]
	if len(values) != 1 || !present || value != 22 {
		return ruraq.Drop
	}
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(len(values)))
	binary.LittleEndian.PutUint32(pkt[4:8], value)
	binary.LittleEndian.PutUint32(pkt[8:12], boolAsUint32(present))
	return ruraq.Pass
}

func NativeGoMapFloatNaNKey(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 12 {
		return ruraq.Drop
	}

	values := make(map[float64]uint32, 1)
	nan := math.Float64frombits(0x7ff8000000000001)
	values[nan] = 11
	values[nan] = 22
	value, present := values[nan]
	if len(values) != 2 || present || value != 0 {
		return ruraq.Drop
	}
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(len(values)))
	binary.LittleEndian.PutUint32(pkt[4:8], value)
	binary.LittleEndian.PutUint32(pkt[8:12], boolAsUint32(present))
	return ruraq.Pass
}

func NativeGoMapOverwriteDelete(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	values := make(map[uint16]uint32, 0)
	values[7] = 11
	values[7] = 22
	delete(values, 7)
	value, ok := values[7]
	binary.LittleEndian.PutUint32(pkt[0:4], value)
	binary.LittleEndian.PutUint32(pkt[4:8], boolAsUint32(ok))
	return ruraq.Pass
}

func NativeGoMapClearAndLength(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	values := make(map[int8]uint16, 1)
	values[-1] = 11
	values[2] = 22
	before := len(values)
	clear(values)
	after := len(values)
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(before))
	binary.LittleEndian.PutUint32(pkt[4:8], uint32(after))
	return ruraq.Pass
}

func NativeGoMapAbsentValue(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	values := make(map[uint32]uint32)
	values[1] = 9
	value, ok := values[2]
	binary.LittleEndian.PutUint32(pkt[0:4], value)
	binary.LittleEndian.PutUint32(pkt[4:8], boolAsUint32(ok))
	return ruraq.Pass
}

func NativeGoMapBranchBound(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	values := make(map[uint32]uint32, 1)
	if binary.LittleEndian.Uint32(pkt[0:4])&1 == 0 {
		values[3] = 30
	} else {
		values[5] = 50
	}
	value, ok := values[3]
	if !ok {
		value = 0
	}
	binary.LittleEndian.PutUint32(pkt[4:8], value)
	return ruraq.Pass
}

func NativeGoMapIdentityThroughAlias(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	values := make(map[uint32]uint32)
	alias := values
	if binary.LittleEndian.Uint32(pkt[0:4])&1 == 0 {
		alias = values
	} else {
		alias = values
	}
	alias[17] = 170
	value, ok := values[17]
	if !ok {
		return ruraq.Drop
	}
	binary.LittleEndian.PutUint32(pkt[4:8], value)
	return ruraq.Pass
}

func NativeGoMapReadOnlyRangeSum(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	values := make(map[uint32]uint32)
	values[3] = 30
	values[5] = 50
	var sum uint32
	for key, value := range values {
		sum += key + value
	}
	binary.LittleEndian.PutUint32(pkt[0:4], sum)
	return ruraq.Pass
}

func NativeGoMapBoundedPopulation(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	values := make(map[uint32]uint32, 1)
	for index := uint32(0); index < 32; index++ {
		values[index] = index + 1
	}
	cardinality := uint32(len(values))
	last := values[31]
	binary.LittleEndian.PutUint32(pkt[0:4], cardinality)
	binary.LittleEndian.PutUint32(pkt[4:8], last)
	return ruraq.Pass
}

func NativeGoMapBoundedLifecycle(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	values := make(map[uint32]uint32, 1)
	for index := uint32(0); index < 32; index++ {
		values[index] = index + 1
	}
	if len(values) != 32 {
		return ruraq.Drop
	}
	delete(values, 7)
	if _, present := values[7]; present {
		return ruraq.Drop
	}
	clear(values)
	if len(values) != 0 {
		return ruraq.Drop
	}
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(len(values)))
	return ruraq.Pass
}

func NativeGoMapPopulationExceedsStackRejected(ctx *ruraq.XDP) ruraq.Verdict {
	values := make(map[uint32]uint32, 1)
	for index := uint32(0); index < 256; index++ {
		values[index] = index + 1
	}
	return ruraq.Verdict(uint32(len(values)))
}

func NativeGoMapDeleteCurrentDuringRange(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 12 {
		return ruraq.Drop
	}

	values := make(map[uint32]uint32)
	values[3] = 30
	values[5] = 50
	var count, sum uint32
	for key, value := range values {
		count++
		sum += key + value
		delete(values, key)
	}
	binary.LittleEndian.PutUint32(pkt[0:4], count)
	binary.LittleEndian.PutUint32(pkt[4:8], sum)
	binary.LittleEndian.PutUint32(pkt[8:12], uint32(len(values)))
	return ruraq.Pass
}

func NativeGoMapDeleteFutureDuringRange(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	values := make(map[uint32]uint32)
	values[3] = 30
	values[5] = 50
	var count, sum uint32
	for key := range values {
		count++
		sum += key
		if key == 3 {
			delete(values, 5)
		}
	}
	_, hasThree := values[3]
	_, hasFive := values[5]
	valid := count >= 1 && count <= 2 && (sum == 3 || sum == 8) && len(values) == 1 && hasThree && !hasFive
	result := uint32(0)
	if valid {
		result = 1
	}
	binary.LittleEndian.PutUint32(pkt[0:4], result)
	return ruraq.Pass
}

func NativeGoMapInsertDuringRange(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	values := make(map[uint32]uint32, 1)
	values[3] = 30
	values[5] = 50
	var count, sum uint32
	for key, value := range values {
		count++
		sum += key + value
		if key == 3 {
			values[9] = 90
		}
	}
	valid := count >= 2 && count <= 3 && (sum == 88 || sum == 187) && len(values) == 3
	result := uint32(0)
	if valid {
		result = 1
	}
	binary.LittleEndian.PutUint32(pkt[0:4], result)
	return ruraq.Pass

}

func NativeGoMapUpdateCurrentDuringRange(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 12 {
		return ruraq.Drop
	}

	values := make(map[uint32]uint32)
	values[3] = 30
	values[5] = 50
	var count, sum uint32
	for key, value := range values {
		values[key] = value + 1
		count++
		sum += values[key]
	}
	binary.LittleEndian.PutUint32(pkt[0:4], count)
	binary.LittleEndian.PutUint32(pkt[4:8], sum)
	binary.LittleEndian.PutUint32(pkt[8:12], uint32(len(values)))
	return ruraq.Pass
}

func NativeGoMapUpdateInLoopRejected(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	values := make(map[uint32]uint32)
	for key := uint32(0); key < binary.LittleEndian.Uint32(pkt[0:4]); key++ {
		values[key] = key
	}
	return ruraq.Pass
}

func NativeNilGoMapReads(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 12 {
		return ruraq.Drop
	}

	var values map[uint32]uint32
	value, ok := values[1]
	length := len(values)
	delete(values, 1)
	clear(values)
	binary.LittleEndian.PutUint32(pkt[0:4], value)
	binary.LittleEndian.PutUint32(pkt[4:8], boolAsUint32(ok))
	binary.LittleEndian.PutUint32(pkt[8:12], uint32(length))
	return ruraq.Pass
}

func NativeNilGoMapUpdateRejected(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	var values map[uint32]uint32
	values[1] = binary.LittleEndian.Uint32(pkt[0:4])
	return ruraq.Pass
}

func boolAsUint32(value bool) uint32 {
	if value {
		return 1
	}
	return 0
}

type RecordHeader struct {
	Kind  uint16
	Flags uint8
	Pad   uint8
	Seq   uint32
}

type Record struct {
	Hdr RecordHeader
	Acc uint64
	Tag uint32
}

func transformNestedRecord(rec Record, delta uint32) Record {
	rec.Hdr.Seq += delta
	rec.Acc += uint64(rec.Hdr.Kind) + uint64(rec.Hdr.Seq)
	rec.Tag ^= uint32(rec.Acc) ^ uint32(rec.Hdr.Flags)
	return rec
}

func NestedRecordTransform(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 24 {
		return ruraq.Drop
	}
	rec := Record{
		Hdr: RecordHeader{
			Kind:  binary.LittleEndian.Uint16(pkt[0:2]),
			Flags: pkt[2],
			Pad:   pkt[3],
			Seq:   binary.LittleEndian.Uint32(pkt[4:8]),
		},
		Acc: binary.LittleEndian.Uint64(pkt[8:16]),
		Tag: binary.LittleEndian.Uint32(pkt[16:20]),
	}
	delta := binary.LittleEndian.Uint32(pkt[20:24])
	out := transformNestedRecord(rec, delta)

	binary.LittleEndian.PutUint16(pkt[0:2], out.Hdr.Kind)
	pkt[2] = out.Hdr.Flags
	pkt[3] = out.Hdr.Pad
	binary.LittleEndian.PutUint32(pkt[4:8], out.Hdr.Seq)
	binary.LittleEndian.PutUint64(pkt[8:16], out.Acc)
	binary.LittleEndian.PutUint32(pkt[16:20], out.Tag)
	return ruraq.Pass
}

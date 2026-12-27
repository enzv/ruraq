// SPDX-License-Identifier: (GPL-2.0-only OR BSD-2-Clause)
// Copyright Authors of Ruraq

package fixtures

import (
	"encoding/binary"
	"iter"
	"math/bits"
	"os"
	"ruraq.dev"
	"syscall"
)

func FallthroughSwitch(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	var result uint32
	switch uint32(pkt[0]) {
	case 1:
		result = 1
		fallthrough
	case 2:
		result += 2
	}
	packetResult := result
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.Pass
}

func ParallelAssignmentCycle(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	seed := binary.LittleEndian.Uint32(pkt[4:8])
	a, b, c := seed, seed+1, seed+2
	if seed&1 == 0 {
		a, b, c = b, c, a
	} else {
		a, b, c = c, a, b
	}
	result := a*31 + b*7 + c
	packetResult := result
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.Pass
}

func LoopControl(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	stop := uint32(uint32(pkt[0]))
	swapAt := uint32(uint32(pkt[1]))
	packetResult := loopControl(stop, swapAt)
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.Pass
}

func loopControl(stop, swapAt uint32) uint32 {
	first, second := uint32(3), uint32(9)
	var total uint32
	for index := uint32(0); index < 8; index++ {
		if index == stop {
			break
		}
		if index == 1 {
			continue
		}
		if index == swapAt {
			first, second = second, first
		}
		total += index
	}
	return total + first*10 + second
}

func LoopCarriedSwap(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	first, second := uint32(3), uint32(9)
	for index := uint32(0); index < 7; index++ {
		first, second = second, first
	}
	packetResult := first*10 + second
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.Pass
}

func LabeledLoop(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	stopRow := uint32(uint32(pkt[0]))
	stopColumn := uint32(uint32(pkt[1]))
	var total uint32
outer:
	for row := uint32(0); row < 4; row++ {
		for column := uint32(0); column < 4; column++ {
			if row == stopRow && column == stopColumn {
				break outer
			}
			total += row*10 + column + 1
		}
	}
	binary.LittleEndian.PutUint32(pkt[0:4], total)
	return ruraq.Pass
}

func LabeledContinue(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	skipRow := uint32(uint32(pkt[0]))
	skipColumn := uint32(uint32(pkt[1]))
	var total uint32
outer:
	for row := uint32(0); row < 4; row++ {
		for column := uint32(0); column < 4; column++ {
			if row == skipRow && column == skipColumn {
				continue outer
			}
			total += row*10 + column + 1
		}
	}
	packetResult := total
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.Pass
}

func NestedLoops(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	var total uint32
	for outer := uint32(0); outer < 4; outer++ {
		for inner := uint32(0); inner < 3; inner++ {
			total += outer + inner
		}
	}
	packetResult := total
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.Pass
}

func DynamicBoundedLoop(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	limit := uint32(pkt[0])
	var total uint32
	// Keep the verifier-visible loop bound static; the packet limit selects
	// which prefix of those iterations contributes to the result.
	for index := uint32(0); index < 15; index++ {
		if index < limit {
			total += index
		}
	}
	packetResult := total
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.Pass
}

// DynamicForLoopBoundCompileOnly preserves coverage of a packet-derived
// for-loop bound. Older kernel verifiers can exceed their instruction budget
// when asked to load this form, so kernel runtime tests use DynamicBoundedLoop.
func DynamicForLoopBoundCompileOnly(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	limit := uint32(uint32(pkt[0]) & 0x0f)
	var total uint32
	for index := uint32(0); index < limit; index++ {
		total += index
	}
	binary.LittleEndian.PutUint32(pkt[0:4], total)
	return ruraq.Pass
}

func SignedNonzeroStartLoop(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	var total int32
	for index := int32(-3); index <= 2; index++ {
		total += index
	}
	packetResult := uint32(total)
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.Pass
}

func LoopEarlyReturn(ctx *ruraq.Tracepoint) {
	for value := int32(1); value > 0; value++ {
		if value == 2 {
			HelperOutputs[0] = uint64(value)
			return
		}
	}
}

func LoopMutatedBound(ctx *ruraq.Tracepoint) {
	bound := int32(8)
	var total int32
	for value := int32(0); value < bound; value++ {
		bound--
		total += value
	}
	HelperOutputs[0] = uint64(total)
}

func LoopAddressedBound(ctx *ruraq.Tracepoint) {
	bound := int32(8)
	pointer := &bound
	var total int32
	for value := int32(0); value < bound; value++ {
		*pointer = 0
		total += value
	}
	HelperOutputs[0] = uint64(total)
}

func LoopLEQAtMaximum(ctx *ruraq.Tracepoint) {
	var total int32
	for index := uint32(0); index <= 0xffffffff; index++ {
		total += int32(index)
	}
	HelperOutputs[0] = uint64(total)
}

func LoopGotoBypassesPost(ctx *ruraq.Tracepoint) {
	var total int32
	for index := int32(0); index < 8; index++ {
	again:
		total += index
		goto again
	}
	HelperOutputs[0] = uint64(total)
}

func SteppedAscendingLoop(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	var total uint32
	for index := uint32(1); index < 10; index += 3 {
		total += index
	}
	binary.LittleEndian.PutUint32(pkt[0:4], total)
	return ruraq.Pass
}

func SteppedDescendingLoop(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	var total int32
	for index := int32(10); index > 0; index -= 3 {
		total += index
	}
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(total))
	return ruraq.Pass
}

func SteppedInclusiveDescendingLoop(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	var total int32
	for index := int32(10); index >= 2; index -= 2 {
		total += index
	}
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(total))
	return ruraq.Pass
}

func ReversedConditionLoop(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	var total int32
	for index := int32(5); 0 < index; index-- {
		total += index
	}
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(total))
	return ruraq.Pass
}

func ExactUnequalStrideLoop(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	var total uint32
	for index := uint32(0); index != 12; index += 3 {
		total += index
	}
	binary.LittleEndian.PutUint32(pkt[0:4], total)
	return ruraq.Pass
}

func DynamicDescendingLoopCompileOnly(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	limit := uint32(uint32(pkt[0]))
	var total uint32
	for index := uint32(15); index > limit; index-- {
		total += index
	}
	binary.LittleEndian.PutUint32(pkt[0:4], total)
	return ruraq.Pass
}

func DescendingLoopWithRuntimeThreshold(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	threshold := uint32(uint32(pkt[0]))
	var total uint32
	for index := uint32(15); index > 0; index-- {
		if index > threshold {
			total += index
		}
	}
	binary.LittleEndian.PutUint32(pkt[0:4], total)
	return ruraq.Pass
}

func UnreachableUnequalStrideLoop(ctx *ruraq.XDP) ruraq.Verdict {
	for index := uint32(0); index != 10; index += 4 {
	}
	return ruraq.Pass
}

func AscendingInclusiveOverflowLoop(ctx *ruraq.XDP) ruraq.Verdict {
	for index := uint8(254); index <= 255; index++ {
	}
	return ruraq.Pass
}

func BreakControlledAscendingLoop(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	var total uint32
	index := uint32(1)
	for {
		if index >= 7 {
			break
		}
		total += index
		index++
	}
	binary.LittleEndian.PutUint32(pkt[0:4], total)
	return ruraq.Pass
}

func BreakControlledDescendingLoop(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	var total int32
	index := int32(7)
	for {
		if index <= 2 {
			break
		}
		total += index
		index--
	}
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(total))
	return ruraq.Pass
}

func BreakControlledRuntimeBoundCompileOnly(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	limit := uint32(uint32(pkt[0]) & 7)
	var total uint32
	index := uint32(0)
	for {
		if index >= limit {
			break
		}
		total += index
		index++
	}
	binary.LittleEndian.PutUint32(pkt[0:4], total)
	return ruraq.Pass
}

func BreakControlledMutatedBoundRejected(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 1 {
		return ruraq.Drop
	}

	limit := uint32(uint32(pkt[0]) & 7)
	index := uint32(0)
	for {
		if index >= limit {
			break
		}
		limit++
		index++
	}
	return ruraq.Pass
}

func BreakControlledInclusiveWrapRejected(ctx *ruraq.XDP) ruraq.Verdict {
	index := uint8(254)
	for {
		if index > 255 {
			break
		}
		index++
	}
	return ruraq.Pass
}

func DynamicIntegerRange(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	limit := uint32(pkt[0])
	var total uint32
	// Use a fixed range ceiling so older kernel verifiers can prove termination;
	// the packet value still determines which range values contribute.
	for index := range 15 {
		if uint32(index) < limit {
			total += uint32(index)
		}
	}
	packetResult := total
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.Pass
}

type RangeArrayCounter struct {
	calls uint32
}

func (counter *RangeArrayCounter) next() [3]uint32 {
	counter.calls++
	return [3]uint32{1, 2, 3}
}

func RangeArray(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	values := [4]uint32{1, 2, 3, 4}
	var total uint32
	for index, value := range values {
		total += uint32(index) + value
	}
	packetResult := total
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.Pass
}

func RangeArrayValueCopies(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 20 {
		return ruraq.Drop
	}

	values := [3]uint32{binary.LittleEndian.Uint32(pkt[4:8]), binary.LittleEndian.Uint32(pkt[8:12]), binary.LittleEndian.Uint32(pkt[12:16])}
	var total uint32
	for index, value := range values {
		if index == 0 {
			values[1] = binary.LittleEndian.Uint32(pkt[16:20])
		}
		total += value
	}
	packetResult := total
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.Pass
}

func RangeArrayIndexOnlyExpressionEvaluatedOnce(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	var counter RangeArrayCounter
	var total uint32
	for index := range counter.next() {
		total += uint32(index)
	}
	packetResult := total + counter.calls*10
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.Pass
}

func RangeArrayIndexOnlyConstantLengthSkipsExpression(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	// Go omits this expression because the array length is constant and the
	// range declares only an index, so the nil pointer is never dereferenced.
	var values *[3]uint32
	var total uint32
	for index := range *values {
		total += uint32(index)
	}
	packetResult := total
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.Pass
}

func RangeNilPointerArrayValues(ctx *ruraq.XDP) ruraq.Verdict {
	var values *[3]uint32
	var total uint32
	for index, value := range *values {
		total += uint32(index) + value
	}
	return ruraq.Verdict(total)
}

func RangeArrayExpressionEvaluatedOnce(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	var counter RangeArrayCounter
	var total uint32
	for _, value := range counter.next() {
		total += value
	}
	packetResult := total + counter.calls*10
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.Pass
}

func RangePointerArray(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 20 {
		return ruraq.Drop
	}

	values := [3]uint32{binary.LittleEndian.Uint32(pkt[4:8]), binary.LittleEndian.Uint32(pkt[8:12]), binary.LittleEndian.Uint32(pkt[12:16])}
	var total uint32
	for index, value := range &values {
		total += value
		if index == 0 {
			values[1] = binary.LittleEndian.Uint32(pkt[16:20])
		}
	}
	packetResult := total
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.Pass
}

func RangeIntegerMax(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	var total int
	for index := range 32 {
		total += index
	}
	packetResult := uint32(total)
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.Pass
}

func RangeIntegerTooLarge(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	var total int
	for index := range 33 {
		total += index
	}
	packetResult := uint32(total)
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.Pass
}

func RangeIntegerDynamic(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	encoded := uint32(pkt[0])
	bound := int8(encoded & 0x0f)
	if encoded&0x80 != 0 {
		bound = -bound
	}
	var total int
	// Compile-only: packet-derived integer range bounds are too costly for
	// verifier coverage on the oldest matrix kernels.
	for index := range bound {
		total += int(index)
	}
	packetResult := uint32(total)
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.Pass
}

func rangeValues(yield func(uint32) bool) {
	for value := uint32(1); value <= 3; value++ {
		if !yield(value) {
			return
		}
	}
}

func rangeIndexed(yield func(uint32, uint32) bool) {
	for index, value := range [3]uint32{1, 2, 3} {
		if !yield(uint32(index), value) {
			return
		}
	}
}

func rangeValuesIgnoringFalse(yield func(uint32) bool) {
	for value := uint32(1); value <= 3; value++ {
		yield(value)
	}
}

func rangeValuesPanicking(yield func(uint32) bool) {
	if !yield(1) {
		return
	}
	panic("iterator panic")
}

func RangeFuncSum(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	var sum uint32
	for value := range rangeValues {
		sum += value
	}
	binary.LittleEndian.PutUint32(pkt[0:4], sum)
	return ruraq.Pass
}

func RangeFuncTwoValues(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	var weighted uint32
	for index, value := range iter.Seq2[uint32, uint32](rangeIndexed) {
		weighted += index * value
	}
	binary.LittleEndian.PutUint32(pkt[0:4], weighted)
	return ruraq.Pass
}

func RangeFuncSeq(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}
	var sum uint32
	for value := range iter.Seq[uint32](rangeValues) {
		sum += value
	}
	binary.LittleEndian.PutUint32(pkt[0:4], sum)
	return ruraq.Pass
}

func RangeFuncContinue(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	var sum uint32
	for value := range rangeValues {
		if value == 2 {
			continue
		}
		sum += value
	}
	binary.LittleEndian.PutUint32(pkt[0:4], sum)
	return ruraq.Pass
}

func RangeFuncBreak(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	var sum uint32
	for value := range rangeValues {
		sum += value
		if value == 2 {
			break
		}
	}
	binary.LittleEndian.PutUint32(pkt[0:4], sum)
	return ruraq.Pass
}

func RangeFuncLabeledExit(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	var sum uint32
outer:
	for value := range rangeValues {
		if value == 2 {
			break outer
		}
		sum += value
	}
	binary.LittleEndian.PutUint32(pkt[0:4], sum)
	return ruraq.Pass
}

func RangeFuncReturn(ctx *ruraq.XDP) ruraq.Verdict {
	for value := range rangeValues {
		if value == 2 {
			return ruraq.Drop
		}
	}
	return ruraq.Pass
}

func RangeFuncIgnoringFalseRejected(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	var sum uint32
	for value := range rangeValuesIgnoringFalse {
		sum += value
	}
	binary.LittleEndian.PutUint32(pkt[0:4], sum)
	return ruraq.Pass
}

func RangeFuncIteratorPanicRejected(ctx *ruraq.XDP) ruraq.Verdict {
	var total uint32
	for value := range rangeValuesPanicking {
		total += value
	}
	if total == 0 {
		return ruraq.Drop
	}
	return ruraq.Pass
}

func rangeValuesUnbounded(yield func(uint32) bool) {
	for value := uint32(0); ; value++ {
		if !yield(value) {
			return
		}
	}
}

func recursiveRangeHelper() {
	recursiveRangeHelper()
}

func recursiveRangeValues(yield func(uint32) bool) {
	recursiveRangeHelper()
	if !yield(1) {
		return
	}
}

func selectRangeValues(seq iter.Seq[uint32]) iter.Seq[uint32] {
	return seq
}

func RangeFuncUnboundedRejected(ctx *ruraq.XDP) ruraq.Verdict {
	var total uint32
	for value := range rangeValuesUnbounded {
		total += value
	}
	if total == 0 {
		return ruraq.Drop
	}
	return ruraq.Pass
}

func RangeFuncRecursiveRejected(ctx *ruraq.XDP) ruraq.Verdict {
	var total uint32
	for value := range recursiveRangeValues {
		total += value
	}
	if total == 0 {
		return ruraq.Drop
	}
	return ruraq.Pass
}

func RangeFuncDynamicRejected(ctx *ruraq.XDP) ruraq.Verdict {
	var total uint32
	for value := range selectRangeValues(iter.Seq[uint32](rangeValues)) {
		total += value
	}
	if total == 0 {
		return ruraq.Drop
	}
	return ruraq.Pass
}

func IterPullRejected(_ *ruraq.XDP) ruraq.Verdict {
	next, stop := iter.Pull[uint32](nil)
	if next == nil || stop == nil {
		return ruraq.Drop
	}
	return ruraq.Pass
}

func IterNumSum50K(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}
	var sum uint64
	for i := 0; i < 50_000; i++ {
		sum += uint64(i)
	}
	binary.LittleEndian.PutUint64(pkt[0:8], sum)
	return ruraq.Pass
}

func IterNumBreakDefer(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 12 {
		return ruraq.Drop
	}
	limit := binary.LittleEndian.Uint32(pkt[0:4])
	if limit > 100_000 {
		return ruraq.Drop
	}
	defer binary.LittleEndian.PutUint32(pkt[8:12], 0xdeadbeef)
	var sum uint32
	for i := uint32(0); i < limit; i++ {
		if i == 10_000 {
			break
		}
		sum += i
	}
	binary.LittleEndian.PutUint32(pkt[4:8], sum)
	return ruraq.Pass
}

func HybridClassicSmall(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}
	var sum uint64
	for i := 0; i < 32; i++ {
		sum += uint64(i)
	}
	binary.LittleEndian.PutUint64(pkt[0:8], sum)
	return ruraq.Pass
}

func HybridLargeIterNum(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}
	var sum uint64
	for i := 0; i < 50_000; i++ {
		sum += uint64(i)
	}
	binary.LittleEndian.PutUint64(pkt[0:8], sum)
	return ruraq.Pass
}

func HybridDynamicBreakDefer(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 12 {
		return ruraq.Drop
	}
	limit := binary.LittleEndian.Uint32(pkt[0:4])
	if limit > 100_000 {
		return ruraq.Drop
	}
	defer binary.LittleEndian.PutUint32(pkt[8:12], 0xcafebabe)
	var sum uint32
	for i := uint32(0); i < limit; i++ {
		if i == 8_000 {
			break
		}
		sum += i
	}
	binary.LittleEndian.PutUint32(pkt[4:8], sum)
	return ruraq.Pass
}

func IterNumLargeConstantLoop(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}
	var sum uint64
	for i := 0; i < 50_000; i++ {
		sum += uint64(i)
	}
	binary.LittleEndian.PutUint64(pkt[0:8], sum)
	return ruraq.Pass
}

func IterNumDynamicBoundedLoop(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}
	n := binary.LittleEndian.Uint32(pkt[0:4])
	if n > 100_000 {
		return ruraq.Drop
	}
	var sum uint32
	for i := uint32(0); i < n; i++ {
		sum += i
	}
	binary.LittleEndian.PutUint32(pkt[4:8], sum)
	return ruraq.Pass
}

func IterNumSmallConstantLoop(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}
	var sum uint32
	for i := 0; i < 16; i++ {
		sum += uint32(i)
	}
	binary.LittleEndian.PutUint32(pkt[0:4], sum)
	return ruraq.Pass
}

func IterNumBreakDeferLoop(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 12 {
		return ruraq.Drop
	}
	limit := binary.LittleEndian.Uint32(pkt[0:4])
	if limit > 100_000 {
		return ruraq.Drop
	}
	defer binary.LittleEndian.PutUint32(pkt[8:12], 0xdeadbeef)
	var sum uint32
	for i := uint32(0); i < limit; i++ {
		if i == 10_000 {
			break
		}
		sum += i
	}
	binary.LittleEndian.PutUint32(pkt[4:8], sum)
	return ruraq.Pass
}

func factorialRecursive(n uint32) uint32 {
	if n == 0 {
		return 1
	}
	return n * factorialRecursive(n-1)
}

func FactorialConstants(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	var value uint32
	switch binary.LittleEndian.Uint32(pkt[0:4]) {
	case 0:
		value = factorialRecursive(0)
	case 1:
		value = factorialRecursive(1)
	case 2:
		value = factorialRecursive(2)
	case 3:
		value = factorialRecursive(3)
	case 4:
		value = factorialRecursive(4)
	case 5:
		value = factorialRecursive(5)
	case 6:
		value = factorialRecursive(6)
	case 7:
		value = factorialRecursive(7)
	case 8:
		value = factorialRecursive(8)
	case 9:
		value = factorialRecursive(9)
	case 10:
		value = factorialRecursive(10)
	case 11:
		value = factorialRecursive(11)
	case 12:
		value = factorialRecursive(12)
	default:
		return ruraq.Drop
	}
	binary.LittleEndian.PutUint32(pkt[4:8], value)
	return ruraq.Pass
}

func evenRecursive(n uint32) uint32 {
	if n == 0 {
		return 1
	}
	return oddRecursive(n - 1)
}

func oddRecursive(n uint32) uint32 {
	if n == 0 {
		return 0
	}
	return evenRecursive(n - 1)
}

func MutualRecursionConstants(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	binary.LittleEndian.PutUint32(pkt[0:4], evenRecursive(8))
	return ruraq.Pass
}

func FactorialBoundedInput(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	n := binary.LittleEndian.Uint32(pkt[0:4])
	if n > 15 {
		return ruraq.Drop
	}
	binary.LittleEndian.PutUint32(pkt[4:8], factorialRecursive(n))
	return ruraq.Pass
}

func FactorialBeyondSpecializationLimit(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	n := binary.LittleEndian.Uint32(pkt[0:4])
	if n > 16 {
		return ruraq.Drop
	}
	binary.LittleEndian.PutUint32(pkt[4:8], factorialRecursive(n))
	return ruraq.Pass
}

func FactorialBeyondDepthBudget(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	n := binary.LittleEndian.Uint32(pkt[0:4])
	if n != 65 {
		return ruraq.Drop
	}
	binary.LittleEndian.PutUint32(pkt[4:8], factorialRecursive(n))
	return ruraq.Pass
}

func MutualRecursionBoundedInput(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	n := binary.LittleEndian.Uint32(pkt[0:4])
	if n > 8 {
		return ruraq.Drop
	}
	binary.LittleEndian.PutUint32(pkt[4:8], evenRecursive(n))
	return ruraq.Pass
}

func UnboundedRecursiveInput(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	binary.LittleEndian.PutUint32(pkt[0:4], factorialRecursive(binary.LittleEndian.Uint32(pkt[0:4])))
	return ruraq.Pass
}

func UnboundedMutualRecursiveInput(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	binary.LittleEndian.PutUint32(pkt[0:4], evenRecursive(binary.LittleEndian.Uint32(pkt[0:4])))
	return ruraq.Pass
}

func divergingRecursive(n uint32) uint32 {
	return divergingRecursive(n)
}

func NonTerminatingConstantRecursion(ctx *ruraq.XDP) ruraq.Verdict {
	return ruraq.Verdict(divergingRecursive(0))
}

func recursive(value uint32) uint32 {
	return recursive(value)
}

func RecursiveCall(ctx *ruraq.Tracepoint) {
	HelperOutputs[0] = uint64(recursive(uint32(os.Getpid())))
}

func LoopPlanStatic() {
	for index := uint32(0); index < 32; index++ {
	}
}

func LoopPlanDynamic(limit uint32) {
	for index := uint32(0); index < limit; index++ {
	}
}

func LoopPlanMutated() {
	limit := uint32(8)
	for index := uint32(0); index < limit; index++ {
		limit--
	}
}

func LoopPlanAscendingStep() {
	for index := uint32(1); index < 10; index += 3 {
	}
}

func LoopPlanDescendingStep() {
	for index := int32(10); index > 0; index -= 3 {
	}
}

func LoopPlanDescendingInclusive() {
	for index := int32(10); index >= 2; index -= 2 {
	}
}

func LoopPlanReversedCondition() {
	for index := int32(5); 0 < index; index-- {
	}
}

func ControlBPFThrow(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}
	if pkt[0] == 0xff {
		panic("xdp abort")
	}
	pkt[1] = pkt[0] ^ 0x5a
	return ruraq.Pass
}

func ControlMayGotoLoop(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 12 {
		return ruraq.Drop
	}
	limit := binary.LittleEndian.Uint32(pkt[0:4])
	if limit > 512 {
		limit = 512
	}
	var sum uint32
	for i := uint32(0); i < limit; i++ {
		sum += i
	}
	binary.LittleEndian.PutUint32(pkt[4:8], sum)
	return ruraq.Pass
}

var IterCounts [8]uint64

func ControlIterTasks(_ *ruraq.Syscall) error {
	IterCounts[0] = 0
	for range ruraq.Tasks() {
		IterCounts[0]++
		if IterCounts[0] >= 4 {
			break
		}
	}
	if IterCounts[0] == 0 {
		return syscall.EIO
	}
	return nil
}

func ControlIterTaskThreads(_ *ruraq.Syscall, task *ruraq.Task) error {
	if task == nil {
		return syscall.EIO
	}
	IterCounts[1] = 0
	for range task.Threads() {
		IterCounts[1]++
		if IterCounts[1] >= 4 {
			break
		}
	}
	if IterCounts[1] == 0 {
		return syscall.EIO
	}
	return nil
}

func ControlIterTaskVMAs(_ *ruraq.Syscall, task *ruraq.Task) error {
	if task == nil {
		return syscall.EIO
	}
	IterCounts[2] = 0
	var initFailed bool
	for _, err := range task.VMAs() {
		if err != nil {
			initFailed = true
			break
		}
		IterCounts[2]++
		if IterCounts[2] >= 4 {
			break
		}
	}
	if initFailed {
		return syscall.EIO
	}
	return nil
}

func ControlIterCgroupTasks(_ *ruraq.Syscall) error {
	cg := ruraq.CgroupFromID(1)
	if cg == nil {
		return nil
	}
	IterCounts[3] = 0
	for range cg.Tasks() {
		IterCounts[3]++
		if IterCounts[3] >= 4 {
			break
		}
	}
	return nil
}

func ControlIterCgroupDescendants(_ *ruraq.Syscall) error {
	cg := ruraq.CgroupFromID(1)
	if cg == nil {
		return nil
	}
	IterCounts[4] = 0
	for range cg.Descendants() {
		IterCounts[4]++
		if IterCounts[4] >= 4 {
			break
		}
	}
	return nil
}

func ControlIterBits(_ *ruraq.Syscall) error {
	IterCounts[5] = 0
	words := [2]uint64{0x5, 0xa}
	var sum uint64
	for i, word := range words {
		for word != 0 {
			bit := bits.TrailingZeros64(word)
			sum += uint64(i*64+bit) + 1
			word &= word - 1
		}
	}
	IterCounts[5] = sum
	// Bits set in {0x5, 0xa}: 0, 2, 65, 67 -> sum(bit+1) = 1 + 3 + 66 + 68 = 138.
	if IterCounts[5] != 138 {
		return syscall.EIO
	}
	return nil
}

func ControlBitScanStable(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 16 {
		return ruraq.Drop
	}
	words := [2]uint64{
		binary.LittleEndian.Uint64(pkt[0:8]),
		binary.LittleEndian.Uint64(pkt[8:16]),
	}
	var sum uint32
	for i, word := range words {
		for word != 0 {
			bit := bits.TrailingZeros64(word)
			sum += uint32(i*64 + bit + 1)
			word &= word - 1
		}
	}
	binary.LittleEndian.PutUint32(pkt[0:4], sum)
	return ruraq.Pass
}

func ControlBitScanMutated(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 16 {
		return ruraq.Drop
	}
	words := [2]uint64{
		binary.LittleEndian.Uint64(pkt[0:8]),
		binary.LittleEndian.Uint64(pkt[8:16]),
	}
	var sum uint32
	for i := range words {
		if i == 0 {
			words[1] = 0
		}
		word := words[i]
		for word != 0 {
			bit := bits.TrailingZeros64(word)
			sum += uint32(i*64 + bit + 1)
			word &= word - 1
		}
	}
	binary.LittleEndian.PutUint32(pkt[0:4], sum)
	return ruraq.Pass
}

func ControlIterKmemCaches(_ *ruraq.Syscall) error {
	IterCounts[6] = 0
	for range ruraq.KmemCaches() {
		IterCounts[6]++
		if IterCounts[6] >= 4 {
			break
		}
	}
	if IterCounts[6] == 0 {
		return syscall.EIO
	}
	return nil
}

func ControlIterDMABufs(_ *ruraq.Syscall) error {
	IterCounts[7] = 0
	for range ruraq.DMABufs() {
		IterCounts[7]++
		if IterCounts[7] >= 4 {
			break
		}
	}
	return nil
}

func LoopPlanExactUnequalStride() {
	for index := uint32(0); index != 12; index += 3 {
	}
}

func LoopPlanUnreachableUnequalStride() {
	for index := uint32(0); index != 10; index += 4 {
	}
}

func LoopPlanAscendingWrap() {
	for index := uint8(254); index <= 255; index++ {
	}
}

func LoopPlanDynamicDescending(limit uint32) {
	for index := uint32(15); index > limit; index-- {
	}
}

func LoopPlanDynamicNonUnit(limit uint32) {
	for index := uint32(0); index < limit; index += 2 {
	}
}

func LoopPlanDynamicInclusive(limit uint32) {
	for index := uint32(0); index <= limit; index++ {
	}
}

func LoopPlanDynamicStringLength(value string) {
	for index := 0; index < len(value); index++ {
	}
}

func LoopPlanAscendingStatic() {
	index := uint8(1)
	for {
		if index >= uint8(6) {
			break
		}
		index++
	}
}

func LoopPlanDescendingStatic() {
	index := int8(7)
	for {
		if index <= int8(2) {
			break
		}
		index--
	}
}

func LoopPlanAscendingDynamic(limit uint32) {
	index := uint32(0)
	for {
		if index >= limit {
			break
		}
		index++
	}
}

func LoopPlanDynamicStride(limit uint32) {
	index := uint32(0)
	for {
		if index >= limit {
			break
		}
		index += 2
	}
}

func LoopPlanMutatedBound(limit uint32) {
	index := uint32(0)
	for {
		if index >= limit {
			break
		}
		limit++
		index++
	}
}

func LoopPlanSkippedProgress(limit uint32) {
	index := uint32(0)
	for {
		if index >= limit {
			break
		}
		if index == 1 {
			continue
		}
		index++
	}
}

func LoopPlanWrongDirection() {
	index := uint32(0)
	for {
		if index <= 5 {
			break
		}
		index++
	}
}

func LoopPlanInclusiveWrap() {
	index := uint8(254)
	for {
		if index > uint8(255) {
			break
		}
		index++
	}
}

func BPFLoopLargeSum(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 12 {
		return ruraq.Drop
	}
	limit := binary.LittleEndian.Uint32(pkt[0:4])
	stop := binary.LittleEndian.Uint32(pkt[4:8])
	if limit > 500 {
		limit = 500
	}
	var sum uint32
	for i := uint32(0); i < limit; i++ {
		if i == stop {
			break
		}
		sum += i
	}
	binary.LittleEndian.PutUint32(pkt[8:12], sum)
	return ruraq.Pass
}

func paritySeqU32(start, step, count uint32) iter.Seq[uint32] {
	return func(yield func(uint32) bool) {
		val := start
		for i := uint32(0); i < count && i < 16; i++ {
			if !yield(val) {
				return
			}
			val += step
		}
	}
}

func paritySeq2Pairs(base, count uint32) iter.Seq2[uint32, uint32] {
	return func(yield func(uint32, uint32) bool) {
		for i := uint32(0); i < count && i < 12; i++ {
			if !yield(i, base^((i+1)*0x11)) {
				return
			}
		}
	}
}

func IterSeqEarlyBreak(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 32 {
		return ruraq.Drop
	}
	start := binary.LittleEndian.Uint32(pkt[0:4])
	step := binary.LittleEndian.Uint32(pkt[4:8]) & 0xff
	limit := binary.LittleEndian.Uint32(pkt[8:12])
	stopIdx := binary.LittleEndian.Uint32(pkt[12:16]) & 7

	var seqSum, seqCount uint32
	for v := range paritySeqU32(start, step, 12) {
		seqSum += v
		seqCount++
		if seqSum >= limit && seqCount >= 2 {
			break
		}
	}

	var seq2Acc, seq2LastK uint32
	for k, v := range paritySeq2Pairs(start, 10) {
		seq2Acc = (seq2Acc << 3) ^ (seq2Acc >> 5) ^ (v + k*13)
		seq2LastK = k
		if k == stopIdx {
			break
		}
	}

	binary.LittleEndian.PutUint32(pkt[16:20], seqSum)
	binary.LittleEndian.PutUint32(pkt[20:24], seqCount)
	binary.LittleEndian.PutUint32(pkt[24:28], seq2Acc)
	binary.LittleEndian.PutUint32(pkt[28:32], seq2LastK)
	if (seqSum^seq2Acc)&1 == 0 {
		return ruraq.Pass
	}
	return ruraq.Drop
}

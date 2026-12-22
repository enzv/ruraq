// SPDX-License-Identifier: (GPL-2.0-only OR BSD-2-Clause)
// Copyright Authors of Ruraq

package fixtures

import "encoding/binary"
import "ruraq.dev"

func FallthroughSwitch(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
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
	return ruraq.XDPPass
}

func ParallelAssignmentCycle(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.XDPDrop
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
	return ruraq.XDPPass
}

func LoopControl(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	stop := uint32(uint32(pkt[0]))
	swapAt := uint32(uint32(pkt[1]))
	packetResult := loopControl(stop, swapAt)
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.XDPPass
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

func LoopCarriedSwap(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	first, second := uint32(3), uint32(9)
	for index := uint32(0); index < 7; index++ {
		first, second = second, first
	}
	packetResult := first*10 + second
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.XDPPass
}

func LabeledLoop(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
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
	return ruraq.XDPPass
}

func LabeledContinue(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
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
	return ruraq.XDPPass
}

func NestedLoops(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	var total uint32
	for outer := uint32(0); outer < 4; outer++ {
		for inner := uint32(0); inner < 3; inner++ {
			total += outer + inner
		}
	}
	packetResult := total
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.XDPPass
}

func DynamicBoundedLoop(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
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
	return ruraq.XDPPass
}

// DynamicForLoopBoundCompileOnly preserves coverage of a packet-derived
// for-loop bound. Older kernel verifiers can exceed their instruction budget
// when asked to load this form, so kernel runtime tests use DynamicBoundedLoop.
func DynamicForLoopBoundCompileOnly(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	limit := uint32(uint32(pkt[0]) & 0x0f)
	var total uint32
	for index := uint32(0); index < limit; index++ {
		total += index
	}
	binary.LittleEndian.PutUint32(pkt[0:4], total)
	return ruraq.XDPPass
}

func SignedNonzeroStartLoop(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	var total int32
	for index := int32(-3); index <= 2; index++ {
		total += index
	}
	packetResult := uint32(total)
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.XDPPass
}

func LoopEarlyReturn(ctx *ruraq.Tracepoint) {
	for value := int32(1); value > 0; value++ {
		if value == 2 {
			_ = value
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
	_ = total
}

func LoopAddressedBound(ctx *ruraq.Tracepoint) {
	bound := int32(8)
	pointer := &bound
	var total int32
	for value := int32(0); value < bound; value++ {
		*pointer = 0
		total += value
	}
	_ = total
}

func LoopLEQAtMaximum(ctx *ruraq.Tracepoint) {
	var total int32
	for index := uint32(0); index <= 0xffffffff; index++ {
		total += int32(index)
	}
	_ = total
}

func LoopGotoBypassesPost(ctx *ruraq.Tracepoint) {
	var total int32
	for index := int32(0); index < 8; index++ {
	again:
		total += index
		goto again
	}
	_ = total
}

func SteppedAscendingLoop(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	var total uint32
	for index := uint32(1); index < 10; index += 3 {
		total += index
	}
	binary.LittleEndian.PutUint32(pkt[0:4], total)
	return ruraq.XDPPass
}

func SteppedDescendingLoop(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	var total int32
	for index := int32(10); index > 0; index -= 3 {
		total += index
	}
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(total))
	return ruraq.XDPPass
}

func SteppedInclusiveDescendingLoop(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	var total int32
	for index := int32(10); index >= 2; index -= 2 {
		total += index
	}
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(total))
	return ruraq.XDPPass
}

func ReversedConditionLoop(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	var total int32
	for index := int32(5); 0 < index; index-- {
		total += index
	}
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(total))
	return ruraq.XDPPass
}

func ExactUnequalStrideLoop(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	var total uint32
	for index := uint32(0); index != 12; index += 3 {
		total += index
	}
	binary.LittleEndian.PutUint32(pkt[0:4], total)
	return ruraq.XDPPass
}

func DynamicDescendingLoopCompileOnly(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	limit := uint32(uint32(pkt[0]))
	var total uint32
	for index := uint32(15); index > limit; index-- {
		total += index
	}
	binary.LittleEndian.PutUint32(pkt[0:4], total)
	return ruraq.XDPPass
}

func DescendingLoopWithRuntimeThreshold(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	threshold := uint32(uint32(pkt[0]))
	var total uint32
	for index := uint32(15); index > 0; index-- {
		if index > threshold {
			total += index
		}
	}
	binary.LittleEndian.PutUint32(pkt[0:4], total)
	return ruraq.XDPPass
}

func UnreachableUnequalStrideLoop(ctx *ruraq.XDP) ruraq.XDPAction {
	for index := uint32(0); index != 10; index += 4 {
	}
	return ruraq.XDPPass
}

func AscendingInclusiveOverflowLoop(ctx *ruraq.XDP) ruraq.XDPAction {
	for index := uint8(254); index <= 255; index++ {
	}
	return ruraq.XDPPass
}

func BreakControlledAscendingLoop(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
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
	return ruraq.XDPPass
}

func BreakControlledDescendingLoop(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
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
	return ruraq.XDPPass
}

func BreakControlledRuntimeBoundCompileOnly(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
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
	return ruraq.XDPPass
}

func BreakControlledMutatedBoundRejected(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 1 {
		return ruraq.XDPDrop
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
	return ruraq.XDPPass
}

func BreakControlledInclusiveWrapRejected(ctx *ruraq.XDP) ruraq.XDPAction {
	index := uint8(254)
	for {
		if index > 255 {
			break
		}
		index++
	}
	return ruraq.XDPPass
}

func DynamicIntegerRange(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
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
	return ruraq.XDPPass
}

type RangeArrayCounter struct {
	calls uint32
}

func (counter *RangeArrayCounter) next() [3]uint32 {
	counter.calls++
	return [3]uint32{1, 2, 3}
}

func RangeArray(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	values := [4]uint32{1, 2, 3, 4}
	var total uint32
	for index, value := range values {
		total += uint32(index) + value
	}
	packetResult := total
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.XDPPass
}

func RangeArrayValueCopies(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 20 {
		return ruraq.XDPDrop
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
	return ruraq.XDPPass
}

func RangeArrayIndexOnlyExpressionEvaluatedOnce(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	var counter RangeArrayCounter
	var total uint32
	for index := range counter.next() {
		total += uint32(index)
	}
	packetResult := total + counter.calls*10
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.XDPPass
}

func RangeArrayIndexOnlyConstantLengthSkipsExpression(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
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
	return ruraq.XDPPass
}

func RangeNilPointerArrayValues(ctx *ruraq.XDP) ruraq.XDPAction {
	var values *[3]uint32
	var total uint32
	for index, value := range *values {
		total += uint32(index) + value
	}
	return ruraq.XDPAction(total)
}

func RangeArrayExpressionEvaluatedOnce(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	var counter RangeArrayCounter
	var total uint32
	for _, value := range counter.next() {
		total += value
	}
	packetResult := total + counter.calls*10
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.XDPPass
}

func RangePointerArray(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 20 {
		return ruraq.XDPDrop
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
	return ruraq.XDPPass
}

func RangeIntegerMax(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	var total int
	for index := range 32 {
		total += index
	}
	packetResult := uint32(total)
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.XDPPass
}

func RangeIntegerTooLarge(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	var total int
	for index := range 33 {
		total += index
	}
	packetResult := uint32(total)
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.XDPPass
}

func RangeIntegerDynamic(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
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
	return ruraq.XDPPass
}

// SPDX-License-Identifier: (GPL-2.0-only OR BSD-2-Clause)
// Copyright Authors of Ruraq

package fixtures

import "encoding/binary"
import "ruraq.dev"

var ChannelRoundTripQueue = make(chan uint32, 2)
var ChannelFullQueue = make(chan uint32, 2)
var ChannelEmptyQueue = make(chan uint32, 1)
var ChannelLengthQueue = make(chan uint32, 3)
var ChannelAliasQueue = make(chan uint32, 1)
var ChannelAlias = ChannelAliasQueue
var ChannelIndependentA = make(chan uint32, 1)
var ChannelIndependentB = make(chan uint32, 1)
var ChannelWrapQueue = make(chan uint32, 2)
var ChannelRecordQueue = make(chan ChannelRecord, 1)
var ChannelPaddedQueue = make(chan ChannelPadded, 1)
var ChannelNestedQueue = make(chan ChannelNested, 1)
var ChannelInitMutationQueue = make(chan uint32, 1)
var ChannelNil chan uint32
var ChannelUnbuffered = make(chan uint32)
var ChannelPointerQueue = make(chan *uint32, 1)
var ChannelAmbiguousA = make(chan uint32, 1)
var ChannelAmbiguousB = make(chan uint32, 1)
var ChannelConcurrentQueue = make(chan uint32, 8)
var ChannelAsyncQueue = make(chan uint32, 1)
var ChannelAsyncSelectLeftQueue = make(chan uint32, 1)
var ChannelAsyncSelectRightQueue = make(chan uint64, 1)
var ChannelLaunchFailureQueue = make(chan uint32, 1)
var ChannelTCQueue = make(chan uint32, 1)
var ChannelTracepointQueue = make(chan uint32, 1)
var ChannelSelectQueue = make(chan uint32, 2)
var ChannelEvaluationQueue = make(chan uint32, 1)
var ChannelEvaluationByteQueue = make(chan uint8, 1)
var ChanAsync = make(ruraq.Array[uint32], 4)
var ChanAsyncSelect = make(ruraq.Array[uint32], 7)
var ChanEffects = make(ruraq.Array[uint32], 1)
var ChanLaunchFail = make(ruraq.Array[uint32], 3)

type ChannelRecord struct {
	Sequence uint32
	Pair     [2]uint16
}

type ChannelPadded struct {
	Kind uint8
	PID  uint32
}

type ChannelNested struct {
	Footer [2]struct {
		Kind  uint8
		Count uint16
	}
}

func init() {
	ChannelInitMutationQueue = nil
}

func ChannelRoundTrip(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.XDPDrop
	}

	value := binary.LittleEndian.Uint32(pkt[4:8])
	sent := false
	select {
	case ChannelRoundTripQueue <- value:
		sent = true
	default:
	}

	var received uint32
	receivedOK := false
	select {
	case received, receivedOK = <-ChannelRoundTripQueue:
	default:
	}
	if !sent || !receivedOK {
		return ruraq.XDPDrop
	}
	binary.LittleEndian.PutUint32(pkt[0:4], received)
	return ruraq.XDPPass
}

func ChannelSelectDefaultWhenFull(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.XDPDrop
	}

	accepted := uint32(0)
	select {
	case ChannelFullQueue <- 11:
		accepted |= 1
	default:
	}
	select {
	case ChannelFullQueue <- 22:
		accepted |= 2
	default:
	}
	select {
	case ChannelFullQueue <- 33:
		accepted |= 4
	default:
	}
	binary.LittleEndian.PutUint32(pkt[0:4], accepted)
	binary.LittleEndian.PutUint32(pkt[4:8], uint32(len(ChannelFullQueue)))
	return ruraq.XDPPass
}

func ChannelSelectDefaultWhenEmpty(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	value := uint32(99)
	receivedOK := true
	select {
	case value, receivedOK = <-ChannelEmptyQueue:
	default:
	}
	binary.LittleEndian.PutUint32(pkt[0:4], value)
	if receivedOK {
		return ruraq.XDPPass
	}
	return ruraq.XDPDrop
}

func ChannelLengthCapacity(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 16 {
		return ruraq.XDPDrop
	}

	before := uint32(len(ChannelLengthQueue))
	capacity := uint32(cap(ChannelLengthQueue))
	select {
	case ChannelLengthQueue <- 7:
	default:
	}
	afterSend := uint32(len(ChannelLengthQueue))
	var received uint32
	select {
	case received = <-ChannelLengthQueue:
	default:
	}
	afterReceive := uint32(len(ChannelLengthQueue))
	binary.LittleEndian.PutUint32(pkt[0:4], before)
	binary.LittleEndian.PutUint32(pkt[4:8], capacity)
	binary.LittleEndian.PutUint32(pkt[8:12], afterSend)
	binary.LittleEndian.PutUint32(pkt[12:16], afterReceive)
	if received != 7 {
		return ruraq.XDPDrop
	}
	return ruraq.XDPPass
}

func ChannelAliasIdentity(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	select {
	case ChannelAlias <- 41:
	default:
		return ruraq.XDPDrop
	}
	var received uint32
	select {
	case received = <-ChannelAliasQueue:
	default:
		return ruraq.XDPDrop
	}
	binary.LittleEndian.PutUint32(pkt[0:4], received)
	return ruraq.XDPPass
}

func ChannelLocalAliasIdentity(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	queue := ChannelAliasQueue
	select {
	case queue <- 43:
	default:
		return ruraq.XDPDrop
	}
	var received uint32
	select {
	case received = <-queue:
	default:
		return ruraq.XDPDrop
	}
	binary.LittleEndian.PutUint32(pkt[0:4], received)
	return ruraq.XDPPass
}

func channelTransfer(queue chan uint32, value uint32) uint32 {
	select {
	case queue <- value:
	default:
	}
	var received uint32
	select {
	case received = <-queue:
	default:
	}
	return received
}

func ChannelCallsiteIdentity(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	value := channelTransfer(ChannelAliasQueue, 47)
	binary.LittleEndian.PutUint32(pkt[0:4], value)
	return ruraq.XDPPass
}

func ChannelIndependentStorage(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.XDPDrop
	}

	accepted := uint32(0)
	select {
	case ChannelIndependentA <- 11:
		accepted |= 1
	default:
	}
	select {
	case ChannelIndependentB <- 22:
		accepted |= 2
	default:
	}
	select {
	case ChannelIndependentA <- 33:
		accepted |= 4
	default:
	}
	var fromB uint32
	select {
	case fromB = <-ChannelIndependentB:
		accepted |= 8
	default:
	}
	binary.LittleEndian.PutUint32(pkt[0:4], accepted)
	binary.LittleEndian.PutUint32(pkt[4:8], fromB)
	return ruraq.XDPPass
}

func PersistentChannelFIFO(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 12 {
		return ruraq.XDPDrop
	}

	select {
	case ChannelWrapQueue <- 11:
	default:
		return ruraq.XDPDrop
	}
	select {
	case ChannelWrapQueue <- 22:
	default:
		return ruraq.XDPDrop
	}
	var first uint32
	select {
	case first = <-ChannelWrapQueue:
	default:
		return ruraq.XDPDrop
	}
	select {
	case ChannelWrapQueue <- 33:
	default:
		return ruraq.XDPDrop
	}
	var second, third uint32
	select {
	case second = <-ChannelWrapQueue:
	default:
		return ruraq.XDPDrop
	}
	select {
	case third = <-ChannelWrapQueue:
	default:
		return ruraq.XDPDrop
	}
	binary.LittleEndian.PutUint32(pkt[0:4], first)
	binary.LittleEndian.PutUint32(pkt[4:8], second)
	binary.LittleEndian.PutUint32(pkt[8:12], third)
	return ruraq.XDPPass
}

func ChannelAggregateSnapshot(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.XDPDrop
	}

	record := ChannelRecord{Sequence: 51, Pair: [2]uint16{12, 34}}
	select {
	case ChannelRecordQueue <- record:
	default:
		return ruraq.XDPDrop
	}
	record.Sequence = 99
	record.Pair[0] = 98
	var received ChannelRecord
	select {
	case received = <-ChannelRecordQueue:
	default:
		return ruraq.XDPDrop
	}
	binary.LittleEndian.PutUint32(pkt[0:4], received.Sequence)
	binary.LittleEndian.PutUint16(pkt[4:6], uint16(uint32(received.Pair[0])))
	binary.LittleEndian.PutUint16(pkt[6:8], uint16(uint32(received.Pair[1])))
	return ruraq.XDPPass
}

func ChannelPaddedSnapshot(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.XDPDrop
	}

	event := ChannelPadded{Kind: 7, PID: 0x12345678}
	select {
	case ChannelPaddedQueue <- event:
	default:
		return ruraq.XDPDrop
	}
	event.Kind = 99
	event.PID = 0xabcdef01
	var received ChannelPadded
	select {
	case received = <-ChannelPaddedQueue:
	default:
		return ruraq.XDPDrop
	}
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(received.Kind))
	binary.LittleEndian.PutUint32(pkt[4:8], received.PID)
	return ruraq.XDPPass
}

func ChannelNestedArraySnapshot(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.XDPDrop
	}

	value := ChannelNested{
		Footer: [2]struct {
			Kind  uint8
			Count uint16
		}{{Kind: 3, Count: 0x7788}, {Kind: 4, Count: 0x99aa}},
	}
	select {
	case ChannelNestedQueue <- value:
	default:
		return ruraq.XDPDrop
	}
	value.Footer[0].Kind = 0
	value.Footer[1].Count = 0
	var received ChannelNested
	select {
	case received = <-ChannelNestedQueue:
	default:
		return ruraq.XDPDrop
	}
	firstFooter := uint32(received.Footer[0].Kind) | uint32(received.Footer[0].Count)<<16
	secondFooter := uint32(received.Footer[1].Kind) | uint32(received.Footer[1].Count)<<16
	binary.LittleEndian.PutUint32(pkt[0:4], firstFooter)
	binary.LittleEndian.PutUint32(pkt[4:8], secondFooter)
	return ruraq.XDPPass
}

func ChannelInitMutationUnsupported(ctx *ruraq.XDP) ruraq.XDPAction {
	select {
	case ChannelInitMutationQueue <- 1:
	default:
	}
	return ruraq.XDPPass
}

func channelOperandWithSideEffect() uint32 {
	ChanEffects.Update(0, 0xc0ffee)
	return 73
}

func recordChannelEvaluationStep(step uint32) {
	sequence := ChanEffects.Lookup(0)
	if sequence != nil {
		ChanEffects.Update(0, *sequence*10+step)
	}
}

func channelEvaluationQueueFirst() chan uint32 {
	recordChannelEvaluationStep(1)
	return ChannelEvaluationQueue
}

func channelEvaluationValueSecond() uint32 {
	recordChannelEvaluationStep(2)
	return 7
}

func channelEvaluationQueueThird() chan uint32 {
	recordChannelEvaluationStep(3)
	return ChannelEvaluationQueue
}

func channelEvaluationValueFourth() uint32 {
	recordChannelEvaluationStep(4)
	return 8
}

func channelReceiveTargetIndex() uint8 {
	recordChannelEvaluationStep(5)
	return 1
}

func ChannelNilSendEvaluatesOperand(ctx *ruraq.XDP) ruraq.XDPAction {
	select {
	case ChannelNil <- channelOperandWithSideEffect():
	default:
	}
	return ruraq.XDPPass
}

func ChannelSendOperandEvaluationOrder(ctx *ruraq.XDP) ruraq.XDPAction {
	select {
	case ChannelEvaluationQueue <- 55:
	default:
		return ruraq.XDPDrop
	}

	select {
	case channelEvaluationQueueFirst() <- channelEvaluationValueSecond():
	case channelEvaluationQueueThird() <- channelEvaluationValueFourth():
	default:
	}

	if len(ChannelEvaluationQueue) != 1 {
		return ruraq.XDPDrop
	}
	return ruraq.XDPPass
}

func ChannelReceiveLHSSelected(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.XDPDrop
	}

	if !ChanEffects.Update(0, 0) {
		return ruraq.XDPDrop
	}
	select {
	case ChannelEvaluationByteQueue <- 77:
	default:
		return ruraq.XDPDrop
	}
	var destination [2]uint8
	select {
	case destination[channelReceiveTargetIndex()&1] = <-ChannelEvaluationByteQueue:
	default:
		return ruraq.XDPDrop
	}
	sequence := ChanEffects.Lookup(0)
	if sequence == nil {
		return ruraq.XDPDrop
	}
	if *sequence != 5 {
		return ruraq.XDPDrop
	}
	if destination[1] != 77 {
		return ruraq.XDPDrop
	}
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(destination[1]))
	binary.LittleEndian.PutUint32(pkt[4:8], *sequence)
	return ruraq.XDPPass
}

func ChannelReceiveLHSDefault(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.XDPDrop
	}

	if !ChanEffects.Update(0, 0) {
		return ruraq.XDPDrop
	}
	var destination [2]uint8
	select {
	case destination[channelReceiveTargetIndex()&1] = <-ChannelEvaluationByteQueue:
	default:
	}
	sequence := ChanEffects.Lookup(0)
	if sequence == nil {
		return ruraq.XDPDrop
	}
	if *sequence != 0 {
		return ruraq.XDPDrop
	}
	if destination[0] != 0 {
		return ruraq.XDPDrop
	}
	binary.LittleEndian.PutUint32(pkt[0:4], *sequence)
	binary.LittleEndian.PutUint32(pkt[4:8], uint32(destination[0]))
	return ruraq.XDPPass
}

func ChannelNilLengthCapacity(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.XDPDrop
	}

	binary.LittleEndian.PutUint32(pkt[0:4], uint32(len(ChannelNil)))
	binary.LittleEndian.PutUint32(pkt[4:8], uint32(cap(ChannelNil)))
	return ruraq.XDPPass
}

func ChannelConcurrentOperations(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.XDPDrop
	}

	operation := binary.LittleEndian.Uint32(pkt[0:4])
	if operation == 2 {
		binary.LittleEndian.PutUint32(pkt[0:4], uint32(len(ChannelConcurrentQueue)))
		return ruraq.XDPPass
	}
	if operation == 0 {
		value := binary.LittleEndian.Uint32(pkt[4:8])
		sent := false
		select {
		case ChannelConcurrentQueue <- value:
			sent = true
		default:
		}
		if sent {
			binary.LittleEndian.PutUint32(pkt[0:4], 1)
			return ruraq.XDPPass
		}
		return ruraq.XDPDrop
	}

	var value uint32
	receivedOK := false
	select {
	case value, receivedOK = <-ChannelConcurrentQueue:
	default:
	}
	binary.LittleEndian.PutUint32(pkt[0:4], value)
	binary.LittleEndian.PutUint32(pkt[4:8], boolToUint32(receivedOK))
	return ruraq.XDPPass
}

func boolToUint32(value bool) uint32 {
	if value {
		return 1
	}
	return 0
}

func channelAsyncReceive() {
	var value uint32
	receivedOK := false
	select {
	case value, receivedOK = <-ChannelAsyncQueue:
	default:
	}
	if receivedOK {
		ChanAsync.Update(0, value)
	}
}

func ChannelAsyncCallbackReceive(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.XDPDrop
	}

	select {
	case ChannelAsyncQueue <- binary.LittleEndian.Uint32(pkt[4:8]):
	default:
		return ruraq.XDPDrop
	}
	go channelAsyncReceive()
	return ruraq.XDPPass
}

func channelAsyncSelectReceive() {
	request := ChanAsyncSelect.Lookup(6)
	if request == nil {
		return
	}
	requestValue := *request

	selected, low, high := uint32(3), uint32(0), uint32(0)
	select {
	case low = <-ChannelAsyncSelectLeftQueue:
		selected = 1
	case value := <-ChannelAsyncSelectRightQueue:
		selected, low, high = 2, uint32(value), uint32(value>>32)
	default:
		return
	}

	if !ChanAsyncSelect.Update(0, selected) || !ChanAsyncSelect.Update(1, low) ||
		!ChanAsyncSelect.Update(2, high) ||
		!ChanAsyncSelect.Update(3, uint32(len(ChannelAsyncSelectLeftQueue))) ||
		!ChanAsyncSelect.Update(4, uint32(len(ChannelAsyncSelectRightQueue))) {
		return
	}
	ChanAsyncSelect.Update(5, requestValue)
}

func ChannelAsyncCallbackMultiSelect(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.XDPDrop
	}

	select {
	case <-ChannelAsyncSelectLeftQueue:
	default:
	}
	select {
	case <-ChannelAsyncSelectRightQueue:
	default:
	}

	request := binary.LittleEndian.Uint32(pkt[4:8])
	if !ChanAsyncSelect.Update(5, 0) || !ChanAsyncSelect.Update(6, request) {
		return ruraq.XDPDrop
	}
	select {
	case ChannelAsyncSelectLeftQueue <- request:
	default:
		return ruraq.XDPDrop
	}
	select {
	case ChannelAsyncSelectRightQueue <- uint64(request)<<32 | uint64(request^0xffffffff):
	default:
		return ruraq.XDPDrop
	}
	go channelAsyncSelectReceive()
	return ruraq.XDPPass
}

func channelLaunchFailureNoop(value uint32) {}

func ChannelSendThenLaunchFailure(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	value := binary.LittleEndian.Uint32(pkt[0:4])
	select {
	case ChannelLaunchFailureQueue <- value:
	default:
		return ruraq.XDPDrop
	}
	go channelLaunchFailureNoop(value)

	depth := uint32(len(ChannelLaunchFailureQueue))
	var received uint32
	receivedOK := false
	select {
	case received, receivedOK = <-ChannelLaunchFailureQueue:
	default:
	}
	ChanLaunchFail.Update(0, depth)
	ChanLaunchFail.Update(1, received)
	ChanLaunchFail.Update(2, boolToUint32(receivedOK))
	return ruraq.XDPPass
}

func ChannelTCBuffered(ctx *ruraq.TC) ruraq.TCAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.TCShot
	}

	select {
	case <-ChannelTCQueue:
	default:
	}
	value := binary.LittleEndian.Uint32(pkt[0:4])
	select {
	case ChannelTCQueue <- value:
	default:
		return ruraq.TCShot
	}
	if len(ChannelTCQueue) != 1 {
		return ruraq.TCShot
	}
	return ruraq.TCOK
}

func ChannelTracepointLockUnsupported(ctx *ruraq.Tracepoint) {
	var value uint32
	select {
	case value = <-ChannelTracepointQueue:
	default:
	}
	_ = int32(value)
}

func ChannelBlockingSend(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.XDPDrop
	}

	ChannelFullQueue <- binary.LittleEndian.Uint32(pkt[4:8])
	return ruraq.XDPPass
}

func ChannelBlockingReceive(ctx *ruraq.XDP) ruraq.XDPAction {
	return ruraq.XDPAction(<-ChannelFullQueue)
}

func ChannelBlockingSelect(ctx *ruraq.XDP) ruraq.XDPAction {
	select {
	case <-ChannelFullQueue:
	}
	return ruraq.XDPPass
}

func ChannelBlockingSendSelect(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.XDPDrop
	}

	select {
	case ChannelFullQueue <- binary.LittleEndian.Uint32(pkt[4:8]):
	}
	return ruraq.XDPPass
}

func ChannelBlockingMultiSelect(ctx *ruraq.XDP) ruraq.XDPAction {
	select {
	case <-ChannelFullQueue:
	case ChannelSelectQueue <- 7:
	}
	return ruraq.XDPPass
}

func ChannelMultipleSelectCases(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 12 {
		return ruraq.XDPDrop
	}

	select {
	case ChannelSelectQueue <- 1:
	default:
		return ruraq.XDPDrop
	}

	var received uint32
	selected := uint32(0)
	select {
	case received = <-ChannelSelectQueue:
		selected = 1
	case ChannelSelectQueue <- 2:
		selected = 2
	default:
		selected = 3
	}
	binary.LittleEndian.PutUint32(pkt[0:4], selected)
	binary.LittleEndian.PutUint32(pkt[4:8], uint32(len(ChannelSelectQueue)))
	binary.LittleEndian.PutUint32(pkt[8:12], received)
	return ruraq.XDPPass
}

func ChannelUnbufferedSelect(ctx *ruraq.XDP) ruraq.XDPAction {
	select {
	case ChannelUnbuffered <- 1:
	default:
	}
	return ruraq.XDPPass
}

func ChannelPointerElement(ctx *ruraq.XDP) ruraq.XDPAction {
	var value *uint32
	select {
	case ChannelPointerQueue <- value:
	default:
	}
	return ruraq.XDPPass
}

func ChannelCloseUnsupported(ctx *ruraq.XDP) ruraq.XDPAction {
	close(ChannelFullQueue)
	return ruraq.XDPPass
}

func ChannelRangeUnsupported(ctx *ruraq.XDP) ruraq.XDPAction {
	for range ChannelFullQueue {
		break
	}
	return ruraq.XDPPass
}

func ChannelAmbiguousLocalIdentity(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.XDPDrop
	}

	var queue chan uint32
	if binary.LittleEndian.Uint32(pkt[4:8]) != 0 {
		queue = ChannelAliasQueue
	}
	var value uint32
	select {
	case value = <-queue:
	default:
	}
	return ruraq.XDPAction(value)
}

func channelTryReceive(queue chan uint32) uint32 {
	var value uint32
	select {
	case value = <-queue:
	default:
	}
	return value
}

func ChannelAmbiguousParameter(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	first := channelTryReceive(ChannelAmbiguousA)
	second := channelTryReceive(ChannelAmbiguousB)
	binary.LittleEndian.PutUint32(pkt[0:4], first+second)
	return ruraq.XDPPass
}

var PersistentWork = make(ruraq.Channel[uint32], 2)

func PersistentChannelCloseRejected(ctx *ruraq.XDP) ruraq.XDPAction {
	close(PersistentWork)
	return ruraq.XDPPass
}

func PersistentChannelSendTracepointRejected(ctx *ruraq.Tracepoint) {
	select {
	case PersistentWork <- 1:
	default:
	}
}

func recoverClosedLocalChannelSend() (result uint32) {
	queue := make(chan uint32, 1)
	defer func() {
		result = 42
		_ = recover()
	}()
	close(queue)
	queue <- 7
	result = 99
	return
}

func ChannelSendClosedRecovered(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	result := recoverClosedLocalChannelSend()
	if result != 42 {
		return ruraq.XDPDrop
	}
	binary.LittleEndian.PutUint32(pkt[0:4], result)
	return ruraq.XDPPass
}

func ChannelSendClosedUnrecoveredRejected(ctx *ruraq.XDP) ruraq.XDPAction {
	queue := make(chan uint32, 1)
	close(queue)
	queue <- 7
	return ruraq.XDPPass
}

func LocalChannelDirectCloseDrain(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 20 {
		return ruraq.XDPDrop
	}

	queue := make(chan uint32, 1)
	queue <- 42
	close(queue)
	first, firstOK := <-queue
	second, secondOK := <-queue
	if first != 42 || !firstOK || second != 0 || secondOK || len(queue) != 0 {
		return ruraq.XDPDrop
	}
	binary.LittleEndian.PutUint32(pkt[0:4], first)
	binary.LittleEndian.PutUint32(pkt[4:8], localChannelBoolWord(firstOK))
	binary.LittleEndian.PutUint32(pkt[8:12], second)
	binary.LittleEndian.PutUint32(pkt[12:16], localChannelBoolWord(secondOK))
	binary.LittleEndian.PutUint32(pkt[16:20], uint32(len(queue)))
	return ruraq.XDPPass
}

func LocalChannelAliasCloseDrain(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 12 {
		return ruraq.XDPDrop
	}

	queue := make(chan uint32, 1)
	alias := queue
	select {
	case queue <- 42:
	default:
		return ruraq.XDPDrop
	}
	close(alias)

	var value uint32
	var ok bool
	select {
	case value, ok = <-queue:
	default:
		return ruraq.XDPDrop
	}
	if !ok || value != 42 {
		return ruraq.XDPDrop
	}
	select {
	case value, ok = <-alias:
	default:
		return ruraq.XDPDrop
	}
	if ok || value != 0 || len(queue) != 0 || cap(queue) != 1 {
		return ruraq.XDPDrop
	}
	binary.LittleEndian.PutUint32(pkt[0:4], value)
	binary.LittleEndian.PutUint32(pkt[4:8], localChannelBoolWord(ok))
	binary.LittleEndian.PutUint32(pkt[8:12], uint32(len(queue)))
	return ruraq.XDPPass
}

func LocalChannelRangeClosedValues(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 16 {
		return ruraq.XDPDrop
	}

	queue := make(chan uint32, 3)
	select {
	case queue <- 11:
	default:
		return ruraq.XDPDrop
	}
	select {
	case queue <- 22:
	default:
		return ruraq.XDPDrop
	}
	select {
	case queue <- 33:
	default:
		return ruraq.XDPDrop
	}
	close(queue)

	var sum uint32
	var count uint32
	for value := range queue {
		sum += value
		count++
	}
	binary.LittleEndian.PutUint32(pkt[0:4], sum)
	binary.LittleEndian.PutUint32(pkt[4:8], count)
	binary.LittleEndian.PutUint32(pkt[8:12], uint32(len(queue)))
	binary.LittleEndian.PutUint32(pkt[12:16], uint32(cap(queue)))
	if sum != 66 || count != 3 || len(queue) != 0 {
		return ruraq.XDPDrop
	}
	return ruraq.XDPPass
}

func LocalChannelRangeClosedEmpty(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 12 {
		return ruraq.XDPDrop
	}

	queue := make(chan uint32, 1)
	close(queue)

	var sum uint32
	var count uint32
	for value := range queue {
		sum += value
		count++
	}
	binary.LittleEndian.PutUint32(pkt[0:4], count)
	binary.LittleEndian.PutUint32(pkt[4:8], sum)
	binary.LittleEndian.PutUint32(pkt[8:12], uint32(len(queue)))
	return ruraq.XDPPass
}

func LocalChannelRangeMayBlockRejected(ctx *ruraq.XDP) ruraq.XDPAction {
	queue := make(chan uint32, 1)
	select {
	case queue <- 11:
	default:
	}
	for range queue {
	}
	return ruraq.XDPPass
}

func LocalChannelCloseNilRejected(ctx *ruraq.XDP) ruraq.XDPAction {
	var queue chan uint32
	close(queue)
	return ruraq.XDPPass
}

func LocalChannelCloseRepeatedRejected(ctx *ruraq.XDP) ruraq.XDPAction {
	queue := make(chan uint32, 1)
	close(queue)
	close(queue)
	return ruraq.XDPPass
}

func LocalChannelCloseLoopedRejected(ctx *ruraq.XDP) ruraq.XDPAction {
	queue := make(chan uint32, 1)
	for index := uint32(0); index < 2; index++ {
		close(queue)
	}
	return ruraq.XDPPass
}

func localChannelBoolWord(value bool) uint32 {
	if value {
		return 1
	}
	return 0
}

func LocalChannelSendAfterCloseRejected(ctx *ruraq.XDP) ruraq.XDPAction {
	queue := make(chan uint32, 1)
	close(queue)
	select {
	case queue <- 7:
	default:
	}
	return ruraq.XDPPass
}

type LocalChannelRecord struct {
	Kind     uint8
	Sequence uint32
	Pair     [2]uint16
}

func LocalChannelRoundTrip(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.XDPDrop
	}

	queue := make(chan uint32, 1)
	value := binary.LittleEndian.Uint32(pkt[4:8])
	select {
	case queue <- value:
	default:
		return ruraq.XDPDrop
	}

	var received uint32
	var ok bool
	select {
	case received, ok = <-queue:
	default:
		return ruraq.XDPDrop
	}
	if !ok || received != value || len(queue) != 0 || cap(queue) != 1 {
		return ruraq.XDPDrop
	}
	binary.LittleEndian.PutUint32(pkt[0:4], received)
	return ruraq.XDPPass
}

func LocalChannelFIFO(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 20 {
		return ruraq.XDPDrop
	}

	queue := make(chan uint32, 2)
	queue <- 11
	queue <- 22
	first := <-queue
	queue <- 33
	second := <-queue
	third := <-queue
	if len(queue) != 0 || cap(queue) != 2 {
		return ruraq.XDPDrop
	}
	binary.LittleEndian.PutUint32(pkt[0:4], first)
	binary.LittleEndian.PutUint32(pkt[4:8], second)
	binary.LittleEndian.PutUint32(pkt[8:12], third)
	binary.LittleEndian.PutUint32(pkt[12:16], uint32(len(queue)))
	binary.LittleEndian.PutUint32(pkt[16:20], uint32(cap(queue)))
	return ruraq.XDPPass
}

func LocalChannelDirectAggregate(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 24 {
		return ruraq.XDPDrop
	}

	queue := make(chan LocalChannelRecord, 1)
	var source LocalChannelRecord
	source.Kind = 7
	source.Sequence = 0x12345678
	source.Pair = [2]uint16{12, 34}
	queue <- source
	source.Kind = 99
	source.Sequence = 0
	source.Pair = [2]uint16{}
	received, ok := <-queue
	if !ok || len(queue) != 0 || cap(queue) != 1 {
		return ruraq.XDPDrop
	}
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(received.Kind))
	binary.LittleEndian.PutUint32(pkt[4:8], received.Sequence)
	binary.LittleEndian.PutUint32(pkt[8:12], uint32(received.Pair[0]))
	binary.LittleEndian.PutUint32(pkt[12:16], uint32(received.Pair[1]))
	binary.LittleEndian.PutUint32(pkt[16:20], uint32(len(queue)))
	binary.LittleEndian.PutUint32(pkt[20:24], uint32(cap(queue)))
	return ruraq.XDPPass
}

func LocalChannelAliasIdentity(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.XDPDrop
	}

	queue := make(chan uint32, 1)
	alias := queue
	select {
	case alias <- 0x12345678:
	default:
		return ruraq.XDPDrop
	}

	var received uint32
	select {
	case received = <-queue:
	default:
		return ruraq.XDPDrop
	}
	if len(alias) != 0 || cap(queue) != 1 {
		return ruraq.XDPDrop
	}
	binary.LittleEndian.PutUint32(pkt[0:4], received)
	binary.LittleEndian.PutUint32(pkt[4:8], uint32(len(queue)))
	return ruraq.XDPPass
}

func LocalChannelLengthCapacity(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 16 {
		return ruraq.XDPDrop
	}

	queue := make(chan uint32, 2)
	initialLength := uint32(len(queue))
	capacity := uint32(cap(queue))
	select {
	case queue <- 17:
	default:
		return ruraq.XDPDrop
	}
	queuedLength := uint32(len(queue))
	var received uint32
	select {
	case received = <-queue:
	default:
		return ruraq.XDPDrop
	}
	finalLength := uint32(len(queue))
	if received != 17 || initialLength != 0 || capacity != 2 || queuedLength != 1 || finalLength != 0 {
		return ruraq.XDPDrop
	}
	binary.LittleEndian.PutUint32(pkt[0:4], initialLength)
	binary.LittleEndian.PutUint32(pkt[4:8], capacity)
	binary.LittleEndian.PutUint32(pkt[8:12], queuedLength)
	binary.LittleEndian.PutUint32(pkt[12:16], finalLength)
	return ruraq.XDPPass
}

func LocalChannelAggregateSnapshot(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 24 {
		return ruraq.XDPDrop
	}

	queue := make(chan LocalChannelRecord, 1)
	var record LocalChannelRecord
	record.Kind = 7
	record.Sequence = 0x12345678
	record.Pair[0] = 12
	record.Pair[1] = 34
	select {
	case queue <- record:
	default:
		return ruraq.XDPDrop
	}
	record.Kind = 99
	record.Sequence = 0
	record.Pair[0] = 0
	record.Pair[1] = 0

	var received LocalChannelRecord
	select {
	case received = <-queue:
	default:
		return ruraq.XDPDrop
	}
	if received.Kind != 7 || received.Sequence != 0x12345678 ||
		received.Pair[0] != 12 || received.Pair[1] != 34 ||
		len(queue) != 0 || cap(queue) != 1 {
		return ruraq.XDPDrop
	}
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(received.Kind))
	binary.LittleEndian.PutUint32(pkt[4:8], received.Sequence)
	binary.LittleEndian.PutUint32(pkt[8:12], uint32(received.Pair[0]))
	binary.LittleEndian.PutUint32(pkt[12:16], uint32(received.Pair[1]))
	binary.LittleEndian.PutUint32(pkt[16:20], uint32(len(queue)))
	binary.LittleEndian.PutUint32(pkt[20:24], uint32(cap(queue)))
	return ruraq.XDPPass
}

func LocalChannelMultipleReady(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 24 {
		return ruraq.XDPDrop
	}

	queue := make(chan uint32, 2)
	select {
	case queue <- 7:
	default:
		return ruraq.XDPDrop
	}

	selected := uint32(0)
	var received uint32
	select {
	case received = <-queue:
		selected = 1
	case queue <- 9:
		selected = 2
	default:
		selected = 3
	}
	lengthBeforeDrain := uint32(len(queue))
	var first, second uint32
	select {
	case first = <-queue:
	default:
	}
	select {
	case second = <-queue:
	default:
	}
	lengthAfterDrain := uint32(len(queue))
	if selected == 1 && (received != 7 || lengthBeforeDrain != 0 || first != 0 || second != 0) {
		return ruraq.XDPDrop
	}
	if selected == 2 && (received != 0 || lengthBeforeDrain != 2 || first != 7 || second != 9) {
		return ruraq.XDPDrop
	}
	if selected != 1 && selected != 2 || lengthAfterDrain != 0 {
		return ruraq.XDPDrop
	}
	binary.LittleEndian.PutUint32(pkt[0:4], selected)
	binary.LittleEndian.PutUint32(pkt[4:8], received)
	binary.LittleEndian.PutUint32(pkt[8:12], lengthBeforeDrain)
	binary.LittleEndian.PutUint32(pkt[12:16], first)
	binary.LittleEndian.PutUint32(pkt[16:20], second)
	binary.LittleEndian.PutUint32(pkt[20:24], lengthAfterDrain)
	return ruraq.XDPPass
}

func LocalChannelDynamicCapacityRejected(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.XDPDrop
	}

	queue := make(chan uint32, int(binary.LittleEndian.Uint32(pkt[4:8])))
	select {
	case queue <- 1:
	default:
	}
	return ruraq.XDPPass
}

func LocalChannelBoundedDynamicCapacity(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 16 {
		return ruraq.XDPDrop
	}

	requested := binary.LittleEndian.Uint32(pkt[4:8])
	capacity := requested
	if capacity < 1 {
		capacity = 1
	}
	if capacity > 3 {
		capacity = 3
	}

	queue := make(chan uint32, int(capacity))
	var accepted uint32
	select {
	case queue <- 11:
		accepted |= 1
	default:
	}
	select {
	case queue <- 22:
		accepted |= 2
	default:
	}
	select {
	case queue <- 33:
		accepted |= 4
	default:
	}

	length := uint32(len(queue))
	actualCapacity := uint32(cap(queue))
	var first uint32
	select {
	case first = <-queue:
	default:
	}
	binary.LittleEndian.PutUint32(pkt[0:4], actualCapacity)
	binary.LittleEndian.PutUint32(pkt[4:8], accepted)
	binary.LittleEndian.PutUint32(pkt[8:12], length)
	binary.LittleEndian.PutUint32(pkt[12:16], first)
	return ruraq.XDPPass
}

func LocalChannelCallEscapeRejected(ctx *ruraq.XDP) ruraq.XDPAction {
	queue := make(chan uint32, 1)
	localChannelHelper(queue)
	return ruraq.XDPPass
}

func localChannelHelper(queue chan uint32) {
	select {
	case queue <- 1:
	default:
	}
}

func LocalChannelLoopAllocationRejected(ctx *ruraq.XDP) ruraq.XDPAction {
	for index := 0; index < 2; index++ {
		queue := make(chan uint32, 1)
		select {
		case queue <- uint32(index):
		default:
		}
	}
	return ruraq.XDPPass
}

func LocalChannelInterfaceEscapeRejected(ctx *ruraq.XDP) ruraq.XDPAction {
	queue := make(chan uint32, 1)
	var value any = queue
	_ = value
	return ruraq.XDPPass
}

func LocalChannelReceiveMayBlockRejected(ctx *ruraq.XDP) ruraq.XDPAction {
	queue := make(chan uint32, 1)
	_ = <-queue
	return ruraq.XDPPass
}

func LocalChannelSendMayBlockRejected(ctx *ruraq.XDP) ruraq.XDPAction {
	queue := make(chan uint32, 1)
	queue <- 11
	queue <- 22
	return ruraq.XDPPass
}

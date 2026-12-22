// SPDX-License-Identifier: (GPL-2.0-only OR BSD-2-Clause)
// Copyright Authors of Ruraq

package fixtures

import (
	"encoding/binary"
	"time"

	"ruraq.dev"
)

var AsyncResults = make(ruraq.Array[uint32], 16)

var AsyncCalls = make(ruraq.Array[uint32], 16)

// asyncRecord records one callback result and a test-only invocation count.
// Callers must not update the same key concurrently because Lookup and Update
// are separate map operations.
func asyncRecord(index, value uint32) {
	AsyncResults.Update(index, value)
	if count := AsyncCalls.Lookup(index); count != nil {
		AsyncCalls.Update(index, *count+1)
	}
}

func asyncStoreDirect() {
	asyncRecord(0, 101)
}

func AsyncDirectNoArgs(ctx *ruraq.XDP) ruraq.XDPAction {
	go asyncStoreDirect()
	return ruraq.XDPPass
}

func AsyncTCNoArgs(ctx *ruraq.TC) ruraq.TCAction {
	go asyncStoreDirect()
	return ruraq.TCOK
}

func asyncStoreScalar(value uint32) {
	asyncRecord(1, value)
}

func AsyncScalarArgument(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 18 {
		return ruraq.XDPDrop
	}

	value := binary.LittleEndian.Uint32(pkt[14:18])
	go asyncStoreScalar(value)
	return ruraq.XDPPass
}

func asyncScheduleFromHelper(value uint32) {
	go asyncStoreScalar(value)
}

func AsyncHelperLaunch(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 18 {
		return ruraq.XDPDrop
	}

	value := binary.LittleEndian.Uint32(pkt[14:18])
	asyncScheduleFromHelper(value)
	return ruraq.XDPPass
}

func asyncNestedSchedule(value uint32) {
	go asyncStoreIndexed(11, value)
}

func AsyncNestedCallback(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 18 {
		return ruraq.XDPDrop
	}

	value := binary.LittleEndian.Uint32(pkt[14:18])
	go asyncNestedSchedule(value)
	return ruraq.XDPPass
}

func AsyncScalarClosure(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 18 {
		return ruraq.XDPDrop
	}

	value := binary.LittleEndian.Uint32(pkt[14:18])
	go func() {
		asyncRecord(2, value)
	}()
	return ruraq.XDPPass
}

func asyncStoreIndexed(index, value uint32) {
	asyncRecord(index, value)
}

func AsyncDistinctCallSites(ctx *ruraq.XDP) ruraq.XDPAction {
	go asyncStoreIndexed(3, 11)
	go asyncStoreIndexed(4, 22)
	go asyncStoreIndexed(5, 33)
	return ruraq.XDPPass
}

func AsyncEarlierSubmissionSurvivesLaterFailure(ctx *ruraq.XDP) ruraq.XDPAction {
	go asyncStoreIndexed(8, 41)
	go asyncStoreIndexed(9, 42)
	return ruraq.XDPPass
}

func AsyncConcurrentEvents(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 22 {
		return ruraq.XDPDrop
	}

	index := binary.LittleEndian.Uint32(pkt[14:18])
	value := binary.LittleEndian.Uint32(pkt[18:22])
	go asyncStoreIndexed(index, value)
	return ruraq.XDPPass
}

func asyncIncrement(index uint32) {
	if count := AsyncCalls.Lookup(index); count != nil {
		next := *count + 1
		AsyncCalls.Update(index, next)
		AsyncResults.Update(index, next)
	}
}

func AsyncRepeatedScheduling(ctx *ruraq.XDP) ruraq.XDPAction {
	go asyncIncrement(7)
	return ruraq.XDPPass
}

func asyncTimerStore() {
	asyncRecord(10, 73)
}

func AsyncAfterFunc(ctx *ruraq.XDP) ruraq.XDPAction {
	time.AfterFunc(10*time.Millisecond, asyncTimerStore)
	return ruraq.XDPPass
}

func asyncTimerStoreSecond() {
	asyncRecord(11, 83)
}

func asyncTimerStoreThird() {
	asyncRecord(12, 93)
}

func AsyncAfterFuncDistinctSites(ctx *ruraq.XDP) ruraq.XDPAction {
	time.AfterFunc(10*time.Millisecond, asyncTimerStore)
	time.AfterFunc(10*time.Millisecond, asyncTimerStoreSecond)
	time.AfterFunc(10*time.Millisecond, asyncTimerStoreThird)
	return ruraq.XDPPass
}

func AsyncAfterFuncTimerResultUnsupported(ctx *ruraq.XDP) ruraq.XDPAction {
	timer := time.AfterFunc(10*time.Millisecond, asyncTimerStore)
	timer.Stop()
	return ruraq.XDPPass
}

func AsyncAfterFuncDynamicDurationUnsupported(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 18 {
		return ruraq.XDPDrop
	}

	delay := time.Duration(binary.LittleEndian.Uint32(pkt[14:18]))
	time.AfterFunc(delay, asyncTimerStore)
	return ruraq.XDPPass
}

func AsyncAfterFuncCaptureUnsupported(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 18 {
		return ruraq.XDPDrop
	}

	value := binary.LittleEndian.Uint32(pkt[14:18])
	time.AfterFunc(time.Millisecond, func() {
		asyncRecord(10, value)
	})
	return ruraq.XDPPass
}

func AsyncTracepointUnsupported(ctx *ruraq.Tracepoint) {
	go asyncStoreDirect()
}

func asyncCaptureContext(ctx *ruraq.XDP) {
	pkt := ctx.Bytes()
	if len(pkt) < 18 {
		return
	}

	_ = binary.LittleEndian.Uint32(pkt[14:18])
}

func AsyncContextCaptureUnsupported(ctx *ruraq.XDP) ruraq.XDPAction {
	go asyncCaptureContext(ctx)
	return ruraq.XDPPass
}

func AsyncMutatedCaptureUnsupported(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 18 {
		return ruraq.XDPDrop
	}

	value := binary.LittleEndian.Uint32(pkt[14:18])
	go func() {
		AsyncResults.Update(6, value)
	}()
	value = 99
	return ruraq.XDPPass
}

func GoClosure(ctx *ruraq.Tracepoint) {
	go func() {}()
}

func GoClosureCapture(ctx *ruraq.Tracepoint) {
	value := int32(17)
	go func() {
		_ = value
	}()
	_ = value
}

func timerCallback() {}

func TimeAfterFunc(ctx *ruraq.Tracepoint) {
	time.AfterFunc(time.Second, timerCallback)
}

func TimeTimerStop(ctx *ruraq.Tracepoint) {
	var timer *time.Timer
	if timer.Stop() {
		return
	}
}

func TimeTimerReset(ctx *ruraq.Tracepoint) {
	var timer *time.Timer
	timer.Reset(time.Second)
}

func TimeTickerStop(ctx *ruraq.Tracepoint) {
	var ticker *time.Ticker
	ticker.Stop()
}

func TimeSleep(ctx *ruraq.Tracepoint) {
	time.Sleep(time.Nanosecond)
}

func TimeAfter(ctx *ruraq.Tracepoint) {
	<-time.After(time.Nanosecond)
}

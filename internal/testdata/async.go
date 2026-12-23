// SPDX-License-Identifier: (GPL-2.0-only OR BSD-2-Clause)
// Copyright Authors of Ruraq

package fixtures

import (
	"encoding/binary"
	"time"

	"ruraq.dev"
)

var AsyncResults [16]uint32

var AsyncCalls [16]uint32

// asyncRecord records one callback result and a test-only invocation count.
func asyncRecord(index, value uint32) {
	AsyncResults[index] = value
	AsyncCalls[index]++
}

func asyncStoreDirect() {
	asyncRecord(0, 101)
}

func AsyncDirectNoArgs(ctx *ruraq.XDP) ruraq.Verdict {
	go asyncStoreDirect()
	return ruraq.Pass
}

func AsyncTCNoArgs(ctx *ruraq.TC) ruraq.Verdict {
	go asyncStoreDirect()
	return ruraq.Pass
}

func asyncStoreScalar(value uint32) {
	asyncRecord(1, value)
}

func AsyncScalarArgument(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 18 {
		return ruraq.Drop
	}

	value := binary.LittleEndian.Uint32(pkt[14:18])
	go asyncStoreScalar(value)
	return ruraq.Pass
}

func asyncScheduleFromHelper(value uint32) {
	go asyncStoreScalar(value)
}

func AsyncHelperLaunch(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 18 {
		return ruraq.Drop
	}

	value := binary.LittleEndian.Uint32(pkt[14:18])
	asyncScheduleFromHelper(value)
	return ruraq.Pass
}

func asyncNestedSchedule(value uint32) {
	go asyncStoreIndexed(11, value)
}

func AsyncNestedCallback(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 18 {
		return ruraq.Drop
	}

	value := binary.LittleEndian.Uint32(pkt[14:18])
	go asyncNestedSchedule(value)
	return ruraq.Pass
}

func AsyncScalarClosure(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 18 {
		return ruraq.Drop
	}

	value := binary.LittleEndian.Uint32(pkt[14:18])
	go func() {
		asyncRecord(2, value)
	}()
	return ruraq.Pass
}

func asyncStoreIndexed(index, value uint32) {
	asyncRecord(index, value)
}

func AsyncDistinctCallSites(ctx *ruraq.XDP) ruraq.Verdict {
	go asyncStoreIndexed(3, 11)
	go asyncStoreIndexed(4, 22)
	go asyncStoreIndexed(5, 33)
	return ruraq.Pass
}

func AsyncEarlierSubmissionSurvivesLaterFailure(ctx *ruraq.XDP) ruraq.Verdict {
	go asyncStoreIndexed(8, 41)
	go asyncStoreIndexed(9, 42)
	return ruraq.Pass
}

func AsyncConcurrentEvents(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 22 {
		return ruraq.Drop
	}

	index := binary.LittleEndian.Uint32(pkt[14:18])
	value := binary.LittleEndian.Uint32(pkt[18:22])
	go asyncStoreIndexed(index, value)
	return ruraq.Pass
}

func asyncIncrement(index uint32) {
	next := AsyncCalls[index] + 1
	AsyncCalls[index] = next
	AsyncResults[index] = next
}

func AsyncRepeatedScheduling(ctx *ruraq.XDP) ruraq.Verdict {
	go asyncIncrement(7)
	return ruraq.Pass
}

func asyncTimerStore() {
	asyncRecord(10, 73)
}

func AsyncAfterFunc(ctx *ruraq.XDP) ruraq.Verdict {
	time.AfterFunc(10*time.Millisecond, asyncTimerStore)
	return ruraq.Pass
}

func asyncTimerStoreSecond() {
	asyncRecord(11, 83)
}

func asyncTimerStoreThird() {
	asyncRecord(12, 93)
}

func AsyncAfterFuncDistinctSites(ctx *ruraq.XDP) ruraq.Verdict {
	time.AfterFunc(10*time.Millisecond, asyncTimerStore)
	time.AfterFunc(10*time.Millisecond, asyncTimerStoreSecond)
	time.AfterFunc(10*time.Millisecond, asyncTimerStoreThird)
	return ruraq.Pass
}

func AsyncAfterFuncTimerResultUnsupported(ctx *ruraq.XDP) ruraq.Verdict {
	timer := time.AfterFunc(10*time.Millisecond, asyncTimerStore)
	timer.Stop()
	return ruraq.Pass
}

func AsyncAfterFuncDynamicDurationUnsupported(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 18 {
		return ruraq.Drop
	}

	delay := time.Duration(binary.LittleEndian.Uint32(pkt[14:18]))
	time.AfterFunc(delay, asyncTimerStore)
	return ruraq.Pass
}

func AsyncAfterFuncCaptureUnsupported(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 18 {
		return ruraq.Drop
	}

	value := binary.LittleEndian.Uint32(pkt[14:18])
	time.AfterFunc(time.Millisecond, func() {
		asyncRecord(10, value)
	})
	return ruraq.Pass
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

func AsyncContextCaptureUnsupported(ctx *ruraq.XDP) ruraq.Verdict {
	go asyncCaptureContext(ctx)
	return ruraq.Pass
}

func AsyncMutatedCaptureUnsupported(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 18 {
		return ruraq.Drop
	}

	value := binary.LittleEndian.Uint32(pkt[14:18])
	go func() {
		AsyncResults[6] = value
	}()
	value = 99
	return ruraq.Pass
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

// SPDX-License-Identifier: (GPL-2.0-only OR BSD-2-Clause)
// Copyright Authors of Ruraq

package fixtures

import (
	"encoding/binary"
	"ruraq.dev"
	syncatomic "sync/atomic"
	"syscall"
	"time"
	"unsafe"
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

	HelperOutputs[0] = uint64(binary.LittleEndian.Uint32(pkt[14:18]))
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
		HelperOutputs[0] = uint64(value)
	}()
	HelperOutputs[1] = uint64(value)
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

var AtomicGlobalDropped syncatomic.Uint64
var AtomicGlobalActive syncatomic.Int64
var AtomicGlobalEnabled syncatomic.Bool
var AtomicGlobalCount32 syncatomic.Int32
var AtomicGlobalLimit32 syncatomic.Uint32

func AtomicGlobalAddDiscard(_ *ruraq.Tracepoint) {
	AtomicGlobalDropped.Add(1)
}

func AtomicGlobalAddReturn(_ *ruraq.Tracepoint) {
	if AtomicGlobalActive.Add(1) < 0 {
		AtomicGlobalActive.Store(0)
	}
}

func AtomicGlobalCompareAndSwap(_ *ruraq.Tracepoint) {
	AtomicGlobalEnabled.CompareAndSwap(false, true)
}

func AtomicGlobalSwapAndBitwise(_ *ruraq.Tracepoint) {
	AtomicGlobalDropped.Swap(2)
	AtomicGlobalDropped.And(0xff)
	AtomicGlobalDropped.Or(1)
}

func AtomicGlobalInt32AndUint32(_ *ruraq.Tracepoint) {
	AtomicGlobalCount32.Add(1)
	AtomicGlobalLimit32.Add(2)
}

func AtomicAddUint64(ctx *ruraq.Tracepoint) {
	var value uint64
	if syncatomic.AddUint64(&value, 1) == 0 {
		return
	}
}

func AtomicTypedAdd(ctx *ruraq.Tracepoint) {
	var value syncatomic.Uint64
	if value.Add(1) == 0 {
		return
	}
}

func AtomicAnd(ctx *ruraq.Tracepoint) {
	var value int32
	if syncatomic.AndInt32(&value, 1) == 0 {
		return
	}
}

func AtomicTypedOr(ctx *ruraq.Tracepoint) {
	var value syncatomic.Int32
	if (*syncatomic.Int32).Or(&value, 1) == 0 {
		return
	}
}

func AtomicCompareAndSwap(ctx *ruraq.Tracepoint) {
	var value uint64
	if syncatomic.CompareAndSwapUint64(&value, 0, 1) {
		return
	}
}

func AtomicTypedLoad(ctx *ruraq.Tracepoint) {
	var value syncatomic.Int32
	if value.Load() == 0 {
		return
	}
}

func AtomicTypedStore(ctx *ruraq.Tracepoint) {
	var value syncatomic.Int32
	value.Store(1)
}

func AtomicSwap(ctx *ruraq.Tracepoint) {
	var value uint32
	if syncatomic.SwapUint32(&value, 1) == 0 {
		return
	}
}

func AtomicTypedBool(ctx *ruraq.Tracepoint) {
	var value syncatomic.Bool
	value.Store(true)
}

func AtomicTypedPointer(ctx *ruraq.Tracepoint) {
	var target int32
	var value syncatomic.Pointer[int32]
	value.Store(&target)
}

func AtomicTypedValue(ctx *ruraq.Tracepoint) {
	var value syncatomic.Value
	value.Store(int32(1))
}

func AtomicLegacyPointer(ctx *ruraq.Tracepoint) {
	var value unsafe.Pointer
	if syncatomic.CompareAndSwapPointer(&value, nil, nil) {
		return
	}
}

type localAtomicLookalike struct {
	value uint64
}

func (counter *localAtomicLookalike) Add(delta uint64) uint64 {
	counter.value += delta
	return counter.value
}

func LocalAtomicLookalike(ctx *ruraq.Tracepoint) {
	var counter localAtomicLookalike
	if counter.Add(1) == 0 {
		return
	}
}

// AtomicLocalStoreLoad checks the values observed after a store and a load on
// invocation-local storage. No other BPF invocation can observe this cell.
func AtomicLocalStoreLoad(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	var cell uint64
	syncatomic.StoreUint64(&cell, 0x123456789abcdef0)
	loaded := syncatomic.LoadUint64(&cell)
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(loaded))
	binary.LittleEndian.PutUint32(pkt[4:8], uint32(loaded>>32))
	return ruraq.Pass
}

// AtomicLocalAdd checks that Add returns the new value and mutates its cell.
func AtomicLocalAdd(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 16 {
		return ruraq.Drop
	}

	initial := uint64(binary.LittleEndian.Uint32(pkt[4:8]))<<32 | uint64(binary.LittleEndian.Uint32(pkt[0:4]))
	delta := uint64(binary.LittleEndian.Uint32(pkt[12:16]))<<32 | uint64(binary.LittleEndian.Uint32(pkt[8:12]))
	var cell uint64
	syncatomic.StoreUint64(&cell, initial)
	newValue := syncatomic.AddUint64(&cell, delta)
	storedValue := syncatomic.LoadUint64(&cell)
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(newValue))
	binary.LittleEndian.PutUint32(pkt[4:8], uint32(newValue>>32))
	binary.LittleEndian.PutUint32(pkt[8:12], uint32(storedValue))
	binary.LittleEndian.PutUint32(pkt[12:16], uint32(storedValue>>32))
	return ruraq.Pass
}

// AtomicLocalSwap checks the old return value and the new stored value.
func AtomicLocalSwap(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 12 {
		return ruraq.Drop
	}

	var cell uint32
	syncatomic.StoreUint32(&cell, binary.LittleEndian.Uint32(pkt[4:8]))
	old := syncatomic.SwapUint32(&cell, binary.LittleEndian.Uint32(pkt[8:12]))
	current := syncatomic.LoadUint32(&cell)
	binary.LittleEndian.PutUint32(pkt[0:4], old)
	binary.LittleEndian.PutUint32(pkt[4:8], current)
	return ruraq.Pass
}

// AtomicLocalCompareAndSwap covers successful and failed CAS operations.
func AtomicLocalCompareAndSwap(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	var cell uint32
	syncatomic.StoreUint32(&cell, 7)
	first := syncatomic.CompareAndSwapUint32(&cell, 7, 0x12345678)
	second := syncatomic.CompareAndSwapUint32(&cell, 7, 0xabcdef01)
	current := syncatomic.LoadUint32(&cell)
	var flags uint32
	if first {
		flags |= 1
	}
	if second {
		flags |= 2
	}
	binary.LittleEndian.PutUint32(pkt[0:4], flags)
	binary.LittleEndian.PutUint32(pkt[4:8], current)
	return ruraq.Pass
}

// AtomicLocalBitwise checks the old values returned by And and Or.
func AtomicLocalBitwise(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 12 {
		return ruraq.Drop
	}

	var cell uint32
	syncatomic.StoreUint32(&cell, 0xf3)
	oldAnd := syncatomic.AndUint32(&cell, 0x3c)
	oldOr := syncatomic.OrUint32(&cell, 0x80)
	current := syncatomic.LoadUint32(&cell)
	binary.LittleEndian.PutUint32(pkt[0:4], oldAnd)
	binary.LittleEndian.PutUint32(pkt[4:8], oldOr)
	binary.LittleEndian.PutUint32(pkt[8:12], current)
	return ruraq.Pass
}

// AtomicLocalTypedAdd checks typed atomic methods over a stack-local value.
func AtomicLocalTypedAdd(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 16 {
		return ruraq.Drop
	}

	var cell syncatomic.Uint64
	cell.Store(0x100000002)
	newValue := cell.Add(0x300000004)
	loaded := cell.Load()
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(newValue))
	binary.LittleEndian.PutUint32(pkt[4:8], uint32(newValue>>32))
	binary.LittleEndian.PutUint32(pkt[8:12], uint32(loaded))
	binary.LittleEndian.PutUint32(pkt[12:16], uint32(loaded>>32))
	return ruraq.Pass
}

// AtomicLocalTypedInt32 checks signed typed storage and old-value Or semantics.
func AtomicLocalTypedInt32(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	var cell syncatomic.Int32
	cell.Store(-16)
	old := cell.Or(3)
	current := cell.Load()
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(old))
	binary.LittleEndian.PutUint32(pkt[4:8], uint32(current))
	return ruraq.Pass
}

// AtomicLocalTypedInt64 checks signed 64-bit typed addition and load.
func AtomicLocalTypedInt64(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 16 {
		return ruraq.Drop
	}

	var cell syncatomic.Int64
	cell.Store(-2)
	updated := cell.Add(4)
	loaded := cell.Load()
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(updated))
	binary.LittleEndian.PutUint32(pkt[4:8], uint32(uint64(updated)>>32))
	binary.LittleEndian.PutUint32(pkt[8:12], uint32(loaded))
	binary.LittleEndian.PutUint32(pkt[12:16], uint32(uint64(loaded)>>32))
	return ruraq.Pass
}

// AtomicLocalTypedUint32 checks typed unsigned wrapping at 32 bits.
func AtomicLocalTypedUint32(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	var cell syncatomic.Uint32
	cell.Store(0xfffffff0)
	updated := cell.Add(0x30)
	loaded := cell.Load()
	binary.LittleEndian.PutUint32(pkt[0:4], updated)
	binary.LittleEndian.PutUint32(pkt[4:8], loaded)
	return ruraq.Pass
}

// AtomicLocalTypedUintptr checks the architecture-sized typed atomic wrapper.
func AtomicLocalTypedUintptr(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	var cell syncatomic.Uintptr
	cell.Store(9)
	old := cell.Swap(17)
	loaded := cell.Load()
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(old))
	binary.LittleEndian.PutUint32(pkt[4:8], uint32(loaded))
	return ruraq.Pass
}

// AtomicLocalBool covers the typed Bool API, including a failed CAS.
func AtomicLocalBool(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	var cell syncatomic.Bool
	cell.Store(true)
	loaded := cell.Load()
	swapped := cell.CompareAndSwap(true, false)
	failed := cell.CompareAndSwap(true, true)
	current := cell.Load()
	var flags uint32
	if loaded {
		flags |= 1
	}
	if swapped {
		flags |= 2
	}
	if failed {
		flags |= 4
	}
	if current {
		flags |= 8
	}
	binary.LittleEndian.PutUint32(pkt[0:4], flags)
	return ruraq.Pass
}

// AtomicLocalWrap verifies that uint32 arithmetic wraps at the Go type width.
func AtomicLocalWrap(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	var cell uint32
	syncatomic.StoreUint32(&cell, ^uint32(0))
	updated := syncatomic.AddUint32(&cell, 2)
	binary.LittleEndian.PutUint32(pkt[0:4], updated)
	return ruraq.Pass
}

// AtomicSharedGlobal is deliberately outside the local proof domain.
var atomicSharedGlobal uint64

func AtomicSharedGlobalUnsupported(ctx *ruraq.XDP) ruraq.Verdict {
	syncatomic.AddUint64(&atomicSharedGlobal, 1)
	return ruraq.Pass
}

var (
	AtomArrCounts [4]syncatomic.Uint64
	AtomArrSigned [4]syncatomic.Int64
)

func AtomicArrayAdd(*ruraq.Tracepoint) {
	AtomArrCounts[1].Add(1)
	if AtomArrSigned[2].Add(-1) == 0 {
		AtomArrCounts[0].Add(1)
	}
}

func DeferLIFO(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	captured := binary.LittleEndian.Uint32(pkt[0:4])
	defer binary.LittleEndian.PutUint32(pkt[0:4], 1)
	defer binary.LittleEndian.PutUint32(pkt[0:4], 2)
	defer binary.LittleEndian.PutUint32(pkt[4:8], captured)
	binary.LittleEndian.PutUint32(pkt[0:4], 9)
	return 0
}

func DeferArgumentTiming(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	value := uint32(1)
	defer binary.LittleEndian.PutUint32(pkt[0:4], value)
	value = 2
	return 0
}

func DeferInBranch(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	if uint32(pkt[0]) != 0 {
		defer binary.LittleEndian.PutUint32(pkt[4:8], 2)
	} else {
		defer binary.LittleEndian.PutUint32(pkt[4:8], 1)
	}
	return 0
}

func DeferConditionalOrder(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	defer binary.LittleEndian.PutUint32(pkt[4:8], 1)
	if uint32(pkt[0]) != 0 {
		defer binary.LittleEndian.PutUint32(pkt[4:8], 2)
	}
	return 0
}

func DeferMultipleReturns(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	if uint32(pkt[0]) == 0 {
		defer binary.LittleEndian.PutUint32(pkt[4:8], 3)
		return 0
	}
	defer binary.LittleEndian.PutUint32(pkt[4:8], 4)
	return 0
}

func DeferInLoop(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	for index := uint32(0); index < 2; index++ {
		defer binary.LittleEndian.PutUint32(pkt[0:4], index)
	}
	return 0
}

func DeferEightCalls(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	for index := uint32(0); index < 8; index++ {
		defer binary.LittleEndian.PutUint32(pkt[0:4], index)
	}
	return 0
}

func DeferLoopOverCapacityRejected(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	for index := uint32(0); index < 9; index++ {
		defer binary.LittleEndian.PutUint32(pkt[0:4], index)
	}
	return 0
}

func deferredNamedResult(value uint32) (result uint32) {
	a, b, c, d, e := uint32(1), uint32(2), uint32(3), uint32(4), uint32(5)
	defer func() { result += value + a + b + c + d + e }()
	defer func() { result *= 3 }()
	result = 11
	value = 9
	return
}

func DeferNamedResultClosures(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	result := deferredNamedResult(5)
	binary.LittleEndian.PutUint32(pkt[0:4], result)
	return ruraq.Pass
}

func DeferOpaqueContextCaptureRejected(ctx *ruraq.XDP) ruraq.Verdict {
	defer func() {
		if len(ctx.Bytes()) == 0 {
			return
		}
	}()
	return ruraq.Pass
}

func RecoverOutsideDefer(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	if recover() != nil {
		return ruraq.Drop
	}
	binary.LittleEndian.PutUint32(pkt[0:4], 42)
	return ruraq.Pass
}

func RecoverOutsideDeferCommaOk(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	value, ok := recover().(uint32)
	if ok || value != 0 {
		return ruraq.Drop
	}
	binary.LittleEndian.PutUint32(pkt[0:4], 42)
	return ruraq.Pass
}

func RecoverInsideDeferredFunctionRejected(ctx *ruraq.XDP) ruraq.Verdict {
	defer func() { _ = recover() }()
	return ruraq.Pass
}

func RecoverOutsideDeferSingleResultAssertionRejected(ctx *ruraq.XDP) ruraq.Verdict {
	return ruraq.Verdict(recover().(uint32))
}

func panicWithoutRecovery() {
	panic("unhandled panic")
}

func ExplicitPanicInHelperRejected(ctx *ruraq.XDP) ruraq.Verdict {
	panicWithoutRecovery()
	return ruraq.Pass
}

func recoverExplicitPanic() (result uint32) {
	defer func() {
		result = 42
		_ = recover()
	}()
	panic("caught")
}

func RecoverExplicitPanic(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	if recoverExplicitPanic() != 42 {
		return ruraq.Drop
	}
	binary.LittleEndian.PutUint32(pkt[0:4], 42)
	return ruraq.Pass
}

func recoverPanicThreeDefers() (result uint32) {
	defer func() { result = result*10 + 1 }()
	defer func() { result = result*10 + 2 }()
	defer func() {
		result = result*10 + 3
		_ = recover()
	}()
	panic("three defers")
}

func RecoverExplicitPanicThreeDefers(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	value := recoverPanicThreeDefers()
	if value != 321 {
		return ruraq.Drop
	}
	binary.LittleEndian.PutUint32(pkt[0:4], value)
	return ruraq.Pass
}

func recoverConditionalPanic(panicNow bool) (result uint32) {
	defer func() {
		result += 10
		_ = recover()
	}()
	result = 20
	if panicNow {
		panic("conditional panic")
	}
	result++
	return
}

func RecoverExplicitPanicConditional(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	result := recoverConditionalPanic(uint32(pkt[0]) != 0)
	binary.LittleEndian.PutUint32(pkt[4:8], result)
	return ruraq.Pass
}

func recoverConditionalDeferNotOnEveryPanicPath(panicNow, installRecovery bool) (result uint32) {
	if installRecovery {
		defer func() { _ = recover() }()
	}
	if panicNow {
		panic("not always recovered")
	}
	return 1
}

func RecoverConditionalDeferWithoutCoverageRejected(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 2 {
		return ruraq.Drop
	}

	if recoverConditionalDeferNotOnEveryPanicPath(uint32(pkt[0]) != 0, uint32(pkt[1]) != 0) == 0 {
		return ruraq.Drop
	}
	return ruraq.Pass
}

func recoverPanicFourDefers() (result uint32) {
	defer func() { result = result*10 + 1 }()
	defer func() { result = result*10 + 2 }()
	defer func() { result = result*10 + 3 }()
	defer func() {
		result = result*10 + 4
		_ = recover()
	}()
	panic("four defers")
}

func RecoverExplicitPanicFourDefersRejected(ctx *ruraq.XDP) ruraq.Verdict {
	if recoverPanicFourDefers() == 0 {
		return ruraq.Drop
	}
	return ruraq.Pass
}

func recoverPanicPayloadObserved() (result uint32) {
	defer func() {
		if recover() != nil {
			result = 42
		}
	}()
	panic("caught")
}

func RecoverExplicitPanicPayloadObservedRejected(ctx *ruraq.XDP) ruraq.Verdict {
	if recoverPanicPayloadObserved() == 0 {
		return ruraq.Drop
	}
	return ruraq.Pass
}

func TCDeferStore(ctx *ruraq.TC) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	defer binary.LittleEndian.PutUint32(pkt[0:4], 0x12345678)
	return ruraq.Pass
}

func deferLoopHelper(seed, step, stopAt uint32) (acc uint32) {
	acc = seed ^ 0x5a5a
	for i := uint32(0); i < 6; i++ {
		if i == stopAt {
			break
		}
		captured := seed + i*step
		defer func(k, v uint32) {
			acc = acc*31 + k*7 + v
		}(i, captured)
	}
	acc += 3
	return acc
}

func DeferBoundedLoopAcc(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 24 {
		return ruraq.Drop
	}
	seed := binary.LittleEndian.Uint32(pkt[0:4])
	step := binary.LittleEndian.Uint32(pkt[4:8])
	stopAt := binary.LittleEndian.Uint32(pkt[8:12]) & 7

	res1 := deferLoopHelper(seed, step, stopAt)
	res2 := deferLoopHelper(seed^0xff, step+1, 6)

	binary.LittleEndian.PutUint32(pkt[12:16], res1)
	binary.LittleEndian.PutUint32(pkt[16:20], res2)
	binary.LittleEndian.PutUint32(pkt[20:24], res1^res2)
	return ruraq.Pass
}

func deferNamedReturnHelper(a, b, mode uint32) (res uint64) {
	scale := uint64(2)
	defer func(snap uint64) {
		res += snap + scale
	}(uint64(a))
	if mode&1 != 0 {
		defer func() {
			res = res*3 + uint64(b)
		}()
	}
	defer func() {
		res ^= uint64(a) << 8
	}()
	scale = uint64(b&15) + 5
	res = uint64(a)*7 + uint64(b)
	return
}

func DeferNamedReturnMode(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 24 {
		return ruraq.Drop
	}
	a := binary.LittleEndian.Uint32(pkt[0:4])
	b := binary.LittleEndian.Uint32(pkt[4:8])
	mode := binary.LittleEndian.Uint32(pkt[8:12])

	out := deferNamedReturnHelper(a, b, mode)
	binary.LittleEndian.PutUint64(pkt[12:20], out)
	binary.LittleEndian.PutUint32(pkt[20:24], uint32(out^(out>>32)))
	if out&1 == 0 {
		return ruraq.Pass
	}
	return ruraq.Drop
}

var sharedAcquireReleaseCell syncatomic.Uint64

func AtomicSharedAcquireRelease(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 16 {
		return ruraq.Drop
	}
	v := binary.LittleEndian.Uint64(pkt[0:8])
	sharedAcquireReleaseCell.Store(v)
	got := sharedAcquireReleaseCell.Load()
	binary.LittleEndian.PutUint64(pkt[8:16], got)
	return ruraq.Pass
}

func AsyncTaskSignal(_ *ruraq.Syscall) error {
	task := ruraq.CurrentTask()
	if task == nil {
		return nil
	}
	if err := task.Signal(syscall.Signal(0)); err != nil {
		return syscall.EIO
	}
	if err := task.SignalGroup(syscall.Signal(0)); err != nil {
		return syscall.EIO
	}
	return nil
}

func asyncTaskWorkCallback(_ *ruraq.Task) {
	AsyncCalls[0]++
}

func AsyncTaskSchedule(_ *ruraq.Syscall) error {
	task := ruraq.CurrentTask()
	if task == nil {
		return nil
	}
	if err := task.Schedule(asyncTaskWorkCallback); err != nil {
		HelperOutputs[0] = 1
		return nil
	}
	HelperOutputs[0] = 2
	return nil
}

func AsyncTimerCancel(ctx *ruraq.XDP) ruraq.Verdict {
	time.AfterFunc(10*time.Millisecond, asyncTimerStore)
	return ruraq.Pass
}

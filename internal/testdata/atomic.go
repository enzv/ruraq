// SPDX-License-Identifier: (GPL-2.0-only OR BSD-2-Clause)
// Copyright Authors of Ruraq

package fixtures

import (
	"encoding/binary"
	syncatomic "sync/atomic"
	"unsafe"

	"ruraq.dev"
)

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
	_ = int32(syncatomic.AddUint64(&value, 1))
}

func AtomicTypedAdd(ctx *ruraq.Tracepoint) {
	var value syncatomic.Uint64
	_ = int32(value.Add(1))
}

func AtomicAnd(ctx *ruraq.Tracepoint) {
	var value int32
	_ = syncatomic.AndInt32(&value, 1)
}

func AtomicTypedOr(ctx *ruraq.Tracepoint) {
	var value syncatomic.Int32
	_ = (*syncatomic.Int32).Or(&value, 1)
}

func AtomicCompareAndSwap(ctx *ruraq.Tracepoint) {
	var value uint64
	if syncatomic.CompareAndSwapUint64(&value, 0, 1) {
		return
	}
}

func AtomicTypedLoad(ctx *ruraq.Tracepoint) {
	var value syncatomic.Int32
	_ = value.Load()
}

func AtomicTypedStore(ctx *ruraq.Tracepoint) {
	var value syncatomic.Int32
	value.Store(1)
}

func AtomicSwap(ctx *ruraq.Tracepoint) {
	var value uint32
	_ = int32(syncatomic.SwapUint32(&value, 1))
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
	_ = int32(counter.Add(1))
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

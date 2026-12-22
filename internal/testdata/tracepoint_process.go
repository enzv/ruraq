// SPDX-License-Identifier: (GPL-2.0-only OR BSD-2-Clause)
// Copyright Authors of Ruraq

package fixtures

import (
	"bytes"
	"math/rand/v2"
	"time"

	"ruraq.dev"
)

type ProcessTraceEvent struct {
	PID   uint32
	Kind  uint32
	Value uint64
}

var ProcessEvents = make(ruraq.RingBuffer[ProcessTraceEvent], 32768)

func TracepointProcessEvent(ctx *ruraq.Tracepoint) {
	pid := ctx.PID()
	if pid != 0 {
		println("Process observed", pid, int32(-1), uint64(3))
		event := ProcessTraceEvent{PID: pid, Kind: 3, Value: 0x50524f43455353}
		select {
		case ProcessEvents <- event:
		default:
		}
	}
}

func TaskIteratorObservation(_ *ruraq.TaskIter) {}

var SyscallSamples = make(ruraq.Array[int64], 3)

//ruraq:section raw_tp/sys_enter
func TracepointSyscallNumber(ctx *ruraq.RawTracepoint) {
	pid := SyscallSamples.Lookup(0)
	if pid == nil || *pid != int64(ctx.PID()) {
		return
	}
	number := ctx.SyscallNumber()
	expected := SyscallSamples.Lookup(1)
	if expected != nil && number == *expected {
		SyscallSamples.Update(2, number)
	}
}

//ruraq:section raw_tp/sys_exit
func TracepointSyscallResult(ctx *ruraq.RawTracepoint) {
	pid := SyscallSamples.Lookup(0)
	if pid == nil || *pid != int64(ctx.PID()) {
		return
	}
	result := ctx.SyscallResult()
	expected := SyscallSamples.Lookup(1)
	if expected != nil && result == *expected {
		SyscallSamples.Update(2, result)
	}
}

func TracepointUnprovenRawContext(ctx *ruraq.RawTracepoint) {
	var other ruraq.RawTracepoint
	_ = int32(other.SyscallNumber())
}

func TracepointForwardsRawContext(ctx *ruraq.RawTracepoint) {
	_ = rawSyscallNumberFromHelper(ctx)
}

func rawSyscallNumberFromHelper(ctx *ruraq.RawTracepoint) int32 {
	return int32(ctx.SyscallNumber())
}

func TracepointCompilerManagedLocal(ctx *ruraq.RawTracepoint) {
	event := new(ProcessTraceEvent)
	event.PID = ctx.PID()
	_ = event.PID
}

func TracepointTestFinish(ctx *ruraq.RawTracepoint) {
	ctx.SetStatus(40 + int32(ctx.PID()&7))
}

var HelperOutputs = make(ruraq.Array[uint64], 6)

func TracepointScalarAndCommHelpers(ctx *ruraq.Tracepoint) {
	started := time.Now()
	deadline := started.Add(5 * time.Millisecond)
	if deadline.After(started) {
		HelperOutputs.Update(0, uint64(time.Since(started)))
	}
	HelperOutputs.Update(1, uint64(ruraq.CurrentCPU()))
	HelperOutputs.Update(2, uint64(ctx.UID()))
	HelperOutputs.Update(3, uint64(ctx.GID()))
	HelperOutputs.Update(4, uint64(rand.Uint32()))
	if comm, err := ctx.Comm(); err == nil {
		HelperOutputs.Update(5, uint64(comm[0]))
	}
}

var RandomSamples = make(ruraq.Array[uint64], 2)
var StartTimes = make(ruraq.TaskStorage[time.Time])
var HashStartTimes = make(ruraq.HashMap[uint32, time.Time], 64)

func TracepointRandomSamples(ctx *ruraq.Tracepoint) {
	RandomSamples.Update(0, uint64(rand.IntN(100)))
	RandomSamples.Update(1, rand.Uint64())
}

func TracepointRandomZeroRejected(ctx *ruraq.Tracepoint) {
	_ = rand.IntN(0)
}

func TracepointTaskTime(ctx *ruraq.RawTracepoint) {
	task := ctx.Task()
	if task == nil {
		return
	}
	if started, ok := StartTimes[task]; ok {
		delete(StartTimes, task)
		if time.Since(started) > 10*time.Millisecond {
			println("slow task", ctx.PID())
		}
		return
	}
	StartTimes[task] = time.Now()
}

func TracepointHashTime(ctx *ruraq.Tracepoint) {
	if started, ok := HashStartTimes[ctx.PID()]; ok {
		delete(HashStartTimes, ctx.PID())
		_ = time.Since(started)
		return
	}
	HashStartTimes[ctx.PID()] = time.Now()
}

func TracepointProbeReadHelpers(ctx *ruraq.Tracepoint) {
	kbuf, err := ruraq.ProbeReadKernel[uint64](0)
	if err != nil {
		kbuf = 0xdeadbeef
	}
	ubuf, err := ruraq.ProbeReadUser[uint64](0)
	if err != nil {
		ubuf = 0xcafebabe
	}
	HelperOutputs.Update(0, kbuf)
	HelperOutputs.Update(1, ubuf)
}

func TracepointProbeReadBoolRejected(ctx *ruraq.Tracepoint) {
	_, _ = ruraq.ProbeReadKernel[bool](0)
}

func TracepointCommName(ctx *ruraq.Tracepoint) {
	c, err := ctx.Comm()
	if err != nil {
		return
	}
	name := c.Bytes()
	_ = int32(len(name) + len(c.String()) + bytes.IndexByte(name, 'a') + bytes.LastIndexByte(name, 'z'))
}

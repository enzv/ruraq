// SPDX-License-Identifier: (GPL-2.0-only OR BSD-2-Clause)
// Copyright Authors of Ruraq

package fixtures

import (
	"bytes"
	"math/rand/v2"
	"os"
	"time"

	"golang.org/x/sys/unix"

	"ruraq.dev"
)

type ProcessTraceEvent struct {
	PID   uint32
	Kind  uint32
	Value uint64
}

var ProcessEvents chan<- ProcessTraceEvent = make(chan ProcessTraceEvent, 32768)

func TracepointProcessEvent(ctx *ruraq.Tracepoint) {
	pid := uint32(os.Getpid())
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

var SyscallSamples [3]int64

//ruraq:section raw_tp/sys_enter
func TracepointSyscallNumber(ctx *ruraq.RawTracepoint) {
	if SyscallSamples[0] != int64(os.Getpid()) {
		return
	}
	number := ctx.SyscallNumber()
	if number == SyscallSamples[1] {
		SyscallSamples[2] = number
	}
}

//ruraq:section raw_tp/sys_exit
func TracepointSyscallResult(ctx *ruraq.RawTracepoint) {
	if SyscallSamples[0] != int64(os.Getpid()) {
		return
	}
	result := ctx.SyscallResult()
	if result == SyscallSamples[1] {
		SyscallSamples[2] = result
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
	event.PID = uint32(os.Getpid())
	_ = event.PID
}

func TracepointTestFinish(ctx *ruraq.RawTracepoint) {
	ctx.SetStatus(40 + int32(uint32(os.Getpid())&7))
}

var HelperOutputs [6]uint64

func TracepointScalarAndCommHelpers(ctx *ruraq.Tracepoint) {
	started := time.Now()
	deadline := started.Add(5 * time.Millisecond)
	if deadline.After(started) {
		HelperOutputs[0] = uint64(time.Since(started))
	}
	HelperOutputs[1] = uint64(ruraq.CurrentCPU())
	HelperOutputs[2] = uint64(os.Getuid())
	HelperOutputs[3] = uint64(os.Getgid())
	HelperOutputs[4] = uint64(rand.Uint32())
	if comm, err := ctx.Comm(); err == nil {
		HelperOutputs[5] = uint64(comm[0])
	}
}

var RandomSamples [2]uint64
var StartTimes = make(map[*ruraq.Task]time.Time)
var HashStartTimes = make(map[uint32]time.Time, 64)

func TracepointRandomSamples(ctx *ruraq.Tracepoint) {
	RandomSamples[0] = uint64(rand.IntN(100))
	RandomSamples[1] = rand.Uint64()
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
			println("slow task", uint32(os.Getpid()))
		}
		return
	}
	StartTimes[task] = time.Now()
}

func TracepointHashTime(ctx *ruraq.Tracepoint) {
	pid := uint32(os.Getpid())
	if started, ok := HashStartTimes[pid]; ok {
		delete(HashStartTimes, pid)
		_ = time.Since(started)
		return
	}
	HashStartTimes[pid] = time.Now()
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
	HelperOutputs[0] = kbuf
	HelperOutputs[1] = ubuf
}

func TracepointProbeReadBoolRejected(ctx *ruraq.Tracepoint) {
	_, _ = ruraq.ProbeReadKernel[bool](0)
}

func TracepointCommName(tp *ruraq.Tracepoint) {
	c, err := tp.Comm()
	if err != nil {
		return
	}
	name := c[:]
	if i := bytes.IndexByte(name, 0); i >= 0 && i <= len(name) {
		name = name[:i]
	}
	_ = int32(len(name) + len(unix.ByteSliceToString(c[:])) + bytes.IndexByte(name, 'a') + bytes.LastIndexByte(name, 'z'))
}

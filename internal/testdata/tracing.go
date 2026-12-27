// SPDX-License-Identifier: (GPL-2.0-only OR BSD-2-Clause)
// Copyright Authors of Ruraq

package fixtures

import (
	"bytes"
	"encoding/binary"
	"math/rand/v2"
	"os"
	"syscall"
	"time"

	"golang.org/x/sys/unix"

	"ruraq.dev"
)

type HelloTraceEvent struct {
	PID   uint32
	Kind  uint32
	Value uint64
}

var HelloEvents chan<- HelloTraceEvent = make(chan HelloTraceEvent, 32768)

type MmapGuard struct {
	Address uint64
	PID     uint32
}

var MmapPolicy [1]MmapGuard

func LSMMmapDeny(ctx *ruraq.Tracing, addr uint64, previous int32) error {
	if previous != 0 {
		return syscall.Errno(-previous)
	}
	guard := &MmapPolicy[0]
	if addr == guard.Address && uint32(os.Getpid()) == guard.PID {
		return syscall.EPERM
	}
	return nil
}

func LSMMmapDenyAccess(ctx *ruraq.Tracing, addr uint64, previous int32) error {
	if previous != 0 {
		return syscall.Errno(-previous)
	}
	guard := &MmapPolicy[0]
	if addr == guard.Address && uint32(os.Getpid()) == guard.PID {
		return syscall.EACCES
	}
	return nil
}

func LSMMmapIgnoresPrevious(addr uint64, previous int32) error {
	return nil
}

func LSMMmapBadErrno(addr uint64, previous int32) error {
	if previous != 0 {
		return syscall.Errno(-previous)
	}
	return syscall.Errno(4096)
}

func LSMMmapMissingPrevious(addr uint64) error {
	return nil
}

func MeasurePerfSample(ctx *ruraq.PerfEvent) {
	event := HelloTraceEvent{PID: uint32(os.Getpid()), Kind: 5, Value: ctx.SamplePeriod()}
	select {
	case HelloEvents <- event:
	default:
	}
}

func PerfSampleFromFabricatedContext(ctx *ruraq.PerfEvent) {
	var other ruraq.PerfEvent
	if other.SamplePeriod() == ctx.SamplePeriod() {
		return
	}
}

func MeasureKprobeIP(ctx *ruraq.Probe) {
	event := HelloTraceEvent{PID: uint32(os.Getpid()), Kind: 6, Value: ctx.Registers().PC()}
	select {
	case HelloEvents <- event:
	default:
	}
}

func TraceFEntry(ctx *ruraq.Tracing, a int32, b uint64) {
	event := HelloTraceEvent{PID: uint32(os.Getpid()), Kind: 3, Value: uint64(a)<<32 | b}
	select {
	case HelloEvents <- event:
	default:
	}
}

func TraceFExit(ctx *ruraq.Tracing, a int32, b uint64, result int32) {
	event := HelloTraceEvent{PID: uint32(os.Getpid()), Kind: 4, Value: uint64(a)<<32 | b<<16 | uint64(result)}
	select {
	case HelloEvents <- event:
	default:
	}
}

func ReplacePacketVerdict(mode int32) int32 {
	if mode == 7 {
		return 2
	}
	return 1
}

var IRPulseLength [1]uint32

func ObserveIRPulse(ctx *ruraq.LIRCMode2) int32 {
	// Linux UAPI stores the mode in the high byte and duration in microseconds
	// in the remaining bits. Only pulse events update the observation.
	sample := ctx.Sample()
	if sample&0xff000000 == 0x01000000 {
		IRPulseLength[0] = sample & 0x00ffffff
	}
	return 0
}

func TracepointRingbufEvent(ctx *ruraq.Tracepoint) {
	print("Hello World from ruraq!")
	event := HelloTraceEvent{PID: uint32(os.Getpid()), Kind: 2, Value: 0x48454c4c4f}
	select {
	case HelloEvents <- event:
	default:
	}
}

var TaskIdentityOut [4]int32

func TaskIdentityTracepoint(_ *ruraq.Tracepoint) {
	TaskIdentityOut[0] = int32(os.Getpid())
	TaskIdentityOut[1] = int32(os.Getuid())
	TaskIdentityOut[2] = int32(os.Getgid())
	TaskIdentityOut[3] = int32(unix.Gettid())
}

func TaskIdentityXDPRejected(_ *ruraq.XDP) ruraq.Verdict {
	TaskIdentityOut[0] = int32(os.Getpid())
	return ruraq.Pass
}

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
	number := int64(ctx.Arg(1))
	if number == SyscallSamples[1] {
		SyscallSamples[2] = number
	}
}

//ruraq:section raw_tp/sys_exit
func TracepointSyscallResult(ctx *ruraq.RawTracepoint) {
	if SyscallSamples[0] != int64(os.Getpid()) {
		return
	}
	result := int64(ctx.Arg(1))
	if result == SyscallSamples[1] {
		SyscallSamples[2] = result
	}
}

func TracepointUnprovenRawContext(ctx *ruraq.RawTracepoint) {
	var other ruraq.RawTracepoint
	_ = int32(other.Arg(1))
}

func TracepointForwardsRawContext(ctx *ruraq.RawTracepoint) {
	_ = rawSyscallNumberFromHelper(ctx)
}

func rawSyscallNumberFromHelper(ctx *ruraq.RawTracepoint) int32 {
	return int32(ctx.Arg(1))
}

func TracepointCompilerManagedLocal(ctx *ruraq.RawTracepoint) {
	event := new(ProcessTraceEvent)
	event.PID = uint32(os.Getpid())
	_ = event.PID
}

func TracepointTestFinish(ctx *ruraq.RawTracepoint) {
	_ = ctx.Arg(0)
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
	if comm, err := ruraq.CurrentTask().Comm(); err == nil {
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

func TracepointTaskTime(_ *ruraq.RawTracepoint) {
	task := ruraq.CurrentTask()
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

func TracepointCommName(_ *ruraq.Tracepoint) {
	c, err := ruraq.CurrentTask().Comm()
	if err != nil {
		return
	}
	name := c[:]
	if i := bytes.IndexByte(name, 0); i >= 0 && i <= len(name) {
		name = name[:i]
	}
	_ = int32(len(name) + len(unix.ByteSliceToString(c[:])) + bytes.IndexByte(name, 'a') + bytes.LastIndexByte(name, 'z'))
}

var structOpsValues = [2]uint32{0x6b736f70, 0}

func StructOpsRegister() int32 {
	structOpsValues[1] = structOpsValues[0]*3 + 7
	return 0
}

func TraceTAITimeAndVprintk(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}
	tai := ruraq.TAITime()
	println("tai", uint64(tai), uint32(1), uint32(2), uint32(3), uint32(4))
	binary.LittleEndian.PutUint64(pkt[0:8], uint64(tai))
	return ruraq.Pass
}

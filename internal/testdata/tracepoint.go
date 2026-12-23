// SPDX-License-Identifier: (GPL-2.0-only OR BSD-2-Clause)
// Copyright Authors of Ruraq

package fixtures

import (
	"os"
	"syscall"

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
	event := HelloTraceEvent{PID: uint32(os.Getpid()), Kind: 6, Value: ctx.InstructionPointer()}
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

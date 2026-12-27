// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

//go:generate go tool ruraq build

import (
	"os"
	"sync/atomic"
	"syscall"
	"time"

	"golang.org/x/sys/unix"

	"ruraq.dev"
)

const (
	stageNone          uint32 = 0
	stageNetworkSocket uint32 = 1
	stageExecOrDup     uint32 = 2

	alertNone               uint32 = 0
	alertSuspiciousSequence uint32 = 1
	alertPrivilegeDenied    uint32 = 2
)

// AuditState tracks a Falco-style per-PID syscall sequence state machine.
type AuditState struct {
	PrevSyscallNr int64
	Stage         uint32
	DeniedCount   uint32
}

// AuditEvent is pushed into the FIFO BPF_MAP_TYPE_QUEUE on every audited syscall exit.
type AuditEvent struct {
	SyscallNr     int64
	PrevSyscallNr int64
	Result        int64
	DurationNs    uint64
	PID           uint32
	AlertKind     uint32
	Comm          [16]byte
}

var (
	targetPID [1]uint32
	//ruraq:map queue
	events = make(chan AuditEvent, 256)
	//ruraq:map lru
	inFlightStart = make(map[uint32]time.Time, 1024)
	//ruraq:map lru
	inFlightNr = make(map[uint32]int64, 1024)
	//ruraq:map lru
	pidStates    = make(map[uint32]AuditState, 1024)
	lastTaskComm [1][16]byte
	tasksSeen    atomic.Uint64
)

func advanceAuditState(st AuditState, syscallNr, result int64) (AuditState, uint32) {
	alert := alertNone
	switch syscallNr {
	case unix.SYS_SOCKET, unix.SYS_CONNECT:
		st.Stage = stageNetworkSocket
	case unix.SYS_DUP3, unix.SYS_EXECVE, unix.SYS_EXECVEAT:
		if st.Stage == stageNetworkSocket {
			st.Stage = stageExecOrDup
			alert = alertSuspiciousSequence
		}
	}
	if result == -int64(syscall.EPERM) || result == -int64(syscall.EACCES) {
		st.DeniedCount++
		if alert == alertNone {
			alert = alertPrivilegeDenied
		}
	}
	st.PrevSyscallNr = syscallNr
	return st, alert
}

//ruraq:section iter/task
func WalkTasks(_ *ruraq.TaskIter, task *ruraq.Task) {
	if comm, err := task.Comm(); err == nil {
		lastTaskComm[0] = comm
	}
	tasksSeen.Add(1)
}

//ruraq:section raw_tp/sys_enter
func OnSysEnter(rt *ruraq.RawTracepoint) {
	pid := uint32(os.Getpid())
	if targetPID[0] != pid {
		return
	}
	tid := uint32(unix.Gettid())
	inFlightStart[tid] = time.Now()
	inFlightNr[tid] = int64(rt.Arg(1))
}

//ruraq:section raw_tp/sys_exit
func OnSysExit(rt *ruraq.RawTracepoint, task *ruraq.Task) {
	pid := uint32(os.Getpid())
	if targetPID[0] != pid {
		return
	}

	tid := uint32(unix.Gettid())
	started, ok := inFlightStart[tid]
	if !ok {
		return
	}
	delete(inFlightStart, tid)
	nr := inFlightNr[tid]
	delete(inFlightNr, tid)

	var durationNs uint64
	if elapsed := time.Since(started); elapsed > 0 {
		durationNs = uint64(elapsed.Nanoseconds())
	}

	ret := int64(rt.Arg(1))
	prevState := pidStates[pid]
	prevNr := prevState.PrevSyscallNr
	nextState, alert := advanceAuditState(prevState, nr, ret)
	pidStates[pid] = nextState

	comm, _ := task.Comm()
	select {
	case events <- AuditEvent{
		PID:           pid,
		AlertKind:     alert,
		Comm:          comm,
		SyscallNr:     nr,
		PrevSyscallNr: prevNr,
		Result:        ret,
		DurationNs:    durationNs,
	}:
	default:
	}
}

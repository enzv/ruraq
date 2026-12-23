// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

//go:generate go tool ruraq build

import (
	"os"
	"sync/atomic"

	"ruraq.dev"
)

// SyscallRecord carries one raw syscall enter or exit observation.
type SyscallRecord struct {
	PID    uint32
	Kind   uint32 // 1 = enter, 2 = exit
	Number int64
	Result int64
}

var (
	targetPID [1]uint32
	events    = make(chan SyscallRecord, 256)
	tasksSeen atomic.Uint64
)

//ruraq:section iter/task
func WalkTasks(_ *ruraq.TaskIter) {
	tasksSeen.Add(1)
}

//ruraq:section raw_tp/sys_enter
func OnSysEnter(ctx *ruraq.RawTracepoint) {
	pid := uint32(os.Getpid())
	if targetPID[0] != pid {
		return
	}
	select {
	case events <- SyscallRecord{
		PID:    pid,
		Kind:   1,
		Number: ctx.SyscallNumber(),
	}:
	default:
	}
}

//ruraq:section raw_tp/sys_exit
func OnSysExit(ctx *ruraq.RawTracepoint) {
	pid := uint32(os.Getpid())
	if targetPID[0] != pid {
		return
	}
	select {
	case events <- SyscallRecord{
		PID:    pid,
		Kind:   2,
		Result: ctx.SyscallResult(),
	}:
	default:
	}
}

// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

//go:generate go tool ruraq build

import (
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
	targetPID = make(ruraq.Array[uint32], 1)
	events    = make(ruraq.Queue[SyscallRecord], 256)
	tasksSeen atomic.Uint64
)

//ruraq:section iter/task
func WalkTasks(_ *ruraq.TaskIter) {
	tasksSeen.Add(1)
}

//ruraq:section raw_tp/sys_enter
func OnSysEnter(ctx *ruraq.RawTracepoint) {
	pid := targetPID.Lookup(0)
	if pid == nil || *pid != ctx.PID() {
		return
	}
	select {
	case events <- SyscallRecord{
		PID:    ctx.PID(),
		Kind:   1,
		Number: ctx.SyscallNumber(),
	}:
	default:
	}
}

//ruraq:section raw_tp/sys_exit
func OnSysExit(ctx *ruraq.RawTracepoint) {
	pid := targetPID.Lookup(0)
	if pid == nil || *pid != ctx.PID() {
		return
	}
	select {
	case events <- SyscallRecord{
		PID:    ctx.PID(),
		Kind:   2,
		Result: ctx.SyscallResult(),
	}:
	default:
	}
}

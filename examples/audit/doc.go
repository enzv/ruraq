// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

// Auditing live tasks with iter/task and raw syscall tracepoints
//
// Reading /proc for thousands of tasks costs one open and read syscall
// per process. A BPF task iterator (iter/task) walks the kernel task
// list directly in kernel space on demand. Pairing [ruraq.TaskIter] with
// [ruraq.RawTracepoint] (raw_tp/sys_enter and raw_tp/sys_exit) provides
// low-overhead syscall auditing delivered through a keyless FIFO
// [ruraq.Queue].
//
// # Declaring the FIFO queue and target filter
//
// events is a BPF_MAP_TYPE_QUEUE backed by Go's buffered channel syntax.
// targetPID filters raw tracepoints to a single process, while tasksSeen
// counts tasks visited by the iterator.
//
// snippet audit.go:SyscallRecord
// snippet audit.go:targetPID
// snippet audit.go:events
// snippet audit.go:tasksSeen
//
// # Walking kernel tasks on demand
//
// WalkTasks runs once per task whenever userspace reads from the opened
// iterator file descriptor.
//
// snippet audit.go:WalkTasks
//
// # Capturing raw syscall numbers and return values
//
// OnSysEnter and OnSysExit use [ruraq.RawTracepoint] to read the raw
// syscall number and return code without tracepoint format overhead.
//
// snippet audit.go:OnSysEnter
// snippet audit.go:OnSysExit
//
// # Triggering the iterator and draining the queue
//
// The loader attaches WalkTasks with link.AttachIter, drains the
// iterator descriptor to snapshot the task count, and reads queued
// syscall records until interrupted.
//
// snippet main.go:run
package main

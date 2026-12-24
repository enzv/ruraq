// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

// Falco-style syscall sequence auditing with iter/task, raw tracepoints, and Queue
//
// Reading /proc for thousands of tasks costs one open and read syscall per
// process. A BPF task iterator (iter/task) walks live kernel tasks directly
// in kernel space to seed process inventory, while pairing raw_tp/sys_enter
// and raw_tp/sys_exit tracks per-PID syscall transitions, privilege denials,
// and exact syscall durations delivered through a keyless FIFO
// BPF_MAP_TYPE_QUEUE (//ruraq:map queue).
//
// # Declaring the FIFO queue and state machine maps
//
// events is a BPF_MAP_TYPE_QUEUE backed by Go's buffered channel syntax and
// //ruraq:map queue. inFlightStart and inFlightNr correlate entry timestamps
// and syscall numbers with exit return codes, and pidStates tracks per-PID
// sequence transitions.
//
// snippet audit.go:AuditState
// snippet audit.go:AuditEvent
// snippet audit.go:events
// snippet audit.go:pidStates
//
// # Seeding task inventory on demand
//
// WalkTasks runs once per kernel task whenever userspace reads from the
// opened iterator file descriptor, capturing each task's comm name and
// incrementing tasksSeen.
//
// snippet audit.go:WalkTasks
//
// # Tracking syscall sequences and durations across raw tracepoints
//
// OnSysEnter records the raw syscall number and entry timestamp per thread.
// OnSysExit computes elapsed duration, advances the Falco-style sequence
// state machine (socket/connect followed by dup3/execve, plus EPERM/EACCES
// denial detection), and pushes an enriched AuditEvent into the FIFO queue.
//
// snippet audit.go:advanceAuditState
// snippet audit.go:OnSysEnter
// snippet audit.go:OnSysExit
//
// # Triggering the iterator and draining the FIFO queue
//
// The loader attaches WalkTasks with link.AttachIter, drains the iterator
// descriptor to seed task inventory, attaches both raw tracepoints, and
// dequeues AuditEvent records until interrupted.
//
// snippet main.go:run
package main

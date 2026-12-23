// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

// Enforcing runtime policy with LSM and RawTracepoint
//
// Combining a raw syscall tracepoint with a Linux Security Module hook
// lets a single Go package track per-task state in a native
// map[*ruraq.Task]V (BPF_MAP_TYPE_TASK_STORAGE), deny unsafe operations
// with [syscall.EPERM], and stream audit records to user space over a
// send-only channel (BPF_MAP_TYPE_RINGBUF).
//
// # Per-task state and audit channel
//
// A package-level map[*ruraq.Task]V attaches typed values directly to
// kernel task structs, and chan<- DenyEvent exposes a non-blocking Go
// channel send for audit events.
//
// snippet enforce.go:DenyEvent
// snippet enforce.go:taskPolicy
// snippet enforce.go:denies
//
// # Tagging tasks on syscall entry
//
// MarkTask records the first observed syscall number per task in
// taskPolicy.
//
// snippet enforce.go:MarkTask
//
// # Denying low-address mappings in LSM
//
// GuardMmap preserves any prior LSM verdict, uses errors.Is to match
// syscall.EPERM, and records a DenyEvent when a low address is
// requested.
//
// snippet enforce.go:GuardMmap
//
// # Loading and reading audit events from user space
//
// User space attaches both programs and reads DenyEvent records from
// the ring buffer until shutdown.
//
// snippet main.go:run
package main

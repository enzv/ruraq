// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

// Dynamic kernel memory with Arena pages and linear ownership
//
// eBPF programs have a 512-byte stack. When a program needs a
// multi-kilobyte working buffer or acquires a kernel task reference,
// [ruraq.Arena] (BPF_MAP_TYPE_ARENA) and linear ownership checking enforce
// safe allocation and release at compile time without garbage collection.
//
// # Declaring an Arena and a report map
//
// An [ruraq.Arena] reserves a virtual address window aligned to 64 KiB.
// A regular [ruraq.Array] publishes the summarized result to user space.
//
// snippet share.go:scratch
// snippet share.go:reports
//
// # Scoped multi-page scratchpad and task ownership
//
// Publish allocates two 4 KiB pages from scratch with AllocPages, checks
// for nil, aggregates 64 words in arena memory, and releases the pages
// with Free. It then acquires a kernel reference to the current task via
// ruraq.CurrentTask().Acquire() and closes it deterministically. The compiler
// rejects leaks, double frees, escapes, and unchecked dereferences at
// build time.
//
// snippet share.go:Publish
//
// # Single-page Arena allocation and reset
//
// Reset allocates a single-page Summary with Alloc, releases it with
// Free, and clears the published report.
//
// snippet share.go:Reset
//
// # Running sleepable syscall programs from userspace
//
// BPF_PROG_TYPE_SYSCALL programs execute on demand via BPF_PROG_TEST_RUN
// (prog.Run in cilium/ebpf) without attaching to a hook.
//
// snippet main.go:run
package main

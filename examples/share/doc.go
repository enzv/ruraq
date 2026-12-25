// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

// Count-Min Sketch in Arena memory with lock-free kptr publication
//
// eBPF programs have a 512-byte stack, far too small for a multi-kilobyte
// sketch matrix. Pairing [ruraq.Arena] (BPF_MAP_TYPE_ARENA), linear task
// ownership, and [sync/atomic.Pointer] (BTF task_struct kptr via
// bpf_task_acquire and bpf_kptr_xchg) lets a sleepable [ruraq.Syscall] program
// aggregate a flow batch into a 4x256 Count-Min Sketch and record the winning
// heavy-hitter report without leaks.
//
// # Declaring the Arena, flow batch, and kptr slot
//
// An [ruraq.Arena] reserves a virtual address window for multi-page
// allocations. flowBatch holds per-flow packet counts populated from user
// space, lastOwner retains the last publishing task via a BTF kptr slot, and
// reports mirrors the latest summary for inspection.
//
// snippet share.go:FlowEntry
// snippet share.go:SketchWorkspace
// snippet share.go:HeavyHitterReport
// snippet share.go:scratch
// snippet share.go:flowBatch
// snippet share.go:lastOwner
//
// # Sketching flow batches and publishing atomically
//
// Publish acquires a kernel reference to the current task and transfers it
// into lastOwner via bpf_kptr_xchg, allocates two 4 KiB Arena pages for
// SketchWorkspace, scans flowBatch to compute four-row Count-Min Sketch
// minimum estimates, publishes the summary report, and frees the Arena pages.
//
// snippet share.go:Publish
//
// # Deterministic kptr release
//
// Reset stores nil into lastOwner to release the retained task reference via
// bpf_task_release and clears the summary slot.
//
// snippet share.go:Reset
//
// # Running sleepable syscall programs from user space
//
// BPF_PROG_TYPE_SYSCALL programs execute on demand via BPF_PROG_RUN
// (prog.Run in cilium/ebpf) without attaching to a hook.
//
// snippet main.go:run
package main

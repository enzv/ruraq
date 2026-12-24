// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

// Classifying interactive vs batch workloads in a sched_ext CPU scheduler
//
// BPF struct_ops lets a Go package populate a kernel operations table
// resolved by BTF and attach it at runtime without a kernel module.
// On Linux 6.12 and newer with CONFIG_SCHED_CLASS_EXT enabled, the
// sched_ext_ops table replaces the active CPU scheduler while the link
// stays open, delegates dispatch to the kernel's global FIFO queue
// (SCX_DSQ_GLOBAL), and restores EEVDF automatically when the link closes.
//
// # Declaring CO-RE task projections and the struct_ops table
//
// schedTask and schedExitInfo project task_struct and scx_exit_info via
// [ruraq.KernelType] without unsafe. The //ruraq:structopstable directive
// binds Ops to sched_ext_ops so the compiler emits a .struct_ops.link map
// wired to Init, Enable, Running, Stopping, and Exit.
//
// snippet schedule.go:schedTask
// snippet schedule.go:schedExitInfo
// snippet schedule.go:Ops
//
// # Classifying time slices as interactive or batch
//
// Enable and Running record per-PID voluntary switch baselines and start
// timestamps in LRU hash maps. Stopping measures slice duration and voluntary
// context-switch deltas: tasks that sleep voluntarily in under 2ms with
// deltaNVCSW > 0 are classified as interactive; CPU-bound or preempted slices
// count as batch. Exit records the scheduler teardown reason.
//
// snippet schedule.go:classifySlice
// snippet schedule.go:Init
// snippet schedule.go:Enable
// snippet schedule.go:Running
// snippet schedule.go:Stopping
// snippet schedule.go:Exit
//
// # Attaching and restoring the host scheduler
//
// User space registers Ops with link.AttachStructOps, confirms
// /sys/kernel/sched_ext/state reports enabled, prints periodic interactive
// and batch counts, and closes the link cleanly on SIGINT or SIGTERM.
//
// snippet main.go:run
package main

// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

// Registering a sched_ext CPU scheduler with struct_ops
//
// BPF struct_ops lets a Go package populate a kernel operations table
// resolved by BTF and attach it at runtime without a kernel module.
// On Linux 6.12 and newer with CONFIG_SCHED_CLASS_EXT enabled, the
// sched_ext_ops table replaces the active CPU scheduler while the link
// stays open and restores EEVDF automatically when the link closes.
//
// # Declaring the struct_ops table
//
// The //ruraq:structopstable directive binds a package variable to the
// kernel BTF struct sched_ext_ops. The compiler emits a .struct_ops.link
// map with the resolved callback pointers populated.
//
// snippet schedule.go:Ops
//
// # Lifecycle callback and global FIFO dispatch
//
// When enqueue and dispatch are omitted, sched_ext routes runnable tasks
// through its built-in global FIFO dispatch queue (SCX_DSQ_GLOBAL).
// Init runs in sleepable struct_ops.s context when the scheduler attaches
// and records its activation in an atomic counter.
//
// snippet schedule.go:Init
//
// # Attaching and restoring the host scheduler
//
// The loader registers Ops with link.AttachStructOps, reads
// /sys/kernel/sched_ext/state to confirm activation, and releases the
// link cleanly on SIGINT or SIGTERM.
//
// snippet main.go:run
package main

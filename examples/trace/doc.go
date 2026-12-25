// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

// Portable CO-RE VFS auditing with fentry, fexit, KernelType, and BloomFilter
//
// BTF trampolines (fentry and fexit) pass typed kernel arguments directly
// to Go programs with minimal overhead while [ruraq.KernelType] and
// [ruraq.FieldExists] preserve Compile-Once Run-Everywhere (CO-RE)
// portability across kernel releases. This example pairs a //ruraq:map bloom
// filter for O(1) PID filtering with CO-RE projections of struct path and
// struct file to audit openat2 syscalls, write intent, regular versus
// executable file opens, latency, and granted versus denied outcomes.
//
// # CO-RE projections and audit maps
//
// kernelPath traverses dentry.d_inode.i_mode and kernelFile projects
// f_flags via BTF field tags without C headers. watchedPIDs filters target
// processes in O(1), inFlightStart correlates entry and exit timestamps per
// thread, and openStats stores contention-free per-CPU counters.
//
// snippet trace.go:kernelPath
// snippet trace.go:kernelFile
// snippet trace.go:OpenStats
// snippet trace.go:watchedPIDs
// snippet trace.go:openStats
//
// # Auditing VFS open flags, outcomes, and file modes
//
// AuditOpenAt counts openat2 syscalls for watched PIDs. EnterOpen guards
// file.Flags with ruraq.FieldExists[kernelFile]("f_flags") to classify write
// intent and starts the per-thread latency timer. ExitOpen correlates
// latency, classifies granted versus denied opens, and inspects the opened
// inode mode on fexit/vfs_open.
//
// snippet trace.go:AuditOpenAt
// snippet trace.go:EnterOpen
// snippet trace.go:ExitOpen
//
// # Loading and attaching from user space
//
// User space registers target PIDs in the Bloom filter, attaches all three
// tracing programs via link.AttachTracing, and reports aggregated per-CPU
// OpenStats on a periodic ticker until shutdown.
//
// snippet main.go:run
package main

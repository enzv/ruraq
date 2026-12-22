// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

// Profiling stacks and tasks with Tracepoint, PerfEvent, and TaskIter
//
// Capturing kernel stack traces and walking active tasks in pure Go
// combines [ruraq.Tracepoint], [ruraq.StackTrace], [ruraq.PerfEvent],
// [ruraq.PerCPUHashMap], and [ruraq.TaskIter] inside one compiled ELF
// object.
//
// # Declaring stack and counter maps
//
// StackTrace stores deduplicated kernel call stacks keyed by stack ID,
// while PerCPUHashMap tallies how often each stack ID is observed.
//
// snippet profile.go:stacks
// snippet profile.go:stackCounts
//
// # Capturing stacks, sampling CPUs, and walking tasks
//
// CaptureSwitch records a kernel stack on every scheduler switch,
// SampleCPU observes perf-event sampling periods, and WalkTasks runs
// once per task when user space reads the BPF task iterator.
//
// snippet profile.go:CaptureSwitch
// snippet profile.go:SampleCPU
// snippet profile.go:WalkTasks
//
// # Loading and attaching from user space
//
// User space attaches the sched_switch tracepoint and the task
// iterator, then reports observed stack IDs until shutdown.
//
// snippet main.go:run
package main

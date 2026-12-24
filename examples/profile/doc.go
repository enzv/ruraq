// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

// Continuous on-CPU and off-CPU profiling with PerfEvent, Tracepoint, and TaskIter
//
// Building a continuous profiler in pure Go unites [ruraq.PerfEvent] stack
// unwinding via [runtime.Callers], [ruraq.Tracepoint] scheduler-switch
// latency tracking with [time.Now], and [ruraq.TaskIter] process command
// inventory inside a single compiled ELF object.
//
// # Declaring profile keys and kernel maps
//
// ProfileKey pairs a process ID with a 64-bit FNV-1a stack ID. stacks stores
// the captured 16-frame instruction-pointer vectors, onCPU and offCPUNanos
// accumulate per-CPU sample periods and scheduler sleep durations, sleepStart
// tracks switch timestamps in an LRU hash map, and taskComms records observed
// task command names.
//
// snippet profile.go:ProfileKey
// snippet profile.go:stacks
// snippet profile.go:onCPU
// snippet profile.go:sleepStart
// snippet profile.go:offCPUNanos
// snippet profile.go:taskComms
//
// # Unwinding stacks, measuring off-CPU intervals, and walking tasks
//
// SampleCPU unwinds up to 16 kernel frames with runtime.Callers, folds them
// deterministically with hash/fnv, and adds pe.SamplePeriod() to onCPU.
// CaptureSwitch measures elapsed nanoseconds between sched_switch events, and
// WalkTasks records each iterated task context's command name via
// ruraq.CurrentTask().Comm().
//
// snippet profile.go:foldStack
// snippet profile.go:SampleCPU
// snippet profile.go:CaptureSwitch
// snippet profile.go:WalkTasks
//
// # Attaching perf events, tracepoints, and iterators from user space
//
// User space opens software CPU-clock perf events on every CPU, attaches
// SampleCPU, CaptureSwitch, and WalkTasks, and prints periodic summaries
// until shutdown.
//
// snippet main.go:run
package main

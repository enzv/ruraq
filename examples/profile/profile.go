// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

//go:generate go tool ruraq build

import (
	"os"
	"runtime"

	"ruraq.dev"
)

//ruraq:map percpu
var stackCounts = make(map[uint64]uint64, 4096)

//ruraq:section tracepoint/sched/sched_switch
func CaptureSwitch(_ *ruraq.Tracepoint) {
	var pcs [8]uintptr
	n := runtime.Callers(0, pcs[:])
	if n <= 0 {
		return
	}
	stackCounts[uint64(pcs[0])]++
}

// SampleCPU observes hardware or software perf-event sampling periods.
func SampleCPU(pe *ruraq.PerfEvent) {
	_ = pe.SamplePeriod()
}

//ruraq:section iter/task
func WalkTasks(_ *ruraq.TaskIter) {
	_ = os.Getpid()
}

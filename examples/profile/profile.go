// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

//go:generate go tool ruraq build

import (
	"ruraq.dev"
)

var (
	stacks      = ruraq.StackTrace{MaxEntries: 1024, Depth: 32}
	stackCounts = make(ruraq.PerCPUHashMap[uint32, uint64], 4096)
)

//ruraq:section tracepoint/sched/sched_switch
func CaptureSwitch(ctx *ruraq.Tracepoint) {
	id, err := stacks.Capture(ctx)
	if err != nil {
		return
	}
	if c := stackCounts.Lookup(id); c != nil {
		stackCounts.Update(id, *c+1)
		return
	}
	stackCounts.Update(id, 1)
}

// SampleCPU observes hardware or software perf-event sampling periods.
func SampleCPU(ctx *ruraq.PerfEvent) {
	_ = ctx.SamplePeriod()
}

//ruraq:section iter/task
func WalkTasks(ctx *ruraq.TaskIter) {
	_ = ctx.PID()
}

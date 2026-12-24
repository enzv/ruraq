// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

//go:generate go tool ruraq build

import (
	"encoding/binary"
	"hash/fnv"
	"os"
	"runtime"
	"time"

	"ruraq.dev"
)

const maxStackDepth = 16

// ProfileKey identifies a process and deterministic folded stack trace.
type ProfileKey struct {
	StackID uint64
	PID     uint32
	_       uint32
}

var (
	stacks = make(map[uint64][maxStackDepth]uint64, 4096)
	//ruraq:map percpu
	onCPU = make(map[ProfileKey]uint64, 4096)
	//ruraq:map lru
	sleepStart = make(map[uint32]time.Time, 4096)
	//ruraq:map percpu
	offCPUNanos = make(map[uint32]uint64, 4096)
	//ruraq:map lru
	taskComms = make(map[[16]byte]uint64, 4096)
)

func foldStack(pcs []uintptr, depth int) uint64 {
	if depth > len(pcs) {
		depth = len(pcs)
	}
	h := fnv.New64a()
	var buf [8]byte
	for i := 0; i < len(pcs); i++ {
		if i >= depth {
			break
		}
		binary.LittleEndian.PutUint64(buf[:], uint64(pcs[i]))
		_, _ = h.Write(buf[:])
	}
	return h.Sum64()
}

// SampleCPU unwinds up to 16 kernel frames on each perf-event sample, folds
// them into a deterministic FNV-1a stack ID, stores the frame table, and
// attributes the sample period to the running PID.
func SampleCPU(pe *ruraq.PerfEvent) {
	var pcs [maxStackDepth]uintptr
	depth := runtime.Callers(0, pcs[:])
	if depth <= 0 {
		return
	}
	stackID := foldStack(pcs[:], depth)

	var frames [maxStackDepth]uint64
	for i := range maxStackDepth {
		if i < depth {
			frames[i] = uint64(pcs[i])
		}
	}
	stacks[stackID] = frames

	period := pe.SamplePeriod()
	if period == 0 {
		period = 1
	}
	onCPU[ProfileKey{
		PID:     uint32(os.Getpid()),
		StackID: stackID,
	}] += period
}

//ruraq:section tracepoint/sched/sched_switch
func CaptureSwitch(_ *ruraq.Tracepoint) {
	pid := uint32(os.Getpid())
	now := time.Now()
	if prev, ok := sleepStart[pid]; ok {
		ns := now.Sub(prev).Nanoseconds()
		if ns > 0 {
			offCPUNanos[pid] += uint64(ns)
		}
	}
	sleepStart[pid] = now
}

//ruraq:section iter/task
func WalkTasks(_ *ruraq.TaskIter) {
	comm, err := ruraq.CurrentTask().Comm()
	if err != nil {
		return
	}
	taskComms[comm]++
}

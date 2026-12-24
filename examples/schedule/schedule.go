// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

//go:generate go tool ruraq build

import (
	"sync/atomic"
	"time"

	"ruraq.dev"
)

const (
	interactiveSliceLimit = 2 * time.Millisecond

	statInit        uint32 = 0
	statEnabled     uint32 = 1
	statRunning     uint32 = 2
	statInteractive uint32 = 3
	statBatch       uint32 = 4
	statExit        uint32 = 5
)

type schedTask struct {
	_      ruraq.KernelType `btf:"task_struct"`
	PID    int32            `btf:"pid"`
	NVCSW  uint64           `btf:"nvcsw"`
	NIVCSW uint64           `btf:"nivcsw"`
}

type schedExitInfo struct {
	_        ruraq.KernelType `btf:"scx_exit_info"`
	ExitCode int64            `btf:"exit_code"`
}

type taskSnapshot struct {
	NVCSW  uint64
	NIVCSW uint64
}

//ruraq:structopstable sched_ext_ops
var Ops struct{}

var (
	//ruraq:map lru
	runStart = make(map[int32]time.Time, 4096)
	//ruraq:map lru
	prevSwitches = make(map[int32]taskSnapshot, 4096)
	//ruraq:map percpu
	schedStats [6]uint64
	exitCode   atomic.Int64
)

func classifySlice(elapsed time.Duration, runnable bool, deltaNVCSW uint64) bool {
	return elapsed < interactiveSliceLimit && !runnable && deltaNVCSW > 0
}

//ruraq:section struct_ops.s/init
func Init() int32 {
	schedStats[statInit]++
	return 0
}

//ruraq:section struct_ops/enable
func Enable(p *schedTask) int32 {
	if p == nil {
		return 0
	}
	prevSwitches[p.PID] = taskSnapshot{
		NVCSW:  p.NVCSW,
		NIVCSW: p.NIVCSW,
	}
	schedStats[statEnabled]++
	return 0
}

//ruraq:section struct_ops/running
func Running(p *schedTask) int32 {
	if p == nil {
		return 0
	}
	pid := p.PID
	runStart[pid] = time.Now()
	if _, ok := prevSwitches[pid]; !ok {
		prevSwitches[pid] = taskSnapshot{
			NVCSW:  p.NVCSW,
			NIVCSW: p.NIVCSW,
		}
	}
	schedStats[statRunning]++
	return 0
}

//ruraq:section struct_ops/stopping
func Stopping(p *schedTask, runnable bool) int32 {
	if p == nil {
		return 0
	}
	pid := p.PID
	nvcsw := p.NVCSW
	nivcsw := p.NIVCSW
	var elapsed time.Duration
	if started, ok := runStart[pid]; ok {
		elapsed = time.Since(started)
	}
	var deltaNVCSW uint64
	if prev, ok := prevSwitches[pid]; ok {
		if nvcsw >= prev.NVCSW {
			deltaNVCSW = nvcsw - prev.NVCSW
		}
	}
	prevSwitches[pid] = taskSnapshot{
		NVCSW:  nvcsw,
		NIVCSW: nivcsw,
	}
	if classifySlice(elapsed, runnable, deltaNVCSW) {
		schedStats[statInteractive]++
		return 0
	}
	schedStats[statBatch]++
	return 0
}

//ruraq:section struct_ops/exit
func Exit(ei *schedExitInfo) int32 {
	if ei != nil {
		exitCode.Store(ei.ExitCode)
	}
	schedStats[statExit]++
	return 0
}

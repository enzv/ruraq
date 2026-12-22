// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

//go:generate go tool ruraq build

import (
	"ruraq.dev"
)

type taskStruct struct {
	_    ruraq.KernelType `btf:"task_struct"`
	TGID int32            `btf:"tgid"`
}

var (
	watchedPIDs = ruraq.BloomFilter[uint32]{MaxEntries: 4096}
	callCounts  = make(ruraq.PerCPUHashMap[uint32, uint64], 1024)
)

//ruraq:section fentry/do_sys_openat2
func EnterOpen(ctx *ruraq.Tracing) {
	if !ruraq.FieldExists[taskStruct]("tgid") {
		return
	}
	pid := ctx.PID()
	if !watchedPIDs.Contains(pid) {
		return
	}
	if c := callCounts.Lookup(pid); c != nil {
		callCounts.Update(pid, *c+1)
		return
	}
	callCounts.Update(pid, 1)
}

//ruraq:section fexit/do_sys_openat2
func ExitOpen(ctx *ruraq.Tracing) {
	pid := ctx.PID()
	if !watchedPIDs.Contains(pid) {
		return
	}
	if c := callCounts.Lookup(pid); c != nil {
		callCounts.Update(pid, *c+1)
	}
}

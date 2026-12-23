// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

//go:generate go tool ruraq build

import (
	"os"

	"ruraq.dev"
)

type taskStruct struct {
	_    ruraq.KernelType `btf:"task_struct"`
	TGID int32            `btf:"tgid"`
}

var (
	watchedPIDs = ruraq.BloomFilter[uint32]{MaxEntries: 4096}
	//ruraq:map percpu
	callCounts = make(map[uint32]uint64, 1024)
)

//ruraq:section fentry/do_sys_openat2
func EnterOpen(_ *ruraq.Tracing) {
	if !ruraq.FieldExists[taskStruct]("tgid") {
		return
	}
	pid := uint32(os.Getpid())
	if !watchedPIDs.Contains(pid) {
		return
	}
	callCounts[pid]++
}

//ruraq:section fexit/do_sys_openat2
func ExitOpen(_ *ruraq.Tracing) {
	pid := uint32(os.Getpid())
	if !watchedPIDs.Contains(pid) {
		return
	}
	if _, ok := callCounts[pid]; ok {
		callCounts[pid]++
	}
}

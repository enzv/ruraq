// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

//go:generate go tool ruraq build

import (
	"errors"
	"os"
	"syscall"

	"ruraq.dev"
)

// DenyEvent is emitted over the ring buffer when GuardMmap rejects a mapping.
type DenyEvent struct {
	PID     uint32
	Pad     uint32
	Address uint64
}

var (
	taskPolicy              = make(map[*ruraq.Task]uint32)
	denies chan<- DenyEvent = make(chan DenyEvent, 1024)
)

//ruraq:section raw_tp/sys_enter
func MarkTask(ctx *ruraq.RawTracepoint) {
	task := ctx.Task()
	if task == nil {
		return
	}
	if _, ok := taskPolicy[task]; !ok {
		taskPolicy[task] = uint32(ctx.SyscallNumber())
	}
}

func checkMmapAddr(address uint64) error {
	if address < 4096 {
		return syscall.EPERM
	}
	return nil
}

//ruraq:section lsm/mmap_addr
func GuardMmap(ctx *ruraq.Tracing, address uint64, previous int32) error {
	if previous != 0 {
		return syscall.Errno(-previous)
	}
	if err := checkMmapAddr(address); errors.Is(err, syscall.EPERM) {
		select {
		case denies <- DenyEvent{PID: uint32(os.Getpid()), Address: address}:
		default:
		}
		return syscall.EPERM
	}
	return nil
}

// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

//go:generate go tool ruraq build

import (
	"syscall"

	"ruraq.dev"
)

// ScratchBatch exceeds both the 512-byte BPF stack and a single 4 KiB page
// (4104 bytes), requiring AllocPages(2) from the Arena.
type ScratchBatch struct {
	Count uint32
	Seed  uint32
	Words [1024]uint32
}

// Summary fits in a single Arena page and is released via defer.
type Summary struct {
	Checksum uint32
	Count    uint32
}

// Report mirrors the latest published checksum, run count, and caller PID.
type Report struct {
	Runs     uint64
	Checksum uint32
	Count    uint32
	LastPID  uint32
	Pad      uint32
}

var (
	scratch = ruraq.Arena{MaxPages: 16, MapExtra: 0x1_0000_0000}
	reports = make(ruraq.Array[Report], 1)
)

// Publish allocates a multi-page Arena scratchpad, acquires a reference to the
// current task, computes a batch checksum, and records the result.
func Publish(ctx *ruraq.Syscall) error {
	batch := scratch.AllocPages[ScratchBatch](2)
	if batch == nil {
		return syscall.ENOMEM
	}

	const batchLen uint32 = 64
	batch.Seed = 0x9e3779b9
	var sum uint32
	for i := uint32(0); i < batchLen; i++ {
		val := batch.Seed ^ (i * 2654435761)
		batch.Words[i] = val
		sum += batch.Words[i]
	}
	batch.Count = batchLen
	scratch.Free(batch)

	task := ctx.Task().Acquire()
	if task == nil {
		return syscall.EIO
	}
	pid := uint32(task.PID)
	_ = task.Close()

	var runs uint64
	if prev := reports.Lookup(0); prev != nil {
		runs = prev.Runs
	}
	reports.Update(0, Report{
		Runs:     runs + 1,
		Checksum: sum,
		Count:    batchLen,
		LastPID:  pid,
	})
	return nil
}

// Reset allocates a single Arena page, zeroes it, releases it, and clears the
// published report.
func Reset(_ *ruraq.Syscall) error {
	summary := scratch.Alloc[Summary]()
	if summary == nil {
		return syscall.ENOMEM
	}
	summary.Checksum = 0
	summary.Count = 0
	scratch.Free(summary)
	reports.Update(0, Report{})
	return nil
}

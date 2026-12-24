// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

//go:generate go tool ruraq build

import (
	"os"
	"structs"
	"sync/atomic"
	"syscall"

	"ruraq.dev"
)

const (
	cmsRows       = 4
	cmsCols       = 256
	cmsMask       = cmsCols - 1
	maxBatchFlows = 64
)

// FlowEntry is one (flowHash, packets) sample populated from user space.
type FlowEntry struct {
	FlowID  uint32
	Packets uint32
}

// SketchWorkspace holds a 4x256 Count-Min Sketch (4,096 bytes) plus winner
// accumulators in Arena memory, exceeding both the 512-byte BPF stack and a
// single 4 KiB page.
type SketchWorkspace struct {
	_            structs.HostLayout
	Table        [cmsRows][cmsCols]uint32
	BestFlow     uint32
	BestCount    uint32
	TotalFlows   uint32
	TotalPackets uint32
}

// HeavyHitterReport summarizes the winning heavy-hitter flow in reports[0].
type HeavyHitterReport struct {
	Runs          uint64
	TotalPackets  uint64
	FlowID        uint32
	Estimate      uint32
	DistinctFlows uint32
	LastPID       uint32
}

var (
	scratch   = ruraq.Arena{MaxPages: 8, MapExtra: 0x1_0000_0000}
	flowBatch [maxBatchFlows]FlowEntry
	lastOwner atomic.Pointer[ruraq.Task]
	reports   [1]HeavyHitterReport
)

func cmsColumns(flowID uint32) [cmsRows]uint32 {
	h0 := flowID * 0x9e3779b1
	h1 := (flowID ^ 0x85ebca6b) * 0xc2b2ae35
	h2 := (flowID + 0x27d4eb2d) * 0x165667b1
	h3 := (flowID ^ (flowID >> 16)) * 0x45d9f3b
	return [cmsRows]uint32{
		(h0 ^ (h0 >> 16)) & cmsMask,
		(h1 ^ (h1 >> 16)) & cmsMask,
		(h2 ^ (h2 >> 16)) & cmsMask,
		(h3 ^ (h3 >> 16)) & cmsMask,
	}
}

func min4(a, b, c, d uint32) uint32 {
	return min(a, b, c, d)
}

// Publish allocates a multi-page Arena workspace for a 4x256 Count-Min Sketch,
// scans flowBatch to find the heavy-hitter flow, publishes the summary report,
// and transfers an acquired *ruraq.Task reference into the lastOwner kptr slot.
func Publish(_ *ruraq.Syscall) error {
	task := ruraq.CurrentTask().Acquire()
	if task == nil {
		return syscall.EIO
	}
	lastOwner.Store(task)

	ws := scratch.AllocPages[SketchWorkspace](2)
	if ws == nil {
		return syscall.ENOMEM
	}
	defer scratch.Free(ws)

	for i := range uint32(maxBatchFlows) {
		entry := flowBatch[i]
		if entry.Packets == 0 {
			continue
		}
		cols := cmsColumns(entry.FlowID)
		c0 := cols[0] & cmsMask
		c1 := cols[1] & cmsMask
		c2 := cols[2] & cmsMask
		c3 := cols[3] & cmsMask
		ws.Table[0][c0] += entry.Packets
		ws.Table[1][c1] += entry.Packets
		ws.Table[2][c2] += entry.Packets
		ws.Table[3][c3] += entry.Packets

		est := min4(
			ws.Table[0][c0],
			ws.Table[1][c1],
			ws.Table[2][c2],
			ws.Table[3][c3],
		)
		ws.TotalFlows++
		ws.TotalPackets += entry.Packets
		if est > ws.BestCount {
			ws.BestCount = est
			ws.BestFlow = entry.FlowID
		}
	}

	reports[0] = HeavyHitterReport{
		Runs:          reports[0].Runs + 1,
		TotalPackets:  uint64(ws.TotalPackets),
		FlowID:        ws.BestFlow,
		Estimate:      ws.BestCount,
		DistinctFlows: ws.TotalFlows,
		LastPID:       uint32(os.Getpid()),
	}
	return nil
}

// Reset deterministically releases the published BTF task kptr and clears the
// userspace summary report.
func Reset(_ *ruraq.Syscall) error {
	lastOwner.Store(nil)
	reports[0] = HeavyHitterReport{}
	return nil
}

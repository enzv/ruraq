// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

import (
	"errors"
	"os"
	"strings"
	"testing"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/btf"
)

func kernelHasArenaAndKptr() bool {
	spec, err := btf.LoadKernelSpec()
	if err != nil {
		return false
	}
	var fn *btf.Func
	return spec.TypeByName("bpf_arena_alloc_pages", &fn) == nil &&
		spec.TypeByName("bpf_task_acquire", &fn) == nil
}

func TestLoadSpec(t *testing.T) {
	spec, err := LoadBPF()
	if err != nil {
		t.Fatalf("LoadBPF(): %v", err)
	}
	for _, name := range []string{"Publish", "Reset"} {
		if spec.Programs[name] == nil {
			t.Fatalf("spec missing program %q", name)
		}
	}
	for _, name := range []string{"scratch", "flowBatch", "lastOwner", "reports"} {
		if spec.Maps[name] == nil {
			t.Fatalf("spec missing map %q", name)
		}
	}
}

func TestShare(t *testing.T) {
	t.Run("go", func(t *testing.T) {
		const elephantFlow uint32 = 0xdeadbeef
		const elephantPkts uint32 = 5000

		var ws SketchWorkspace
		record := func(flowID, pkts uint32) {
			cols := cmsColumns(flowID)
			for row := range cmsRows {
				ws.Table[row][cols[row]] += pkts
			}
			est := min4(
				ws.Table[0][cols[0]],
				ws.Table[1][cols[1]],
				ws.Table[2][cols[2]],
				ws.Table[3][cols[3]],
			)
			ws.TotalFlows++
			ws.TotalPackets += pkts
			if est > ws.BestCount {
				ws.BestCount = est
				ws.BestFlow = flowID
			}
		}

		var expectedTotal uint32
		for i := uint32(1); i <= 20; i++ {
			pkts := i * 5
			record(0x1000+i, pkts)
			expectedTotal += pkts
		}
		record(elephantFlow, elephantPkts)
		expectedTotal += elephantPkts

		if ws.BestFlow != elephantFlow {
			t.Fatalf("BestFlow = %#x, want %#x", ws.BestFlow, elephantFlow)
		}
		if ws.BestCount < elephantPkts {
			t.Fatalf("BestCount = %d, want >= %d (CMS never underestimates)", ws.BestCount, elephantPkts)
		}
		if ws.TotalFlows != 21 || ws.TotalPackets != expectedTotal {
			t.Fatalf("totals = (%d flows, %d pkts), want (21, %d)", ws.TotalFlows, ws.TotalPackets, expectedTotal)
		}

		cols := cmsColumns(elephantFlow)
		minEst := min4(
			ws.Table[0][cols[0]],
			ws.Table[1][cols[1]],
			ws.Table[2][cols[2]],
			ws.Table[3][cols[3]],
		)
		if ws.BestCount != minEst {
			t.Fatalf("BestCount = %d, want row minimum %d", ws.BestCount, minEst)
		}
	})

	if os.Geteuid() != 0 {
		t.Skip("requires root")
	}
	if !kernelHasArenaAndKptr() {
		t.Skip("kernel lacks bpf_arena_alloc_pages or bpf_task_acquire (requires Linux 6.9+)")
	}

	var objs BPFObjects
	if err := LoadBPFObjects(&objs, nil); err != nil {
		var ve *ebpf.VerifierError
		if errors.As(err, &ve) && strings.Contains(ve.Error(), "arena") {
			t.Skipf("kernel verifier does not support typed arena pointers: %v", err)
		}
		t.Fatalf("LoadBPFObjects(): %v", err)
	}
	defer func() { _ = objs.Close() }()

	const elephantFlow uint32 = 0xdeadbeef
	const elephantPkts uint32 = 5000

	var expectedTotal uint32
	if err := objs.FlowBatch.Put(uint32(0), FlowEntry{FlowID: elephantFlow, Packets: elephantPkts}); err != nil {
		t.Fatalf("FlowBatch.Put(elephant): %v", err)
	}
	expectedTotal += elephantPkts
	for i := uint32(1); i <= 20; i++ {
		pkts := i * 5
		if err := objs.FlowBatch.Put(i, FlowEntry{FlowID: 0x1000 + i, Packets: pkts}); err != nil {
			t.Fatalf("FlowBatch.Put(mouse %d): %v", i, err)
		}
		expectedTotal += pkts
	}

	ret, err := objs.Publish.Run(&ebpf.RunOptions{})
	if err != nil {
		t.Fatalf("Publish.Run(): %v", err)
	}
	if ret != 0 {
		t.Fatalf("Publish.Run() = %d, want 0", ret)
	}

	var rep HeavyHitterReport
	if err := objs.Reports.Lookup(uint32(0), &rep); err != nil {
		t.Fatalf("Reports.Lookup(0): %v", err)
	}
	if rep.Runs != 1 || rep.FlowID != elephantFlow || rep.Estimate < elephantPkts || rep.DistinctFlows != 21 || rep.TotalPackets != uint64(expectedTotal) || rep.LastPID == 0 {
		t.Fatalf("HeavyHitterReport = %+v, want Runs=1 FlowID=%#x Estimate>=%d DistinctFlows=21 TotalPackets=%d LastPID>0",
			rep, elephantFlow, elephantPkts, expectedTotal)
	}

	ret, err = objs.Reset.Run(&ebpf.RunOptions{})
	if err != nil {
		t.Fatalf("Reset.Run(): %v", err)
	}
	if ret != 0 {
		t.Fatalf("Reset.Run() = %d, want 0", ret)
	}
	if err := objs.Reports.Lookup(uint32(0), &rep); err != nil {
		t.Fatalf("Reports.Lookup(0) after reset: %v", err)
	}
	if rep.Runs != 0 || rep.FlowID != 0 || rep.Estimate != 0 {
		t.Fatalf("HeavyHitterReport after reset = %+v, want zeroed", rep)
	}
}

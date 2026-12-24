// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

import (
	"fmt"
	"os"

	"github.com/cilium/ebpf"
)

func run() error {
	var objs BPFObjects
	if err := LoadBPFObjects(&objs, nil); err != nil {
		return fmt.Errorf("load BPF objects: %w", err)
	}
	defer func() { _ = objs.Close() }()

	// Seed a sample Zipf-like batch: one elephant flow plus 20 background mice.
	if err := objs.FlowBatch.Put(uint32(0), FlowEntry{FlowID: 0xdeadbeef, Packets: 5000}); err != nil {
		return fmt.Errorf("seed elephant flow: %w", err)
	}
	for i := uint32(1); i <= 20; i++ {
		if err := objs.FlowBatch.Put(i, FlowEntry{FlowID: 0x1000 + i, Packets: i * 5}); err != nil {
			return fmt.Errorf("seed mouse flow %d: %w", i, err)
		}
	}

	ret, err := objs.Publish.Run(&ebpf.RunOptions{})
	if err != nil {
		return fmt.Errorf("run Publish: %w", err)
	}
	if ret != 0 {
		return fmt.Errorf("Publish returned %d", ret)
	}

	var rep HeavyHitterReport
	if err := objs.Reports.Lookup(uint32(0), &rep); err != nil {
		return fmt.Errorf("read report: %w", err)
	}
	fmt.Printf("runs=%d flow=0x%08x estimate=%d distinct=%d total_pkts=%d pid=%d\n",
		rep.Runs, rep.FlowID, rep.Estimate, rep.DistinctFlows, rep.TotalPackets, rep.LastPID)

	ret, err = objs.Reset.Run(&ebpf.RunOptions{})
	if err != nil {
		return fmt.Errorf("run Reset: %w", err)
	}
	if ret != 0 {
		return fmt.Errorf("Reset returned %d", ret)
	}
	return nil
}

func main() {
	if err := run(); err != nil {
		fmt.Fprintf(os.Stderr, "share: %v\n", err)
		os.Exit(1)
	}
}

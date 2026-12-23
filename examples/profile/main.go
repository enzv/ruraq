// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

import (
	"context"
	"flag"
	"fmt"
	"io"
	"os"
	"os/signal"
	"syscall"
	"time"

	"github.com/cilium/ebpf/link"
)

func run(ctx context.Context, interval time.Duration) error {
	var objs BPFObjects
	if err := LoadBPFObjects(&objs, nil); err != nil {
		return fmt.Errorf("load BPF objects: %w", err)
	}
	defer func() { _ = objs.Close() }()

	tpLink, err := link.Tracepoint("sched", "sched_switch", objs.CaptureSwitch, nil)
	if err != nil {
		return fmt.Errorf("attach tracepoint/sched/sched_switch: %w", err)
	}
	defer func() { _ = tpLink.Close() }()

	iterLink, err := link.AttachIter(link.IterOptions{
		Program: objs.WalkTasks,
	})
	if err != nil {
		return fmt.Errorf("attach iter/task: %w", err)
	}
	defer func() { _ = iterLink.Close() }()

	ticker := time.NewTicker(interval)
	defer ticker.Stop()

	for {
		select {
		case <-ctx.Done():
			return nil
		case <-ticker.C:
			rd, err := iterLink.Open()
			if err == nil {
				_, _ = io.Copy(io.Discard, rd)
				_ = rd.Close()
			}
			var (
				pc   uint64
				vals []uint64
			)
			iter := objs.StackCounts.Iterate()
			seen := 0
			for iter.Next(&pc, &vals) {
				seen++
			}
			fmt.Printf("captured unique kernel stacks=%d\n", seen)
		}
	}
}

func main() {
	interval := flag.Duration("interval", time.Second, "summary reporting interval")
	flag.Parse()

	ctx, stop := signal.NotifyContext(context.Background(), syscall.SIGINT, syscall.SIGTERM)
	err := run(ctx, *interval)
	stop()
	if err != nil {
		fmt.Fprintf(os.Stderr, "profile: %v\n", err)
		os.Exit(1)
	}
}

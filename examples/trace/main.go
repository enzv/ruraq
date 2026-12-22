// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

import (
	"context"
	"flag"
	"fmt"
	"os"
	"os/signal"
	"syscall"
	"time"

	"github.com/cilium/ebpf/link"
)

func sumPerCPU(vals []uint64) uint64 {
	var total uint64
	for _, v := range vals {
		total += v
	}
	return total
}

func run(ctx context.Context, pid uint, interval time.Duration) error {
	var objs BPFObjects
	if err := LoadBPFObjects(&objs, nil); err != nil {
		return fmt.Errorf("load BPF objects: %w", err)
	}
	defer func() { _ = objs.Close() }()

	targetPID := uint32(pid)
	if err := objs.WatchedPIDs.Put(nil, targetPID); err != nil {
		return fmt.Errorf("insert PID %d into BloomFilter: %w", targetPID, err)
	}

	enterLink, err := link.AttachTracing(link.TracingOptions{
		Program: objs.EnterOpen,
	})
	if err != nil {
		return fmt.Errorf("attach fentry/do_sys_openat2: %w", err)
	}
	defer func() { _ = enterLink.Close() }()

	exitLink, err := link.AttachTracing(link.TracingOptions{
		Program: objs.ExitOpen,
	})
	if err != nil {
		return fmt.Errorf("attach fexit/do_sys_openat2: %w", err)
	}
	defer func() { _ = exitLink.Close() }()

	ticker := time.NewTicker(interval)
	defer ticker.Stop()

	for {
		select {
		case <-ctx.Done():
			return nil
		case <-ticker.C:
			var vals []uint64
			if err := objs.CallCounts.Lookup(targetPID, &vals); err == nil {
				fmt.Printf("pid=%d openat2_events=%d\n", targetPID, sumPerCPU(vals))
			}
		}
	}
}

func main() {
	pid := flag.Uint("pid", uint(os.Getpid()), "PID to watch in BloomFilter")
	interval := flag.Duration("interval", time.Second, "summary reporting interval")
	flag.Parse()

	ctx, stop := signal.NotifyContext(context.Background(), syscall.SIGINT, syscall.SIGTERM)
	err := run(ctx, *pid, *interval)
	stop()
	if err != nil {
		fmt.Fprintf(os.Stderr, "trace: %v\n", err)
		os.Exit(1)
	}
}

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

func sumOpenStats(vals []OpenStats) OpenStats {
	var total OpenStats
	for _, v := range vals {
		total.Syscalls += v.Syscalls
		total.Entered += v.Entered
		total.Granted += v.Granted
		total.Denied += v.Denied
		total.RegularFiles += v.RegularFiles
		total.ExecFiles += v.ExecFiles
		total.WriteAttempts += v.WriteAttempts
		total.TotalLatencyNs += v.TotalLatencyNs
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

	openAtLink, err := link.AttachTracing(link.TracingOptions{
		Program: objs.AuditOpenAt,
	})
	if err != nil {
		return fmt.Errorf("attach fentry/do_sys_openat2: %w", err)
	}
	defer func() { _ = openAtLink.Close() }()

	enterLink, err := link.AttachTracing(link.TracingOptions{
		Program: objs.EnterOpen,
	})
	if err != nil {
		return fmt.Errorf("attach fentry/vfs_open: %w", err)
	}
	defer func() { _ = enterLink.Close() }()

	exitLink, err := link.AttachTracing(link.TracingOptions{
		Program: objs.ExitOpen,
	})
	if err != nil {
		return fmt.Errorf("attach fexit/vfs_open: %w", err)
	}
	defer func() { _ = exitLink.Close() }()

	ticker := time.NewTicker(interval)
	defer ticker.Stop()

	for {
		select {
		case <-ctx.Done():
			return nil
		case <-ticker.C:
			var vals []OpenStats
			if err := objs.OpenStats.Lookup(targetPID, &vals); err == nil {
				st := sumOpenStats(vals)
				fmt.Printf("pid=%d syscalls=%d entered=%d granted=%d denied=%d regular=%d exec=%d writes=%d latency_ns=%d\n",
					targetPID, st.Syscalls, st.Entered, st.Granted, st.Denied, st.RegularFiles, st.ExecFiles, st.WriteAttempts, st.TotalLatencyNs)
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

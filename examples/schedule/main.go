// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

import (
	"context"
	"flag"
	"fmt"
	"os"
	"os/signal"
	"strings"
	"syscall"
	"time"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/link"
)

const schedExtStatePath = "/sys/kernel/sched_ext/state"

func readSchedExtState() (string, error) {
	data, err := os.ReadFile(schedExtStatePath)
	if err != nil {
		return "", err
	}
	return strings.TrimSpace(string(data)), nil
}

func sumStat(m *ebpf.Map, idx uint32) uint64 {
	var vals []uint64
	if err := m.Lookup(idx, &vals); err != nil {
		return 0
	}
	var total uint64
	for _, v := range vals {
		total += v
	}
	return total
}

func run(ctx context.Context, interval time.Duration) error {
	var objs BPFObjects
	if err := LoadBPFObjects(&objs, nil); err != nil {
		return fmt.Errorf("load BPF objects: %w", err)
	}
	defer func() { _ = objs.Close() }()

	opsLink, err := link.AttachStructOps(link.StructOpsOptions{
		Map: objs.Ops,
	})
	if err != nil {
		return fmt.Errorf("attach sched_ext_ops: %w", err)
	}
	defer func() { _ = opsLink.Close() }()

	state, err := readSchedExtState()
	if err != nil {
		return fmt.Errorf("read %s: %w", schedExtStatePath, err)
	}
	fmt.Printf("sched_ext state=%s\n", state)

	ticker := time.NewTicker(interval)
	defer ticker.Stop()

	for {
		select {
		case <-ctx.Done():
			return nil
		case <-ticker.C:
			fmt.Printf("interactive=%d batch=%d running=%d enabled=%d\n",
				sumStat(objs.SchedStats, statInteractive),
				sumStat(objs.SchedStats, statBatch),
				sumStat(objs.SchedStats, statRunning),
				sumStat(objs.SchedStats, statEnabled),
			)
		}
	}
}

func main() {
	interval := flag.Duration("interval", time.Second, "telemetry reporting interval")
	flag.Parse()

	ctx, stop := signal.NotifyContext(context.Background(), syscall.SIGINT, syscall.SIGTERM)
	err := run(ctx, *interval)
	stop()
	if err != nil {
		fmt.Fprintf(os.Stderr, "schedule: %v\n", err)
		os.Exit(1)
	}
}

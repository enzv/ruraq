// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

import (
	"context"
	"fmt"
	"os"
	"os/signal"
	"strings"
	"syscall"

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

func run(ctx context.Context) error {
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

	<-ctx.Done()
	return nil
}

func main() {
	ctx, stop := signal.NotifyContext(context.Background(), syscall.SIGINT, syscall.SIGTERM)
	err := run(ctx)
	stop()
	if err != nil {
		fmt.Fprintf(os.Stderr, "schedule: %v\n", err)
		os.Exit(1)
	}
}

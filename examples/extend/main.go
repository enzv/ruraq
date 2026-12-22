// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

import (
	"context"
	"fmt"
	"os"
	"os/signal"
	"syscall"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/link"

	"ruraq.dev/examples/extend/plugin"
)

func run(ctx context.Context) error {
	var base BPFObjects
	if err := LoadBPFObjects(&base, nil); err != nil {
		return fmt.Errorf("load base objects: %w", err)
	}
	defer func() { _ = base.Close() }()

	spec, err := plugin.LoadBPF()
	if err != nil {
		return fmt.Errorf("load plugin spec: %w", err)
	}
	spec.Programs["AllowAll"].AttachTarget = base.Classify
	spec.Programs["AllowAll"].AttachTo = "policy_verdict"

	var ext plugin.BPFObjects
	if err := spec.LoadAndAssign(&ext, &ebpf.CollectionOptions{}); err != nil {
		return fmt.Errorf("load plugin objects: %w", err)
	}
	defer func() { _ = ext.Close() }()

	freplaceLink, err := link.AttachFreplace(base.Classify, "policy_verdict", ext.AllowAll)
	if err != nil {
		return fmt.Errorf("attach freplace: %w", err)
	}
	defer func() { _ = freplaceLink.Close() }()

	fmt.Println("freplace active: policy_verdict overridden in place (Ctrl+C to revert)")
	<-ctx.Done()
	return nil
}

func main() {
	ctx, stop := signal.NotifyContext(context.Background(), syscall.SIGINT, syscall.SIGTERM)
	err := run(ctx)
	stop()
	if err != nil {
		fmt.Fprintf(os.Stderr, "extend: %v\n", err)
		os.Exit(1)
	}
}

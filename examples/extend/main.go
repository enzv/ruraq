// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

import (
	"context"
	"flag"
	"fmt"
	"net"
	"os"
	"os/signal"
	"syscall"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/link"

	"ruraq.dev/examples/extend/plugin"
)

func run(ctx context.Context, ifaceName string, enableHotPatch bool) error {
	var base BPFObjects
	if err := LoadBPFObjects(&base, nil); err != nil {
		return fmt.Errorf("load base objects: %w", err)
	}
	defer func() { _ = base.Close() }()

	if err := base.Stages.Put(uint32(0), uint32(base.InspectL4L7.FD())); err != nil {
		return fmt.Errorf("register tail-call stage 0: %w", err)
	}

	if ifaceName != "" {
		iface, err := net.InterfaceByName(ifaceName)
		if err != nil {
			return fmt.Errorf("lookup interface %q: %w", ifaceName, err)
		}
		xdpLink, err := link.AttachXDP(link.XDPOptions{
			Program:   base.IngressEntry,
			Interface: iface.Index,
		})
		if err != nil {
			return fmt.Errorf("attach XDP to %s: %w", ifaceName, err)
		}
		defer func() { _ = xdpLink.Close() }()
	}

	if enableHotPatch {
		spec, err := plugin.LoadBPF()
		if err != nil {
			return fmt.Errorf("load plugin spec: %w", err)
		}
		spec.Programs["EvaluatePayloadHotPatch"].AttachTarget = base.InspectL4L7
		spec.Programs["EvaluatePayloadHotPatch"].AttachTo = "evaluate_payload"

		var ext plugin.BPFObjects
		if err := spec.LoadAndAssign(&ext, &ebpf.CollectionOptions{}); err != nil {
			return fmt.Errorf("load plugin objects: %w", err)
		}
		defer func() { _ = ext.Close() }()

		freplaceLink, err := link.AttachFreplace(base.InspectL4L7, "evaluate_payload", ext.EvaluatePayloadHotPatch)
		if err != nil {
			return fmt.Errorf("attach freplace: %w", err)
		}
		defer func() { _ = freplaceLink.Close() }()
		fmt.Println("freplace active: evaluate_payload hot-patched live (Ctrl+C to revert)")
	}

	<-ctx.Done()
	return nil
}

func main() {
	iface := flag.String("iface", "", "optional network interface to attach XDP pipeline")
	hotPatch := flag.Bool("hot-patch", true, "attach freplace signature hot-patch onto evaluate_payload")
	flag.Parse()

	ctx, stop := signal.NotifyContext(context.Background(), syscall.SIGINT, syscall.SIGTERM)
	err := run(ctx, *iface, *hotPatch)
	stop()
	if err != nil {
		fmt.Fprintf(os.Stderr, "extend: %v\n", err)
		os.Exit(1)
	}
}

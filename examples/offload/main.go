// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

import (
	"context"
	"flag"
	"fmt"
	"log/slog"
	"net"
	"os"
	"os/signal"
	"syscall"
	"time"

	"github.com/cilium/ebpf/link"
)

func run(ctx context.Context, ifaceName string, interval time.Duration) error {
	iface, err := net.InterfaceByName(ifaceName)
	if err != nil {
		return fmt.Errorf("lookup interface %q: %w", ifaceName, err)
	}

	var objs BPFObjects
	if err := LoadBPFObjects(&objs, nil); err != nil {
		return fmt.Errorf("load BPF objects: %w", err)
	}
	defer func() { _ = objs.Close() }()

	xdpLink, err := link.AttachXDP(link.XDPOptions{
		Program:   objs.Inspect,
		Interface: iface.Index,
	})
	if err != nil {
		return fmt.Errorf("attach XDP on %s: %w", ifaceName, err)
	}
	defer func() { _ = xdpLink.Close() }()

	if objs.Logs != nil {
		go func() {
			_ = objs.Logs.Copy(ctx, slog.Default().Handler())
		}()
	}

	ticker := time.NewTicker(interval)
	defer ticker.Stop()

	for {
		select {
		case <-ctx.Done():
			return nil
		case <-ticker.C:
			var sum Summary
			if err := objs.Stats.Lookup(uint32(0), &sum); err != nil {
				return fmt.Errorf("read stats: %w", err)
			}
			fmt.Printf("drained=%d last_len=%d\n", sum.Drained, sum.LastLen)
		}
	}
}

func main() {
	ifaceName := flag.String("iface", "lo", "network interface to attach XDP program")
	interval := flag.Duration("interval", time.Second, "summary print interval")
	flag.Parse()

	ctx, stop := signal.NotifyContext(context.Background(), syscall.SIGINT, syscall.SIGTERM)
	err := run(ctx, *ifaceName, *interval)
	stop()
	if err != nil {
		fmt.Fprintf(os.Stderr, "offload: %v\n", err)
		os.Exit(1)
	}
}

// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

import (
	"context"
	"flag"
	"fmt"
	"net"
	"net/netip"
	"os"
	"os/signal"
	"syscall"

	"github.com/cilium/ebpf/link"
)

type lpmKey struct {
	PrefixLen uint32
	Addr      [16]byte
}

func makeLPMKey(prefix netip.Prefix) (lpmKey, error) {
	if !prefix.IsValid() {
		return lpmKey{}, fmt.Errorf("invalid CIDR prefix %q", prefix)
	}
	bits := prefix.Bits()
	if prefix.Addr().Is4() {
		bits += 96
	}
	return lpmKey{
		PrefixLen: uint32(bits),
		Addr:      prefix.Addr().As16(),
	}, nil
}

func run(ctx context.Context, ifaceName, blockCIDR string) error {
	iface, err := net.InterfaceByName(ifaceName)
	if err != nil {
		return fmt.Errorf("lookup interface %q: %w", ifaceName, err)
	}

	var objs BPFObjects
	if err := LoadBPFObjects(&objs, nil); err != nil {
		return fmt.Errorf("load BPF objects: %w", err)
	}
	defer func() { _ = objs.Close() }()

	if blockCIDR != "" {
		prefix, err := netip.ParsePrefix(blockCIDR)
		if err != nil {
			return fmt.Errorf("parse block CIDR %q: %w", blockCIDR, err)
		}
		key, err := makeLPMKey(prefix)
		if err != nil {
			return err
		}
		if err := objs.BlockedCIDRs.Put(key, uint8(1)); err != nil {
			return fmt.Errorf("insert blocked CIDR: %w", err)
		}
	}

	l, err := link.AttachXDP(link.XDPOptions{
		Program:   objs.Balance,
		Interface: iface.Index,
	})
	if err != nil {
		return fmt.Errorf("attach XDP to %s: %w", ifaceName, err)
	}
	defer func() { _ = l.Close() }()

	<-ctx.Done()
	return nil
}

func main() {
	iface := flag.String("iface", "lo", "network interface to attach XDP program")
	block := flag.String("block", "192.0.2.0/24", "IPv4 CIDR prefix to drop")
	flag.Parse()

	ctx, stop := signal.NotifyContext(context.Background(), syscall.SIGINT, syscall.SIGTERM)
	err := run(ctx, *iface, *block)
	stop()
	if err != nil {
		fmt.Fprintf(os.Stderr, "balance: %v\n", err)
		os.Exit(1)
	}
}

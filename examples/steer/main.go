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

	"github.com/cilium/ebpf/link"
)

type portStatsValue struct {
	Lock    uint64
	Blocked uint64
	Packets uint64
	Dropped uint64
}

func run(ctx context.Context, netnsPath string, blockPort uint) error {
	var objs BPFObjects
	if err := LoadBPFObjects(&objs, nil); err != nil {
		return fmt.Errorf("load BPF objects: %w", err)
	}
	defer func() { _ = objs.Close() }()

	if blockPort > 0 && blockPort <= 65535 {
		val := portStatsValue{Blocked: 1}
		if err := objs.PortTable.Put(uint16(blockPort), val); err != nil {
			return fmt.Errorf("configure blocked port %d: %w", blockPort, err)
		}
	}

	nfLink, err := link.AttachNetfilter(link.NetfilterOptions{
		Program:        objs.FilterNetfilter,
		ProtocolFamily: link.NetfilterProtoIPv4,
		Hook:           link.NetfilterInetLocalIn,
		Priority:       10,
	})
	if err != nil {
		return fmt.Errorf("attach Netfilter IPv4 LOCAL_IN: %w", err)
	}
	defer func() { _ = nfLink.Close() }()

	nsFile, err := os.Open(netnsPath)
	if err != nil {
		return fmt.Errorf("open netns %q: %w", netnsPath, err)
	}
	defer func() { _ = nsFile.Close() }()

	skLink, err := link.AttachNetNs(int(nsFile.Fd()), objs.LookupSocket)
	if err != nil {
		return fmt.Errorf("attach SkLookup to %s: %w", netnsPath, err)
	}
	defer func() { _ = skLink.Close() }()

	<-ctx.Done()
	return nil
}

func main() {
	netns := flag.String("netns", "/proc/self/ns/net", "network namespace path for SkLookup")
	blockPort := flag.Uint("block-port", 0, "optional TCP/UDP destination port to drop")
	flag.Parse()

	ctx, stop := signal.NotifyContext(context.Background(), syscall.SIGINT, syscall.SIGTERM)
	err := run(ctx, *netns, *blockPort)
	stop()
	if err != nil {
		fmt.Fprintf(os.Stderr, "steer: %v\n", err)
		os.Exit(1)
	}
}

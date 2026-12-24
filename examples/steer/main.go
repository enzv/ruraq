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

type portLimiterValue struct {
	Lock           uint64
	Tokens         uint64
	LastNs         uint64
	RatePerSec     uint64
	Burst          uint64
	TrippedUntilNs uint64
	Packets        uint64
	Dropped        uint64
	DroppedStreak  uint64
}

func run(ctx context.Context, netnsPath string, limitPort uint, ratePerSec, burst uint64) error {
	var objs BPFObjects
	if err := LoadBPFObjects(&objs, nil); err != nil {
		return fmt.Errorf("load BPF objects: %w", err)
	}
	defer func() { _ = objs.Close() }()

	if limitPort > 0 && limitPort <= 65535 {
		val := portLimiterValue{
			Tokens:     burst,
			RatePerSec: ratePerSec,
			Burst:      burst,
		}
		if err := objs.PortTable.Put(uint16(limitPort), val); err != nil {
			return fmt.Errorf("configure rate limit on port %d: %w", limitPort, err)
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
	limitPort := flag.Uint("port", 0, "optional TCP/UDP destination port to rate-limit")
	rate := flag.Uint64("rate", 100, "token bucket refill rate (packets/sec)")
	burst := flag.Uint64("burst", 20, "token bucket burst capacity")
	flag.Parse()

	ctx, stop := signal.NotifyContext(context.Background(), syscall.SIGINT, syscall.SIGTERM)
	err := run(ctx, *netns, *limitPort, *rate, *burst)
	stop()
	if err != nil {
		fmt.Fprintf(os.Stderr, "steer: %v\n", err)
		os.Exit(1)
	}
}

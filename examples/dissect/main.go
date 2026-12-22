// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

import (
	"context"
	"encoding/binary"
	"flag"
	"fmt"
	"net/netip"
	"os"
	"os/signal"
	"syscall"

	"github.com/cilium/ebpf/link"
)

func sumMetric(objs *BPFObjects, idx uint32) (uint64, error) {
	var vals []uint64
	if err := objs.Counters.Lookup(idx, &vals); err != nil {
		return 0, err
	}
	var total uint64
	for _, v := range vals {
		total += v
	}
	return total, nil
}

func run(ctx context.Context, netnsPath, srcIP string) error {
	var objs BPFObjects
	if err := LoadBPFObjects(&objs, nil); err != nil {
		return fmt.Errorf("load BPF objects: %w", err)
	}
	defer func() { _ = objs.Close() }()

	if srcIP != "" {
		addr, err := netip.ParseAddr(srcIP)
		if err != nil || !addr.Is4() {
			return fmt.Errorf("invalid IPv4 source %q", srcIP)
		}
		raw := addr.As4()
		if err := objs.KnownSources.Put(nil, binary.BigEndian.Uint32(raw[:])); err != nil {
			return fmt.Errorf("insert source %s into BloomFilter: %w", srcIP, err)
		}
	}

	nsFile, err := os.Open(netnsPath)
	if err != nil {
		return fmt.Errorf("open netns %q: %w", netnsPath, err)
	}
	defer func() { _ = nsFile.Close() }()

	fdLink, err := link.AttachNetNs(int(nsFile.Fd()), objs.Dissect)
	if err != nil {
		return fmt.Errorf("attach flow_dissector to %s: %w", netnsPath, err)
	}
	defer func() { _ = fdLink.Close() }()

	<-ctx.Done()

	parsed, _ := sumMetric(&objs, metricParsed)
	matched, _ := sumMetric(&objs, metricMatched)
	rejected, _ := sumMetric(&objs, metricRejected)
	fmt.Printf("parsed=%d matched=%d rejected=%d\n", parsed, matched, rejected)
	return nil
}

func main() {
	netns := flag.String("netns", "/proc/self/ns/net", "network namespace path for flow_dissector")
	srcIP := flag.String("src", "10.0.0.1", "IPv4 source address to track in BloomFilter")
	flag.Parse()

	ctx, stop := signal.NotifyContext(context.Background(), syscall.SIGINT, syscall.SIGTERM)
	err := run(ctx, *netns, *srcIP)
	stop()
	if err != nil {
		fmt.Fprintf(os.Stderr, "dissect: %v\n", err)
		os.Exit(1)
	}
}

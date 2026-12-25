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

func run(ctx context.Context, netnsPath string, vni uint) error {
	if vni > 0xffffff {
		return fmt.Errorf("invalid 24-bit VXLAN VNI %d", vni)
	}

	var objs BPFObjects
	if err := LoadBPFObjects(&objs, nil); err != nil {
		return fmt.Errorf("load BPF objects: %w", err)
	}
	defer func() { _ = objs.Close() }()

	if err := objs.TrustedVNIs.Put(nil, uint32(vni)); err != nil {
		return fmt.Errorf("insert VNI %d into BloomFilter: %w", vni, err)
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
	tagged, _ := sumMetric(&objs, metricTagged)
	rejected, _ := sumMetric(&objs, metricRejected)
	fmt.Printf("parsed=%d matched=%d tagged=%d rejected=%d\n", parsed, matched, tagged, rejected)
	return nil
}

func main() {
	netns := flag.String("netns", "/proc/self/ns/net", "network namespace path for flow_dissector")
	vni := flag.Uint("vni", 100, "24-bit VXLAN VNI to allow in BloomFilter")
	flag.Parse()

	ctx, stop := signal.NotifyContext(context.Background(), syscall.SIGINT, syscall.SIGTERM)
	err := run(ctx, *netns, *vni)
	stop()
	if err != nil {
		fmt.Fprintf(os.Stderr, "dissect: %v\n", err)
		os.Exit(1)
	}
}

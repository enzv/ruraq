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

func sumBuckets(objs *BPFObjects) ([numBuckets]uint64, error) {
	var totals [numBuckets]uint64
	for i := range uint32(numBuckets) {
		var perCPU []uint64
		if err := objs.LatencyBuckets.Lookup(i, &perCPU); err != nil {
			return totals, fmt.Errorf("lookup bucket %d: %w", i, err)
		}
		for _, v := range perCPU {
			totals[i] += v
		}
	}
	return totals, nil
}

func run(ctx context.Context, binaryPath, symbol string) error {
	if binaryPath == "" || symbol == "" {
		return fmt.Errorf("both -binary and -symbol are required")
	}

	var objs BPFObjects
	if err := LoadBPFObjects(&objs, nil); err != nil {
		return fmt.Errorf("load BPF objects: %w", err)
	}
	defer func() { _ = objs.Close() }()

	ex, err := link.OpenExecutable(binaryPath)
	if err != nil {
		return fmt.Errorf("open executable %q: %w", binaryPath, err)
	}

	enterLink, err := ex.Uprobe(symbol, objs.EnterCall, nil)
	if err != nil {
		return fmt.Errorf("attach uprobe %s:%s: %w", binaryPath, symbol, err)
	}
	defer func() { _ = enterLink.Close() }()

	exitLink, err := ex.Uretprobe(symbol, objs.ExitCall, nil)
	if err != nil {
		return fmt.Errorf("attach uretprobe %s:%s: %w", binaryPath, symbol, err)
	}
	defer func() { _ = exitLink.Close() }()

	<-ctx.Done()

	totals, err := sumBuckets(&objs)
	if err != nil {
		return err
	}
	for b, n := range totals {
		if n > 0 {
			fmt.Printf("hdr_bucket=%-3d count=%d\n", b, n)
		}
	}
	var okCnt, errCnt, maxNs, slowPC uint64
	_ = objs.SuccessCount.Get(&okCnt)
	_ = objs.ErrorCount.Get(&errCnt)
	_ = objs.MaxLatencyNs.Get(&maxNs)
	_ = objs.SlowestPC.Get(&slowPC)
	fmt.Printf("ok=%d err=%d max_ns=%d slowest_pc=0x%x\n", okCnt, errCnt, maxNs, slowPC)
	return nil
}

func main() {
	binaryPath := flag.String("binary", "/proc/self/exe", "path to target ELF binary")
	symbol := flag.String("symbol", "", "symbol name to trace with uprobe/uretprobe")
	flag.Parse()

	ctx, stop := signal.NotifyContext(context.Background(), syscall.SIGINT, syscall.SIGTERM)
	err := run(ctx, *binaryPath, *symbol)
	stop()
	if err != nil {
		fmt.Fprintf(os.Stderr, "measure: %v\n", err)
		os.Exit(1)
	}
}

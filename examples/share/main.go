// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

import (
	"fmt"
	"os"

	"github.com/cilium/ebpf"
)

func run() error {
	var objs BPFObjects
	if err := LoadBPFObjects(&objs, nil); err != nil {
		return fmt.Errorf("load BPF objects: %w", err)
	}
	defer func() { _ = objs.Close() }()

	ret, err := objs.Publish.Run(&ebpf.RunOptions{})
	if err != nil {
		return fmt.Errorf("run Publish: %w", err)
	}
	if ret != 0 {
		return fmt.Errorf("Publish returned %d", ret)
	}

	var rep Report
	if err := objs.Reports.Lookup(uint32(0), &rep); err != nil {
		return fmt.Errorf("read report: %w", err)
	}
	fmt.Printf("runs=%d count=%d checksum=0x%08x\n", rep.Runs, rep.Count, rep.Checksum)

	ret, err = objs.Reset.Run(&ebpf.RunOptions{})
	if err != nil {
		return fmt.Errorf("run Reset: %w", err)
	}
	if ret != 0 {
		return fmt.Errorf("Reset returned %d", ret)
	}
	return nil
}

func main() {
	if err := run(); err != nil {
		fmt.Fprintf(os.Stderr, "share: %v\n", err)
		os.Exit(1)
	}
}

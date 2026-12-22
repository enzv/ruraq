// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

import (
	"errors"
	"os"
	"path/filepath"
	"strings"
	"syscall"
	"testing"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/link"
)

func TestLoadSpec(t *testing.T) {
	spec, err := LoadBPF()
	if err != nil {
		t.Fatalf("LoadBPF(): %v", err)
	}
	for _, name := range []string{"EnterOpen", "ExitOpen"} {
		if spec.Programs[name] == nil {
			t.Fatalf("spec missing program %q", name)
		}
	}
	for _, name := range []string{"watchedPIDs", "callCounts"} {
		if spec.Maps[name] == nil {
			t.Fatalf("spec missing map %q", name)
		}
	}
}

func TestKernel_Trace(t *testing.T) {
	if os.Geteuid() != 0 {
		t.Skip("requires root")
	}

	var objs BPFObjects
	if err := LoadBPFObjects(&objs, nil); err != nil {
		if errors.Is(err, ebpf.ErrNotSupported) ||
			(errors.Is(err, syscall.EINVAL) && strings.HasPrefix(os.Getenv("RURAQ_KERNEL_RELEASE"), "5.15")) {
			t.Skipf("BloomFilter requires Linux 5.16+: %v", err)
		}
		t.Fatalf("LoadBPFObjects(): %v", err)
	}
	defer func() { _ = objs.Close() }()

	selfPID := uint32(os.Getpid())
	if err := objs.WatchedPIDs.Put(nil, selfPID); err != nil {
		t.Fatalf("WatchedPIDs.Put(%d): %v", selfPID, err)
	}

	enterLink, err := link.AttachTracing(link.TracingOptions{Program: objs.EnterOpen})
	if err != nil {
		t.Fatalf("AttachTracing(EnterOpen): %v", err)
	}
	defer func() { _ = enterLink.Close() }()

	exitLink, err := link.AttachTracing(link.TracingOptions{Program: objs.ExitOpen})
	if err != nil {
		t.Fatalf("AttachTracing(ExitOpen): %v", err)
	}
	defer func() { _ = exitLink.Close() }()

	probePath := filepath.Join(t.TempDir(), "probe.txt")
	if err := os.WriteFile(probePath, []byte("ok"), 0o600); err != nil {
		t.Fatal(err)
	}
	f, err := os.Open(probePath)
	if err != nil {
		t.Fatal(err)
	}
	_ = f.Close()

	var vals []uint64
	if err := objs.CallCounts.Lookup(selfPID, &vals); err != nil {
		t.Fatalf("CallCounts.Lookup(%d): %v", selfPID, err)
	}
	if total := sumPerCPU(vals); total < 2 {
		t.Fatalf("do_sys_openat2 event count for PID %d = %d, want >= 2 (fentry + fexit)", selfPID, total)
	}
}

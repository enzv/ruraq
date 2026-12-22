// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

import (
	"io"
	"os"
	"runtime"
	"testing"
	"time"

	"github.com/cilium/ebpf/link"
)

func TestLoadSpec(t *testing.T) {
	spec, err := LoadBPF()
	if err != nil {
		t.Fatalf("LoadBPF(): %v", err)
	}
	for _, name := range []string{"CaptureSwitch", "SampleCPU", "WalkTasks"} {
		if spec.Programs[name] == nil {
			t.Fatalf("spec missing program %q", name)
		}
	}
	for _, name := range []string{"stacks", "stackCounts"} {
		if spec.Maps[name] == nil {
			t.Fatalf("spec missing map %q", name)
		}
	}
}

func TestKernel_Profile(t *testing.T) {
	if os.Geteuid() != 0 {
		t.Skip("requires root")
	}

	var objs BPFObjects
	if err := LoadBPFObjects(&objs, nil); err != nil {
		t.Fatalf("LoadBPFObjects(): %v", err)
	}
	defer func() { _ = objs.Close() }()

	tpLink, err := link.Tracepoint("sched", "sched_switch", objs.CaptureSwitch, nil)
	if err != nil {
		t.Fatalf("Tracepoint(sched_switch): %v", err)
	}
	defer func() { _ = tpLink.Close() }()

	iterLink, err := link.AttachIter(link.IterOptions{Program: objs.WalkTasks})
	if err != nil {
		t.Fatalf("AttachIter(WalkTasks): %v", err)
	}
	defer func() { _ = iterLink.Close() }()

	rd, err := iterLink.Open()
	if err != nil {
		t.Fatalf("iterLink.Open(): %v", err)
	}
	if _, err := io.Copy(io.Discard, rd); err != nil {
		_ = rd.Close()
		t.Fatalf("read task iterator: %v", err)
	}
	_ = rd.Close()

	// Trigger brief scheduler activity so sched_switch captures at least one stack.
	for range 5 {
		runtime.Gosched()
		time.Sleep(10 * time.Millisecond)
	}

	var (
		id    uint32
		vals  []uint64
		found bool
	)
	iter := objs.StackCounts.Iterate()
	if iter.Next(&id, &vals) {
		var frames [32]uint64
		if err := objs.Stacks.Lookup(id, &frames); err != nil {
			t.Fatalf("Stacks.Lookup(%d): %v", id, err)
		}
		found = true
	}
	if err := iter.Err(); err != nil {
		t.Fatalf("StackCounts.Iterate(): %v", err)
	}
	if !found {
		t.Fatal("no kernel stacks captured during sched_switch activity")
	}
}

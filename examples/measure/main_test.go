// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

import (
	"debug/elf"
	"os"
	"reflect"
	"runtime"
	"strings"
	"testing"

	"github.com/cilium/ebpf/link"
)

//go:noinline
func measureProbeTarget(n int) int {
	acc := n + 1
	for i := range 256 {
		acc = (acc*31 + i) ^ (acc >> 3)
	}
	return acc
}

func findSelfProbeTarget(t *testing.T, fn any, suffix string) (string, *link.UprobeOptions) {
	t.Helper()
	f, err := elf.Open("/proc/self/exe")
	if err != nil {
		t.Fatalf("elf.Open(/proc/self/exe): %v", err)
	}
	defer func() { _ = f.Close() }()

	if syms, err := f.Symbols(); err == nil {
		for _, s := range syms {
			if strings.HasSuffix(s.Name, suffix) && s.Value != 0 {
				return s.Name, nil
			}
		}
	}

	pc := uint64(reflect.ValueOf(fn).Pointer())
	return "", &link.UprobeOptions{Address: pc}
}

func TestLoadSpec(t *testing.T) {
	spec, err := LoadBPF()
	if err != nil {
		t.Fatalf("LoadBPF(): %v", err)
	}
	for _, name := range []string{"EnterCall", "ExitCall"} {
		if spec.Programs[name] == nil {
			t.Fatalf("spec missing program %q", name)
		}
	}
	for _, name := range []string{"inFlight", "latencyBuckets"} {
		if spec.Maps[name] == nil {
			t.Fatalf("spec missing map %q", name)
		}
	}
}

func TestKernel_Measure(t *testing.T) {
	if os.Geteuid() != 0 {
		t.Skip("requires root")
	}

	var objs BPFObjects
	if err := LoadBPFObjects(&objs, nil); err != nil {
		t.Fatalf("LoadBPFObjects(): %v", err)
	}
	defer func() { _ = objs.Close() }()

	ex, err := link.OpenExecutable("/proc/self/exe")
	if err != nil {
		t.Fatalf("OpenExecutable(/proc/self/exe): %v", err)
	}

	sym, opts := findSelfProbeTarget(t, measureProbeTarget, ".measureProbeTarget")

	enterLink, err := ex.Uprobe(sym, objs.EnterCall, opts)
	if err != nil {
		t.Fatalf("Uprobe(%q, %+v): %v", sym, opts, err)
	}
	defer func() { _ = enterLink.Close() }()

	exitLink, err := ex.Uretprobe(sym, objs.ExitCall, opts)
	if err != nil {
		t.Fatalf("Uretprobe(%q, %+v): %v", sym, opts, err)
	}
	defer func() { _ = exitLink.Close() }()

	runtime.LockOSThread()
	defer runtime.UnlockOSThread()

	sum := 0
	for i := range 10 {
		sum += measureProbeTarget(i)
	}
	if sum == 0 {
		t.Fatal("unexpected zero sum")
	}

	totals, err := sumBuckets(&objs)
	if err != nil {
		t.Fatalf("sumBuckets(): %v", err)
	}
	var samples uint64
	for _, n := range totals {
		samples += n
	}
	if samples < 10 {
		t.Fatalf("captured latency samples = %d, want >= 10", samples)
	}
}

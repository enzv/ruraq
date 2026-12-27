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
	acc := n
	for i := range 256 {
		acc = (acc*31 + i) ^ (acc >> 3)
	}
	if n < 0 {
		return -(acc & 0xff) - 1
	}
	return (acc & 0xff) + 1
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
	for _, name := range []string{"inFlightStart", "inFlightPC", "latencyBuckets"} {
		if spec.Maps[name] == nil {
			t.Fatalf("spec missing map %q", name)
		}
	}
}

func TestMeasure(t *testing.T) {
	t.Run("go", func(t *testing.T) {
		cases := []struct {
			name string
			ns   uint64
			want uint32
		}{
			{name: "0ns", ns: 0, want: 0},
			{name: "1ns", ns: 1, want: 1},
			{name: "15ns", ns: 15, want: 15},
			{name: "16ns", ns: 16, want: 16},
			{name: "31ns", ns: 31, want: 23},
			{name: "32ns", ns: 32, want: 24},
			{name: "1us", ns: 1_000, want: 63},
			{name: "10us", ns: 10_000, want: 89},
			{name: "1ms", ns: 1_000_000, want: 143},
			{name: "1s", ns: 1_000_000_000, want: 222},
			{name: "clamped", ns: 1 << 40, want: numBuckets - 1},
		}

		var prev uint32
		for _, tc := range cases {
			got := hdrBucket(tc.ns)
			if got != tc.want {
				t.Errorf("hdrBucket(%s=%d) = %d, want %d", tc.name, tc.ns, got, tc.want)
			}
			if got < prev {
				t.Errorf("hdrBucket not monotonic at %s: %d < %d", tc.name, got, prev)
			}
			prev = got
		}
	})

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

	for i := range 6 {
		if measureProbeTarget(i) <= 0 {
			t.Fatalf("expected positive return for i=%d", i)
		}
	}
	for i := 1; i <= 4; i++ {
		if measureProbeTarget(-i) >= 0 {
			t.Fatalf("expected negative return for i=%d", -i)
		}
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

	var okCnt, errCnt, maxNs, slowPC uint64
	if err := objs.SuccessCount.Get(&okCnt); err != nil {
		t.Fatalf("SuccessCount.Get(): %v", err)
	}
	if err := objs.ErrorCount.Get(&errCnt); err != nil {
		t.Fatalf("ErrorCount.Get(): %v", err)
	}
	if err := objs.MaxLatencyNs.Get(&maxNs); err != nil {
		t.Fatalf("MaxLatencyNs.Get(): %v", err)
	}
	if err := objs.SlowestPC.Get(&slowPC); err != nil {
		t.Fatalf("SlowestPC.Get(): %v", err)
	}
	if okCnt < 6 || errCnt < 4 {
		t.Fatalf("return split (ok=%d, err=%d), want ok>=6 err>=4", okCnt, errCnt)
	}
	if maxNs == 0 || slowPC == 0 {
		t.Fatalf("max latency/PC = (%d ns, %#x), want both > 0", maxNs, slowPC)
	}
}

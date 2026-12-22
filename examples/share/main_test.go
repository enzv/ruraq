// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

import (
	"errors"
	"os"
	"strings"
	"testing"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/btf"
)

func kernelHasArenaAndTaskAcquire() bool {
	spec, err := btf.LoadKernelSpec()
	if err != nil {
		return false
	}
	var fn *btf.Func
	return spec.TypeByName("bpf_arena_alloc_pages", &fn) == nil &&
		spec.TypeByName("bpf_task_acquire", &fn) == nil
}

func expectedBatchChecksum() uint32 {
	const seed uint32 = 0x9e3779b9
	var sum uint32
	for i := range uint32(64) {
		sum += seed ^ (i * 2654435761)
	}
	return sum
}

func TestLoadSpec(t *testing.T) {
	spec, err := LoadBPF()
	if err != nil {
		t.Fatalf("LoadBPF(): %v", err)
	}
	for _, name := range []string{"Publish", "Reset"} {
		if spec.Programs[name] == nil {
			t.Fatalf("spec missing program %q", name)
		}
	}
	for _, name := range []string{"scratch", "reports"} {
		if spec.Maps[name] == nil {
			t.Fatalf("spec missing map %q", name)
		}
	}
}

func TestKernel_Share(t *testing.T) {
	if os.Geteuid() != 0 {
		t.Skip("requires root")
	}
	if !kernelHasArenaAndTaskAcquire() {
		t.Skip("kernel lacks bpf_arena_alloc_pages or bpf_task_acquire (requires Linux 6.9+)")
	}

	var objs BPFObjects
	if err := LoadBPFObjects(&objs, nil); err != nil {
		var ve *ebpf.VerifierError
		if errors.As(err, &ve) && strings.Contains(ve.Error(), "arena") {
			t.Skipf("kernel verifier does not support typed arena pointers: %v", err)
		}
		t.Fatalf("LoadBPFObjects(): %v", err)
	}
	defer func() { _ = objs.Close() }()

	for runIdx := range 2 {
		ret, err := objs.Publish.Run(&ebpf.RunOptions{})
		if err != nil {
			t.Fatalf("Publish.Run(%d): %v", runIdx+1, err)
		}
		if ret != 0 {
			t.Fatalf("Publish.Run(%d) = %d, want 0", runIdx+1, ret)
		}
	}

	var rep Report
	if err := objs.Reports.Lookup(uint32(0), &rep); err != nil {
		t.Fatalf("Reports.Lookup(0): %v", err)
	}
	if rep.Runs != 2 || rep.Count != 64 || rep.LastPID == 0 {
		t.Fatalf("Report = %+v, want Runs=2 Count=64 LastPID>0", rep)
	}
	if want := expectedBatchChecksum(); rep.Checksum != want {
		t.Fatalf("Report.Checksum = %#x, want %#x", rep.Checksum, want)
	}

	ret, err := objs.Reset.Run(&ebpf.RunOptions{})
	if err != nil {
		t.Fatalf("Reset.Run(): %v", err)
	}
	if ret != 0 {
		t.Fatalf("Reset.Run() = %d, want 0", ret)
	}
	if err := objs.Reports.Lookup(uint32(0), &rep); err != nil {
		t.Fatalf("Reports.Lookup(0) after reset: %v", err)
	}
	if rep.Runs != 0 || rep.Checksum != 0 {
		t.Fatalf("Report after reset = %+v, want zeroed", rep)
	}
}

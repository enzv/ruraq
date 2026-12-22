// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

import (
	"os"
	"testing"
	"time"

	"github.com/cilium/ebpf/btf"
	"github.com/cilium/ebpf/link"
)

func kernelHasSchedExt() bool {
	if _, err := os.Stat(schedExtStatePath); err != nil {
		return false
	}
	spec, err := btf.LoadKernelSpec()
	if err != nil {
		return false
	}
	var st *btf.Struct
	return spec.TypeByName("sched_ext_ops", &st) == nil
}

func TestLoadSpec(t *testing.T) {
	spec, err := LoadBPF()
	if err != nil {
		t.Fatalf("LoadBPF(): %v", err)
	}
	if spec.Programs["Init"] == nil {
		t.Fatal("spec missing Init program")
	}
	if spec.Maps["Ops"] == nil {
		t.Fatal("spec missing Ops struct_ops map")
	}
}

func TestKernel_Schedule(t *testing.T) {
	if os.Geteuid() != 0 {
		t.Skip("requires root")
	}
	if !kernelHasSchedExt() {
		t.Skip("kernel lacks CONFIG_SCHED_CLASS_EXT / sched_ext_ops support")
	}

	var objs BPFObjects
	if err := LoadBPFObjects(&objs, nil); err != nil {
		t.Fatalf("LoadBPFObjects(): %v", err)
	}
	defer func() { _ = objs.Close() }()

	opsLink, err := link.AttachStructOps(link.StructOpsOptions{
		Map: objs.Ops,
	})
	if err != nil {
		t.Fatalf("AttachStructOps(Ops): %v", err)
	}
	closed := false
	defer func() {
		if !closed {
			_ = opsLink.Close()
		}
	}()

	state, err := readSchedExtState()
	if err != nil {
		t.Fatalf("readSchedExtState(): %v", err)
	}
	if state != "enabled" {
		t.Fatalf("sched_ext state while attached = %q, want enabled", state)
	}

	if err := opsLink.Close(); err != nil {
		t.Fatalf("opsLink.Close(): %v", err)
	}
	closed = true

	deadline := time.Now().Add(300 * time.Millisecond)
	for time.Now().Before(deadline) {
		state, err = readSchedExtState()
		if err == nil && state == "disabled" {
			return
		}
		time.Sleep(10 * time.Millisecond)
	}
	t.Fatalf("sched_ext state after close = %q (err=%v), want disabled", state, err)
}

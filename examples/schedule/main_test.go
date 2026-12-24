// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

import (
	"os"
	"sync"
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
	for _, name := range []string{"Init", "Enable", "Running", "Stopping", "Exit"} {
		if spec.Programs[name] == nil {
			t.Fatalf("spec missing program %q", name)
		}
	}
	for _, name := range []string{"Ops", "runStart", "prevSwitches", "schedStats"} {
		if spec.Maps[name] == nil {
			t.Fatalf("spec missing map %q", name)
		}
	}
}

func TestNative_Schedule(t *testing.T) {
	if !classifySlice(500*time.Microsecond, false, 1) {
		t.Fatal("short voluntary sleep should classify as interactive")
	}
	if classifySlice(5*time.Millisecond, false, 1) {
		t.Fatal("long slice >= 2ms should classify as batch")
	}
	if classifySlice(500*time.Microsecond, true, 1) {
		t.Fatal("preempted runnable task should classify as batch")
	}
	if classifySlice(500*time.Microsecond, false, 0) {
		t.Fatal("zero voluntary switches should classify as batch")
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

	// Drive both an interactive sleeper goroutine and a CPU-bound batch goroutine.
	var wg sync.WaitGroup
	wg.Add(2)
	go func() {
		defer wg.Done()
		for range 30 {
			time.Sleep(1 * time.Millisecond)
		}
	}()
	go func() {
		defer wg.Done()
		deadline := time.Now().Add(40 * time.Millisecond)
		var acc uint64
		for time.Now().Before(deadline) {
			for i := range uint64(50000) {
				acc += i * 7
			}
		}
		_ = acc
	}()
	wg.Wait()

	if err := opsLink.Close(); err != nil {
		t.Fatalf("opsLink.Close(): %v", err)
	}
	closed = true

	deadline := time.Now().Add(300 * time.Millisecond)
	disabled := false
	for time.Now().Before(deadline) {
		state, err = readSchedExtState()
		if err == nil && state == "disabled" {
			disabled = true
			break
		}
		time.Sleep(10 * time.Millisecond)
	}
	if !disabled {
		t.Fatalf("sched_ext state after close = %q (err=%v), want disabled", state, err)
	}

	if got := sumStat(objs.SchedStats, statInit); got < 1 {
		t.Fatalf("statInit = %d, want >= 1", got)
	}
	if got := sumStat(objs.SchedStats, statInteractive); got == 0 {
		t.Fatal("statInteractive = 0, want > 0")
	}
	if got := sumStat(objs.SchedStats, statBatch); got == 0 {
		t.Fatal("statBatch = 0, want > 0")
	}
	if got := sumStat(objs.SchedStats, statExit); got < 1 {
		t.Fatalf("statExit = %d, want >= 1", got)
	}
}

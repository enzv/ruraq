// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

import (
	"encoding/binary"
	"errors"
	"os"
	"strings"
	"testing"
	"time"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/btf"

	"ruraq.dev"
)

func buildUDPWatchFrame(srcIP [4]byte, dstPort uint16) []byte {
	frame := make([]byte, 54)
	binary.BigEndian.PutUint16(frame[12:14], etherTypeIPv4)
	frame[14] = 0x45 // IPv4, IHL 5 (20 bytes)
	frame[23] = ipProtoUDP
	copy(frame[26:30], srcIP[:])
	binary.BigEndian.PutUint16(frame[36:38], dstPort)
	return frame
}

func kernelHasBPFWQ() bool {
	spec, err := btf.LoadKernelSpec()
	if err != nil {
		return false
	}
	var fn *btf.Func
	return spec.TypeByName("bpf_wq_init", &fn) == nil && spec.TypeByName("bpf_wq_start", &fn) == nil
}

func TestLoadSpec(t *testing.T) {
	spec, err := LoadBPF()
	if err != nil {
		t.Fatalf("LoadBPF(): %v", err)
	}
	if spec.Programs["Inspect"] == nil {
		t.Fatal("spec missing Inspect program")
	}
	if spec.Maps["stats"] == nil {
		t.Fatal("spec missing stats map")
	}
}

func TestNative_Inspect(t *testing.T) {
	cooling.Store(false)
	drained.Store(0)

	frame := buildUDPWatchFrame([4]byte{192, 0, 2, 10}, watchPort)
	var ctx ruraq.XDP
	ctx.Data = frame

	if got := Inspect(&ctx); got != ruraq.XDPPass {
		t.Fatalf("Inspect() = %v, want XDPPass", got)
	}
	deadline := time.Now().Add(coolingWindow + 100*time.Millisecond)
	for time.Now().Before(deadline) {
		if drained.Load() >= 1 && !cooling.Load() {
			return
		}
		time.Sleep(5 * time.Millisecond)
	}
	t.Fatalf("native drain did not complete: drained=%d cooling=%v", drained.Load(), cooling.Load())
}

func TestKernel_Offload(t *testing.T) {
	if os.Geteuid() != 0 {
		t.Skip("requires root")
	}
	if !kernelHasBPFWQ() {
		t.Skip("kernel lacks bpf_wq_init/bpf_wq_start (requires Linux 6.10+)")
	}

	var objs BPFObjects
	if err := LoadBPFObjects(&objs, nil); err != nil {
		if errors.Is(err, ebpf.ErrNotSupported) || strings.Contains(err.Error(), "bpf_res_spin_lock_irqsave") {
			t.Skipf("kernel lacks required channel kfunc: %v", err)
		}
		t.Fatalf("LoadBPFObjects(): %v", err)
	}
	defer func() { _ = objs.Close() }()

	frame := buildUDPWatchFrame([4]byte{192, 0, 2, 10}, watchPort)
	ret, _, err := objs.Inspect.Test(frame)
	if err != nil {
		t.Fatalf("Inspect.Test(1): %v", err)
	}
	if ruraq.XDPAction(ret) != ruraq.XDPPass {
		t.Fatalf("Inspect(1) = %d, want XDPPass (%d)", ret, ruraq.XDPPass)
	}

	waitForDrained := func(want uint64) Summary {
		deadline := time.Now().Add(300 * time.Millisecond)
		var sum Summary
		for time.Now().Before(deadline) {
			if err := objs.Stats.Lookup(uint32(0), &sum); err == nil && sum.Drained >= want {
				return sum
			}
			time.Sleep(5 * time.Millisecond)
		}
		t.Fatalf("timed out waiting for drained >= %d (got %+v)", want, sum)
		return sum
	}

	sum := waitForDrained(1)
	if sum.LastLen != uint32(len(frame)) {
		t.Fatalf("summary.LastLen = %d, want %d", sum.LastLen, len(frame))
	}

	// Wait past coolingWindow so bpf_timer resets cooling and permits a second cycle.
	time.Sleep(coolingWindow + 25*time.Millisecond)
	ret, _, err = objs.Inspect.Test(frame)
	if err != nil {
		t.Fatalf("Inspect.Test(2): %v", err)
	}
	if ruraq.XDPAction(ret) != ruraq.XDPPass {
		t.Fatalf("Inspect(2) = %d, want XDPPass (%d)", ret, ruraq.XDPPass)
	}
	waitForDrained(2)
}

func BenchmarkKernel_Offload(b *testing.B) {
	if os.Geteuid() != 0 {
		b.Skip("requires root")
	}
	if !kernelHasBPFWQ() {
		b.Skip("kernel lacks bpf_wq_init/bpf_wq_start (requires Linux 6.10+)")
	}

	var objs BPFObjects
	if err := LoadBPFObjects(&objs, nil); err != nil {
		if errors.Is(err, ebpf.ErrNotSupported) || strings.Contains(err.Error(), "bpf_res_spin_lock_irqsave") {
			b.Skipf("kernel lacks required channel kfunc: %v", err)
		}
		b.Fatalf("LoadBPFObjects(): %v", err)
	}
	defer func() { _ = objs.Close() }()

	frame := buildUDPWatchFrame([4]byte{192, 0, 2, 10}, watchPort)
	b.ResetTimer()
	_, dur, err := objs.Inspect.Benchmark(frame, b.N, nil)
	if err != nil {
		b.Fatalf("Inspect.Benchmark(): %v", err)
	}
	b.ReportMetric(float64(dur.Nanoseconds()), "ns/pkt")
}

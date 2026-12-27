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

func buildIPv4BurstFrame(srcIP [4]byte, size int) []byte {
	if size < ethHeaderLen+ipv4HeaderMin {
		size = ethHeaderLen + ipv4HeaderMin
	}
	frame := make([]byte, size)
	binary.BigEndian.PutUint16(frame[12:14], etherTypeIPv4)
	frame[14] = 0x45 // IPv4, IHL 5 (20 bytes)
	frame[23] = 17   // UDP
	copy(frame[26:30], srcIP[:])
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
	if spec.Programs["Mitigate"] == nil {
		t.Fatal("spec missing Mitigate program")
	}
	for _, name := range []string{"bursts", "quarantine", "stats"} {
		if spec.Maps[name] == nil {
			t.Fatalf("spec missing map %q", name)
		}
	}
}

func TestOffload(t *testing.T) {
	t.Run("go", func(t *testing.T) {
		// Verify /24 prefix masking groups hosts in the same subnet.
		a := binary.BigEndian.Uint32([]byte{198, 51, 100, 10})
		b := binary.BigEndian.Uint32([]byte{198, 51, 100, 200})
		c := binary.BigEndian.Uint32([]byte{203, 0, 113, 10})
		if subnetPrefix(a) != subnetPrefix(b) {
			t.Fatalf("same /24 masked differently: %#x vs %#x", subnetPrefix(a), subnetPrefix(b))
		}
		if subnetPrefix(a) == subnetPrefix(c) {
			t.Fatalf("distinct /24 collided: %#x", subnetPrefix(a))
		}

		// Verify EWMA convergence: (prev*3 + rate) >> 2.
		var ewma uint64
		ewma = updateEWMA(ewma, 512)
		if ewma != 128 {
			t.Fatalf("first updateEWMA(0, 512) = %d, want 128", ewma)
		}
		ewma = updateEWMA(ewma, 512)
		if ewma != 224 {
			t.Fatalf("second updateEWMA(128, 512) = %d, want 224", ewma)
		}
		if ewma < ewmaThreshold {
			t.Fatalf("ewma %d below threshold %d", ewma, ewmaThreshold)
		}

		// Verify fast-path XDP mitigation + synchronous worker quarantine + lease release natively.
		clear(subnetCounters)
		clear(subnetEWMA)
		clear(quarantine)
		activeLeases = [maxActiveLeases]uint32{}
		stats[0] = QuarantineStats{}
		droppedPackets.Store(0)
		quarantinedTotal.Store(0)
		releasedTotal.Store(0)
		// Keep workerActive set while feeding Mitigate so the host test drives
		// evaluateBursts and releaseExpiredLeases synchronously without map races.
		workerActive.Store(true)

		burstFrame := buildIPv4BurstFrame([4]byte{198, 51, 100, 7}, 128)
		for i := range burstWatermark {
			var ctx ruraq.XDP
			ctx.Data = burstFrame
			if got := Mitigate(&ctx); got != ruraq.Pass {
				t.Fatalf("burst frame %d verdict = %v, want Pass", i+1, got)
			}
		}

		evaluateBursts()
		if quarantinedTotal.Load() < 1 {
			t.Fatalf("subnet was not quarantined in native execution")
		}

		// Another host in the same /24 should be dropped while a clean /24 passes.
		var sameNetCtx ruraq.XDP
		sameNetCtx.Data = buildIPv4BurstFrame([4]byte{198, 51, 100, 99}, 128)
		if got := Mitigate(&sameNetCtx); got != ruraq.Drop {
			t.Fatalf("quarantined /24 verdict = %v, want Drop", got)
		}

		var cleanNetCtx ruraq.XDP
		cleanNetCtx.Data = buildIPv4BurstFrame([4]byte{203, 0, 113, 5}, 128)
		if got := Mitigate(&cleanNetCtx); got != ruraq.Pass {
			t.Fatalf("clean /24 verdict = %v, want Pass", got)
		}

		// Release leases synchronously and verify traffic is admitted again.
		releaseExpiredLeases()
		if releasedTotal.Load() < 1 {
			t.Fatalf("quarantine lease did not expire")
		}
		if got := Mitigate(&sameNetCtx); got != ruraq.Pass {
			t.Fatalf("post-expiry verdict = %v, want Pass", got)
		}
	})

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

	// Send burst from 198.51.100.0/24; initial burst passes and schedules bpf_wq.
	burstFrame := buildIPv4BurstFrame([4]byte{198, 51, 100, 10}, 128)
	for i := range burstWatermark {
		ret, _, err := objs.Mitigate.Test(burstFrame)
		if err != nil {
			t.Fatalf("Mitigate.Test(burst %d): %v", i+1, err)
		}
		if ret != 2 {
			t.Fatalf("Mitigate(burst %d) = %d, want XDP_PASS (2)", i+1, ret)
		}
	}

	waitForStats := func(check func(QuarantineStats) bool, desc string) QuarantineStats {
		deadline := time.Now().Add(400 * time.Millisecond)
		var st QuarantineStats
		for time.Now().Before(deadline) {
			if err := objs.Stats.Lookup(uint32(0), &st); err == nil && check(st) {
				return st
			}
			time.Sleep(5 * time.Millisecond)
		}
		t.Fatalf("timed out waiting for %s (got %+v)", desc, st)
		return st
	}

	st := waitForStats(func(s QuarantineStats) bool { return s.Quarantined >= 1 }, "quarantined >= 1")
	wantNet := subnetPrefix(binary.BigEndian.Uint32([]byte{198, 51, 100, 10}))
	if st.LastQuarantinedNet != wantNet {
		t.Fatalf("LastQuarantinedNet = %#x, want %#x", st.LastQuarantinedNet, wantNet)
	}

	// Next packet from same /24 gets XDP_DROP (1), while a clean /24 gets XDP_PASS (2).
	sameNetFrame := buildIPv4BurstFrame([4]byte{198, 51, 100, 99}, 128)
	ret, _, err := objs.Mitigate.Test(sameNetFrame)
	if err != nil {
		t.Fatalf("Mitigate.Test(quarantined): %v", err)
	}
	if ret != 1 {
		t.Fatalf("Mitigate(quarantined /24) = %d, want XDP_DROP (1)", ret)
	}

	cleanFrame := buildIPv4BurstFrame([4]byte{203, 0, 113, 5}, 128)
	ret, _, err = objs.Mitigate.Test(cleanFrame)
	if err != nil {
		t.Fatalf("Mitigate.Test(clean): %v", err)
	}
	if ret != 2 {
		t.Fatalf("Mitigate(clean /24) = %d, want XDP_PASS (2)", ret)
	}

	// Wait for bpf_timer lease expiry and confirm the /24 returns to XDP_PASS (2).
	waitForStats(func(s QuarantineStats) bool { return s.Released >= 1 }, "released >= 1")
	ret, _, err = objs.Mitigate.Test(sameNetFrame)
	if err != nil {
		t.Fatalf("Mitigate.Test(post-expiry): %v", err)
	}
	if ret != 2 {
		t.Fatalf("Mitigate(post-expiry) = %d, want XDP_PASS (2)", ret)
	}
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

	frame := buildIPv4BurstFrame([4]byte{203, 0, 113, 10}, 64)
	b.ResetTimer()
	_, dur, err := objs.Mitigate.Benchmark(frame, b.N, nil)
	if err != nil {
		b.Fatalf("Mitigate.Benchmark(): %v", err)
	}
	b.ReportMetric(float64(dur.Nanoseconds()), "ns/pkt")
}

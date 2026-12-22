// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

import (
	"encoding/binary"
	"net/netip"
	"os"
	"testing"

	"ruraq.dev"
)

func buildIPv4Frame(src, dst [4]byte) []byte {
	frame := make([]byte, 64)
	binary.BigEndian.PutUint16(frame[12:14], 0x0800) // EtherType IPv4
	frame[14] = 0x45                                 // Version 4, IHL 5
	copy(frame[26:30], src[:])
	copy(frame[30:34], dst[:])
	return frame
}

func TestLoadSpec(t *testing.T) {
	spec, err := LoadBPF()
	if err != nil {
		t.Fatalf("LoadBPF(): %v", err)
	}
	if spec.Programs["Balance"] == nil {
		t.Fatal("spec missing Balance program")
	}
	for _, name := range []string{"blockedCIDRs", "backendMap", "packetCounts"} {
		if spec.Maps[name] == nil {
			t.Fatalf("spec missing map %q", name)
		}
	}
}

func TestNative_Balance(t *testing.T) {
	var short ruraq.XDP
	short.Data = make([]byte, 14)
	if got := Balance(&short); got != ruraq.XDPPass {
		t.Fatalf("Balance(short) = %v, want XDPPass", got)
	}

	frame := buildIPv4Frame([4]byte{192, 0, 2, 10}, [4]byte{10, 0, 0, 1})
	src, dstIP, ok := parseIPv4Endpoints(frame)
	if !ok {
		t.Fatal("parseIPv4Endpoints(IPv4) = false, want true")
	}
	if netip.AddrFrom4(src) != netip.MustParseAddr("192.0.2.10") {
		t.Fatalf("src = %v, want 192.0.2.10", netip.AddrFrom4(src))
	}
	if dstIP != binary.BigEndian.Uint32([]byte{10, 0, 0, 1}) {
		t.Fatalf("dstIP = %#x, want 0x0a000001", dstIP)
	}
}

func TestKernel_Balance(t *testing.T) {
	if os.Geteuid() != 0 {
		t.Skip("requires root")
	}

	var objs BPFObjects
	if err := LoadBPFObjects(&objs, nil); err != nil {
		t.Fatalf("LoadBPFObjects(): %v", err)
	}
	defer func() { _ = objs.Close() }()

	prefix := netip.MustParsePrefix("192.0.2.0/24")
	key, err := makeLPMKey(prefix)
	if err != nil {
		t.Fatal(err)
	}
	if err := objs.BlockedCIDRs.Put(key, uint8(1)); err != nil {
		t.Fatalf("BlockedCIDRs.Put(): %v", err)
	}

	dst := [4]byte{10, 0, 0, 1}
	dropFrame := buildIPv4Frame([4]byte{192, 0, 2, 10}, dst)
	ret, _, err := objs.Balance.Test(dropFrame)
	if err != nil {
		t.Fatalf("Balance.Test(drop): %v", err)
	}
	if ruraq.XDPAction(ret) != ruraq.XDPDrop {
		t.Fatalf("Balance(192.0.2.10) = %d, want XDPDrop (%d)", ret, ruraq.XDPDrop)
	}

	passFrame := buildIPv4Frame([4]byte{198, 51, 100, 1}, dst)
	ret, _, err = objs.Balance.Test(passFrame)
	if err != nil {
		t.Fatalf("Balance.Test(pass): %v", err)
	}
	if ruraq.XDPAction(ret) != ruraq.XDPPass {
		t.Fatalf("Balance(198.51.100.1) = %d, want XDPPass (%d)", ret, ruraq.XDPPass)
	}

	sumPerCPU := func(idx uint32) uint64 {
		var vals []uint64
		if err := objs.PacketCounts.Lookup(idx, &vals); err != nil {
			t.Fatalf("PacketCounts.Lookup(%d): %v", idx, err)
		}
		var total uint64
		for _, v := range vals {
			total += v
		}
		return total
	}
	if got := sumPerCPU(1); got != 1 {
		t.Fatalf("drop counter = %d, want 1", got)
	}
	if got := sumPerCPU(0); got != 1 {
		t.Fatalf("pass counter = %d, want 1", got)
	}
}

func BenchmarkKernel_Balance(b *testing.B) {
	if os.Geteuid() != 0 {
		b.Skip("requires root")
	}

	var objs BPFObjects
	if err := LoadBPFObjects(&objs, nil); err != nil {
		b.Fatalf("LoadBPFObjects(): %v", err)
	}
	defer func() { _ = objs.Close() }()

	frame := buildIPv4Frame([4]byte{10, 0, 0, 2}, [4]byte{10, 0, 0, 1})
	b.ResetTimer()
	_, dur, err := objs.Balance.Benchmark(frame, b.N, nil)
	if err != nil {
		b.Fatalf("Balance.Benchmark(): %v", err)
	}
	b.ReportMetric(float64(dur.Nanoseconds()), "ns/pkt")
}

// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

import (
	"bytes"
	"encoding/binary"
	"net/netip"
	"os"
	"testing"

	"golang.org/x/sys/unix"

	"ruraq.dev"
)

func buildTCPVIPFrame(src, dst [4]byte, srcPort, dstPort uint16, flags uint8) []byte {
	frame := make([]byte, 64)
	// Ethernet header: dst MAC, src MAC, EtherType IPv4
	copy(frame[0:6], []byte{0x02, 0x00, 0x00, 0x00, 0x00, 0x01})
	copy(frame[6:12], []byte{0x02, 0x00, 0x00, 0x00, 0x00, 0x02})
	binary.BigEndian.PutUint16(frame[12:14], 0x0800)

	// IPv4 header (20 bytes)
	frame[14] = 0x45
	binary.BigEndian.PutUint16(frame[16:18], uint16(len(frame)-14))
	frame[22] = 64
	frame[23] = unix.IPPROTO_TCP
	copy(frame[26:30], src[:])
	copy(frame[30:34], dst[:])
	var ipHdr [20]byte
	copy(ipHdr[:], frame[14:34])
	binary.BigEndian.PutUint16(frame[24:26], ipv4HeaderChecksum(ipHdr))

	// TCP header (20 bytes) + 10-byte payload
	binary.BigEndian.PutUint16(frame[34:36], srcPort)
	binary.BigEndian.PutUint16(frame[36:38], dstPort)
	frame[46] = 0x50
	frame[47] = flags
	copy(frame[54:64], []byte("ruraq-dsr!"))
	return frame
}

func onesComplementSum16(hdr []byte) uint16 {
	var sum uint32
	for i := 0; i < len(hdr); i += 2 {
		sum += uint32(binary.BigEndian.Uint16(hdr[i : i+2]))
	}
	sum = (sum >> 16) + (sum & 0xffff)
	sum += sum >> 16
	return uint16(sum)
}

func TestLoadSpec(t *testing.T) {
	spec, err := LoadBPF()
	if err != nil {
		t.Fatalf("LoadBPF(): %v", err)
	}
	if spec.Programs["Balance"] == nil {
		t.Fatal("spec missing Balance program")
	}
	for _, name := range []string{"aclPrefixes", "vipConfig", "backends", "maglevRing", "flowCache", "txPorts", "packetCounts"} {
		if spec.Maps[name] == nil {
			t.Fatalf("spec missing map %q", name)
		}
	}
}

func TestBalance(t *testing.T) {
	t.Run("go", func(t *testing.T) {
		// 1. Maglev distribution uniformity and minimal disruption on backend removal.
		four := []string{"10.10.0.1", "10.10.0.2", "10.10.0.3", "10.10.0.4"}
		t4 := buildMaglevTable(four, maglevTableSize)
		counts := make([]int, len(four))
		for _, b := range t4 {
			counts[b]++
		}
		for i, c := range counts {
			if c < 50 || c > 75 {
				t.Fatalf("backend %d got %d/%d Maglev slots, expected ~63", i, c, maglevTableSize)
			}
		}

		three := four[:3]
		t3 := buildMaglevTable(three, maglevTableSize)
		preserved := 0
		for slot := range maglevTableSize {
			if t4[slot] < 3 && t3[slot] == t4[slot] {
				preserved++
			}
		}
		// With 1 of 4 backends removed, >70% of surviving-backend slots should remain unchanged.
		if preserved < 140 {
			t.Fatalf("Maglev preserved only %d/%d slots after removing 1 backend", preserved, maglevTableSize)
		}

		// 2. IPIP outer header construction and RFC 1071 checksum validation.
		outer := buildOuterIPIPHeader([4]byte{10, 0, 0, 254}, [4]byte{10, 10, 0, 2}, 50)
		if outer[0] != 0x45 || outer[8] != 64 || outer[9] != unix.IPPROTO_IPIP {
			t.Fatalf("unexpected outer header fields: verIHL=%#x ttl=%d proto=%d", outer[0], outer[8], outer[9])
		}
		if gotLen := binary.BigEndian.Uint16(outer[2:4]); gotLen != 70 {
			t.Fatalf("outer total length = %d, want 70", gotLen)
		}
		if sum := onesComplementSum16(outer[:]); sum != 0xffff {
			t.Fatalf("RFC 1071 ones-complement sum = %#04x, want 0xffff", sum)
		}

		// 3. Native Balance short frame & ACL drop paths.
		if got := Balance(&ruraq.XDP{Data: make([]byte, 14)}); got != ruraq.Pass {
			t.Fatalf("Balance(short) = %v, want Pass", got)
		}
		aclPrefixes[netip.MustParsePrefix("192.0.2.0/24")] = 1
		defer delete(aclPrefixes, netip.MustParsePrefix("192.0.2.0/24"))
		denied := buildTCPVIPFrame([4]byte{192, 0, 2, 10}, [4]byte{10, 0, 0, 1}, 40000, 443, 0x02)
		if got := Balance(&ruraq.XDP{Data: denied}); got != ruraq.Drop {
			t.Fatalf("Balance(denied CIDR) = %v, want Drop", got)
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

	vip := [4]byte{10, 0, 0, 1}
	encapSrc := [4]byte{10, 0, 0, 254}
	if err := objs.VipConfig.Put(uint32(0), VIPConfig{VIP: vip, EncapSrc: encapSrc}); err != nil {
		t.Fatalf("VipConfig.Put(): %v", err)
	}

	realIPs := [][4]byte{
		{10, 10, 0, 1},
		{10, 10, 0, 2},
		{10, 10, 0, 3},
	}
	names := []string{"10.10.0.1", "10.10.0.2", "10.10.0.3"}
	for i, ip := range realIPs {
		if err := objs.Backends.Put(uint32(i), Backend{RealIP: ip, PortSlot: 0}); err != nil {
			t.Fatalf("Backends.Put(%d): %v", i, err)
		}
	}
	table := buildMaglevTable(names, maglevTableSize)
	for slot, bIdx := range table {
		if err := objs.MaglevRing.Put(uint32(slot), bIdx); err != nil {
			t.Fatalf("MaglevRing.Put(%d): %v", slot, err)
		}
	}

	prefixKey, err := makeLPMKey(netip.MustParsePrefix("192.0.2.0/24"))
	if err != nil {
		t.Fatal(err)
	}
	if err := objs.AclPrefixes.Put(prefixKey, uint8(1)); err != nil {
		t.Fatalf("AclPrefixes.Put(): %v", err)
	}

	// 1. Denied source prefix must drop.
	dropFrame := buildTCPVIPFrame([4]byte{192, 0, 2, 10}, vip, 54321, 443, 0x02)
	ret, _, err := objs.Balance.Test(dropFrame)
	if err != nil {
		t.Fatalf("Balance.Test(drop): %v", err)
	}
	if ret != 1 {
		t.Fatalf("Balance(denied CIDR) = %d, want XDP_DROP (1)", ret)
	}

	// 2. TCP SYN to VIP must be IPIP-encapsulated and returned with XDP_TX (3).
	in := buildTCPVIPFrame([4]byte{198, 51, 100, 7}, vip, 54321, 443, 0x02)
	ret, out, err := objs.Balance.Test(in)
	if err != nil {
		t.Fatalf("Balance.Test(encap): %v", err)
	}
	if ret != 3 {
		t.Fatalf("Balance(VIP SYN) = %d, want XDP_TX (3)", ret)
	}
	if len(out) != len(in)+20 {
		t.Fatalf("len(out) = %d, want %d (len(in)+20)", len(out), len(in)+20)
	}
	if !bytes.Equal(out[0:14], in[0:14]) {
		t.Fatalf("Ethernet header corrupted: got %x, want %x", out[0:14], in[0:14])
	}
	if out[23] != unix.IPPROTO_IPIP {
		t.Fatalf("outer protocol = %d, want IPPROTO_IPIP (%d)", out[23], unix.IPPROTO_IPIP)
	}
	if sum := onesComplementSum16(out[14:34]); sum != 0xffff {
		t.Fatalf("outer IPv4 checksum verification = %#04x, want 0xffff", sum)
	}
	if !bytes.Equal(out[26:30], encapSrc[:]) {
		t.Fatalf("outer src IP = %v, want %v", out[26:30], encapSrc)
	}
	if !bytes.Equal(out[34:], in[14:]) {
		t.Fatal("inner IPv4+TCP packet was not preserved intact at out[34:]")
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

	vip := [4]byte{10, 0, 0, 1}
	_ = objs.VipConfig.Put(uint32(0), VIPConfig{VIP: vip, EncapSrc: [4]byte{10, 0, 0, 254}})
	_ = objs.Backends.Put(uint32(0), Backend{RealIP: [4]byte{10, 10, 0, 1}})
	frame := buildTCPVIPFrame([4]byte{198, 51, 100, 7}, vip, 54321, 443, 0x02)
	b.ResetTimer()
	_, dur, err := objs.Balance.Benchmark(frame, b.N, nil)
	if err != nil {
		b.Fatalf("Balance.Benchmark(): %v", err)
	}
	b.ReportMetric(float64(dur.Nanoseconds()), "ns/pkt")
}

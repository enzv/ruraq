// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

import (
	"bytes"
	"encoding/binary"
	"errors"
	"os"
	"strings"
	"syscall"
	"testing"

	"github.com/cilium/ebpf"
	"golang.org/x/sys/unix"

	"ruraq.dev"
)

func buildQinQIPv6TCPFrame(src, dst [16]byte, srcPort, dstPort uint16) []byte {
	// 14B Eth + 4B 802.1ad (0x88A8) + 4B 802.1Q (0x8100) + 40B IPv6 + 20B TCP = 82B.
	frame := make([]byte, 82)
	binary.BigEndian.PutUint16(frame[12:14], ethTypeQinQ)
	binary.BigEndian.PutUint16(frame[16:18], ethTypeVLAN)
	binary.BigEndian.PutUint16(frame[20:22], ethTypeIPv6)
	ipOff := 22
	frame[ipOff] = 0x60 // IPv6
	frame[ipOff+6] = unix.IPPROTO_TCP
	copy(frame[ipOff+8:ipOff+24], src[:])
	copy(frame[ipOff+24:ipOff+40], dst[:])
	l4Off := ipOff + ipv6HeaderLen
	binary.BigEndian.PutUint16(frame[l4Off:l4Off+2], srcPort)
	binary.BigEndian.PutUint16(frame[l4Off+2:l4Off+4], dstPort)
	return frame
}

func buildVXLANIPv4UDPFrame(vni uint32, innerSrc, innerDst [4]byte, srcPort, dstPort uint16) []byte {
	// 14B outer Eth + 20B outer IPv4 + 8B outer UDP + 8B VXLAN + 14B inner Eth + 20B inner IPv4 + 8B inner UDP = 92B.
	frame := make([]byte, 92)
	binary.BigEndian.PutUint16(frame[12:14], ethTypeIPv4)
	frame[14] = 0x45
	frame[23] = unix.IPPROTO_UDP
	copy(frame[26:30], []byte{192, 0, 2, 1})
	copy(frame[30:34], []byte{192, 0, 2, 2})
	binary.BigEndian.PutUint16(frame[34:36], 54321)
	binary.BigEndian.PutUint16(frame[36:38], vxlanPort)

	vxlanOff := 42
	frame[vxlanOff] = vxlanFlagI
	frame[vxlanOff+4] = byte(vni >> 16)
	frame[vxlanOff+5] = byte(vni >> 8)
	frame[vxlanOff+6] = byte(vni)

	innerEth := vxlanOff + vxlanHeaderLen // 50
	binary.BigEndian.PutUint16(frame[innerEth+12:innerEth+14], ethTypeIPv4)
	innerIP := innerEth + ethHeaderLen // 64
	frame[innerIP] = 0x45
	frame[innerIP+9] = unix.IPPROTO_UDP
	copy(frame[innerIP+12:innerIP+16], innerSrc[:])
	copy(frame[innerIP+16:innerIP+20], innerDst[:])
	innerL4 := innerIP + ipv4MinLen // 84
	binary.BigEndian.PutUint16(frame[innerL4:innerL4+2], srcPort)
	binary.BigEndian.PutUint16(frame[innerL4+2:innerL4+4], dstPort)
	return frame
}

func buildGREIPv4TCPFrame(innerSrc, innerDst [4]byte, srcPort, dstPort uint16) []byte {
	// 14B outer Eth + 20B outer IPv4 + 4B GRE + 20B inner IPv4 + 20B inner TCP = 78B.
	frame := make([]byte, 78)
	binary.BigEndian.PutUint16(frame[12:14], ethTypeIPv4)
	frame[14] = 0x45
	frame[23] = unix.IPPROTO_GRE
	copy(frame[26:30], []byte{198, 51, 100, 1})
	copy(frame[30:34], []byte{198, 51, 100, 2})

	greOff := 34
	binary.BigEndian.PutUint16(frame[greOff+2:greOff+4], ethTypeIPv4)

	innerIP := greOff + greHeaderLen // 38
	frame[innerIP] = 0x45
	frame[innerIP+9] = unix.IPPROTO_TCP
	copy(frame[innerIP+12:innerIP+16], innerSrc[:])
	copy(frame[innerIP+16:innerIP+20], innerDst[:])
	innerL4 := innerIP + ipv4MinLen // 58
	binary.BigEndian.PutUint16(frame[innerL4:innerL4+2], srcPort)
	binary.BigEndian.PutUint16(frame[innerL4+2:innerL4+4], dstPort)
	return frame
}

func TestLoadSpec(t *testing.T) {
	spec, err := LoadBPF()
	if err != nil {
		t.Fatalf("LoadBPF(): %v", err)
	}
	if spec.Programs["Dissect"] == nil {
		t.Fatal("spec missing Dissect program")
	}
	for _, name := range []string{"trustedVNIs", "counters"} {
		if spec.Maps[name] == nil {
			t.Fatalf("spec missing map %q", name)
		}
	}
}

func TestNative_Dissect(t *testing.T) {
	oldCounters := counters
	oldVNIs := trustedVNIs
	defer func() {
		counters = oldCounters
		trustedVNIs = oldVNIs
	}()
	counters = [3]uint64{}
	trustedVNIs = map[uint32]struct{}{4096: {}}

	src6 := [16]byte{0x20, 0x01, 0x0d, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1}
	dst6 := [16]byte{0x20, 0x01, 0x0d, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2}

	if !Dissect(&ruraq.FlowDissector{Data: buildQinQIPv6TCPFrame(src6, dst6, 44321, 443)}) {
		t.Fatal("Dissect(QinQ+IPv6/TCP) = false, want true")
	}
	if !Dissect(&ruraq.FlowDissector{Data: buildVXLANIPv4UDPFrame(4096, [4]byte{10, 1, 0, 1}, [4]byte{10, 1, 0, 2}, 12345, 53)}) {
		t.Fatal("Dissect(VXLAN authorized VNI) = false, want true")
	}
	if Dissect(&ruraq.FlowDissector{Data: buildVXLANIPv4UDPFrame(9999, [4]byte{10, 1, 0, 1}, [4]byte{10, 1, 0, 2}, 12345, 53)}) {
		t.Fatal("Dissect(VXLAN unauthorized VNI) = true, want false")
	}
	if !Dissect(&ruraq.FlowDissector{Data: buildGREIPv4TCPFrame([4]byte{10, 2, 0, 1}, [4]byte{10, 2, 0, 2}, 50000, 8080)}) {
		t.Fatal("Dissect(GRE+IPv4/TCP) = false, want true")
	}

	if counters[metricParsed] != 3 || counters[metricMatched] != 1 || counters[metricRejected] != 1 {
		t.Fatalf("counters = %v, want [3 1 1]", counters)
	}
}

func TestKernel_Dissect(t *testing.T) {
	if os.Geteuid() != 0 {
		t.Skip("requires root")
	}

	var objs BPFObjects
	if err := LoadBPFObjects(&objs, nil); err != nil {
		if errors.Is(err, ebpf.ErrNotSupported) ||
			(errors.Is(err, syscall.EINVAL) && strings.HasPrefix(os.Getenv("RURAQ_KERNEL_RELEASE"), "5.15")) {
			t.Skipf("BloomFilter requires Linux 5.16+: %v", err)
		}
		t.Fatalf("LoadBPFObjects(): %v", err)
	}
	defer func() { _ = objs.Close() }()

	const trustedVNI uint32 = 4096
	if err := objs.TrustedVNIs.Put(nil, trustedVNI); err != nil {
		t.Fatalf("TrustedVNIs.Put(%d): %v", trustedVNI, err)
	}

	// 1. QinQ + IPv6/TCP -> verify bpf_flow_keys fields.
	src6 := [16]byte{0x20, 0x01, 0x0d, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1}
	dst6 := [16]byte{0x20, 0x01, 0x0d, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2}
	qinqOpts := &ebpf.RunOptions{
		Data:    buildQinQIPv6TCPFrame(src6, dst6, 44321, 443),
		DataOut: make([]byte, 128),
	}
	if _, err := objs.Dissect.Run(qinqOpts); err != nil {
		t.Fatalf("Dissect.Run(QinQ+IPv6): %v", err)
	}
	keys := qinqOpts.DataOut
	if len(keys) < 48 ||
		binary.NativeEndian.Uint16(keys[2:4]) != 62 ||
		binary.NativeEndian.Uint16(keys[4:6]) != ethTypeIPv6 ||
		keys[9] != unix.IPPROTO_TCP ||
		binary.BigEndian.Uint16(keys[12:14]) != 44321 ||
		binary.BigEndian.Uint16(keys[14:16]) != 443 ||
		!bytes.Equal(keys[16:32], src6[:]) ||
		!bytes.Equal(keys[32:48], dst6[:]) {
		t.Fatalf("QinQ IPv6 flow keys = %x, want thoff=62, IPv6/TCP, 44321->443", keys[:48])
	}

	// 2. Authorized VXLAN + IPv4/UDP -> verify inner bpf_flow_keys.
	vxlanOK := &ebpf.RunOptions{
		Data:    buildVXLANIPv4UDPFrame(trustedVNI, [4]byte{10, 1, 0, 1}, [4]byte{10, 1, 0, 2}, 12345, 53),
		DataOut: make([]byte, 128),
	}
	if _, err := objs.Dissect.Run(vxlanOK); err != nil {
		t.Fatalf("Dissect.Run(VXLAN ok): %v", err)
	}
	keys = vxlanOK.DataOut
	if len(keys) < 24 ||
		binary.NativeEndian.Uint16(keys[2:4]) != 84 ||
		binary.NativeEndian.Uint16(keys[4:6]) != ethTypeIPv4 ||
		keys[9] != unix.IPPROTO_UDP ||
		binary.BigEndian.Uint16(keys[12:14]) != 12345 ||
		binary.BigEndian.Uint16(keys[14:16]) != 53 ||
		!bytes.Equal(keys[16:24], []byte{10, 1, 0, 1, 10, 1, 0, 2}) {
		t.Fatalf("VXLAN IPv4 flow keys = %x, want thoff=84, IPv4/UDP, 10.1.0.1:12345->10.1.0.2:53", keys[:24])
	}

	// 3. Unauthorized VXLAN VNI -> rejected before inner dissection.
	vxlanBad := &ebpf.RunOptions{
		Data:    buildVXLANIPv4UDPFrame(9999, [4]byte{10, 1, 0, 1}, [4]byte{10, 1, 0, 2}, 12345, 53),
		DataOut: make([]byte, 128),
	}
	if _, err := objs.Dissect.Run(vxlanBad); err != nil {
		t.Fatalf("Dissect.Run(VXLAN bad): %v", err)
	}

	// 4. GRE + IPv4/TCP -> verify inner bpf_flow_keys.
	greOK := &ebpf.RunOptions{
		Data:    buildGREIPv4TCPFrame([4]byte{10, 2, 0, 1}, [4]byte{10, 2, 0, 2}, 50000, 8080),
		DataOut: make([]byte, 128),
	}
	if _, err := objs.Dissect.Run(greOK); err != nil {
		t.Fatalf("Dissect.Run(GRE ok): %v", err)
	}
	keys = greOK.DataOut
	if len(keys) < 24 ||
		binary.NativeEndian.Uint16(keys[2:4]) != 58 ||
		binary.NativeEndian.Uint16(keys[4:6]) != ethTypeIPv4 ||
		keys[9] != unix.IPPROTO_TCP ||
		binary.BigEndian.Uint16(keys[12:14]) != 50000 ||
		binary.BigEndian.Uint16(keys[14:16]) != 8080 ||
		!bytes.Equal(keys[16:24], []byte{10, 2, 0, 1, 10, 2, 0, 2}) {
		t.Fatalf("GRE IPv4 flow keys = %x, want thoff=58, IPv4/TCP, 10.2.0.1:50000->10.2.0.2:8080", keys[:24])
	}

	parsed, err := sumMetric(&objs, metricParsed)
	if err != nil || parsed != 3 {
		t.Fatalf("metricParsed = %d (err=%v), want 3", parsed, err)
	}
	matched, err := sumMetric(&objs, metricMatched)
	if err != nil || matched != 1 {
		t.Fatalf("metricMatched = %d (err=%v), want 1", matched, err)
	}
	rejected, err := sumMetric(&objs, metricRejected)
	if err != nil || rejected != 1 {
		t.Fatalf("metricRejected = %d (err=%v), want 1", rejected, err)
	}
}

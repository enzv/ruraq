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

func buildIPv4UDPFrame(src, dst [4]byte, srcPort, dstPort uint16, payload []byte) []byte {
	// 14B Eth + 20B IPv4 + 8B UDP = 42B + payload.
	frame := make([]byte, 42+len(payload))
	binary.BigEndian.PutUint16(frame[12:14], ethTypeIPv4)
	frame[14] = 0x45
	frame[23] = unix.IPPROTO_UDP
	copy(frame[26:30], src[:])
	copy(frame[30:34], dst[:])
	binary.BigEndian.PutUint16(frame[34:36], srcPort)
	binary.BigEndian.PutUint16(frame[36:38], dstPort)
	copy(frame[42:], payload)
	return frame
}

func appendPayload(frame, payload []byte) []byte {
	out := make([]byte, len(frame)+len(payload))
	copy(out, frame)
	copy(out[len(frame):], payload)
	return out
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

func TestValidateL7Label(t *testing.T) {
	cases := []struct {
		name      string
		raw       [l7LabelLen]byte
		wantRunes int
		wantOK    bool
	}{
		{
			name:      "ascii_edge_whitespace",
			raw:       [l7LabelLen]byte{' ', 'a', 'p', 'i', ' ', '\r', '\n'},
			wantRunes: 3,
			wantOK:    true,
		},
		{
			name:      "ascii_tabs_and_spaces",
			raw:       [l7LabelLen]byte{'\t', ' ', 'w', 'e', 'b', '\t', ' '},
			wantRunes: 3,
			wantOK:    true,
		},
		{
			name:      "valid_utf8_2byte_trimmed",
			raw:       [l7LabelLen]byte{' ', 'c', 'a', 'f', 0xc3, 0xa9, ' '},
			wantRunes: 4,
			wantOK:    true,
		},
		{
			name:      "valid_utf8_3byte_trimmed",
			raw:       [l7LabelLen]byte{' ', 0xe6, 0x9d, 0xb1, 0xe4, 0xba, 0xac}, // " 東京"
			wantRunes: 2,
			wantOK:    true,
		},
		{
			name:      "valid_utf8_7bytes_5runes_within_limit",
			raw:       [l7LabelLen]byte{'c', 'a', 'f', 0xc3, 0xa9, 0xce, 0xb1}, // "caféα"
			wantRunes: 5,
			wantOK:    true,
		},
		{
			name:   "whitespace_only_rejected",
			raw:    [l7LabelLen]byte{' ', ' ', '\t', '\r', '\n', ' ', ' '},
			wantOK: false,
		},
		{
			name:   "stray_continuation_byte_leading",
			raw:    [l7LabelLen]byte{' ', 0x80, 't', 'a', 'g', ' ', ' '},
			wantOK: false,
		},
		{
			name:   "stray_continuation_byte_high_range",
			raw:    [l7LabelLen]byte{0xbf, 'a', 'b', 'c', ' ', ' ', ' '},
			wantOK: false,
		},
		{
			name:   "invalid_utf8_0xff_inside",
			raw:    [l7LabelLen]byte{' ', 'o', 'k', 0xff, ' ', ' ', ' '},
			wantOK: false,
		},
		{
			name:   "truncated_multibyte_utf8",
			raw:    [l7LabelLen]byte{' ', 'c', 'a', 'f', 0xc3, ' ', ' '},
			wantOK: false,
		},
		{
			name:   "exceeds_max_rune_count",
			raw:    [l7LabelLen]byte{'a', 'b', 'c', 'd', 'e', 'f', ' '},
			wantOK: false,
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			gotRunes, gotOK := validateL7Label(tc.raw)
			if gotOK != tc.wantOK || gotRunes != tc.wantRunes {
				t.Fatalf("validateL7Label(%q) = (%d, %v), want (%d, %v)", tc.raw[:], gotRunes, gotOK, tc.wantRunes, tc.wantOK)
			}
		})
	}
}

func TestDissect(t *testing.T) {
	t.Run("go", func(t *testing.T) {
		oldCounters := counters
		oldVNIs := trustedVNIs
		defer func() {
			counters = oldCounters
			trustedVNIs = oldVNIs
		}()
		counters = [4]uint64{}
		trustedVNIs = map[uint32]struct{}{4096: {}}

		src6 := [16]byte{0x20, 0x01, 0x0d, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1}
		dst6 := [16]byte{0x20, 0x01, 0x0d, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2}

		// Existing header-only frames (no L7 payload) continue to dissect unchanged.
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

		// Positive L7 tags: trimmed ASCII whitespace and valid multi-byte UTF-8.
		vxlanASCIITag := appendPayload(
			buildVXLANIPv4UDPFrame(4096, [4]byte{10, 1, 0, 1}, [4]byte{10, 1, 0, 2}, 12345, 53),
			[]byte(" api \r\n"),
		)
		if !Dissect(&ruraq.FlowDissector{Data: vxlanASCIITag}) {
			t.Fatal("Dissect(VXLAN + trimmed ASCII L7 tag) = false, want true")
		}
		greUTF8Tag := appendPayload(
			buildGREIPv4TCPFrame([4]byte{10, 2, 0, 1}, [4]byte{10, 2, 0, 2}, 50000, 8080),
			[]byte(" café "),
		)
		if !Dissect(&ruraq.FlowDissector{Data: greUTF8Tag}) {
			t.Fatal("Dissect(GRE + UTF-8 L7 tag) = false, want true")
		}
		qinqUTF8Tag := appendPayload(
			buildQinQIPv6TCPFrame(src6, dst6, 44321, 443),
			[]byte("caféα"),
		)
		if !Dissect(&ruraq.FlowDissector{Data: qinqUTF8Tag}) {
			t.Fatal("Dissect(QinQ + 5-rune UTF-8 L7 tag) = false, want true")
		}
		plainUTF8Tag := buildIPv4UDPFrame([4]byte{10, 3, 0, 1}, [4]byte{10, 3, 0, 2}, 5300, 5353, []byte(" 東京"))
		if !Dissect(&ruraq.FlowDissector{Data: plainUTF8Tag}) {
			t.Fatal("Dissect(IPv4/UDP + CJK UTF-8 L7 tag) = false, want true")
		}

		// Negative L7 tags: stray continuation byte, invalid UTF-8, whitespace-only,
		// rune count overflow, and truncated tag.
		vxlanStrayCont := appendPayload(
			buildVXLANIPv4UDPFrame(4096, [4]byte{10, 1, 0, 1}, [4]byte{10, 1, 0, 2}, 12345, 53),
			[]byte{' ', 0x80, 't', 'a', 'g', ' ', ' '},
		)
		if Dissect(&ruraq.FlowDissector{Data: vxlanStrayCont}) {
			t.Fatal("Dissect(VXLAN + stray UTF-8 continuation byte) = true, want false")
		}
		greInvalidUTF8 := appendPayload(
			buildGREIPv4TCPFrame([4]byte{10, 2, 0, 1}, [4]byte{10, 2, 0, 2}, 50000, 8080),
			[]byte{' ', 'o', 'k', 0xff, ' ', ' ', ' '},
		)
		if Dissect(&ruraq.FlowDissector{Data: greInvalidUTF8}) {
			t.Fatal("Dissect(GRE + invalid UTF-8 L7 tag) = true, want false")
		}
		qinqBlankTag := appendPayload(
			buildQinQIPv6TCPFrame(src6, dst6, 44321, 443),
			[]byte("  \t\r\n  "),
		)
		if Dissect(&ruraq.FlowDissector{Data: qinqBlankTag}) {
			t.Fatal("Dissect(QinQ + whitespace-only L7 tag) = true, want false")
		}
		plainTooManyRunes := buildIPv4UDPFrame([4]byte{10, 3, 0, 1}, [4]byte{10, 3, 0, 2}, 5300, 5353, []byte("abcdef "))
		if Dissect(&ruraq.FlowDissector{Data: plainTooManyRunes}) {
			t.Fatal("Dissect(IPv4/UDP + 6-rune L7 tag) = true, want false")
		}
		plainTruncatedTag := buildIPv4UDPFrame([4]byte{10, 3, 0, 1}, [4]byte{10, 3, 0, 2}, 5300, 5353, []byte("api"))
		if Dissect(&ruraq.FlowDissector{Data: plainTruncatedTag}) {
			t.Fatal("Dissect(IPv4/UDP + truncated L7 tag) = true, want false")
		}

		// Expected counts:
		// parsed:   3 header-only + 4 valid tagged = 7
		// rejected: 1 bad VNI + 5 invalid L7 tags = 6
		// matched:  1 VXLAN header-only + 1 VXLAN ASCII tag + 1 VXLAN stray cont = 3
		// tagged:   4 valid L7 tags
		if counters[metricParsed] != 7 || counters[metricRejected] != 6 ||
			counters[metricMatched] != 3 || counters[metricTagged] != 4 {
			t.Fatalf("counters = %v, want [7 6 3 4]", counters)
		}
	})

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

	// 5. Trimmed ASCII L7 tag over authorized VXLAN -> accepted and tagged.
	vxlanASCIITag := &ebpf.RunOptions{
		Data: appendPayload(
			buildVXLANIPv4UDPFrame(trustedVNI, [4]byte{10, 1, 0, 1}, [4]byte{10, 1, 0, 2}, 12345, 53),
			[]byte(" api \r\n"),
		),
		DataOut: make([]byte, 128),
	}
	if _, err := objs.Dissect.Run(vxlanASCIITag); err != nil {
		t.Fatalf("Dissect.Run(VXLAN + ASCII tag): %v", err)
	}

	// 6. Valid multi-byte UTF-8 L7 tag over GRE -> accepted and tagged.
	greUTF8Tag := &ebpf.RunOptions{
		Data: appendPayload(
			buildGREIPv4TCPFrame([4]byte{10, 2, 0, 1}, [4]byte{10, 2, 0, 2}, 50000, 8080),
			[]byte(" café "),
		),
		DataOut: make([]byte, 128),
	}
	if _, err := objs.Dissect.Run(greUTF8Tag); err != nil {
		t.Fatalf("Dissect.Run(GRE + UTF-8 tag): %v", err)
	}

	// 7. Stray UTF-8 continuation byte L7 tag -> rejected.
	strayCont := &ebpf.RunOptions{
		Data:    buildIPv4UDPFrame([4]byte{10, 3, 0, 1}, [4]byte{10, 3, 0, 2}, 5300, 5353, []byte{' ', 0x80, 't', 'a', 'g', ' ', ' '}),
		DataOut: make([]byte, 128),
	}
	if _, err := objs.Dissect.Run(strayCont); err != nil {
		t.Fatalf("Dissect.Run(stray continuation byte): %v", err)
	}

	// 8. Invalid UTF-8 byte in L7 tag -> rejected.
	invalidUTF8 := &ebpf.RunOptions{
		Data:    buildIPv4UDPFrame([4]byte{10, 3, 0, 1}, [4]byte{10, 3, 0, 2}, 5300, 5353, []byte{' ', 'o', 'k', 0xff, ' ', ' ', ' '}),
		DataOut: make([]byte, 128),
	}
	if _, err := objs.Dissect.Run(invalidUTF8); err != nil {
		t.Fatalf("Dissect.Run(invalid UTF-8 tag): %v", err)
	}

	parsed, err := sumMetric(&objs, metricParsed)
	if err != nil || parsed != 5 {
		t.Fatalf("metricParsed = %d (err=%v), want 5", parsed, err)
	}
	matched, err := sumMetric(&objs, metricMatched)
	if err != nil || matched != 2 {
		t.Fatalf("metricMatched = %d (err=%v), want 2", matched, err)
	}
	tagged, err := sumMetric(&objs, metricTagged)
	if err != nil || tagged != 2 {
		t.Fatalf("metricTagged = %d (err=%v), want 2", tagged, err)
	}
	rejected, err := sumMetric(&objs, metricRejected)
	if err != nil || rejected != 3 {
		t.Fatalf("metricRejected = %d (err=%v), want 3", rejected, err)
	}
}

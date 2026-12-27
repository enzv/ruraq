// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

import (
	"encoding/binary"
	"errors"
	"net"
	"os"
	"testing"
	"time"

	"github.com/cilium/ebpf"
	"golang.org/x/sys/unix"

	"ruraq.dev"
)

func buildSRv6Packet(nextHeader, routingType, segLeft, lastEntry byte, segments [][16]byte) []byte {
	srhLen := 8 + len(segments)*16
	pkt := make([]byte, ipv6HeaderLen+srhLen+8)
	pkt[0] = 0x60 // IPv6 version 6
	pkt[6] = nextHeader
	pkt[40] = 17 // Inner Next Header: UDP
	pkt[41] = byte((srhLen / 8) - 1)
	pkt[42] = routingType
	pkt[43] = segLeft
	pkt[44] = lastEntry
	for i, seg := range segments {
		copy(pkt[48+i*16:64+i*16], seg[:])
	}
	return pkt
}

func buildIPv4Packet(ihlWords byte, totalLen uint16, src [4]byte, extra int) []byte {
	pkt := make([]byte, int(ihlWords)*4+extra)
	pkt[0] = 0x40 | (ihlWords & 0x0f)
	binary.BigEndian.PutUint16(pkt[2:4], totalLen)
	pkt[9] = unix.IPPROTO_UDP
	copy(pkt[12:16], src[:])
	copy(pkt[16:20], []byte{198, 51, 100, 1})
	return pkt
}

func buildLWTInFrame(ipPkt []byte) []byte {
	// BPF_PROG_TEST_RUN for LWTIn strips a 14-byte Ethernet header before
	// invoking the LWT program with the L3 IPv4 packet.
	frame := make([]byte, 14+len(ipPkt))
	frame[12] = 0x08
	frame[13] = 0x00
	copy(frame[14:], ipPkt)
	return frame
}

func buildQUICShortPayload(payloadLen int) []byte {
	p := make([]byte, payloadLen)
	if len(p) > 0 {
		p[0] = 0x40 // QUIC Short Header Fixed Bit
	}
	return p
}

func wrapUDP(payload []byte) []byte {
	pkt := make([]byte, udpHeaderLen+len(payload))
	binary.BigEndian.PutUint16(pkt[4:6], uint16(len(pkt)))
	copy(pkt[udpHeaderLen:], payload)
	return pkt
}

func TestLoadSpec(t *testing.T) {
	spec, err := LoadBPF()
	if err != nil {
		t.Fatalf("LoadBPF(): %v", err)
	}
	for _, name := range []string{"Seg6Gate", "TunnelIn", "SelectSocket"} {
		if spec.Programs[name] == nil {
			t.Fatalf("spec missing program %q", name)
		}
	}
	for _, name := range []string{"metrics", "localUSID", "quicConfig"} {
		if spec.Maps[name] == nil {
			t.Fatalf("spec missing map %q", name)
		}
	}
	if got, want := int(spec.Maps["localUSID"].ValueSize), binary.Size(USIDPrefix{}); got != want {
		t.Fatalf("localUSID.ValueSize = %d, want %d", got, want)
	}
	if got, want := int(spec.Maps["quicConfig"].ValueSize), binary.Size(QUICConfig{}); got != want {
		t.Fatalf("quicConfig.ValueSize = %d, want %d", got, want)
	}
}

func TestForward(t *testing.T) {
	t.Run("go", func(t *testing.T) {
		oldMetrics := metrics
		oldUSID := localUSID
		oldQUIC := quicConfig
		defer func() {
			metrics = oldMetrics
			localUSID = oldUSID
			quicConfig = oldQUIC
		}()
		metrics = [6]uint64{}
		localUSID[0] = USIDPrefix{Block: [4]byte{0xfc, 0x00, 0x00, 0x00}, Enabled: 1}
		quicConfig[0] = QUICConfig{MinLen: quicMinDatagram, MaxLen: quicMaxDatagram, Enabled: 1}

		localSeg := [16]byte{0xfc, 0x00, 0x00, 0x00, 0x01, 0x00}
		foreignSeg := [16]byte{0x20, 0x01, 0x0d, 0xb8, 0x00, 0x01}

		// 1. Seg6Gate: valid active uSID passes; foreign uSID, bad RoutingType, or SegmentsLeft > LastEntry drops.
		validSRv6 := buildSRv6Packet(ipv6NextRoute, srhRoutingType, 1, 1, [][16]byte{foreignSeg, localSeg})
		if got := Seg6Gate(&ruraq.LWT{Data: validSRv6}); got != ruraq.Pass {
			t.Fatalf("Seg6Gate(valid uSID) = %v, want Pass", got)
		}
		badPrefix := buildSRv6Packet(ipv6NextRoute, srhRoutingType, 0, 1, [][16]byte{foreignSeg, localSeg})
		if got := Seg6Gate(&ruraq.LWT{Data: badPrefix}); got != ruraq.Drop {
			t.Fatalf("Seg6Gate(foreign uSID) = %v, want Drop", got)
		}
		badLeft := buildSRv6Packet(ipv6NextRoute, srhRoutingType, 2, 1, [][16]byte{localSeg, localSeg})
		if got := Seg6Gate(&ruraq.LWT{Data: badLeft}); got != ruraq.Drop {
			t.Fatalf("Seg6Gate(segmentsLeft>lastEntry) = %v, want Drop", got)
		}
		badType := buildSRv6Packet(ipv6NextRoute, 2, 0, 0, [][16]byte{localSeg})
		if got := Seg6Gate(&ruraq.LWT{Data: badType}); got != ruraq.Drop {
			t.Fatalf("Seg6Gate(routingType=2) = %v, want Drop", got)
		}

		// 2. TunnelIn: RFC 2827 anti-spoofing and length checks.
		validV4 := buildIPv4Packet(5, 28, [4]byte{198, 51, 100, 42}, 8)
		if got := TunnelIn(&ruraq.LWT{Data: validV4}); got != ruraq.Pass {
			t.Fatalf("TunnelIn(valid) = %v, want Pass", got)
		}
		for _, spoof := range [][4]byte{{0, 0, 0, 1}, {127, 0, 0, 1}, {224, 0, 0, 251}} {
			pkt := buildIPv4Packet(5, 28, spoof, 8)
			if got := TunnelIn(&ruraq.LWT{Data: pkt}); got != ruraq.Drop {
				t.Fatalf("TunnelIn(spoof %v) = %v, want Drop", spoof, got)
			}
		}
		truncV4 := buildIPv4Packet(5, 64, [4]byte{198, 51, 100, 42}, 8)
		if got := TunnelIn(&ruraq.LWT{Data: truncV4}); got != ruraq.Drop {
			t.Fatalf("TunnelIn(truncated TotalLen) = %v, want Drop", got)
		}

		// 3. SelectSocket: QUIC UDP datagram length window.
		validQUIC := wrapUDP(buildQUICShortPayload(quicShortMinBytes + 8))
		if !SelectSocket(&ruraq.ReusePort{Data: validQUIC}) {
			t.Fatal("SelectSocket(valid QUIC datagram) = false, want true")
		}
		shortQUIC := wrapUDP(buildQUICShortPayload(8))
		if SelectSocket(&ruraq.ReusePort{Data: shortQUIC}) {
			t.Fatal("SelectSocket(undersized QUIC datagram) = true, want false")
		}
		oversizedQUIC := wrapUDP(buildQUICShortPayload(quicMaxDatagram))
		if SelectSocket(&ruraq.ReusePort{Data: oversizedQUIC}) {
			t.Fatal("SelectSocket(oversized QUIC datagram) = true, want false")
		}

		if metrics[countSeg6OK] != 1 || metrics[countSeg6Drop] != 3 {
			t.Fatalf("seg6 metrics = %d/%d, want 1/3", metrics[countSeg6OK], metrics[countSeg6Drop])
		}
		if metrics[countTunnelOK] != 1 || metrics[countTunnelDrop] != 4 {
			t.Fatalf("tunnel metrics = %d/%d, want 1/4", metrics[countTunnelOK], metrics[countTunnelDrop])
		}
		if metrics[countReuseOK] != 1 || metrics[countReuseDrop] != 2 {
			t.Fatalf("reuse metrics = %d/%d, want 1/2", metrics[countReuseOK], metrics[countReuseDrop])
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

	if err := objs.LocalUSID.Put(uint32(0), USIDPrefix{Block: [4]byte{0xfc, 0x00, 0x00, 0x00}, Enabled: 1}); err != nil {
		t.Fatalf("LocalUSID.Put: %v", err)
	}
	if err := objs.QuicConfig.Put(uint32(0), QUICConfig{MinLen: quicMinDatagram, MaxLen: quicMaxDatagram, Enabled: 1}); err != nil {
		t.Fatalf("QuicConfig.Put: %v", err)
	}

	localSeg := [16]byte{0xfc, 0x00, 0x00, 0x00, 0x01, 0x00}
	foreignSeg := [16]byte{0x20, 0x01, 0x0d, 0xb8, 0x00, 0x01}

	// 1. lwt_seg6local: verified by the kernel on load; run BPF_PROG_TEST_RUN if supported.
	seg6Tested := false
	ret, _, err := objs.Seg6Gate.Test(buildSRv6Packet(ipv6NextRoute, srhRoutingType, 0, 0, [][16]byte{localSeg}))
	if err == nil {
		seg6Tested = true
		if int32(ret) != unix.BPF_OK {
			t.Fatalf("Seg6Gate(valid) = %d, want BPF_OK (%d)", ret, unix.BPF_OK)
		}
		ret, _, err = objs.Seg6Gate.Test(buildSRv6Packet(ipv6NextRoute, srhRoutingType, 0, 0, [][16]byte{foreignSeg}))
		if err != nil {
			t.Fatalf("Seg6Gate.Test(foreign): %v", err)
		}
		if int32(ret) != unix.BPF_DROP {
			t.Fatalf("Seg6Gate(foreign) = %d, want BPF_DROP (%d)", ret, unix.BPF_DROP)
		}
	} else if !errors.Is(err, ebpf.ErrNotSupported) {
		t.Fatalf("Seg6Gate.Test(valid): %v", err)
	}

	// 2. lwt_in: valid IPv4 frame passes; spoofed loopback source drops.
	ret, _, err = objs.TunnelIn.Test(buildLWTInFrame(buildIPv4Packet(5, 28, [4]byte{198, 51, 100, 42}, 8)))
	if err != nil {
		t.Fatalf("TunnelIn.Test(valid): %v", err)
	}
	if int32(ret) != unix.BPF_OK {
		t.Fatalf("TunnelIn(valid) = %d, want BPF_OK (%d)", ret, unix.BPF_OK)
	}
	ret, _, err = objs.TunnelIn.Test(buildLWTInFrame(buildIPv4Packet(5, 28, [4]byte{127, 0, 0, 1}, 8)))
	if err != nil {
		t.Fatalf("TunnelIn.Test(spoof): %v", err)
	}
	if int32(ret) != unix.BPF_DROP {
		t.Fatalf("TunnelIn(spoof) = %d, want BPF_DROP (%d)", ret, unix.BPF_DROP)
	}

	// 3. sk_reuseport: attach to a real SO_REUSEPORT UDP socket and send valid + undersized datagrams.
	fd, err := unix.Socket(unix.AF_INET, unix.SOCK_DGRAM, 0)
	if err != nil {
		t.Fatalf("unix.Socket: %v", err)
	}
	defer func() { _ = unix.Close(fd) }()
	if err := unix.SetsockoptInt(fd, unix.SOL_SOCKET, unix.SO_REUSEPORT, 1); err != nil {
		t.Fatalf("SO_REUSEPORT: %v", err)
	}
	if err := unix.Bind(fd, &unix.SockaddrInet4{Addr: [4]byte{127, 0, 0, 1}, Port: 0}); err != nil {
		t.Fatalf("Bind: %v", err)
	}
	sa, err := unix.Getsockname(fd)
	if err != nil {
		t.Fatalf("Getsockname: %v", err)
	}
	boundPort := sa.(*unix.SockaddrInet4).Port
	if err := unix.SetsockoptInt(fd, unix.SOL_SOCKET, unix.SO_ATTACH_REUSEPORT_EBPF, objs.SelectSocket.FD()); err != nil {
		t.Fatalf("SO_ATTACH_REUSEPORT_EBPF: %v", err)
	}

	sender, err := net.DialUDP("udp4", nil, &net.UDPAddr{IP: net.IPv4(127, 0, 0, 1), Port: boundPort})
	if err != nil {
		t.Fatalf("DialUDP: %v", err)
	}
	defer func() { _ = sender.Close() }()
	_, _ = sender.Write(buildQUICShortPayload(quicShortMinBytes + 8)) // 8B UDP + 33B >= 33 -> accepted
	_, _ = sender.Write(buildQUICShortPayload(4))                     // 8B UDP + 4B < 33 -> dropped
	time.Sleep(20 * time.Millisecond)

	checks := []struct {
		name string
		idx  uint32
		want uint64
	}{
		{"tunnel_ok", countTunnelOK, 1},
		{"tunnel_drop", countTunnelDrop, 1},
		{"reuse_ok", countReuseOK, 1},
		{"reuse_drop", countReuseDrop, 1},
	}
	if seg6Tested {
		checks = append(checks,
			struct {
				name string
				idx  uint32
				want uint64
			}{"seg6_ok", countSeg6OK, 1},
			struct {
				name string
				idx  uint32
				want uint64
			}{"seg6_drop", countSeg6Drop, 1},
		)
	}
	for _, check := range checks {
		got, err := sumMetric(&objs, check.idx)
		if err != nil {
			t.Fatalf("sumMetric(%s): %v", check.name, err)
		}
		if got != check.want {
			t.Fatalf("metric %s = %d, want %d", check.name, got, check.want)
		}
	}
}

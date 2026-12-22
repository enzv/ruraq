// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

import (
	"errors"
	"net"
	"os"
	"testing"
	"time"

	"github.com/cilium/ebpf"
	"golang.org/x/sys/unix"
)

func buildSRv6Frame(nextHeader byte) []byte {
	// 40-byte IPv6 header + 40-byte SRH + 12-byte UDP/payload.
	pkt := make([]byte, 92)
	pkt[0] = 0x60 // IPv6 version 6
	pkt[6] = nextHeader
	return pkt
}

func buildIPv4Frame(ipLen int) []byte {
	// BPF_PROG_TEST_RUN for LWTIn strips a 14-byte Ethernet header before
	// invoking the LWT program with the L3 IPv4 packet.
	pkt := make([]byte, 14+ipLen)
	pkt[12] = 0x08
	pkt[13] = 0x00
	pkt[14] = 0x45 // IPv4, IHL 5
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
	if spec.Maps["metrics"] == nil {
		t.Fatal("spec missing metrics map")
	}
}

func TestKernel_Forward(t *testing.T) {
	if os.Geteuid() != 0 {
		t.Skip("requires root")
	}

	var objs BPFObjects
	if err := LoadBPFObjects(&objs, nil); err != nil {
		t.Fatalf("LoadBPFObjects(): %v", err)
	}
	defer func() { _ = objs.Close() }()

	// 1. lwt_seg6local: verified by the kernel on load; run BPF_PROG_TEST_RUN if supported.
	seg6Tested := false
	ret, _, err := objs.Seg6Gate.Test(buildSRv6Frame(ipv6NextRoute))
	if err == nil {
		seg6Tested = true
		if int32(ret) != unix.BPF_OK {
			t.Fatalf("Seg6Gate(valid) = %d, want BPF_OK (%d)", ret, unix.BPF_OK)
		}
		ret, _, err = objs.Seg6Gate.Test(buildSRv6Frame(17))
		if err != nil {
			t.Fatalf("Seg6Gate.Test(no-srh): %v", err)
		}
		if int32(ret) != unix.BPF_DROP {
			t.Fatalf("Seg6Gate(no-srh) = %d, want BPF_DROP (%d)", ret, unix.BPF_DROP)
		}
	} else if !errors.Is(err, ebpf.ErrNotSupported) {
		t.Fatalf("Seg6Gate.Test(valid): %v", err)
	}

	// 2. lwt_in: valid IPv4 frame passes, truncated frame drops.
	ret, _, err = objs.TunnelIn.Test(buildIPv4Frame(32))
	if err != nil {
		t.Fatalf("TunnelIn.Test(valid): %v", err)
	}
	if int32(ret) != unix.BPF_OK {
		t.Fatalf("TunnelIn(valid) = %d, want BPF_OK (%d)", ret, unix.BPF_OK)
	}
	ret, _, err = objs.TunnelIn.Test(buildIPv4Frame(20))
	if err != nil {
		t.Fatalf("TunnelIn.Test(short): %v", err)
	}
	if int32(ret) != unix.BPF_DROP {
		t.Fatalf("TunnelIn(short) = %d, want BPF_DROP (%d)", ret, unix.BPF_DROP)
	}

	// 3. sk_reuseport: attach to a real SO_REUSEPORT UDP socket and send valid + short datagrams.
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
	_, _ = sender.Write(make([]byte, 20)) // 8B UDP hdr + 20B >= 16 -> accepted
	_, _ = sender.Write(make([]byte, 4))  // 8B UDP hdr + 4B < 16 -> dropped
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

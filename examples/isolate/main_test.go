// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

import (
	"encoding/binary"
	"errors"
	"net"
	"os"
	"path/filepath"
	"strconv"
	"strings"
	"syscall"
	"testing"
	"time"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/link"
	"golang.org/x/sys/unix"

	"ruraq.dev"
)

func buildIPv4Packet(ecn uint8) []byte {
	pkt := make([]byte, 64)
	pkt[0] = 0x45 // IPv4, IHL 5
	pkt[1] = ecn & 0x03
	binary.BigEndian.PutUint16(pkt[2:4], uint16(len(pkt)))
	pkt[9] = unix.IPPROTO_UDP
	return pkt
}

func buildIPv6Packet(ecn uint8) []byte {
	pkt := make([]byte, 64)
	pkt[0] = 0x60 // IPv6
	pkt[1] = (ecn & 0x03) << 4
	binary.BigEndian.PutUint16(pkt[4:6], uint16(len(pkt)-40))
	pkt[6] = unix.IPPROTO_UDP
	return pkt
}

func mountTestCgroup(t *testing.T) string {
	t.Helper()
	root := t.TempDir()
	if err := syscall.Mount("none", root, "cgroup2", 0, ""); err != nil {
		t.Skipf("mount cgroup2: %v", err)
	}
	t.Cleanup(func() {
		_ = syscall.Unmount(root, 0)
	})
	membership, err := os.ReadFile("/proc/self/cgroup")
	if err != nil {
		t.Fatal(err)
	}
	var group string
	for _, line := range strings.Split(string(membership), "\n") {
		if path, ok := strings.CutPrefix(line, "0::"); ok {
			group = path
			break
		}
	}
	if group == "" {
		t.Skipf("no cgroup v2 membership (%q)", string(membership))
	}
	parent := filepath.Join(root, group)
	leaf := filepath.Join(parent, "ruraq-isolate-test")
	if err := os.Mkdir(leaf, 0o755); err != nil {
		t.Fatalf("mkdir %s: %v", leaf, err)
	}
	pidBytes := []byte(strconv.Itoa(os.Getpid()))
	if err := os.WriteFile(filepath.Join(leaf, "cgroup.procs"), pidBytes, 0o600); err != nil {
		_ = os.Remove(leaf)
		t.Fatalf("join leaf cgroup: %v", err)
	}
	t.Cleanup(func() {
		_ = os.WriteFile(filepath.Join(parent, "cgroup.procs"), pidBytes, 0o600)
		_ = os.Remove(leaf)
	})
	return leaf
}

func TestLoadSpec(t *testing.T) {
	spec, err := LoadBPF()
	if err != nil {
		t.Fatalf("LoadBPF(): %v", err)
	}
	for _, name := range []string{"GuardDevice", "GuardSysctl", "GuardSockOpt", "ShapeEgress", "GuardIngress"} {
		if spec.Programs[name] == nil {
			t.Fatalf("spec missing program %q", name)
		}
	}
	for _, name := range []string{"isolateConfig", "windowStart", "hookCounters"} {
		if spec.Maps[name] == nil {
			t.Fatalf("spec missing map %q", name)
		}
	}
	if spec.Variables["windowBytes"] == nil {
		t.Fatal("spec missing variable \"windowBytes\"")
	}
}

func TestIsolate(t *testing.T) {
	t.Run("go", func(t *testing.T) {
		// 1. Device policy: reject dangerous minors and allow safe pseudo-devices.
		for _, minor := range []uint32{1, 2, 4, 11, 229} {
			if isDeviceAllowed(minor) {
				t.Fatalf("isDeviceAllowed(%d) = true, want false", minor)
			}
		}
		for _, minor := range []uint32{3, 5, 7, 8, 9} {
			if !isDeviceAllowed(minor) {
				t.Fatalf("isDeviceAllowed(%d) = false, want true", minor)
			}
		}
		if !GuardDevice(&ruraq.CgroupDevice{}) {
			t.Fatal("GuardDevice(zero) = false, want true")
		}

		// 2. Sysctl policy: offset 0 allowed.
		if !GuardSysctl(&ruraq.Sysctl{}) {
			t.Fatal("GuardSysctl(offset 0) = false, want true")
		}

		// 3. SockOpt policy: deny privileged socket options and clamp SO_SNDBUF.
		if !isSockOptDenied(unix.SOL_SOCKET, unix.SO_MARK) {
			t.Fatal("SO_MARK should be denied")
		}
		if !isSockOptDenied(unix.SOL_SOCKET, unix.SO_BINDTODEVICE) {
			t.Fatal("SO_BINDTODEVICE should be denied")
		}
		if !isSockOptDenied(unix.IPPROTO_IP, unix.IP_HDRINCL) {
			t.Fatal("IP_HDRINCL should be denied")
		}
		if isSockOptDenied(unix.SOL_SOCKET, unix.SO_REUSEADDR) {
			t.Fatal("SO_REUSEADDR should be allowed")
		}
		if val, changed := clampSndBufValue(512*1024, 64*1024); !changed || val != 64*1024 {
			t.Fatalf("clampSndBufValue(512KiB, 64KiB) = (%d, %v), want (65536, true)", val, changed)
		}
		if val, changed := clampSndBufValue(32*1024, 64*1024); changed || val != 32*1024 {
			t.Fatalf("clampSndBufValue(32KiB, 64KiB) = (%d, %v), want (32768, false)", val, changed)
		}
		if !GuardSockOpt(&ruraq.SockOpt{}) {
			t.Fatal("GuardSockOpt(zero) = false, want true")
		}

		// 4. ECN detection and CgroupSKB shaping / ingress gating.
		v4NoECN := buildIPv4Packet(0)
		if hasECNHeader(v4NoECN[0], v4NoECN[1]) {
			t.Fatal("IPv4 non-ECN reported as ECN-capable")
		}
		v4ECN := buildIPv4Packet(0x02)
		if !hasECNHeader(v4ECN[0], v4ECN[1]) {
			t.Fatal("IPv4 ECN(0x02) not detected")
		}
		v6NoECN := buildIPv6Packet(0)
		if hasECNHeader(v6NoECN[0], v6NoECN[1]) {
			t.Fatal("IPv6 non-ECN reported as ECN-capable")
		}
		v6ECN := buildIPv6Packet(0x01)
		if !hasECNHeader(v6ECN[0], v6ECN[1]) {
			t.Fatal("IPv6 ECN(0x01) not detected")
		}

		isolateConfig[0] = IsolateConfig{
			SoftLimitBytes: 100,
			HardLimitBytes: 180,
			WindowNanos:    uint64(10 * time.Second),
		}
		windowStart[0] = time.Now()
		windowBytes.Store(0)

		ecnPkt := buildIPv4Packet(0x02)
		if got := ShapeEgress(&ruraq.CgroupSKB{Data: ecnPkt}); got != ruraq.Pass {
			t.Fatalf("ShapeEgress(below soft) = %v, want Pass", got)
		}
		if got := ShapeEgress(&ruraq.CgroupSKB{Data: ecnPkt}); got != ruraq.Pass {
			t.Fatalf("ShapeEgress(soft..hard) = %v, want Pass (with CN)", got)
		}
		if got := ShapeEgress(&ruraq.CgroupSKB{Data: ecnPkt}); got != ruraq.Drop {
			t.Fatalf("ShapeEgress(above hard) = %v, want Drop", got)
		}

		if got := GuardIngress(&ruraq.CgroupSKB{Data: ecnPkt}); got != ruraq.Pass {
			t.Fatalf("GuardIngress(allow) = %v, want Pass", got)
		}
		isolateConfig[0].DenyIngress = 1
		if got := GuardIngress(&ruraq.CgroupSKB{Data: ecnPkt}); got != ruraq.Drop {
			t.Fatalf("GuardIngress(deny) = %v, want Drop", got)
		}
		isolateConfig[0] = IsolateConfig{}
	})

	if os.Geteuid() != 0 {
		t.Skip("requires root")
	}

	var objs BPFObjects
	if err := LoadBPFObjects(&objs, nil); err != nil {
		t.Fatalf("LoadBPFObjects(): %v", err)
	}
	defer func() { _ = objs.Close() }()

	const clampedSndBuf = 32768
	cfg := IsolateConfig{
		MaxSndBuf:      clampedSndBuf,
		SoftLimitBytes: 100,
		HardLimitBytes: 180,
		WindowNanos:    uint64(10 * time.Second),
	}
	if err := objs.IsolateConfig.Put(uint32(0), cfg); err != nil {
		t.Fatalf("IsolateConfig.Put(): %v", err)
	}

	sumCounter := func(idx uint32) uint64 {
		var vals []uint64
		if err := objs.HookCounters.Lookup(idx, &vals); err != nil {
			t.Fatalf("HookCounters.Lookup(%d): %v", idx, err)
		}
		var total uint64
		for _, v := range vals {
			total += v
		}
		return total
	}

	// 1. Verify GuardIngress allow vs deny via BPF_PROG_TEST_RUN.
	// BPF_PROG_TEST_RUN on cgroup_skb strips the 14-byte Ethernet header via
	// eth_type_trans before invoking the program on the L3 IP packet.
	ecnFrame := make([]byte, 14+64)
	binary.BigEndian.PutUint16(ecnFrame[12:14], 0x0800)
	copy(ecnFrame[14:], buildIPv4Packet(0x02)) // 64 bytes IPv4, ECN(0x02)

	ret, _, err := objs.GuardIngress.Test(ecnFrame)
	if err != nil {
		t.Fatalf("GuardIngress.Test(allow): %v", err)
	}
	if ret != 1 {
		t.Fatalf("GuardIngress(allow) = %d, want 1", ret)
	}
	cfg.DenyIngress = 1
	if err := objs.IsolateConfig.Put(uint32(0), cfg); err != nil {
		t.Fatalf("IsolateConfig.Put(denyIngress): %v", err)
	}
	ret, _, err = objs.GuardIngress.Test(ecnFrame)
	if err != nil {
		t.Fatalf("GuardIngress.Test(deny): %v", err)
	}
	if ret != 0 {
		t.Fatalf("GuardIngress(deny) = %d, want 0", ret)
	}
	cfg.DenyIngress = 0
	if err := objs.IsolateConfig.Put(uint32(0), cfg); err != nil {
		t.Fatalf("IsolateConfig.Put(reset): %v", err)
	}

	// 2. Attach all 5 hooks to a temp cgroup v2 leaf; verify SO_MARK EPERM,
	// SO_SNDBUF clamp, and live ShapeEgress pass -> ECN congestion -> EPERM drop.
	cgroupPath := mountTestCgroup(t)
	for _, att := range []struct {
		name string
		typ  ebpf.AttachType
		prog *ebpf.Program
	}{
		{"dev", ebpf.AttachCGroupDevice, objs.GuardDevice},
		{"sysctl", ebpf.AttachCGroupSysctl, objs.GuardSysctl},
		{"setsockopt", ebpf.AttachCGroupSetsockopt, objs.GuardSockOpt},
		{"egress", ebpf.AttachCGroupInetEgress, objs.ShapeEgress},
		{"ingress", ebpf.AttachCGroupInetIngress, objs.GuardIngress},
	} {
		l, err := link.AttachCgroup(link.CgroupOptions{
			Path:    cgroupPath,
			Attach:  att.typ,
			Program: att.prog,
		})
		if err != nil {
			t.Fatalf("AttachCgroup(%s): %v", att.name, err)
		}
		defer func() { _ = l.Close() }()
	}

	fd, err := syscall.Socket(syscall.AF_INET, syscall.SOCK_DGRAM, 0)
	if err != nil {
		t.Fatalf("socket(): %v", err)
	}
	defer func() { _ = syscall.Close(fd) }()

	err = syscall.SetsockoptInt(fd, unix.SOL_SOCKET, unix.SO_MARK, 42)
	if !errors.Is(err, syscall.EPERM) {
		t.Fatalf("SetsockoptInt(SO_MARK) = %v, want EPERM", err)
	}
	if got := sumCounter(counterSockOptDeny); got < 1 {
		t.Fatalf("hookCounters[sockoptDeny] = %d, want >= 1", got)
	}

	if err := syscall.SetsockoptInt(fd, unix.SOL_SOCKET, unix.SO_SNDBUF, 512*1024); err != nil {
		t.Fatalf("SetsockoptInt(SO_SNDBUF) = %v, want nil (clamped)", err)
	}
	actualBuf, err := syscall.GetsockoptInt(fd, unix.SOL_SOCKET, unix.SO_SNDBUF)
	if err != nil {
		t.Fatalf("GetsockoptInt(SO_SNDBUF): %v", err)
	}
	// Linux doubles SO_SNDBUF on setsockopt for kernel bookkeeping overhead.
	if actualBuf > 2*clampedSndBuf {
		t.Fatalf("SO_SNDBUF after clamp = %d, want <= %d", actualBuf, 2*clampedSndBuf)
	}
	if got := sumCounter(counterSockOptClamp); got < 1 {
		t.Fatalf("hookCounters[sockoptClamp] = %d, want >= 1", got)
	}

	// Send three 64-byte IPv4/UDP ECN-marked packets (20B IP + 8B UDP + 36B payload)
	// through the live cgroup_skb/egress hook so bpf_compute_data_pointers populates
	// direct packet bounds across Linux 5.15+ kernels.
	server, err := net.ListenUDP("udp4", &net.UDPAddr{IP: net.IPv4(127, 0, 0, 1)})
	if err != nil {
		t.Fatalf("ListenUDP(): %v", err)
	}
	defer func() { _ = server.Close() }()

	client, err := net.DialUDP("udp4", nil, server.LocalAddr().(*net.UDPAddr))
	if err != nil {
		t.Fatalf("DialUDP(): %v", err)
	}
	defer func() { _ = client.Close() }()

	rawConn, err := client.SyscallConn()
	if err != nil {
		t.Fatalf("SyscallConn(): %v", err)
	}
	var tosErr error
	if err := rawConn.Control(func(s uintptr) {
		tosErr = syscall.SetsockoptInt(int(s), unix.IPPROTO_IP, unix.IP_TOS, 0x02)
	}); err != nil {
		t.Fatalf("Control(): %v", err)
	}
	if tosErr != nil {
		t.Fatalf("SetsockoptInt(IP_TOS=ECT0): %v", tosErr)
	}

	payload := make([]byte, 36) // 20B IPv4 + 8B UDP + 36B = 64B skb
	if _, err := client.Write(payload); err != nil {
		t.Fatalf("live egress packet 1 (64B <= 100B): %v", err)
	}
	if got := sumCounter(counterEgressPass); got < 1 {
		t.Fatalf("hookCounters[egressPass] = %d, want >= 1", got)
	}
	if _, err := client.Write(payload); err != nil {
		t.Fatalf("live egress packet 2 (128B in soft..hard, ECN): %v", err)
	}
	if got := sumCounter(counterEgressCN); got < 1 {
		t.Fatalf("hookCounters[egressCN] = %d, want >= 1", got)
	}
	if _, err := client.Write(payload); !errors.Is(err, syscall.EPERM) {
		t.Fatalf("live egress packet 3 (192B > 180B) = %v, want EPERM", err)
	}
	if got := sumCounter(counterEgressDrop); got < 1 {
		t.Fatalf("hookCounters[egressDrop] = %d, want >= 1", got)
	}

	// 3. Verify ShapeEgress pass and drop verdicts via BPF_PROG_TEST_RUN.
	cfg.SoftLimitBytes = 300
	cfg.HardLimitBytes = 380
	if err := objs.IsolateConfig.Put(uint32(0), cfg); err != nil {
		t.Fatalf("IsolateConfig.Put(testRun): %v", err)
	}
	ret, _, err = objs.ShapeEgress.Test(ecnFrame)
	if err != nil {
		t.Fatalf("ShapeEgress.Test(pass): %v", err)
	}
	if ret != 1 {
		t.Fatalf("ShapeEgress.Test(256B <= 300B) = %d, want 1", ret)
	}
	ret, _, err = objs.ShapeEgress.Test(ecnFrame)
	if err != nil {
		t.Fatalf("ShapeEgress.Test(soft): %v", err)
	}
	// Pre-5.18 bpf_prog_test_run_skb omits bpf_compute_data_pointers for
	// CGROUP_SKB (direct ECN inspection is verified above on live egress).
	if ret != 3 && ret != 1 {
		t.Fatalf("ShapeEgress.Test(320B in soft..hard) = %d, want 3 or 1", ret)
	}
	ret, _, err = objs.ShapeEgress.Test(ecnFrame)
	if err != nil {
		t.Fatalf("ShapeEgress.Test(drop): %v", err)
	}
	if ret != 0 {
		t.Fatalf("ShapeEgress.Test(384B > 380B) = %d, want 0", ret)
	}
}

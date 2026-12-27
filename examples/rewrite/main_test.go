// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

import (
	"encoding/binary"
	"io"
	"net"
	"net/netip"
	"os"
	"path/filepath"
	"strconv"
	"strings"
	"syscall"
	"testing"
	"time"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/link"

	"ruraq.dev"
)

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
	leaf := filepath.Join(parent, "ruraq-rewrite-test")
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

func startTCPTagServer(t *testing.T, tag string) netip.AddrPort {
	t.Helper()
	ln, err := net.Listen("tcp4", "127.0.0.1:0")
	if err != nil {
		t.Fatalf("listen tcp4 %s: %v", tag, err)
	}
	t.Cleanup(func() { _ = ln.Close() })
	go func() {
		for {
			conn, err := ln.Accept()
			if err != nil {
				return
			}
			_, _ = conn.Write([]byte(tag))
			_ = conn.Close()
		}
	}()
	return netip.MustParseAddrPort(ln.Addr().String())
}

func startUDPTagServer(t *testing.T, tag string) (netip.AddrPort, <-chan string) {
	t.Helper()
	pc, err := net.ListenUDP("udp4", &net.UDPAddr{IP: net.IPv4(127, 0, 0, 1)})
	if err != nil {
		t.Fatalf("listen udp4 %s: %v", tag, err)
	}
	t.Cleanup(func() { _ = pc.Close() })
	ch := make(chan string, 4)
	go func() {
		buf := make([]byte, 64)
		for {
			n, _, err := pc.ReadFromUDP(buf)
			if err != nil {
				return
			}
			ch <- tag + ":" + string(buf[:n])
		}
	}()
	return netip.MustParseAddrPort(pc.LocalAddr().String()), ch
}

func dialTCPTag(t *testing.T, addr string) string {
	t.Helper()
	conn, err := net.DialTimeout("tcp4", addr, 2*time.Second)
	if err != nil {
		t.Fatalf("dial %s: %v", addr, err)
	}
	defer func() { _ = conn.Close() }()
	_ = conn.SetReadDeadline(time.Now().Add(2 * time.Second))
	data, err := io.ReadAll(conn)
	if err != nil {
		t.Fatalf("read from %s: %v", addr, err)
	}
	return string(data)
}

func TestLoadSpec(t *testing.T) {
	spec, err := LoadBPF()
	if err != nil {
		t.Fatalf("LoadBPF(): %v", err)
	}
	for _, name := range []string{"Connect4", "SendMsg4", "Bind4"} {
		if spec.Programs[name] == nil {
			t.Fatalf("spec missing program %q", name)
		}
	}
	for _, name := range []string{"generations", "activeGen", "serviceReplicas", "bindAllowlist", "rrCounter"} {
		if spec.Maps[name] == nil {
			t.Fatalf("spec missing map %q", name)
		}
	}
	inner := spec.Maps["generations"].InnerMap
	if inner == nil {
		t.Fatal("generations missing InnerMap spec")
	}
	if got, want := int(inner.KeySize), binary.Size(VIPSlot{}); got != want {
		t.Fatalf("generations.InnerMap.KeySize = %d, want %d", got, want)
	}
	if got, want := int(inner.ValueSize), binary.Size(Backend{}); got != want {
		t.Fatalf("generations.InnerMap.ValueSize = %d, want %d", got, want)
	}
	if got, want := int(spec.Maps["serviceReplicas"].KeySize), binary.Size(VIPKey{}); got != want {
		t.Fatalf("serviceReplicas.KeySize = %d, want %d", got, want)
	}
}

func TestRewrite(t *testing.T) {
	t.Run("go", func(t *testing.T) {
		oldGens := generations
		oldActive := activeGen
		oldReplicas := serviceReplicas
		oldAllow := bindAllowlist
		oldRR := rrCounter
		defer func() {
			generations = oldGens
			activeGen = oldActive
			serviceReplicas = oldReplicas
			bindAllowlist = oldAllow
			rrCounter = oldRR
		}()

		vip := netip.MustParseAddrPort("10.96.0.10:8080")
		vipIP := vip.Addr().As4()
		blue0 := netip.MustParseAddrPort("10.0.1.1:9001")
		blue1 := netip.MustParseAddrPort("10.0.1.2:9002")
		green0 := netip.MustParseAddrPort("10.0.2.1:9101")

		generations[0] = map[VIPSlot]Backend{
			{IPv4: vipIP, Port: vip.Port(), Slot: 0}: {IPv4: blue0.Addr().As4(), Port: blue0.Port()},
			{IPv4: vipIP, Port: vip.Port(), Slot: 1}: {IPv4: blue1.Addr().As4(), Port: blue1.Port()},
		}
		generations[1] = map[VIPSlot]Backend{
			{IPv4: vipIP, Port: vip.Port(), Slot: 0}: {IPv4: green0.Addr().As4(), Port: green0.Port()},
			{IPv4: vipIP, Port: vip.Port(), Slot: 1}: {IPv4: green0.Addr().As4(), Port: green0.Port()},
		}
		serviceReplicas = map[VIPKey]uint32{
			{IPv4: vipIP, Port: vip.Port()}: 2,
		}
		activeGen[0] = 0
		rrCounter[0] = 0
		bindAllowlist = map[uint16]uint8{443: 1}

		// 1. Round-robin across Blue generation replicas on Connect4 and SendMsg4.
		var sa ruraq.SockAddr
		_ = sa.SetAddrPort(vip)
		if !Connect4(&sa) || sa.AddrPort() != blue0 {
			t.Fatalf("Connect4(blue slot 0) = %v, want %v", sa.AddrPort(), blue0)
		}
		_ = sa.SetAddrPort(vip)
		if !SendMsg4(&sa) || sa.AddrPort() != blue1 {
			t.Fatalf("SendMsg4(blue slot 1) = %v, want %v", sa.AddrPort(), blue1)
		}

		// 2. Atomic flip to Green generation.
		activeGen[0] = 1
		_ = sa.SetAddrPort(vip)
		if !Connect4(&sa) || sa.AddrPort() != green0 {
			t.Fatalf("Connect4(green) = %v, want %v", sa.AddrPort(), green0)
		}

		// 3. Bind4 allows privileged allowlisted port without modifying address.
		bindEP := netip.MustParseAddrPort("127.0.0.1:443")
		_ = sa.SetAddrPort(bindEP)
		if !Bind4(&sa) || sa.AddrPort() != bindEP {
			t.Fatalf("Bind4(443) failed or mutated address: %v", sa.AddrPort())
		}
	})

	if os.Geteuid() != 0 {
		t.Skip("requires root")
	}

	spec, err := LoadBPF()
	if err != nil {
		t.Fatalf("LoadBPF(): %v", err)
	}
	var objs BPFObjects
	if err := LoadBPFObjects(&objs, nil); err != nil {
		t.Fatalf("LoadBPFObjects(): %v", err)
	}
	defer func() { _ = objs.Close() }()

	cgroupPath := mountTestCgroup(t)
	connLink, err := link.AttachCgroup(link.CgroupOptions{
		Path:    cgroupPath,
		Attach:  ebpf.AttachCGroupInet4Connect,
		Program: objs.Connect4,
	})
	if err != nil {
		t.Fatalf("AttachCgroup(connect4): %v", err)
	}
	defer func() { _ = connLink.Close() }()

	sendLink, err := link.AttachCgroup(link.CgroupOptions{
		Path:    cgroupPath,
		Attach:  ebpf.AttachCGroupUDP4Sendmsg,
		Program: objs.SendMsg4,
	})
	if err != nil {
		t.Fatalf("AttachCgroup(sendmsg4): %v", err)
	}
	defer func() { _ = sendLink.Close() }()

	bindLink, err := link.AttachCgroup(link.CgroupOptions{
		Path:    cgroupPath,
		Attach:  ebpf.AttachCGroupInet4Bind,
		Program: objs.Bind4,
	})
	if err != nil {
		t.Fatalf("AttachCgroup(bind4): %v", err)
	}
	defer func() { _ = bindLink.Close() }()

	if err := objs.BindAllowlist.Put(uint16(443), uint8(1)); err != nil {
		t.Fatalf("BindAllowlist.Put(443): %v", err)
	}

	tcpVIP := netip.MustParseAddrPort("127.0.0.2:8080")
	udpVIP := netip.MustParseAddrPort("127.0.0.2:8081")

	blueTCP0 := startTCPTagServer(t, "blue-tcp-0")
	blueTCP1 := startTCPTagServer(t, "blue-tcp-1")
	greenTCP := startTCPTagServer(t, "green-tcp")

	blueUDP, blueUDPCh := startUDPTagServer(t, "blue-udp")
	greenUDP, greenUDPCh := startUDPTagServer(t, "green-udp")

	// Stage both Blue (slot 0) and Green (slot 1) inner maps into Generations.
	innerSpec := spec.Maps["generations"].InnerMap
	blueMap, err := installGeneration(objs.Generations, innerSpec, 0, tcpVIP, []netip.AddrPort{blueTCP0, blueTCP1})
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = blueMap.Close() }()
	if err := blueMap.Put(VIPSlot{IPv4: udpVIP.Addr().As4(), Port: udpVIP.Port(), Slot: 0}, Backend{IPv4: blueUDP.Addr().As4(), Port: blueUDP.Port()}); err != nil {
		t.Fatalf("blueMap.Put(udp): %v", err)
	}

	greenMap, err := installGeneration(objs.Generations, innerSpec, 1, tcpVIP, []netip.AddrPort{greenTCP, greenTCP})
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = greenMap.Close() }()
	if err := greenMap.Put(VIPSlot{IPv4: udpVIP.Addr().As4(), Port: udpVIP.Port(), Slot: 0}, Backend{IPv4: greenUDP.Addr().As4(), Port: greenUDP.Port()}); err != nil {
		t.Fatalf("greenMap.Put(udp): %v", err)
	}

	if err := objs.ServiceReplicas.Put(VIPKey{IPv4: tcpVIP.Addr().As4(), Port: tcpVIP.Port()}, uint32(2)); err != nil {
		t.Fatalf("ServiceReplicas.Put(tcp): %v", err)
	}
	if err := objs.ServiceReplicas.Put(VIPKey{IPv4: udpVIP.Addr().As4(), Port: udpVIP.Port()}, uint32(1)); err != nil {
		t.Fatalf("ServiceReplicas.Put(udp): %v", err)
	}
	if err := objs.ActiveGen.Put(uint32(0), uint32(0)); err != nil {
		t.Fatalf("ActiveGen.Put(0): %v", err)
	}

	// Verify Blue TCP round-robin and Blue UDP sendmsg rewrite.
	seenBlue := map[string]bool{}
	for range 4 {
		seenBlue[dialTCPTag(t, tcpVIP.String())] = true
	}
	if !seenBlue["blue-tcp-0"] && !seenBlue["blue-tcp-1"] {
		t.Fatalf("Blue TCP saw %v, want blue-tcp-0/blue-tcp-1", seenBlue)
	}

	udpSender, err := net.ListenUDP("udp4", &net.UDPAddr{IP: net.IPv4(127, 0, 0, 1)})
	if err != nil {
		t.Fatalf("ListenUDP sender: %v", err)
	}
	defer func() { _ = udpSender.Close() }()

	if _, err := udpSender.WriteToUDP([]byte("ping"), net.UDPAddrFromAddrPort(udpVIP)); err != nil {
		t.Fatalf("WriteToUDP(blue): %v", err)
	}
	select {
	case msg := <-blueUDPCh:
		if msg != "blue-udp:ping" {
			t.Fatalf("Blue UDP = %q, want blue-udp:ping", msg)
		}
	case <-time.After(2 * time.Second):
		t.Fatal("timed out waiting for Blue UDP packet")
	}

	// Atomic Blue -> Green generation flip without reloading BPF programs.
	if err := objs.ActiveGen.Put(uint32(0), uint32(1)); err != nil {
		t.Fatalf("ActiveGen.Put(1): %v", err)
	}

	if got := dialTCPTag(t, tcpVIP.String()); got != "green-tcp" {
		t.Fatalf("post-flip TCP = %q, want green-tcp", got)
	}
	if _, err := udpSender.WriteToUDP([]byte("pong"), net.UDPAddrFromAddrPort(udpVIP)); err != nil {
		t.Fatalf("WriteToUDP(green): %v", err)
	}
	select {
	case msg := <-greenUDPCh:
		if msg != "green-udp:pong" {
			t.Fatalf("Green UDP = %q, want green-udp:pong", msg)
		}
	case <-time.After(2 * time.Second):
		t.Fatal("timed out waiting for Green UDP packet")
	}
}

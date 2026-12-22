// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

import (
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

func startTagServer(t *testing.T, tag string) netip.AddrPort {
	t.Helper()
	ln, err := net.Listen("tcp4", "127.0.0.1:0")
	if err != nil {
		t.Fatalf("listen %s: %v", tag, err)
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

func dialTag(t *testing.T, addr string) string {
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
	for _, name := range []string{"Connect4", "TrackEstablished"} {
		if spec.Programs[name] == nil {
			t.Fatalf("spec missing program %q", name)
		}
	}
	for _, name := range []string{"routes", "lastLocalPort"} {
		if spec.Maps[name] == nil {
			t.Fatalf("spec missing map %q", name)
		}
	}
}

func TestKernel_Rewrite(t *testing.T) {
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

	sockLink, err := link.AttachCgroup(link.CgroupOptions{
		Path:    cgroupPath,
		Attach:  ebpf.AttachCGroupSockOps,
		Program: objs.TrackEstablished,
	})
	if err != nil {
		t.Fatalf("AttachCgroup(sockops): %v", err)
	}
	defer func() { _ = sockLink.Close() }()

	backendA := startTagServer(t, "backend-A")
	backendB := startTagServer(t, "backend-B")
	const servicePort uint16 = 8080

	innerA, err := installRouteTable(objs.Routes, spec.Maps["routes"].InnerMap, servicePort, backendA)
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = innerA.Close() }()

	if got := dialTag(t, "127.0.0.2:8080"); got != "backend-A" {
		t.Fatalf("first dial = %q, want backend-A", got)
	}
	var port uint32
	if err := objs.LastLocalPort.Lookup(uint32(0), &port); err != nil || port == 0 {
		t.Fatalf("LastLocalPort = %d (err=%v), want nonzero ephemeral port", port, err)
	}

	// Atomic blue/green swap to backendB without reloading BPF programs.
	innerB, err := installRouteTable(objs.Routes, spec.Maps["routes"].InnerMap, servicePort, backendB)
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = innerB.Close() }()

	if got := dialTag(t, "127.0.0.2:8080"); got != "backend-B" {
		t.Fatalf("post-swap dial = %q, want backend-B", got)
	}
}

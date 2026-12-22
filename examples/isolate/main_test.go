// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

import (
	"encoding/binary"
	"errors"
	"os"
	"path/filepath"
	"strconv"
	"strings"
	"syscall"
	"testing"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/link"
)

func buildIPv4Packet() []byte {
	pkt := make([]byte, 64)
	pkt[0] = 0x45 // IPv4, IHL 5
	binary.BigEndian.PutUint16(pkt[2:4], uint16(len(pkt)))
	pkt[9] = 17 // UDP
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
	for _, name := range []string{"GuardDevice", "GuardSysctl", "GuardSockOpt", "GuardIngress"} {
		if spec.Programs[name] == nil {
			t.Fatalf("spec missing program %q", name)
		}
	}
	for _, name := range []string{"policyFlags", "denyCounts"} {
		if spec.Maps[name] == nil {
			t.Fatalf("spec missing map %q", name)
		}
	}
}

func TestKernel_Isolate(t *testing.T) {
	if os.Geteuid() != 0 {
		t.Skip("requires root")
	}

	var objs BPFObjects
	if err := LoadBPFObjects(&objs, nil); err != nil {
		t.Fatalf("LoadBPFObjects(): %v", err)
	}
	defer func() { _ = objs.Close() }()

	// 1. Test CgroupSKB allow vs deny via BPF_PROG_TEST_RUN.
	frame := buildIPv4Packet()
	ret, _, err := objs.GuardIngress.Test(frame)
	if err != nil {
		t.Fatalf("GuardIngress.Test(allow): %v", err)
	}
	if ret != 1 {
		t.Fatalf("GuardIngress(allow) = %d, want 1", ret)
	}

	if err := objs.PolicyFlags.Put(policyDenyIngress, uint8(1)); err != nil {
		t.Fatalf("PolicyFlags.Put(denyIngress): %v", err)
	}
	ret, _, err = objs.GuardIngress.Test(frame)
	if err != nil {
		t.Fatalf("GuardIngress.Test(deny): %v", err)
	}
	if ret != 0 {
		t.Fatalf("GuardIngress(deny) = %d, want 0", ret)
	}

	sumCounter := func(idx uint32) uint64 {
		var vals []uint64
		if err := objs.DenyCounts.Lookup(idx, &vals); err != nil {
			t.Fatalf("DenyCounts.Lookup(%d): %v", idx, err)
		}
		var total uint64
		for _, v := range vals {
			total += v
		}
		return total
	}
	if got := sumCounter(policyDenyIngress); got != 1 {
		t.Fatalf("denyCounts[ingress] = %d, want 1", got)
	}

	// 2. Attach all 4 hooks to a temporary cgroup v2 leaf and verify setsockopt denial.
	cgroupPath := mountTestCgroup(t)
	for _, att := range []struct {
		name string
		typ  ebpf.AttachType
		prog *ebpf.Program
	}{
		{"dev", ebpf.AttachCGroupDevice, objs.GuardDevice},
		{"sysctl", ebpf.AttachCGroupSysctl, objs.GuardSysctl},
		{"setsockopt", ebpf.AttachCGroupSetsockopt, objs.GuardSockOpt},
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

	if err := objs.PolicyFlags.Put(policyDenySockOpt, uint8(1)); err != nil {
		t.Fatalf("PolicyFlags.Put(denySockOpt): %v", err)
	}
	fd, err := syscall.Socket(syscall.AF_INET, syscall.SOCK_DGRAM, 0)
	if err != nil {
		t.Fatalf("socket(): %v", err)
	}
	defer func() { _ = syscall.Close(fd) }()

	err = syscall.SetsockoptInt(fd, syscall.SOL_SOCKET, syscall.SO_REUSEADDR, 1)
	if !errors.Is(err, syscall.EPERM) {
		t.Fatalf("SetsockoptInt() = %v, want EPERM", err)
	}
	if got := sumCounter(policyDenySockOpt); got < 1 {
		t.Fatalf("denyCounts[sockopt] = %d, want >= 1", got)
	}
}

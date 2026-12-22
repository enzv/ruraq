// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

import (
	"os"
	"strings"
	"testing"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/link"
)

func bpfLSMAvailable() bool {
	data, err := os.ReadFile("/sys/kernel/security/lsm")
	if err != nil {
		return false
	}
	for _, entry := range strings.Split(strings.TrimSpace(string(data)), ",") {
		if entry == "bpf" {
			return true
		}
	}
	return false
}

func TestLoadSpec(t *testing.T) {
	spec, err := LoadBPF()
	if err != nil {
		t.Fatalf("LoadBPF(): %v", err)
	}
	for _, name := range []string{"MarkTask", "GuardMmap"} {
		if spec.Programs[name] == nil {
			t.Fatalf("spec missing program %q", name)
		}
	}
	for _, name := range []string{"taskPolicy", "denies"} {
		if spec.Maps[name] == nil {
			t.Fatalf("spec missing map %q", name)
		}
	}
}

func TestKernel_Enforce(t *testing.T) {
	if os.Geteuid() != 0 {
		t.Skip("requires root")
	}

	if bpfLSMAvailable() {
		var objs BPFObjects
		if err := LoadBPFObjects(&objs, nil); err != nil {
			t.Fatalf("LoadBPFObjects(): %v", err)
		}
		defer func() { _ = objs.Close() }()

		tpLink, err := link.AttachRawTracepoint(link.RawTracepointOptions{
			Name:    "sys_enter",
			Program: objs.MarkTask,
		})
		if err != nil {
			t.Fatalf("AttachRawTracepoint(MarkTask): %v", err)
		}
		defer func() { _ = tpLink.Close() }()

		lsmLink, err := link.AttachLSM(link.LSMOptions{Program: objs.GuardMmap})
		if err != nil {
			t.Fatalf("AttachLSM(GuardMmap): %v", err)
		}
		defer func() { _ = lsmLink.Close() }()
		return
	}

	// Kernels without CONFIG_LSM=bpf still verify MarkTask + TaskStorage.
	spec, err := LoadBPF()
	if err != nil {
		t.Fatalf("LoadBPF(): %v", err)
	}
	delete(spec.Programs, "GuardMmap")
	coll, err := ebpf.NewCollection(spec)
	if err != nil {
		t.Fatalf("ebpf.NewCollection(MarkTask): %v", err)
	}
	defer coll.Close()

	tpLink, err := link.AttachRawTracepoint(link.RawTracepointOptions{
		Name:    "sys_enter",
		Program: coll.Programs["MarkTask"],
	})
	if err != nil {
		t.Fatalf("AttachRawTracepoint(MarkTask): %v", err)
	}
	defer func() { _ = tpLink.Close() }()
}

// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

import (
	"os"
	"testing"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/btf"
	"github.com/cilium/ebpf/link"

	"ruraq.dev"
	"ruraq.dev/examples/extend/plugin"
)

func kernelHasSecuritySocketCreate() bool {
	spec, err := btf.LoadKernelSpec()
	if err != nil {
		return false
	}
	var fn *btf.Func
	return spec.TypeByName("security_socket_create", &fn) == nil
}

func TestLoadSpec(t *testing.T) {
	baseSpec, err := LoadBPF()
	if err != nil {
		t.Fatalf("LoadBPF(): %v", err)
	}
	for _, name := range []string{"Classify", "OverrideKernelReturn"} {
		if baseSpec.Programs[name] == nil {
			t.Fatalf("base spec missing program %q", name)
		}
	}
	extSpec, err := plugin.LoadBPF()
	if err != nil {
		t.Fatalf("plugin.LoadBPF(): %v", err)
	}
	prog := extSpec.Programs["AllowAll"]
	if prog == nil || prog.SectionName != "freplace/policy_verdict" {
		t.Fatalf("plugin AllowAll = %+v, want section freplace/policy_verdict", prog)
	}
}

func TestKernel_Extend(t *testing.T) {
	if os.Geteuid() != 0 {
		t.Skip("requires root")
	}

	baseSpec, err := LoadBPF()
	if err != nil {
		t.Fatalf("LoadBPF(): %v", err)
	}
	// Load Classify independently so fmod_ret target availability never blocks freplace testing.
	classifyProg, err := ebpf.NewProgram(baseSpec.Programs["Classify"])
	if err != nil {
		t.Fatalf("load Classify: %v", err)
	}
	defer func() { _ = classifyProg.Close() }()

	frame := make([]byte, 64)

	// Phase 1: base PolicyVerdict(0) returns XDPDrop.
	ret, _, err := classifyProg.Test(frame)
	if err != nil {
		t.Fatalf("Classify.Test(before freplace): %v", err)
	}
	if ruraq.XDPAction(ret) != ruraq.XDPDrop {
		t.Fatalf("before freplace: got %d, want XDPDrop (%d)", ret, ruraq.XDPDrop)
	}

	// Phase 2: attach freplace plugin; live Classify now returns XDPPass.
	extSpec, err := plugin.LoadBPF()
	if err != nil {
		t.Fatalf("plugin.LoadBPF(): %v", err)
	}
	extSpec.Programs["AllowAll"].AttachTarget = classifyProg
	extSpec.Programs["AllowAll"].AttachTo = "policy_verdict"

	var ext plugin.BPFObjects
	if err := extSpec.LoadAndAssign(&ext, nil); err != nil {
		t.Fatalf("load plugin objects: %v", err)
	}
	defer func() { _ = ext.Close() }()

	freplaceLink, err := link.AttachFreplace(classifyProg, "policy_verdict", ext.AllowAll)
	if err != nil {
		t.Fatalf("AttachFreplace: %v", err)
	}

	ret, _, err = classifyProg.Test(frame)
	if err != nil {
		_ = freplaceLink.Close()
		t.Fatalf("Classify.Test(with freplace): %v", err)
	}
	if ruraq.XDPAction(ret) != ruraq.XDPPass {
		_ = freplaceLink.Close()
		t.Fatalf("with freplace: got %d, want XDPPass (%d)", ret, ruraq.XDPPass)
	}

	// Phase 3: close freplace link; Classify reverts to XDPDrop.
	if err := freplaceLink.Close(); err != nil {
		t.Fatalf("freplaceLink.Close(): %v", err)
	}
	ret, _, err = classifyProg.Test(frame)
	if err != nil {
		t.Fatalf("Classify.Test(after revert): %v", err)
	}
	if ruraq.XDPAction(ret) != ruraq.XDPDrop {
		t.Fatalf("after revert: got %d, want XDPDrop (%d)", ret, ruraq.XDPDrop)
	}

	// Phase 4: verify fmod_ret/security_socket_create when exported by the kernel.
	if kernelHasSecuritySocketCreate() {
		modRetProg, err := ebpf.NewProgram(baseSpec.Programs["OverrideKernelReturn"])
		if err != nil {
			t.Fatalf("load OverrideKernelReturn: %v", err)
		}
		defer func() { _ = modRetProg.Close() }()

		trLink, err := link.AttachTracing(link.TracingOptions{Program: modRetProg})
		if err != nil {
			t.Fatalf("AttachTracing(fmod_ret): %v", err)
		}
		defer func() { _ = trLink.Close() }()
	}
}

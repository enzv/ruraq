// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package isa

import (
	"cmp"
	"fmt"
	"maps"
	"slices"
	"strings"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/asm"
	"github.com/cilium/ebpf/btf"

	"ruraq.dev/internal/diag"
)

const (
	CapBTF        = "btf"
	CapHelperCall = "helper"
	CapKfunc      = "kfunc"
	CapCallback   = "callback"
	CapLock       = "lock"
	CapMap        = "map"

	capRules = "kfunc:bpf_wq_:callback:workqueue kfunc:bpf_wq_:btf:bpf_wq kfunc:bpf_iter_num_:btf:bpf_iter_num kfunc:spin_lock:btf:bpf_spin_lock :spin_lock:lock:bpf_spin_lock helper:SpinLock:lock:bpf_spin_lock"
)

type Capability struct {
	AttachType *ebpf.AttachType `json:"attachType,omitempty"`
	AttachTo   string           `json:"attachTo,omitempty"`
	Flags      uint32           `json:"flags"`
}
type Requirement struct {
	Kind   string `json:"kind"`
	Name   string `json:"name"`
	Reason string `json:"reason"`
}
type CapabilityError struct {
	Requirement Requirement
	Detail      string
}
type VerifyResult struct {
	Requirements []Requirement

	Entry, ProgramType, Mode string
}

func (e *CapabilityError) Error() string {
	if e == nil {
		return "ruraq: capability error"
	}
	return fmt.Sprintf("ruraq: missing %s %q: %s", e.Requirement.Kind, e.Requirement.Name, e.Detail)
}

func VerifyObject(obj []byte, en string, kb *btf.Spec) (*VerifyResult, error) {
	if len(obj) == 0 || strings.TrimSpace(en) == "" {
		return nil, diag.Errorf("%s", sel(len(obj) == 0, "non-empty ELF", "entry name"))
	}
	sp, err := loadSpec(obj)
	if err != nil {
		return nil, diag.Wrap("parse ELF", err)
	}
	p := sp.Programs[en]
	if p == nil {
		return nil, diag.Errorf("entry %q is absent from the ELF", en)
	}
	if p.Type == 0 {
		return nil, diag.Errorf("entry %q has invalid program type", en)
	}
	rq, pt := RequirementsForProgram(p, sp.Maps), map[ebpf.ProgramType]string{1: "socket", 3: "tc", 4: "action", 27: "struct_ops"}[p.Type]
	if pt == "" {
		pt = strings.ToLower(p.Type.String())
	}
	if kb != nil {
		for _, r := range rq {
			if r.Kind == CapBTF && r.Name != "vmlinux" || r.Kind == CapKfunc {
				if _, e := kb.AnyTypeByName(r.Name); e != nil {
					return nil, &CapabilityError{r, e.Error()}
				}
			}
		}
		return &VerifyResult{rq, en, pt, "btf"}, nil
	}
	c, err := ebpf.NewCollectionWithOptions(IsolateSingleProgramSpec(sp, en), ebpf.CollectionOptions{})
	if err != nil {
		return nil, diag.Wrap("verify load", err)
	}
	c.Close()
	return &VerifyResult{rq, en, pt, "kernel"}, nil
}

func IsolateSingleProgramSpec(sp *ebpf.CollectionSpec, en string) *ebpf.CollectionSpec {
	iso := sp.Copy()
	maps.DeleteFunc(iso.Programs, func(k string, _ *ebpf.ProgramSpec) bool { return k != en })
	for _, m := range iso.Maps {
		if m != nil {
			m.Pinning = 0
		}
	}
	return iso
}

func RequirementsForProgram(p *ebpf.ProgramSpec, ms map[string]*ebpf.MapSpec) []Requirement {
	if p == nil {
		return nil
	}
	rq := map[string]Requirement{}
	add := func(k, n, r string) {
		rq[k+":"+n] = Requirement{k, n, r}
		for c := range strings.FieldsSeq(capRules) {
			if f := strings.Split(c, ":"); (f[0] == "" || k == f[0]) && strings.Contains(n, f[1]) {
				rq[f[2]+":"+f[3]] = Requirement{f[2], f[3], f[1]}
			}
		}
	}
	if r := StructOpsAttachmentRoot(p); r != "" {
		add(CapBTF, r, "struct_ops")
	}
	for _, in := range p.Instructions {
		if btf.CORERelocationMetadata(&in) != nil {
			add(CapBTF, "vmlinux", "CO-RE")
		}
		if in.IsBuiltinCall() {
			add(CapHelperCall, asm.BuiltinFunc(in.Constant).String(), "helper")
		}
		if n := in.Reference(); in.IsKfuncCall() && n != "" {
			add(CapKfunc, n, "kfunc")
		}
	}
	for _, m := range ms {
		if m != nil {
			add(CapMap, m.Type.String(), "map")
		}
	}
	return slices.SortedFunc(maps.Values(rq), func(a, b Requirement) int {
		return cmp.Or(cmp.Compare(a.Kind, b.Kind), cmp.Compare(a.Name, b.Name))
	})
}

func StructOpsAttachmentRoot(p *ebpf.ProgramSpec) string {
	if p != nil && p.Type == ebpf.StructOps {
		if r, m, _ := strings.Cut(p.AttachTo, ":"); m != "" {
			return r
		}
	}
	return ""
}

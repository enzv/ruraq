// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package isa

import (
	"bytes"
	"errors"
	"fmt"
	"sort"
	"strings"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/asm"
	"github.com/cilium/ebpf/btf"
	"github.com/cilium/ebpf/features"
	"golang.org/x/sys/unix"
	"ruraq.dev/internal/diag"
)

// Requirement kinds reported by RequirementsForProgram and validated by VerifyObject.
const (
	CapBTF        = "btf"
	CapHelperCall = "helper"
	CapKfunc      = "kfunc"
	CapCallback   = "callback"
	CapLock       = "lock"
	CapMap        = "map"
)

// Capability identifies the attachment and load flags of an ELF program.
// An explicit attach type of zero denotes BPF_CGROUP_INET_INGRESS. A nil attach
// type denotes an absent attach type.
type Capability struct {
	AttachType *ebpf.AttachType `json:"attachType,omitempty"`
	AttachTo   string           `json:"attachTo,omitempty"`
	Flags      uint32           `json:"flags"`
}

// Requirement describes one kernel capability needed by emitted bytecode.
type Requirement struct {
	Kind   string `json:"kind"`
	Name   string `json:"name"`
	Reason string `json:"reason"`
}

// CapabilityError identifies a required kernel capability that is missing.
type CapabilityError struct {
	Requirement Requirement
	Detail      string
}

func (err *CapabilityError) Error() string {
	if err == nil {
		return "ruraq: target capability error"
	}
	return fmt.Sprintf("ruraq: target does not satisfy %s %q: %s", err.Requirement.Kind, err.Requirement.Name, err.Detail)
}

// VerifyResult reports the outcome of VerifyObject against either the running
// kernel ("kernel") or an explicit reference *btf.Spec ("btf").
type VerifyResult struct {
	Entry        string
	ProgramType  string
	Mode         string
	Requirements []Requirement
}

// VerifyObject verifies one ELF entry against the running kernel (kernelBTF == nil)
// or validates its BTF and kfunc requirements offline against an explicit *btf.Spec.
func VerifyObject(object []byte, entry string, kernelBTF *btf.Spec) (*VerifyResult, error) {
	if len(object) == 0 {
		return nil, diag.Errorf("ruraq: verify requires a non-empty ELF object")
	}
	if strings.TrimSpace(entry) == "" {
		return nil, diag.Errorf("ruraq: verify requires an entry name")
	}

	spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		return nil, diag.Wrap("ruraq: verify parse ELF", err)
	}
	program := spec.Programs[entry]
	if program == nil {
		return nil, diag.Errorf("ruraq: verify entry %q is absent from the ELF", entry)
	}
	if program.Type == ebpf.UnspecifiedProgram {
		return nil, diag.Errorf("ruraq: verify entry %q has no BPF program type", entry)
	}

	reqs := RequirementsForProgram(program, spec.Maps)

	if kernelBTF != nil {
		if err := validateRequirementsAgainstBTF(program, reqs, kernelBTF); err != nil {
			return nil, err
		}
		return &VerifyResult{
			Entry:        entry,
			ProgramType:  programTypeName(program.Type),
			Mode:         "btf",
			Requirements: reqs,
		}, nil
	}

	if err := probeHostFeatures(program, spec.Maps); err != nil {
		return nil, err
	}
	probeSpec := IsolateSingleProgramSpec(spec, entry)
	coll, err := ebpf.NewCollectionWithOptions(probeSpec, ebpf.CollectionOptions{})
	if err != nil {
		return nil, diag.Wrap("ruraq: verify load program", err)
	}
	coll.Close()

	return &VerifyResult{
		Entry:        entry,
		ProgramType:  programTypeName(program.Type),
		Mode:         "kernel",
		Requirements: reqs,
	}, nil
}

func probeHostFeatures(program *ebpf.ProgramSpec, maps map[string]*ebpf.MapSpec) error {
	if err := features.HaveProgramType(program.Type); err != nil {
		if errors.Is(err, unix.EPERM) {
			return err
		}
		return diag.Wrap("ruraq: host kernel lacks program type "+programTypeName(program.Type), err)
	}
	for _, m := range maps {
		if m == nil {
			continue
		}
		if err := features.HaveMapType(m.Type); err != nil {
			if errors.Is(err, unix.EPERM) {
				return err
			}
			return diag.Wrap("ruraq: host kernel lacks map type "+m.Type.String(), err)
		}
	}
	seen := make(map[asm.BuiltinFunc]struct{})
	for _, inst := range program.Instructions {
		if !inst.IsBuiltinCall() {
			continue
		}
		fn := asm.BuiltinFunc(inst.Constant)
		if _, ok := seen[fn]; ok {
			continue
		}
		seen[fn] = struct{}{}
		if err := features.HaveProgramHelper(program.Type, fn); err != nil {
			if errors.Is(err, unix.EPERM) {
				return err
			}
			return diag.Wrap("ruraq: host kernel lacks helper "+fn.String()+" for "+programTypeName(program.Type), err)
		}
	}
	return nil
}

func validateRequirementsAgainstBTF(program *ebpf.ProgramSpec, reqs []Requirement, kernelBTF *btf.Spec) error {
	for _, req := range reqs {
		switch req.Kind {
		case CapBTF:
			if req.Name == "vmlinux" {
				continue
			}
			if _, err := kernelBTF.AnyTypeByName(req.Name); err != nil {
				return &CapabilityError{
					Requirement: req,
					Detail:      fmt.Sprintf("BTF type %q not found in reference kernel BTF: %v", req.Name, err),
				}
			}
		case CapKfunc:
			var fn *btf.Func
			if err := kernelBTF.TypeByName(req.Name, &fn); err != nil {
				return &CapabilityError{
					Requirement: req,
					Detail:      fmt.Sprintf("kfunc %q not found in reference kernel BTF: %v", req.Name, err),
				}
			}
		}
	}
	if root := StructOpsAttachmentRoot(program); root != "" {
		var st *btf.Struct
		if err := kernelBTF.TypeByName(root, &st); err != nil {
			return &CapabilityError{
				Requirement: Requirement{Kind: CapBTF, Name: root, Reason: "struct_ops target type"},
				Detail:      fmt.Sprintf("struct_ops type %q not found in reference kernel BTF: %v", root, err),
			}
		}
	}
	return nil
}

// IsolateSingleProgramSpec returns a copy of spec containing only entry and
// with map pinning disabled for isolated verification.
func IsolateSingleProgramSpec(spec *ebpf.CollectionSpec, entry string) *ebpf.CollectionSpec {
	isolated := spec.Copy()
	for name := range isolated.Programs {
		if name != entry {
			delete(isolated.Programs, name)
		}
	}
	for _, m := range isolated.Maps {
		if m != nil {
			m.Pinning = ebpf.PinNone
		}
	}
	return isolated
}

// RequirementsForProgram extracts helper, kfunc, and map requirements from
// the exact program specification and collection map set.
func RequirementsForProgram(program *ebpf.ProgramSpec, maps map[string]*ebpf.MapSpec) []Requirement {
	if program == nil {
		return nil
	}
	requirements := make(map[string]Requirement)
	if root := StructOpsAttachmentRoot(program); root != "" {
		requirements[CapBTF+":"+root] = Requirement{Kind: CapBTF, Name: root, Reason: "emitted operations callback requires its registered target type"}
	}
	for _, instruction := range program.Instructions {
		if btf.CORERelocationMetadata(&instruction) != nil {
			requirements[CapBTF+":vmlinux"] = Requirement{Kind: CapBTF, Name: "vmlinux", Reason: "CO-RE relocation in emitted instructions"}
		}
		if instruction.IsBuiltinCall() {
			name := asm.BuiltinFunc(instruction.Constant).String()
			requirements[CapHelperCall+":"+name] = Requirement{Kind: CapHelperCall, Name: name, Reason: "BPF helper call in emitted instructions"}
		}
		if instruction.IsKfuncCall() && instruction.Reference() != "" {
			name := instruction.Reference()
			requirements[CapKfunc+":"+name] = Requirement{Kind: CapKfunc, Name: name, Reason: "BPF kfunc call in emitted instructions"}
		}
	}
	for _, requirement := range requirements {
		if requirement.Kind == CapKfunc && (strings.HasPrefix(requirement.Name, "bpf_wq_") || requirement.Name == "bpf_wq_start") {
			requirements[CapCallback+":workqueue"] = Requirement{Kind: CapCallback, Name: "workqueue", Reason: "emitted BPF workqueue callback operation"}
			requirements[CapBTF+":bpf_wq"] = Requirement{Kind: CapBTF, Name: "bpf_wq", Reason: "workqueue value requires target BTF type metadata"}
		}
		if requirement.Kind == CapKfunc && strings.HasPrefix(requirement.Name, "bpf_iter_num_") {
			requirements[CapBTF+":bpf_iter_num"] = Requirement{Kind: CapBTF, Name: "bpf_iter_num", Reason: "open-coded numeric iterator requires target BTF type metadata"}
		}
		if requirement.Kind == CapKfunc && strings.Contains(requirement.Name, "spin_lock") {
			requirements[CapLock+":bpf_spin_lock"] = Requirement{Kind: CapLock, Name: "bpf_spin_lock", Reason: "emitted BPF spin-lock operation"}
			requirements[CapBTF+":bpf_spin_lock"] = Requirement{Kind: CapBTF, Name: "bpf_spin_lock", Reason: "lock field requires target BTF type metadata"}
		}
		if requirement.Kind == CapHelperCall && (strings.Contains(requirement.Name, "SpinLock") || strings.Contains(requirement.Name, "spin_lock")) {
			requirements[CapLock+":bpf_spin_lock"] = Requirement{Kind: CapLock, Name: "bpf_spin_lock", Reason: "emitted BPF spin-lock helper operation"}
		}
	}
	for _, spec := range maps {
		if spec == nil {
			continue
		}
		mapType := spec.Type.String()
		requirements[CapMap+":"+mapType] = Requirement{Kind: CapMap, Name: mapType, Reason: "map referenced by the compiled collection"}
	}
	result := make([]Requirement, 0, len(requirements))
	for _, requirement := range requirements {
		result = append(result, requirement)
	}
	sort.Slice(result, func(i, j int) bool {
		if result[i].Kind != result[j].Kind {
			return result[i].Kind < result[j].Kind
		}
		return result[i].Name < result[j].Name
	})
	return result
}

// StructOpsAttachmentRoot returns the target struct_ops type name from
// program.AttachTo ("<root>:<member>"), or "" if program is not a struct_ops callback.
func StructOpsAttachmentRoot(program *ebpf.ProgramSpec) string {
	if program == nil || program.Type != ebpf.StructOps {
		return ""
	}
	root, member, _ := strings.Cut(program.AttachTo, ":")
	if member == "" {
		return ""
	}
	return root
}

func programTypeName(kind ebpf.ProgramType) string {
	switch kind {
	case ebpf.TracePoint:
		return "tracepoint"
	case ebpf.PerfEvent:
		return "perf_event"
	case ebpf.Kprobe:
		return "kprobe"
	case ebpf.RawTracepoint:
		return "raw_tracepoint"
	case ebpf.RawTracepointWritable:
		return "raw_tracepoint_writable"
	case ebpf.XDP:
		return "xdp"
	case ebpf.SchedACT:
		return "action"
	case ebpf.SchedCLS:
		return "tc"
	case ebpf.SocketFilter:
		return "socket"
	case ebpf.CGroupSKB:
		return "cgroup_skb"
	case ebpf.LWTIn:
		return "lwt_in"
	case ebpf.LWTOut:
		return "lwt_out"
	case ebpf.LWTXmit:
		return "lwt_xmit"
	case ebpf.LWTSeg6Local:
		return "lwt_seg6local"
	case ebpf.CGroupDevice:
		return "cgroup_device"
	case ebpf.CGroupSysctl:
		return "cgroup_sysctl"
	case ebpf.CGroupSock:
		return "cgroup_sock"
	case ebpf.CGroupSockAddr:
		return "cgroup_sock_addr"
	case ebpf.CGroupSockopt:
		return "cgroup_sockopt"
	case ebpf.SockOps:
		return "sockops"
	case ebpf.SkLookup:
		return "sk_lookup"
	case ebpf.SkReuseport:
		return "sk_reuseport"
	case ebpf.SkSKB:
		return "sk_skb"
	case ebpf.SkMsg:
		return "sk_msg"
	case ebpf.FlowDissector:
		return "flow_dissector"
	case ebpf.LircMode2:
		return "lirc_mode2"
	case ebpf.Syscall:
		return "syscall"
	case ebpf.Netfilter:
		return "netfilter"
	case ebpf.Tracing:
		return "tracing"
	case ebpf.LSM:
		return "lsm"
	case ebpf.Extension:
		return "extension"
	case ebpf.StructOps:
		return "struct_ops"
	default:
		return strings.ToLower(kind.String())
	}
}

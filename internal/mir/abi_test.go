// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package mir

import (
	"encoding/json"
	"go/token"
	"go/types"
	"slices"
	"testing"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/asm"
	"github.com/cilium/ebpf/btf"

	"ruraq.dev/internal/isa"
)

func TestPlanSubprogramABI_RegAndFrame(t *testing.T) {
	sizes := &types.StdSizes{WordSize: 8, MaxAlign: 8}

	// Small scalar signature uses RegABI.
	regSig := types.NewSignatureType(nil, nil, nil,
		types.NewTuple(
			types.NewVar(token.NoPos, nil, "a", types.Typ[types.Uint64]),
			types.NewVar(token.NoPos, nil, "b", types.Typ[types.Uint32]),
		),
		types.NewTuple(types.NewVar(token.NoPos, nil, "", types.Typ[types.Uint64])),
		false,
	)
	layout, err := PlanSubprogramABISignature(regSig, nil, sizes, false, nil, nil)
	if err != nil {
		t.Fatalf("PlanSubprogramABISignature(regSig): %v", err)
	}
	if layout.Kind != RegABI || !layout.HasResults || layout.SourceArgCount != 2 {
		t.Fatalf("unexpected RegABI layout: %+v", layout)
	}

	// Signature with 6 scalar params overflows 5 BPF arg registers -> FrameABI.
	sixParams := make([]*types.Var, 6)
	for i := range sixParams {
		sixParams[i] = types.NewVar(token.NoPos, nil, "p", types.Typ[types.Uint64])
	}
	frameSig := types.NewSignatureType(nil, nil, nil,
		types.NewTuple(sixParams...),
		types.NewTuple(
			types.NewVar(token.NoPos, nil, "", types.Typ[types.Uint64]),
			types.NewVar(token.NoPos, nil, "", types.Typ[types.Bool]),
		),
		false,
	)
	frameLayout, err := PlanSubprogramABISignature(frameSig, nil, sizes, false, nil, nil)
	if err != nil {
		t.Fatalf("PlanSubprogramABISignature(frameSig): %v", err)
	}
	if frameLayout.Kind != FrameABI || !frameLayout.HasResults {
		t.Fatalf("expected FrameABI with results, got %+v", frameLayout)
	}
	if len(frameLayout.Arguments.Fields) != 6 || len(frameLayout.Results.Fields) != 2 {
		t.Fatalf("unexpected field counts: args=%d results=%d", len(frameLayout.Arguments.Fields), len(frameLayout.Results.Fields))
	}

	// String parameter forces FrameABI with string descriptor layout.
	strSig := types.NewSignatureType(nil, nil, nil,
		types.NewTuple(types.NewVar(token.NoPos, nil, "s", types.Typ[types.String])),
		types.NewTuple(types.NewVar(token.NoPos, nil, "", types.Typ[types.Int])),
		false,
	)
	strLayout, err := PlanSubprogramABISignature(strSig, nil, sizes, false, nil, nil)
	if err != nil {
		t.Fatalf("PlanSubprogramABISignature(strSig): %v", err)
	}
	if strLayout.Kind != FrameABI || len(strLayout.Arguments.Fields) != 1 || strLayout.Arguments.Fields[0].String == nil {
		t.Fatalf("expected FrameABI string descriptor, got %+v", strLayout)
	}
}

func TestLayoutSubprogramResultsAndValidateCall(t *testing.T) {
	sizes := &types.StdSizes{WordSize: 8, MaxAlign: 8}
	multiSig := types.NewSignatureType(nil, nil, nil,
		types.NewTuple(types.NewVar(token.NoPos, nil, "x", types.Typ[types.Uint32])),
		types.NewTuple(
			types.NewVar(token.NoPos, nil, "", types.Typ[types.Uint64]),
			types.NewVar(token.NoPos, nil, "", types.Typ[types.Uint32]),
		),
		false,
	)
	if !SubprogramUsesIndirectResult(multiSig) {
		t.Fatal("SubprogramUsesIndirectResult(multiSig) = false, want true")
	}
	resLayout, err := LayoutSubprogramResults(multiSig, sizes)
	if err != nil {
		t.Fatalf("LayoutSubprogramResults: %v", err)
	}
	if len(resLayout.Offsets) != 2 || resLayout.Offsets[0] != 0 || resLayout.Offsets[1] != 8 || resLayout.Size != int(sizes.Sizeof(resLayout.Type)) || resLayout.Alignment != 8 {
		t.Fatalf("unexpected result layout: %+v", resLayout)
	}

	if err := ValidateCall(isa.Current.Subprogram, multiSig, 1); err != nil {
		t.Fatalf("ValidateCall(1) failed: %v", err)
	}
	if err := ValidateCall(isa.Current.Subprogram, multiSig, 2); err == nil {
		t.Fatal("ValidateCall(2) accepted mismatched argument count")
	}
}

func TestTrampolineBasicKindAndBTFStructPointer(t *testing.T) {
	u32 := &btf.Int{Name: "u32", Size: 4, Encoding: btf.Unsigned}
	s64 := &btf.Int{Name: "s64", Size: 8, Encoding: btf.Signed}
	b := &btf.Int{Name: "bool", Size: 1, Encoding: btf.Bool}
	if got := TrampolineBasicKind(u32); got != types.Uint32 {
		t.Fatalf("TrampolineBasicKind(u32) = %v, want Uint32", got)
	}
	if got := TrampolineBasicKind(s64); got != types.Int64 {
		t.Fatalf("TrampolineBasicKind(s64) = %v, want Int64", got)
	}
	if got := TrampolineBasicKind(b); got != types.Bool {
		t.Fatalf("TrampolineBasicKind(bool) = %v, want Bool", got)
	}
	taskPtr := &btf.Pointer{Target: &btf.Struct{Name: "task_struct"}}
	if !IsBTFStructPointerNamed(taskPtr, "task_struct") {
		t.Fatal("IsBTFStructPointerNamed(task_struct) = false, want true")
	}
	if IsBTFStructPointerNamed(taskPtr, "sockaddr") {
		t.Fatal("IsBTFStructPointerNamed(sockaddr) = true, want false")
	}
}

func TestContractSpecTableAndLookups(t *testing.T) {
	specs := ContractSpecs()
	if len(specs) < 80 {
		t.Fatalf("ContractSpecs() count = %d, want >= 80", len(specs))
	}

	seenID := map[ContractID]bool{}
	seenName := map[string]bool{}
	seenPrefix := map[string]bool{}
	for _, s := range specs {
		if s.ID == 0 || seenID[s.ID] {
			t.Fatalf("invalid or duplicate ContractID %d for %q", s.ID, s.Name)
		}
		seenID[s.ID] = true
		if s.Name == "" || seenName[s.Name] {
			t.Fatalf("invalid or duplicate ContractSpec Name %q", s.Name)
		}
		seenName[s.Name] = true
		if s.SectionPrefix == "" || seenPrefix[s.SectionPrefix] {
			t.Fatalf("invalid or duplicate SectionPrefix %q", s.SectionPrefix)
		}
		seenPrefix[s.SectionPrefix] = true
		if s.AttachType != 0 && s.Flags&ContractHasAttachType == 0 {
			t.Fatalf("spec %q has AttachType %v without ContractHasAttachType", s.Name, s.AttachType)
		}
	}

	// Returned slice and Fields must be independent copies.
	specs[0].Name = "mutated"
	for i := range specs {
		if len(specs[i].Fields) > 0 {
			specs[i].Fields[0].Method = "Mutated"
			break
		}
	}
	fresh := ContractSpecs()
	if fresh[0].Name == "mutated" {
		t.Fatal("ContractSpecs() did not return an independent slice copy")
	}
	for _, s := range fresh {
		for _, f := range s.Fields {
			if f.Method == "Mutated" {
				t.Fatalf("ContractSpecs() did not clone Fields for %q", s.Name)
			}
		}
	}

	secCases := []struct {
		sec     string
		wantPfx string
		wantPT  ebpf.ProgramType
		wantAT  ebpf.AttachType
		wantFl  ContractFlags
	}{
		{"xdp", "xdp", ebpf.XDP, ebpf.AttachXDP, ContractPacketDirect | ContractAllowTailCall | ContractHasAttachType},
		{"xdp.frags", "xdp.frags", ebpf.XDP, ebpf.AttachXDP, ContractXDPFrags | ContractPacketDirect},
		{"xdp/devmap", "xdp/devmap", ebpf.XDP, ebpf.AttachXDPDevMap, ContractPacketDirect},
		{"xdp.frags/cpumap", "xdp.frags/cpumap", ebpf.XDP, ebpf.AttachXDPCPUMap, ContractXDPFrags},
		{"classifier", "classifier", ebpf.SchedCLS, 0, ContractPacketDirect},
		{"tc", "classifier", ebpf.SchedCLS, 0, ContractPacketDirect},
		{"action", "action", ebpf.SchedACT, 0, ContractPacketDirect},
		{"tcx/ingress", "tcx/ingress", ebpf.SchedCLS, ebpf.AttachTCXIngress, ContractPacketDirect},
		{"tcx/egress", "tcx/egress", ebpf.SchedCLS, ebpf.AttachTCXEgress, ContractPacketDirect},
		{"netkit/primary", "netkit/primary", ebpf.SchedCLS, ebpf.AttachNetkitPrimary, ContractPacketDirect},
		{"netkit/peer", "netkit/peer", ebpf.SchedCLS, ebpf.AttachNetkitPeer, ContractPacketDirect},
		{"lwt_in", "lwt_in", ebpf.LWTIn, 0, ContractPacketDirect},
		{"lwt_out", "lwt_out", ebpf.LWTOut, 0, ContractPacketDirect},
		{"lwt_xmit", "lwt_xmit", ebpf.LWTXmit, 0, ContractPacketDirect},
		{"lwt_seg6local", "lwt_seg6local", ebpf.LWTSeg6Local, 0, ContractPacketDirect},
		{"sk_reuseport", "sk_reuseport", ebpf.SkReuseport, ebpf.AttachSkReuseportSelect, ContractPacketDirect},
		{"sk_reuseport/migrate", "sk_reuseport/migrate", ebpf.SkReuseport, ebpf.AttachSkReuseportSelectOrMigrate, ContractPacketDirect},
		{"sk_skb/stream_parser", "sk_skb/stream_parser", ebpf.SkSKB, ebpf.AttachSkSKBStreamParser, ContractPacketDirect},
		{"sk_skb/stream_verdict", "sk_skb/stream_verdict", ebpf.SkSKB, ebpf.AttachSkSKBStreamVerdict, ContractPacketDirect},
		{"sk_skb/verdict", "sk_skb/verdict", ebpf.SkSKB, ebpf.AttachSkSKBVerdict, ContractPacketDirect},
		{"sk_msg", "sk_msg", ebpf.SkMsg, ebpf.AttachSkMsgVerdict, ContractPacketDirect},
		{"socket", "socket", ebpf.SocketFilter, 0, ContractAllowTailCall | ContractOpaqueCtx},
		{"cgroup_skb/ingress", "cgroup_skb/ingress", ebpf.CGroupSKB, ebpf.AttachCGroupInetIngress, ContractAllowTailCall},
		{"cgroup_skb/egress", "cgroup_skb/egress", ebpf.CGroupSKB, ebpf.AttachCGroupInetEgress, ContractAllowTailCall},
		{"cgroup/sock", "cgroup/sock_create", ebpf.CGroupSock, ebpf.AttachCGroupInetSockCreate, ContractOpaqueCtx},
		{"cgroup/sock_release", "cgroup/sock_release", ebpf.CGroupSock, ebpf.AttachCgroupInetSockRelease, ContractOpaqueCtx},
		{"cgroup/post_bind4", "cgroup/post_bind4", ebpf.CGroupSock, ebpf.AttachCGroupInet4PostBind, ContractOpaqueCtx},
		{"cgroup/post_bind6", "cgroup/post_bind6", ebpf.CGroupSock, ebpf.AttachCGroupInet6PostBind, ContractOpaqueCtx},
		{"cgroup/bind4", "cgroup/bind4", ebpf.CGroupSockAddr, ebpf.AttachCGroupInet4Bind, ContractOpaqueCtx},
		{"cgroup/connect6", "cgroup/connect6", ebpf.CGroupSockAddr, ebpf.AttachCGroupInet6Connect, ContractOpaqueCtx},
		{"cgroup/getpeername4", "cgroup/getpeername4", ebpf.CGroupSockAddr, ebpf.AttachCgroupInet4GetPeername, ContractOpaqueCtx},
		{"cgroup/sendmsg6", "cgroup/sendmsg6", ebpf.CGroupSockAddr, ebpf.AttachCGroupUDP6Sendmsg, ContractOpaqueCtx},
		{"cgroup/connect_unix", "cgroup/connect_unix", ebpf.CGroupSockAddr, ebpf.AttachCgroupUnixConnect, ContractOpaqueCtx},
		{"cgroup/getsockname_unix", "cgroup/getsockname_unix", ebpf.CGroupSockAddr, ebpf.AttachCgroupUnixGetsockname, ContractOpaqueCtx},
		{"cgroup/dev", "cgroup/dev", ebpf.CGroupDevice, ebpf.AttachCGroupDevice, ContractOpaqueCtx},
		{"cgroup/sysctl", "cgroup/sysctl", ebpf.CGroupSysctl, ebpf.AttachCGroupSysctl, ContractOpaqueCtx},
		{"cgroup/getsockopt", "cgroup/getsockopt", ebpf.CGroupSockopt, ebpf.AttachCGroupGetsockopt, ContractOpaqueCtx},
		{"cgroup/setsockopt", "cgroup/setsockopt", ebpf.CGroupSockopt, ebpf.AttachCGroupSetsockopt, ContractOpaqueCtx},
		{"sockops", "sockops", ebpf.SockOps, ebpf.AttachCGroupSockOps, ContractAllowTailCall},
		{"sk_lookup", "sk_lookup", ebpf.SkLookup, ebpf.AttachSkLookup, ContractAllowTailCall},
		{"flow_dissector", "flow_dissector", ebpf.FlowDissector, ebpf.AttachFlowDissector, ContractPacketDirect},
		{"lirc_mode2", "lirc_mode2", ebpf.LircMode2, ebpf.AttachLircMode2, ContractOpaqueCtx},
		{"syscall", "syscall", ebpf.Syscall, 0, ContractSleepable},
		{"netfilter", "netfilter", ebpf.Netfilter, ebpf.AttachNetfilter, ContractOpaqueCtx},
		{"perf_event", "perf_event", ebpf.PerfEvent, 0, ContractAllowTailCall},
		{"iter/task", "iter/task", ebpf.Tracing, ebpf.AttachTraceIter, ContractOpaqueCtx},
		{"iter.s/task", "iter.s/task", ebpf.Tracing, ebpf.AttachTraceIter, ContractSleepable | ContractOpaqueCtx},
		{".text", ".text", ebpf.Extension, 0, 0},
		{"tracepoint", "tracepoint", ebpf.TracePoint, 0, ContractAllowBare},
		{"tracepoint/syscalls/sys_enter_openat", "tracepoint", ebpf.TracePoint, 0, ContractAllowTailCall},
		{"raw_tp", "raw_tp", ebpf.RawTracepoint, 0, ContractAllowBare},
		{"raw_tp/sys_enter", "raw_tp", ebpf.RawTracepoint, 0, ContractAllowTailCall},
		{"raw_tp.w/bpf_test_finish", "raw_tp.w", ebpf.RawTracepointWritable, 0, ContractAllowTailCall},
		{"kprobe", "kprobe", ebpf.Kprobe, 0, ContractAllowBare},
		{"kprobe/do_sys_openat2", "kprobe", ebpf.Kprobe, 0, ContractAllowTailCall},
		{"kretprobe/do_sys_openat2", "kretprobe", ebpf.Kprobe, 0, ContractAllowTailCall},
		{"ksyscall/openat", "ksyscall", ebpf.Kprobe, 0, ContractAllowTailCall},
		{"kretsyscall/openat", "kretsyscall", ebpf.Kprobe, 0, ContractAllowTailCall},
		{"uprobe", "uprobe", ebpf.Kprobe, 0, ContractAllowBare},
		{"uprobe//usr/lib/libc.so.6:malloc", "uprobe", ebpf.Kprobe, 0, ContractAllowTargetSlash},
		{"uretprobe//usr/lib/libc.so.6:malloc", "uretprobe", ebpf.Kprobe, 0, ContractAllowTargetSlash},
		{"usdt//usr/lib/libc.so.6:libc:setjmp", "usdt", ebpf.Kprobe, 0, ContractAllowTargetSlash},
		{"kprobe.multi/do_sys_*", "kprobe.multi", ebpf.Kprobe, ebpf.AttachTraceKprobeMulti, ContractHasAttachType},
		{"kretprobe.multi/do_sys_*", "kretprobe.multi", ebpf.Kprobe, ebpf.AttachTraceKprobeMulti, ContractHasAttachType},
		{"uprobe.multi//usr/bin/app:fn", "uprobe.multi", ebpf.Kprobe, ebpf.AttachTraceUprobeMulti, ContractHasAttachType},
		{"uretprobe.multi//usr/bin/app:fn", "uretprobe.multi", ebpf.Kprobe, ebpf.AttachTraceUprobeMulti, ContractHasAttachType},
		{"fentry/do_unlinkat", "fentry", ebpf.Tracing, ebpf.AttachTraceFEntry, ContractHasAttachType},
		{"fexit/do_unlinkat", "fexit", ebpf.Tracing, ebpf.AttachTraceFExit, ContractHasAttachType},
		{"fentry.s/do_unlinkat", "fentry.s", ebpf.Tracing, ebpf.AttachTraceFEntry, ContractSleepable},
		{"fexit.s/do_unlinkat", "fexit.s", ebpf.Tracing, ebpf.AttachTraceFExit, ContractSleepable},
		{"fmod_ret/do_unlinkat", "fmod_ret", ebpf.Tracing, ebpf.AttachModifyReturn, ContractHasAttachType},
		{"fmod_ret.s/do_unlinkat", "fmod_ret.s", ebpf.Tracing, ebpf.AttachModifyReturn, ContractSleepable},
		{"tp_btf/sched_switch", "tp_btf", ebpf.Tracing, ebpf.AttachTraceRawTp, ContractHasAttachType},
		{"lsm/file_open", "lsm", ebpf.LSM, ebpf.AttachLSMMac, ContractHasAttachType},
		{"lsm.s/bprm_check_security", "lsm.s", ebpf.LSM, ebpf.AttachLSMMac, ContractSleepable},
		{"lsm_cgroup/socket_bind", "lsm_cgroup", ebpf.LSM, ebpf.AttachLSMCgroup, ContractHasAttachType},
		{"freplace/target_fn", "freplace", ebpf.Extension, 0, 0},
		{"struct_ops", "struct_ops", ebpf.StructOps, 0, ContractAllowBare},
		{"struct_ops/tcp_cc", "struct_ops", ebpf.StructOps, 0, 0},
		{"struct_ops.s", "struct_ops.s", ebpf.StructOps, 0, ContractSleepable | ContractAllowBare},
		{"struct_ops.s/hid_bpf", "struct_ops.s", ebpf.StructOps, 0, ContractSleepable},
	}
	for _, tc := range secCases {
		got, ok := LookupContractBySection(tc.sec)
		if !ok {
			t.Fatalf("LookupContractBySection(%q) = not found", tc.sec)
		}
		if got.SectionPrefix != tc.wantPfx || got.ProgType != tc.wantPT || got.AttachType != tc.wantAT {
			t.Fatalf("LookupContractBySection(%q) = (%q, %v, %v), want (%q, %v, %v)",
				tc.sec, got.SectionPrefix, got.ProgType, got.AttachType, tc.wantPfx, tc.wantPT, tc.wantAT)
		}
		if got.Flags&tc.wantFl != tc.wantFl {
			t.Fatalf("LookupContractBySection(%q) flags = %#x, missing %#x", tc.sec, got.Flags, tc.wantFl)
		}
	}

	// Context field projections.
	if spec, ok := LookupContractBySection("cgroup/bind4"); !ok || len(spec.Fields) != 3 || spec.Fields[0].Offset != 28 || spec.Fields[0].Path != "bpf_sock_addr.family" {
		t.Fatalf("unexpected cgroup/bind4 fields: %+v", spec.Fields)
	}
	if spec, ok := LookupContractBySection("perf_event"); !ok || len(spec.Fields) != 1 || spec.Fields[0].Size != asm.DWord {
		t.Fatalf("unexpected perf_event fields: %+v", spec.Fields)
	}
	if spec, ok := LookupContractBySection("kretprobe/foo"); !ok || len(spec.Fields) != 1 || spec.Fields[0].Method != "ReturnValue" || spec.Fields[0].Size != asm.DWord {
		t.Fatalf("unexpected kretprobe fields: %+v", spec.Fields)
	}

	// Negative section lookups.
	for _, bad := range []string{
		"", " xdp", "xdp ", "xdp\n", "xdp\x00", "xdp/unknown",
		"tracepoint/onlyone", "tracepoint/a/b/c", "tracepoint/",
		"fentry", "fentry/", "fentry/a/b",
		"usdt/nocolon", "usdt/:empty", "usdt/empty:",
		"unknown/hook",
	} {
		if _, ok := LookupContractBySection(bad); ok {
			t.Fatalf("LookupContractBySection(%q) unexpectedly matched", bad)
		}
	}

	// Name lookups (canonical and section-prefix fallback).
	for _, nc := range [][2]string{
		{"tc", "classifier"},
		{"classifier", "classifier"},
		{"export", ".text"},
		{".text", ".text"},
		{"xdp", "xdp"},
		{"fentry.s", "fentry.s"},
		{"lsm.s", "lsm.s"},
	} {
		got, ok := LookupContractByName(nc[0])
		if !ok || got.SectionPrefix != nc[1] {
			t.Fatalf("LookupContractByName(%q) = (%q, %v), want %q", nc[0], got.SectionPrefix, ok, nc[1])
		}
	}
	if _, ok := LookupContractByName(""); ok {
		t.Fatal("LookupContractByName(\"\") unexpectedly matched")
	}
	if _, ok := LookupContractByName("no_such_hook"); ok {
		t.Fatal("LookupContractByName(\"no_such_hook\") unexpectedly matched")
	}
}

func TestVerdictABIValue(t *testing.T) {
	// Verdict ordinals: Drop=0, Pass=1, Next=2, Tx=3, Redirect=4, Aborted=5.
	check := func(sec string, want map[uint8]int32) {
		t.Helper()
		spec, ok := LookupContractBySection(sec)
		if !ok {
			t.Fatalf("LookupContractBySection(%q) not found", sec)
		}
		for v := uint8(0); v <= 6; v++ {
			got, ok := VerdictABIValue(spec, v)
			exp, wantOK := want[v]
			if ok != wantOK || (ok && got != exp) {
				t.Fatalf("VerdictABIValue(%q, %d) = (%d, %v), want (%d, %v)", sec, v, got, ok, exp, wantOK)
			}
		}
	}

	check("xdp", map[uint8]int32{0: 1, 1: 2, 3: 3, 4: 4, 5: 0})
	check("classifier", map[uint8]int32{0: 2, 1: 0, 4: 7})
	check("tcx/ingress", map[uint8]int32{0: 2, 1: 0, 2: -1, 4: 7})
	check("netkit/primary", map[uint8]int32{0: 2, 1: 0, 2: -1, 4: 7})
	check("lwt_in", map[uint8]int32{0: 2, 1: 0})
	check("lwt_xmit", map[uint8]int32{0: 2, 1: 0, 4: 7})
	check("cgroup_skb/ingress", map[uint8]int32{0: 0, 1: 1})
	check("cgroup/bind4", map[uint8]int32{0: 0, 1: 1})
	check("netfilter", map[uint8]int32{0: 0, 1: 1})
	check("sk_msg", map[uint8]int32{0: 0, 1: 1})
	check("tracepoint/syscalls/sys_enter_openat", map[uint8]int32{})
	check("fentry/do_unlinkat", map[uint8]int32{})
	check("syscall", map[uint8]int32{})
}

func TestOpSpecTableAndLookups(t *testing.T) {
	ops := OpSpecs()
	if len(ops) < 120 {
		t.Fatalf("OpSpecs() count = %d, want >= 120", len(ops))
	}
	cats := map[OpCategory]int{}
	for _, op := range ops {
		cats[op.Category]++
	}
	for _, c := range []OpCategory{HelperCall, KfuncCall, CtxField, ISAIntrinsic, EnvZero} {
		if cats[c] == 0 {
			t.Fatalf("OpSpecs() missing category %d", c)
		}
	}

	// Copy independence.
	ops[0].GoSym = "mutated"
	if OpSpecs()[0].GoSym == "mutated" {
		t.Fatal("OpSpecs() did not return an independent copy")
	}

	// bpf_iter_num kfunc lifecycle & KernelCallSpec parity.
	iterNew, ok := LookupOpByKfunc(BPFIterNumNewKfunc)
	if !ok || iterNew.Lifecycle != LifecycleInitSlot || iterNew.Resource != ResIterNum || iterNew.Flags&RequireGPL == 0 {
		t.Fatalf("unexpected bpf_iter_num_new OpSpec: %+v (ok=%v)", iterNew, ok)
	}
	iterNext, ok := LookupOpByKfunc(BPFIterNumNextKfunc)
	if !ok || iterNext.Lifecycle != LifecycleBorrow || iterNext.Resource != ResIterNum || iterNext.Flags&OpRetNull == 0 {
		t.Fatalf("unexpected bpf_iter_num_next OpSpec: %+v (ok=%v)", iterNext, ok)
	}
	iterDestroy, ok := LookupOpByKfunc(BPFIterNumDestroyKfunc)
	if !ok || iterDestroy.Lifecycle != LifecycleReleaseSlot || iterDestroy.Resource != ResIterNum || iterDestroy.Flags&OpDestructive == 0 {
		t.Fatalf("unexpected bpf_iter_num_destroy OpSpec: %+v (ok=%v)", iterDestroy, ok)
	}

	// Other key kfunc lifecycles and program-type restrictions.
	ksCreate, ok := LookupOpSpec("ruraq.ksockCreate")
	if !ok || ksCreate.Kfunc != "bpf_ksock_create" || ksCreate.Lifecycle != LifecycleAcquire || ksCreate.Resource != ResKsock || ksCreate.Flags&RequireSleepable == 0 {
		t.Fatalf("unexpected ksock_create OpSpec: %+v (ok=%v)", ksCreate, ok)
	}
	if !ksCreate.AllowsProgType(ebpf.Syscall) || ksCreate.AllowsProgType(ebpf.XDP) {
		t.Fatalf("ksock_create AllowedKinds mismatch: %#x", ksCreate.AllowedKinds)
	}

	dynFile, ok := LookupOpByKfunc("bpf_dynptr_from_file")
	if !ok || dynFile.Lifecycle != LifecycleInitSlot || dynFile.Resource != ResDynptr || !dynFile.AllowsProgType(ebpf.LSM) || dynFile.AllowsProgType(ebpf.XDP) {
		t.Fatalf("unexpected bpf_dynptr_from_file OpSpec: %+v (ok=%v)", dynFile, ok)
	}
	dynDiscard, ok := LookupOpByKfunc("bpf_dynptr_file_discard")
	if !ok || dynDiscard.Lifecycle != LifecycleReleaseSlot || dynDiscard.Flags&RequireSleepable != 0 {
		t.Fatalf("unexpected bpf_dynptr_file_discard OpSpec: %+v (ok=%v)", dynDiscard, ok)
	}

	arenaAlloc, ok := LookupOpByKfunc("bpf_arena_alloc_pages")
	if !ok || arenaAlloc.Lifecycle != LifecycleAcquire || arenaAlloc.Resource != ResArena || arenaAlloc.Flags&OpArenaArg == 0 {
		t.Fatalf("unexpected bpf_arena_alloc_pages OpSpec: %+v (ok=%v)", arenaAlloc, ok)
	}
	kcArena, ok := LookupKernelCallByBTF("bpf_arena_alloc_pages")
	if !ok || kcArena.Flags&CallArenaArg == 0 || kcArena.Flags&CallNullableReturn == 0 || kcArena.ReleaseBy != "bpf_arena_free_pages" {
		t.Fatalf("unexpected bpf_arena_alloc_pages KernelCallSpec: %+v (ok=%v)", kcArena, ok)
	}
	rawJSON, err := json.Marshal(kcArena)
	if err != nil {
		t.Fatalf("MarshalJSON(bpf_arena_alloc_pages): %v", err)
	}
	var payload struct {
		Flags []string `json:"flags"`
	}
	if err := json.Unmarshal(rawJSON, &payload); err != nil {
		t.Fatalf("Unmarshal(bpf_arena_alloc_pages): %v", err)
	}
	if !slices.Contains(payload.Flags, "arena-argument") || !slices.Contains(payload.Flags, "nullable-return") {
		t.Fatalf("unexpected arena JSON flags: %v", payload.Flags)
	}

	// Helpers & ArgConst & ISAIntrinsic & EnvZero lookups.
	adjHead, ok := LookupOpByHelper(asm.FnXdpAdjustHead)
	if !ok || adjHead.GoSym != "(*ruraq.XDP).AdjustHead" || adjHead.Flags&InvalidatesPkt == 0 || !adjHead.AllowsProgType(ebpf.XDP) || adjHead.AllowsProgType(ebpf.Kprobe) {
		t.Fatalf("unexpected FnXdpAdjustHead OpSpec: %+v (ok=%v)", adjHead, ok)
	}
	ktime, ok := LookupOpSpec("time.Now")
	if !ok || ktime.Helper != asm.FnKtimeGetNs || !ktime.AllowsProgType(ebpf.XDP) || !ktime.AllowsProgType(ebpf.Tracing) {
		t.Fatalf("unexpected time.Now OpSpec: %+v (ok=%v)", ktime, ok)
	}
	for _, sym := range []string{"ruraq.FieldExists", "(*ruraq.RawTracepoint).Arg", "bpf_obj_new_impl", "net/netip.MustParseAddr"} {
		op, ok := LookupOpSpec(sym)
		if !ok || !slices.Contains(op.Args[:], ArgConst) {
			t.Fatalf("LookupOpSpec(%q) missing ArgConst: %+v (ok=%v)", sym, op, ok)
		}
	}
	if op, ok := LookupOpSpec("context.Background"); !ok || op.Category != EnvZero {
		t.Fatalf("LookupOpSpec(context.Background) = (%+v, %v), want EnvZero", op, ok)
	}

	// Negative lookups.
	if _, ok := LookupOpSpec(""); ok {
		t.Fatal("LookupOpSpec(\"\") unexpectedly matched")
	}
	if _, ok := LookupOpByKfunc(""); ok {
		t.Fatal("LookupOpByKfunc(\"\") unexpectedly matched")
	}
	if _, ok := LookupOpByHelper(0); ok {
		t.Fatal("LookupOpByHelper(0) unexpectedly matched")
	}
	if _, ok := LookupOpByKfunc("bpf_does_not_exist"); ok {
		t.Fatal("LookupOpByKfunc(unknown) unexpectedly matched")
	}
}

func TestContractSpecsSleepableAndIterators(t *testing.T) {
	for _, tc := range []struct {
		sec       string
		progType  ebpf.ProgramType
		sleepable bool
		ctxBTF    string
	}{
		{"uprobe.s/usr/lib/libc.so.6:malloc", ebpf.Kprobe, true, "bpf_user_pt_regs_t"},
		{"uretprobe.s/usr/lib/libc.so.6:malloc", ebpf.Kprobe, true, "bpf_user_pt_regs_t"},
		{"usdt.s/usr/bin/app:prov:probe", ebpf.Kprobe, true, "bpf_user_pt_regs_t"},
		{"iter/cgroup", ebpf.Tracing, false, "bpf_iter__cgroup"},
		{"iter.s/cgroup", ebpf.Tracing, true, "bpf_iter__cgroup"},
		{"iter/ksym", ebpf.Tracing, false, "bpf_iter__ksym"},
		{"iter.s/ksym", ebpf.Tracing, true, "bpf_iter__ksym"},
		{"iter/bpf_link", ebpf.Tracing, false, "bpf_iter__bpf_link"},
		{"iter.s/bpf_link", ebpf.Tracing, true, "bpf_iter__bpf_link"},
		{"iter.s/tcp", ebpf.Tracing, true, "bpf_iter__tcp"},
		{"iter.s/udp", ebpf.Tracing, true, "bpf_iter__udp"},
		{"iter.s/unix", ebpf.Tracing, true, "bpf_iter__unix"},
	} {
		spec, ok := LookupContractBySection(tc.sec)
		if !ok {
			t.Fatalf("LookupContractBySection(%q) not found", tc.sec)
		}
		if spec.ProgType != tc.progType {
			t.Fatalf("section %q ProgType = %v, want %v", tc.sec, spec.ProgType, tc.progType)
		}
		if got := spec.Flags&ContractSleepable != 0; got != tc.sleepable {
			t.Fatalf("section %q sleepable = %v, want %v", tc.sec, got, tc.sleepable)
		}
		if spec.ContextBTF != tc.ctxBTF {
			t.Fatalf("section %q ContextBTF = %q, want %q", tc.sec, spec.ContextBTF, tc.ctxBTF)
		}
	}
}

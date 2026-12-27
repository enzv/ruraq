// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package mir

import (
	"errors"
	"fmt"
	"go/token"
	ty "go/types"
	"os"
	"slices"
	"strconv"
	st "strings"

	eb "github.com/cilium/ebpf"
	"github.com/cilium/ebpf/asm"
	"github.com/cilium/ebpf/btf"

	"ruraq.dev/internal/diag"
	"ruraq.dev/internal/isa"
	"ruraq.dev/internal/obj"
)

const (
	TrampolineSlotSize       = 8
	DefaultHostKernelBTFPath = "/sys/kernel/btf/vmlinux"
)

var HostKernelBTFPath = DefaultHostKernelBTFPath

type KernelBTFLoader struct {
	Explicit *btf.Spec
	Path     string
	loaded   bool
	spec     *btf.Spec
	err      error
}

func (l *KernelBTFLoader) Load() (*btf.Spec, error) {
	if l != nil && l.Explicit != nil {
		return l.Explicit, nil
	}
	if l != nil && l.loaded {
		return l.spec, l.err
	}
	p := HostKernelBTFPath
	if l != nil && l.Path != "" {
		p = l.Path
	}
	s, err := btf.LoadSpec(p)
	if err != nil {
		if errors.Is(err, os.ErrNotExist) {
			err = ef("ruraq: default kernel BTF %s is unavailable (%v); pass -kernel-btf <path> or set CompileOptions.KernelBTF", p, err)
		} else {
			err = diag.Wrap("ruraq: load kernel BTF "+p, err)
		}
	}
	if l != nil {
		l.loaded, l.spec, l.err = true, s, err
	}
	return s, err
}

type (
	ContractID       uint16
	SectionMatchKind uint8
	ContractFlags    uint16
	VerdictMask      uint16
	ContextField     = ContextFieldRead
)

const (
	MatchExact SectionMatchKind = iota
	MatchPrefixSlash
	MatchPrefixColon
)

const (
	ContractSleepable ContractFlags = 1 << iota
	ContractPacketDirect
	ContractAllowTailCall
	ContractHasAttachType
	ContractOpaqueCtx
	ContractXDPFrags
	ContractAllowBare
	ContractAllowTargetSlash
	ContractReadOnlyCtx
)

const (
	VerdictBitDrop VerdictMask = 1 << iota
	VerdictBitPass
	VerdictBitNext
	VerdictBitTx
	VerdictBitRedirect
	VerdictBitAborted
	VerdictBitContinue

	verdictABIBinary        VerdictMask = 1 << 8
	verdictABIXDP           VerdictMask = 2 << 8
	verdictABITC            VerdictMask = 3 << 8
	verdictABIFlowDissector VerdictMask = 4 << 8

	VerdictsNone          VerdictMask = 0
	VerdictsBinary        VerdictMask = VerdictBitDrop | VerdictBitPass | verdictABIBinary
	VerdictsXDP           VerdictMask = VerdictBitAborted | VerdictBitDrop | VerdictBitPass | VerdictBitTx | VerdictBitRedirect | verdictABIXDP
	VerdictsTC            VerdictMask = VerdictBitPass | VerdictBitDrop | VerdictBitRedirect | verdictABITC
	VerdictsTCX           VerdictMask = VerdictBitNext | VerdictBitPass | VerdictBitDrop | VerdictBitRedirect | verdictABITC
	VerdictsLWT           VerdictMask = VerdictBitPass | VerdictBitDrop | verdictABITC
	VerdictsFlowDissector VerdictMask = VerdictBitDrop | VerdictBitPass | VerdictBitContinue | verdictABIFlowDissector
)

func (m VerdictMask) Allows(verdict uint8) bool { return verdict <= 6 && m&(1<<verdict) != 0 }

// ContractSpec is the master declarative specification for one Linux eBPF hook.
type ContractSpec struct {
	ID            ContractID
	Name          string
	SectionPrefix string
	Match         SectionMatchKind
	ProgType      eb.ProgramType
	AttachType    eb.AttachType
	ContextName   string
	ContextBTF    string
	Flags         ContractFlags
	Verdicts      VerdictMask
	Fields        []ContextField
}

var contractSpecTable = buildContractSpecs()

func buildContractSpecs() []ContractSpec {
	return []ContractSpec{
		{
			ID:            1,
			Name:          "tracepoint",
			SectionPrefix: "tracepoint",
			Match:         MatchPrefixSlash,
			ProgType:      eb.TracePoint,
			ContextName:   "Tracepoint",
			Flags:         ContractAllowTailCall | ContractOpaqueCtx | ContractAllowBare,
		},
		{
			ID:            2,
			Name:          "perf_event",
			SectionPrefix: "perf_event",
			ProgType:      eb.PerfEvent,
			ContextName:   "PerfEvent",
			ContextBTF:    "bpf_perf_event_data",
			Flags:         ContractAllowTailCall | ContractOpaqueCtx,
			Fields: []ContextField{
				{Method: "SamplePeriod", Member: "sample_period", Offset: 0, Size: asm.DWord, Path: ""},
			},
		},
		{
			ID:            3,
			Name:          "raw_tp",
			SectionPrefix: "raw_tp",
			Match:         MatchPrefixSlash,
			ProgType:      eb.RawTracepoint,
			ContextName:   "RawTracepoint",
			Flags:         ContractAllowTailCall | ContractOpaqueCtx | ContractAllowBare,
		},
		{
			ID:            4,
			Name:          "raw_tp.w",
			SectionPrefix: "raw_tp.w",
			Match:         MatchPrefixSlash,
			ProgType:      eb.RawTracepointWritable,
			ContextName:   "RawTracepoint",
			Flags:         ContractAllowTailCall | ContractOpaqueCtx,
		},
		{
			ID:            5,
			Name:          "socket",
			SectionPrefix: "socket",
			ProgType:      eb.SocketFilter,
			ContextName:   "SocketFilter",
			Flags:         ContractAllowTailCall | ContractOpaqueCtx,
		},
		{
			ID:            6,
			Name:          "cgroup_skb/ingress",
			SectionPrefix: "cgroup_skb/ingress",
			ProgType:      eb.CGroupSKB,
			ContextName:   "CgroupSKB",
			Flags:         ContractAllowTailCall | ContractOpaqueCtx,
			Verdicts:      VerdictsBinary,
		},
		{
			ID:            7,
			Name:          "cgroup_skb/egress",
			SectionPrefix: "cgroup_skb/egress",
			ProgType:      eb.CGroupSKB,
			AttachType:    eb.AttachCGroupInetEgress,
			ContextName:   "CgroupSKB",
			Flags:         ContractAllowTailCall | ContractHasAttachType | ContractOpaqueCtx,
			Verdicts:      VerdictsBinary,
		},
		{
			ID:            8,
			Name:          "cgroup/dev",
			SectionPrefix: "cgroup/dev",
			ProgType:      eb.CGroupDevice,
			AttachType:    eb.AttachCGroupDevice,
			ContextName:   "CgroupDevice",
			ContextBTF:    "bpf_cgroup_dev_ctx",
			Flags:         ContractHasAttachType | ContractOpaqueCtx,
			Verdicts:      VerdictsBinary,
			Fields: []ContextField{
				{Method: "Minor", Member: "minor", Offset: 8, Size: asm.Word, Path: "bpf_cgroup_dev_ctx.minor"},
			},
		},
		{
			ID:            9,
			Name:          "cgroup/sysctl",
			SectionPrefix: "cgroup/sysctl",
			ProgType:      eb.CGroupSysctl,
			AttachType:    eb.AttachCGroupSysctl,
			ContextName:   "Sysctl",
			ContextBTF:    "bpf_sysctl",
			Flags:         ContractHasAttachType | ContractOpaqueCtx,
			Verdicts:      VerdictsBinary,
			Fields: []ContextField{
				{Method: "Position", Member: "file_pos", Offset: 4, Size: asm.Word, Path: "bpf_sysctl.file_pos"},
			},
		},
		{
			ID:            10,
			Name:          "cgroup/getsockopt",
			SectionPrefix: "cgroup/getsockopt",
			ProgType:      eb.CGroupSockopt,
			AttachType:    eb.AttachCGroupGetsockopt,
			ContextName:   "SockOpt",
			ContextBTF:    "bpf_sockopt",
			Flags:         ContractHasAttachType | ContractOpaqueCtx,
			Verdicts:      VerdictsBinary,
			Fields: []ContextField{
				{Method: "Level", Member: "level", Offset: 24, Size: asm.Word, Path: "bpf_sockopt.level"},
				{Method: "Option", Member: "optname", Offset: 28, Size: asm.Word, Path: "bpf_sockopt.optname"},
				{Method: "RetVal", Member: "retval", Offset: 36, Size: asm.Word, Path: "bpf_sockopt.retval"},
			},
		},
		{
			ID:            11,
			Name:          "cgroup/setsockopt",
			SectionPrefix: "cgroup/setsockopt",
			ProgType:      eb.CGroupSockopt,
			AttachType:    eb.AttachCGroupSetsockopt,
			ContextName:   "SockOpt",
			ContextBTF:    "bpf_sockopt",
			Flags:         ContractHasAttachType | ContractOpaqueCtx,
			Verdicts:      VerdictsBinary,
			Fields: []ContextField{
				{Method: "Level", Member: "level", Offset: 24, Size: asm.Word, Path: "bpf_sockopt.level"},
				{Method: "Option", Member: "optname", Offset: 28, Size: asm.Word, Path: "bpf_sockopt.optname"},
				{Method: "RetVal", Member: "retval", Offset: 36, Size: asm.Word, Path: "bpf_sockopt.retval"},
			},
		},
		{
			ID:            12,
			Name:          "sockops",
			SectionPrefix: "sockops",
			ProgType:      eb.SockOps,
			AttachType:    eb.AttachCGroupSockOps,
			ContextName:   "SockOps",
			ContextBTF:    "bpf_sock_ops",
			Flags:         ContractAllowTailCall | ContractHasAttachType | ContractOpaqueCtx,
			Verdicts:      VerdictsBinary,
			Fields: []ContextField{
				{Method: "Operation", Member: "op", Offset: 0, Size: asm.Word, Path: "bpf_sock_ops.op"},
				{Method: "LocalPort", Member: "local_port", Offset: 68, Size: asm.Word, Path: "bpf_sock_ops.local_port"},
			},
		},
		{
			ID:            13,
			Name:          "sk_lookup",
			SectionPrefix: "sk_lookup",
			ProgType:      eb.SkLookup,
			AttachType:    eb.AttachSkLookup,
			ContextName:   "SocketLookup",
			ContextBTF:    "bpf_sk_lookup",
			Flags:         ContractAllowTailCall | ContractHasAttachType | ContractOpaqueCtx,
			Verdicts:      VerdictsBinary,
			Fields: []ContextField{
				{Method: "LocalPort", Member: "local_port", Offset: 60, Size: asm.Word, Path: "bpf_sk_lookup.local_port"},
			},
		},
		{
			ID:            14,
			Name:          "flow_dissector",
			SectionPrefix: "flow_dissector",
			ProgType:      eb.FlowDissector,
			AttachType:    eb.AttachFlowDissector,
			ContextName:   "FlowDissector",
			Flags:         ContractPacketDirect | ContractHasAttachType | ContractOpaqueCtx,
			Verdicts:      VerdictsFlowDissector,
		},
		{
			ID:            15,
			Name:          "lirc_mode2",
			SectionPrefix: "lirc_mode2",
			ProgType:      eb.LircMode2,
			AttachType:    eb.AttachLircMode2,
			ContextName:   "LIRCMode2",
			Flags:         ContractHasAttachType | ContractOpaqueCtx,
			Fields: []ContextField{
				{Method: "Sample", Member: "", Offset: 0, Size: asm.Word, Path: ""},
			},
		},
		{
			ID:            16,
			Name:          "syscall",
			SectionPrefix: "syscall",
			ProgType:      eb.Syscall,
			ContextName:   "Syscall",
			Flags:         ContractSleepable,
		},
		{
			ID:            17,
			Name:          "netfilter",
			SectionPrefix: "netfilter",
			ProgType:      eb.Netfilter,
			AttachType:    eb.AttachNetfilter,
			ContextName:   "Netfilter",
			Flags:         ContractHasAttachType | ContractOpaqueCtx,
			Verdicts:      VerdictsBinary,
		},
		{
			ID:            18,
			Name:          "iter/task",
			SectionPrefix: "iter/task",
			ProgType:      eb.Tracing,
			AttachType:    eb.AttachTraceIter,
			ContextName:   "TaskIter",
			Flags:         ContractHasAttachType | ContractOpaqueCtx,
		},
		{
			ID:            19,
			Name:          "iter.s/task",
			SectionPrefix: "iter.s/task",
			ProgType:      eb.Tracing,
			AttachType:    eb.AttachTraceIter,
			ContextName:   "TaskIter",
			Flags:         ContractSleepable | ContractHasAttachType | ContractOpaqueCtx,
		},
		{
			ID:            20,
			Name:          "iter/tcp",
			SectionPrefix: "iter/tcp",
			ProgType:      eb.Tracing,
			AttachType:    eb.AttachTraceIter,
			ContextBTF:    "bpf_iter__tcp",
			Flags:         ContractHasAttachType | ContractOpaqueCtx,
		},
		{
			ID:            21,
			Name:          "iter.s/tcp",
			SectionPrefix: "iter.s/tcp",
			ProgType:      eb.Tracing,
			AttachType:    eb.AttachTraceIter,
			ContextBTF:    "bpf_iter__tcp",
			Flags:         ContractSleepable | ContractHasAttachType | ContractOpaqueCtx,
		},
		{
			ID:            22,
			Name:          "iter/udp",
			SectionPrefix: "iter/udp",
			ProgType:      eb.Tracing,
			AttachType:    eb.AttachTraceIter,
			ContextBTF:    "bpf_iter__udp",
			Flags:         ContractHasAttachType | ContractOpaqueCtx,
		},
		{
			ID:            23,
			Name:          "iter.s/udp",
			SectionPrefix: "iter.s/udp",
			ProgType:      eb.Tracing,
			AttachType:    eb.AttachTraceIter,
			ContextBTF:    "bpf_iter__udp",
			Flags:         ContractSleepable | ContractHasAttachType | ContractOpaqueCtx,
		},
		{
			ID:            24,
			Name:          "iter/unix",
			SectionPrefix: "iter/unix",
			ProgType:      eb.Tracing,
			AttachType:    eb.AttachTraceIter,
			ContextBTF:    "bpf_iter__unix",
			Flags:         ContractHasAttachType | ContractOpaqueCtx,
		},
		{
			ID:            25,
			Name:          "iter.s/unix",
			SectionPrefix: "iter.s/unix",
			ProgType:      eb.Tracing,
			AttachType:    eb.AttachTraceIter,
			ContextBTF:    "bpf_iter__unix",
			Flags:         ContractSleepable | ContractHasAttachType | ContractOpaqueCtx,
		},
		{
			ID:            26,
			Name:          "iter/cgroup",
			SectionPrefix: "iter/cgroup",
			ProgType:      eb.Tracing,
			AttachType:    eb.AttachTraceIter,
			ContextBTF:    "bpf_iter__cgroup",
			Flags:         ContractHasAttachType | ContractOpaqueCtx,
		},
		{
			ID:            27,
			Name:          "iter.s/cgroup",
			SectionPrefix: "iter.s/cgroup",
			ProgType:      eb.Tracing,
			AttachType:    eb.AttachTraceIter,
			ContextBTF:    "bpf_iter__cgroup",
			Flags:         ContractSleepable | ContractHasAttachType | ContractOpaqueCtx,
		},
		{
			ID:            28,
			Name:          "iter/ksym",
			SectionPrefix: "iter/ksym",
			ProgType:      eb.Tracing,
			AttachType:    eb.AttachTraceIter,
			ContextBTF:    "bpf_iter__ksym",
			Flags:         ContractHasAttachType | ContractOpaqueCtx,
		},
		{
			ID:            29,
			Name:          "iter.s/ksym",
			SectionPrefix: "iter.s/ksym",
			ProgType:      eb.Tracing,
			AttachType:    eb.AttachTraceIter,
			ContextBTF:    "bpf_iter__ksym",
			Flags:         ContractSleepable | ContractHasAttachType | ContractOpaqueCtx,
		},
		{
			ID:            30,
			Name:          "iter/bpf_link",
			SectionPrefix: "iter/bpf_link",
			ProgType:      eb.Tracing,
			AttachType:    eb.AttachTraceIter,
			ContextBTF:    "bpf_iter__bpf_link",
			Flags:         ContractHasAttachType | ContractOpaqueCtx,
		},
		{
			ID:            31,
			Name:          "iter.s/bpf_link",
			SectionPrefix: "iter.s/bpf_link",
			ProgType:      eb.Tracing,
			AttachType:    eb.AttachTraceIter,
			ContextBTF:    "bpf_iter__bpf_link",
			Flags:         ContractSleepable | ContractHasAttachType | ContractOpaqueCtx,
		},
		{
			ID:            32,
			Name:          "export",
			SectionPrefix: ".text",
			ProgType:      eb.Extension,
		},
		{
			ID:            33,
			Name:          "tc",
			SectionPrefix: "classifier",
			ProgType:      eb.SchedCLS,
			ContextName:   "TC",
			Flags:         ContractPacketDirect | ContractAllowTailCall | ContractOpaqueCtx,
			Verdicts:      VerdictsTC,
		},
		{
			ID:            34,
			Name:          "action",
			SectionPrefix: "action",
			ProgType:      eb.SchedACT,
			ContextName:   "TC",
			Flags:         ContractPacketDirect | ContractAllowTailCall | ContractOpaqueCtx,
			Verdicts:      VerdictsTC,
		},
		{
			ID:            35,
			Name:          "tcx/ingress",
			SectionPrefix: "tcx/ingress",
			ProgType:      eb.SchedCLS,
			AttachType:    eb.AttachTCXIngress,
			ContextName:   "TC",
			Flags:         ContractPacketDirect | ContractAllowTailCall | ContractHasAttachType | ContractOpaqueCtx,
			Verdicts:      VerdictsTCX,
		},
		{
			ID:            36,
			Name:          "tcx/egress",
			SectionPrefix: "tcx/egress",
			ProgType:      eb.SchedCLS,
			AttachType:    eb.AttachTCXEgress,
			ContextName:   "TC",
			Flags:         ContractPacketDirect | ContractAllowTailCall | ContractHasAttachType | ContractOpaqueCtx,
			Verdicts:      VerdictsTCX,
		},
		{
			ID:            37,
			Name:          "netkit/primary",
			SectionPrefix: "netkit/primary",
			ProgType:      eb.SchedCLS,
			AttachType:    eb.AttachNetkitPrimary,
			ContextName:   "TC",
			Flags:         ContractPacketDirect | ContractAllowTailCall | ContractHasAttachType | ContractOpaqueCtx,
			Verdicts:      VerdictsTCX,
		},
		{
			ID:            38,
			Name:          "netkit/peer",
			SectionPrefix: "netkit/peer",
			ProgType:      eb.SchedCLS,
			AttachType:    eb.AttachNetkitPeer,
			ContextName:   "TC",
			Flags:         ContractPacketDirect | ContractAllowTailCall | ContractHasAttachType | ContractOpaqueCtx,
			Verdicts:      VerdictsTCX,
		},
		{
			ID:            39,
			Name:          "lwt_in",
			SectionPrefix: "lwt_in",
			ProgType:      eb.LWTIn,
			ContextName:   "LWT",
			Flags:         ContractPacketDirect | ContractAllowTailCall | ContractOpaqueCtx,
			Verdicts:      VerdictsLWT,
		},
		{
			ID:            40,
			Name:          "lwt_out",
			SectionPrefix: "lwt_out",
			ProgType:      eb.LWTOut,
			ContextName:   "LWT",
			Flags:         ContractPacketDirect | ContractAllowTailCall | ContractOpaqueCtx,
			Verdicts:      VerdictsLWT,
		},
		{
			ID:            41,
			Name:          "lwt_xmit",
			SectionPrefix: "lwt_xmit",
			ProgType:      eb.LWTXmit,
			ContextName:   "LWT",
			Flags:         ContractPacketDirect | ContractAllowTailCall | ContractOpaqueCtx,
			Verdicts:      VerdictsTC,
		},
		{
			ID:            42,
			Name:          "lwt_seg6local",
			SectionPrefix: "lwt_seg6local",
			ProgType:      eb.LWTSeg6Local,
			ContextName:   "LWT",
			Flags:         ContractPacketDirect | ContractAllowTailCall | ContractOpaqueCtx,
			Verdicts:      VerdictsLWT,
		},
		{
			ID:            43,
			Name:          "sk_reuseport",
			SectionPrefix: "sk_reuseport",
			ProgType:      eb.SkReuseport,
			AttachType:    eb.AttachSkReuseportSelect,
			ContextName:   "ReusePort",
			Flags:         ContractPacketDirect | ContractAllowTailCall | ContractHasAttachType | ContractOpaqueCtx,
			Verdicts:      VerdictsBinary,
		},
		{
			ID:            44,
			Name:          "sk_reuseport/migrate",
			SectionPrefix: "sk_reuseport/migrate",
			ProgType:      eb.SkReuseport,
			AttachType:    eb.AttachSkReuseportSelectOrMigrate,
			ContextName:   "ReusePort",
			Flags:         ContractPacketDirect | ContractAllowTailCall | ContractHasAttachType | ContractOpaqueCtx,
			Verdicts:      VerdictsBinary,
		},
		{
			ID:            45,
			Name:          "sk_skb/stream_parser",
			SectionPrefix: "sk_skb/stream_parser",
			ProgType:      eb.SkSKB,
			AttachType:    eb.AttachSkSKBStreamParser,
			ContextName:   "SKSKB",
			Flags:         ContractPacketDirect | ContractAllowTailCall | ContractHasAttachType | ContractOpaqueCtx,
		},
		{
			ID:            46,
			Name:          "sk_skb/stream_verdict",
			SectionPrefix: "sk_skb/stream_verdict",
			ProgType:      eb.SkSKB,
			AttachType:    eb.AttachSkSKBStreamVerdict,
			ContextName:   "SKSKB",
			Flags:         ContractPacketDirect | ContractAllowTailCall | ContractHasAttachType | ContractOpaqueCtx,
			Verdicts:      VerdictsBinary,
		},
		{
			ID:            47,
			Name:          "sk_skb/verdict",
			SectionPrefix: "sk_skb/verdict",
			ProgType:      eb.SkSKB,
			AttachType:    eb.AttachSkSKBVerdict,
			ContextName:   "SKSKB",
			Flags:         ContractPacketDirect | ContractAllowTailCall | ContractHasAttachType | ContractOpaqueCtx,
			Verdicts:      VerdictsBinary,
		},
		{
			ID:            48,
			Name:          "sk_msg",
			SectionPrefix: "sk_msg",
			ProgType:      eb.SkMsg,
			AttachType:    eb.AttachSkMsgVerdict,
			ContextName:   "SocketMessage",
			Flags:         ContractPacketDirect | ContractAllowTailCall | ContractHasAttachType | ContractOpaqueCtx,
			Verdicts:      VerdictsBinary,
		},
		{
			ID:            49,
			Name:          "fentry",
			SectionPrefix: "fentry",
			Match:         MatchPrefixSlash,
			ProgType:      eb.Tracing,
			AttachType:    eb.AttachTraceFEntry,
			Flags:         ContractHasAttachType,
		},
		{
			ID:            50,
			Name:          "fexit",
			SectionPrefix: "fexit",
			Match:         MatchPrefixSlash,
			ProgType:      eb.Tracing,
			AttachType:    eb.AttachTraceFExit,
			Flags:         ContractHasAttachType,
		},
		{
			ID:            51,
			Name:          "fentry.s",
			SectionPrefix: "fentry.s",
			Match:         MatchPrefixSlash,
			ProgType:      eb.Tracing,
			AttachType:    eb.AttachTraceFEntry,
			Flags:         ContractSleepable | ContractHasAttachType,
		},
		{
			ID:            52,
			Name:          "fexit.s",
			SectionPrefix: "fexit.s",
			Match:         MatchPrefixSlash,
			ProgType:      eb.Tracing,
			AttachType:    eb.AttachTraceFExit,
			Flags:         ContractSleepable | ContractHasAttachType,
		},
		{
			ID:            53,
			Name:          "fmod_ret",
			SectionPrefix: "fmod_ret",
			Match:         MatchPrefixSlash,
			ProgType:      eb.Tracing,
			AttachType:    eb.AttachModifyReturn,
			Flags:         ContractHasAttachType,
		},
		{
			ID:            54,
			Name:          "fmod_ret.s",
			SectionPrefix: "fmod_ret.s",
			Match:         MatchPrefixSlash,
			ProgType:      eb.Tracing,
			AttachType:    eb.AttachModifyReturn,
			Flags:         ContractSleepable | ContractHasAttachType,
		},
		{
			ID:            55,
			Name:          "tp_btf",
			SectionPrefix: "tp_btf",
			Match:         MatchPrefixSlash,
			ProgType:      eb.Tracing,
			AttachType:    eb.AttachTraceRawTp,
			Flags:         ContractHasAttachType,
		},
		{
			ID:            56,
			Name:          "lsm",
			SectionPrefix: "lsm",
			Match:         MatchPrefixSlash,
			ProgType:      eb.LSM,
			AttachType:    eb.AttachLSMMac,
			Flags:         ContractHasAttachType | ContractReadOnlyCtx,
		},
		{
			ID:            57,
			Name:          "lsm.s",
			SectionPrefix: "lsm.s",
			Match:         MatchPrefixSlash,
			ProgType:      eb.LSM,
			AttachType:    eb.AttachLSMMac,
			Flags:         ContractSleepable | ContractHasAttachType | ContractReadOnlyCtx,
		},
		{
			ID:            58,
			Name:          "lsm_cgroup",
			SectionPrefix: "lsm_cgroup",
			Match:         MatchPrefixSlash,
			ProgType:      eb.LSM,
			AttachType:    eb.AttachLSMCgroup,
			Flags:         ContractHasAttachType | ContractReadOnlyCtx,
		},
		{
			ID:            59,
			Name:          "freplace",
			SectionPrefix: "freplace",
			Match:         MatchPrefixSlash,
			ProgType:      eb.Extension,
		},
		{
			ID:            60,
			Name:          "struct_ops",
			SectionPrefix: "struct_ops",
			Match:         MatchPrefixSlash,
			ProgType:      eb.StructOps,
			Flags:         ContractAllowBare,
		},
		{
			ID:            61,
			Name:          "struct_ops.s",
			SectionPrefix: "struct_ops.s",
			Match:         MatchPrefixSlash,
			ProgType:      eb.StructOps,
			Flags:         ContractSleepable | ContractAllowBare,
		},
		{
			ID:            62,
			Name:          "kprobe",
			SectionPrefix: "kprobe",
			Match:         MatchPrefixSlash,
			ProgType:      eb.Kprobe,
			ContextName:   "Probe",
			ContextBTF:    "bpf_user_pt_regs_t",
			Flags:         ContractAllowTailCall | ContractOpaqueCtx | ContractAllowBare,
		},
		{
			ID:            63,
			Name:          "kretprobe",
			SectionPrefix: "kretprobe",
			Match:         MatchPrefixSlash,
			ProgType:      eb.Kprobe,
			ContextName:   "RetProbe",
			ContextBTF:    "bpf_user_pt_regs_t",
			Flags:         ContractAllowTailCall | ContractOpaqueCtx | ContractAllowBare,
			Fields: []ContextField{
				{Method: "ReturnValue", Member: "ax", Offset: 80, Size: asm.DWord, Path: ""},
			},
		},
		{
			ID:            64,
			Name:          "ksyscall",
			SectionPrefix: "ksyscall",
			Match:         MatchPrefixSlash,
			ProgType:      eb.Kprobe,
			ContextName:   "Probe",
			ContextBTF:    "bpf_user_pt_regs_t",
			Flags:         ContractAllowTailCall | ContractOpaqueCtx,
		},
		{
			ID:            65,
			Name:          "kretsyscall",
			SectionPrefix: "kretsyscall",
			Match:         MatchPrefixSlash,
			ProgType:      eb.Kprobe,
			ContextName:   "RetProbe",
			ContextBTF:    "bpf_user_pt_regs_t",
			Flags:         ContractAllowTailCall | ContractOpaqueCtx,
			Fields: []ContextField{
				{Method: "ReturnValue", Member: "ax", Offset: 80, Size: asm.DWord, Path: ""},
			},
		},
		{
			ID:            66,
			Name:          "uprobe",
			SectionPrefix: "uprobe",
			Match:         MatchPrefixSlash,
			ProgType:      eb.Kprobe,
			ContextName:   "Probe",
			ContextBTF:    "bpf_user_pt_regs_t",
			Flags:         ContractAllowTailCall | ContractOpaqueCtx | ContractAllowBare | ContractAllowTargetSlash,
		},
		{
			ID:            67,
			Name:          "uretprobe",
			SectionPrefix: "uretprobe",
			Match:         MatchPrefixSlash,
			ProgType:      eb.Kprobe,
			ContextName:   "RetProbe",
			ContextBTF:    "bpf_user_pt_regs_t",
			Flags:         ContractAllowTailCall | ContractOpaqueCtx | ContractAllowBare | ContractAllowTargetSlash,
			Fields: []ContextField{
				{Method: "ReturnValue", Member: "ax", Offset: 80, Size: asm.DWord, Path: ""},
			},
		},
		{
			ID:            68,
			Name:          "uprobe.s",
			SectionPrefix: "uprobe.s",
			Match:         MatchPrefixSlash,
			ProgType:      eb.Kprobe,
			ContextName:   "Probe",
			ContextBTF:    "bpf_user_pt_regs_t",
			Flags:         ContractSleepable | ContractAllowTailCall | ContractOpaqueCtx | ContractAllowTargetSlash,
		},
		{
			ID:            69,
			Name:          "uretprobe.s",
			SectionPrefix: "uretprobe.s",
			Match:         MatchPrefixSlash,
			ProgType:      eb.Kprobe,
			ContextName:   "RetProbe",
			ContextBTF:    "bpf_user_pt_regs_t",
			Flags:         ContractSleepable | ContractAllowTailCall | ContractOpaqueCtx | ContractAllowTargetSlash,
			Fields: []ContextField{
				{Method: "ReturnValue", Member: "ax", Offset: 80, Size: asm.DWord, Path: ""},
			},
		},
		{
			ID:            70,
			Name:          "usdt",
			SectionPrefix: "usdt",
			Match:         MatchPrefixColon,
			ProgType:      eb.Kprobe,
			ContextName:   "Probe",
			ContextBTF:    "bpf_user_pt_regs_t",
			Flags:         ContractAllowTailCall | ContractOpaqueCtx | ContractAllowTargetSlash,
		},
		{
			ID:            71,
			Name:          "usdt.s",
			SectionPrefix: "usdt.s",
			Match:         MatchPrefixColon,
			ProgType:      eb.Kprobe,
			ContextName:   "Probe",
			ContextBTF:    "bpf_user_pt_regs_t",
			Flags:         ContractSleepable | ContractAllowTailCall | ContractOpaqueCtx | ContractAllowTargetSlash,
		},
		{
			ID:            72,
			Name:          "kprobe.multi",
			SectionPrefix: "kprobe.multi",
			Match:         MatchPrefixSlash,
			ProgType:      eb.Kprobe,
			AttachType:    eb.AttachTraceKprobeMulti,
			ContextName:   "Probe",
			ContextBTF:    "bpf_user_pt_regs_t",
			Flags:         ContractAllowTailCall | ContractHasAttachType | ContractOpaqueCtx,
		},
		{
			ID:            73,
			Name:          "kretprobe.multi",
			SectionPrefix: "kretprobe.multi",
			Match:         MatchPrefixSlash,
			ProgType:      eb.Kprobe,
			AttachType:    eb.AttachTraceKprobeMulti,
			ContextName:   "RetProbe",
			ContextBTF:    "bpf_user_pt_regs_t",
			Flags:         ContractAllowTailCall | ContractHasAttachType | ContractOpaqueCtx,
			Fields: []ContextField{
				{Method: "ReturnValue", Member: "ax", Offset: 80, Size: asm.DWord, Path: ""},
			},
		},
		{
			ID:            74,
			Name:          "uprobe.multi",
			SectionPrefix: "uprobe.multi",
			Match:         MatchPrefixSlash,
			ProgType:      eb.Kprobe,
			AttachType:    eb.AttachTraceUprobeMulti,
			ContextName:   "Probe",
			ContextBTF:    "bpf_user_pt_regs_t",
			Flags:         ContractAllowTailCall | ContractHasAttachType | ContractOpaqueCtx | ContractAllowTargetSlash,
		},
		{
			ID:            75,
			Name:          "uretprobe.multi",
			SectionPrefix: "uretprobe.multi",
			Match:         MatchPrefixSlash,
			ProgType:      eb.Kprobe,
			AttachType:    eb.AttachTraceUprobeMulti,
			ContextName:   "RetProbe",
			ContextBTF:    "bpf_user_pt_regs_t",
			Flags:         ContractAllowTailCall | ContractHasAttachType | ContractOpaqueCtx | ContractAllowTargetSlash,
			Fields: []ContextField{
				{Method: "ReturnValue", Member: "ax", Offset: 80, Size: asm.DWord, Path: ""},
			},
		},
		{
			ID:            103,
			Name:          "uprobe.multi.s",
			SectionPrefix: "uprobe.multi.s",
			Match:         MatchPrefixSlash,
			ProgType:      eb.Kprobe,
			AttachType:    eb.AttachTraceUprobeMulti,
			ContextName:   "Probe",
			ContextBTF:    "bpf_user_pt_regs_t",
			Flags:         ContractSleepable | ContractAllowTailCall | ContractHasAttachType | ContractOpaqueCtx | ContractAllowTargetSlash,
		},
		{
			ID:            104,
			Name:          "uretprobe.multi.s",
			SectionPrefix: "uretprobe.multi.s",
			Match:         MatchPrefixSlash,
			ProgType:      eb.Kprobe,
			AttachType:    eb.AttachTraceUprobeMulti,
			ContextName:   "RetProbe",
			ContextBTF:    "bpf_user_pt_regs_t",
			Flags:         ContractSleepable | ContractAllowTailCall | ContractHasAttachType | ContractOpaqueCtx | ContractAllowTargetSlash,
			Fields: []ContextField{
				{Method: "ReturnValue", Member: "ax", Offset: 80, Size: asm.DWord, Path: ""},
			},
		},
		{
			ID:            105,
			Name:          "kprobe.session",
			SectionPrefix: "kprobe.session",
			Match:         MatchPrefixSlash,
			ProgType:      eb.Kprobe,
			AttachType:    eb.AttachTraceKprobeSession,
			ContextName:   "Probe",
			ContextBTF:    "bpf_user_pt_regs_t",
			Flags:         ContractAllowTailCall | ContractHasAttachType | ContractOpaqueCtx,
		},
		{
			ID:            106,
			Name:          "uprobe.session",
			SectionPrefix: "uprobe.session",
			Match:         MatchPrefixSlash,
			ProgType:      eb.Kprobe,
			AttachType:    eb.AttachTraceUprobeMulti,
			ContextName:   "Probe",
			ContextBTF:    "bpf_user_pt_regs_t",
			Flags:         ContractAllowTailCall | ContractHasAttachType | ContractOpaqueCtx | ContractAllowTargetSlash,
		},
		{
			ID:            107,
			Name:          "fsession",
			SectionPrefix: "fsession",
			Match:         MatchPrefixSlash,
			ProgType:      eb.Tracing,
			AttachType:    eb.AttachTraceFSession,
			ContextName:   "Tracing",
			Flags:         ContractHasAttachType | ContractOpaqueCtx,
		},
		{
			ID:            108,
			Name:          "tracepoint.s",
			SectionPrefix: "tracepoint.s",
			Match:         MatchPrefixSlash,
			ProgType:      eb.TracePoint,
			ContextName:   "Tracepoint",
			Flags:         ContractSleepable | ContractAllowTailCall | ContractOpaqueCtx | ContractAllowBare,
		},
		{
			ID:            109,
			Name:          "raw_tp.s",
			SectionPrefix: "raw_tp.s",
			Match:         MatchPrefixSlash,
			ProgType:      eb.RawTracepoint,
			ContextName:   "RawTracepoint",
			Flags:         ContractSleepable | ContractAllowTailCall | ContractOpaqueCtx,
		},
		{
			ID:            110,
			Name:          "fentry.multi",
			SectionPrefix: "fentry.multi",
			Match:         MatchPrefixSlash,
			ProgType:      eb.Tracing,
			AttachType:    eb.AttachTraceFEntry,
			ContextName:   "Tracing",
			Flags:         ContractHasAttachType | ContractOpaqueCtx,
		},
		{
			ID:            111,
			Name:          "fexit.multi",
			SectionPrefix: "fexit.multi",
			Match:         MatchPrefixSlash,
			ProgType:      eb.Tracing,
			AttachType:    eb.AttachTraceFExit,
			ContextName:   "Tracing",
			Flags:         ContractHasAttachType | ContractOpaqueCtx,
		},
		{
			ID:            112,
			Name:          "fsession.multi",
			SectionPrefix: "fsession.multi",
			Match:         MatchPrefixSlash,
			ProgType:      eb.Tracing,
			AttachType:    eb.AttachTraceFSession,
			ContextName:   "Tracing",
			Flags:         ContractHasAttachType | ContractOpaqueCtx,
		},
		{
			ID:            76,
			Name:          "xdp",
			SectionPrefix: "xdp",
			ProgType:      eb.XDP,
			AttachType:    eb.AttachXDP,
			ContextName:   "XDP",
			Flags:         ContractPacketDirect | ContractAllowTailCall | ContractHasAttachType | ContractOpaqueCtx,
			Verdicts:      VerdictsXDP,
		},
		{
			ID:            77,
			Name:          "xdp.frags",
			SectionPrefix: "xdp.frags",
			ProgType:      eb.XDP,
			AttachType:    eb.AttachXDP,
			ContextName:   "XDP",
			Flags:         ContractPacketDirect | ContractAllowTailCall | ContractHasAttachType | ContractOpaqueCtx | ContractXDPFrags,
			Verdicts:      VerdictsXDP,
		},
		{
			ID:            78,
			Name:          "xdp/devmap",
			SectionPrefix: "xdp/devmap",
			ProgType:      eb.XDP,
			AttachType:    eb.AttachXDPDevMap,
			ContextName:   "XDP",
			Flags:         ContractPacketDirect | ContractAllowTailCall | ContractHasAttachType | ContractOpaqueCtx,
			Verdicts:      VerdictsXDP,
		},
		{
			ID:            79,
			Name:          "xdp/cpumap",
			SectionPrefix: "xdp/cpumap",
			ProgType:      eb.XDP,
			AttachType:    eb.AttachXDPCPUMap,
			ContextName:   "XDP",
			Flags:         ContractPacketDirect | ContractAllowTailCall | ContractHasAttachType | ContractOpaqueCtx,
			Verdicts:      VerdictsXDP,
		},
		{
			ID:            80,
			Name:          "xdp.frags/devmap",
			SectionPrefix: "xdp.frags/devmap",
			ProgType:      eb.XDP,
			AttachType:    eb.AttachXDPDevMap,
			ContextName:   "XDP",
			Flags:         ContractPacketDirect | ContractAllowTailCall | ContractHasAttachType | ContractOpaqueCtx | ContractXDPFrags,
			Verdicts:      VerdictsXDP,
		},
		{
			ID:            81,
			Name:          "xdp.frags/cpumap",
			SectionPrefix: "xdp.frags/cpumap",
			ProgType:      eb.XDP,
			AttachType:    eb.AttachXDPCPUMap,
			ContextName:   "XDP",
			Flags:         ContractPacketDirect | ContractAllowTailCall | ContractHasAttachType | ContractOpaqueCtx | ContractXDPFrags,
			Verdicts:      VerdictsXDP,
		},
		{
			ID:            82,
			Name:          "cgroup/sock_create",
			SectionPrefix: "cgroup/sock_create",
			ProgType:      eb.CGroupSock,
			AttachType:    eb.AttachCGroupInetSockCreate,
			ContextName:   "Sock",
			ContextBTF:    "bpf_sock",
			Flags:         ContractHasAttachType | ContractOpaqueCtx,
			Verdicts:      VerdictsBinary,
			Fields: []ContextField{
				{Method: "Family", Member: "family", Offset: 4, Size: asm.Word, Path: "bpf_sock.family"},
				{Method: "Type", Member: "type", Offset: 8, Size: asm.Word, Path: "bpf_sock.type"},
				{Method: "Protocol", Member: "protocol", Offset: 12, Size: asm.Word, Path: "bpf_sock.protocol"},
			},
		},
		{
			ID:            83,
			Name:          "cgroup/sock_release",
			SectionPrefix: "cgroup/sock_release",
			ProgType:      eb.CGroupSock,
			AttachType:    eb.AttachCgroupInetSockRelease,
			ContextName:   "Sock",
			ContextBTF:    "bpf_sock",
			Flags:         ContractHasAttachType | ContractOpaqueCtx,
			Verdicts:      VerdictsBinary,
			Fields: []ContextField{
				{Method: "Family", Member: "family", Offset: 4, Size: asm.Word, Path: "bpf_sock.family"},
				{Method: "Type", Member: "type", Offset: 8, Size: asm.Word, Path: "bpf_sock.type"},
				{Method: "Protocol", Member: "protocol", Offset: 12, Size: asm.Word, Path: "bpf_sock.protocol"},
			},
		},
		{
			ID:            84,
			Name:          "cgroup/post_bind4",
			SectionPrefix: "cgroup/post_bind4",
			ProgType:      eb.CGroupSock,
			AttachType:    eb.AttachCGroupInet4PostBind,
			ContextName:   "Sock",
			ContextBTF:    "bpf_sock",
			Flags:         ContractHasAttachType | ContractOpaqueCtx,
			Verdicts:      VerdictsBinary,
			Fields: []ContextField{
				{Method: "Family", Member: "family", Offset: 4, Size: asm.Word, Path: "bpf_sock.family"},
				{Method: "Type", Member: "type", Offset: 8, Size: asm.Word, Path: "bpf_sock.type"},
				{Method: "Protocol", Member: "protocol", Offset: 12, Size: asm.Word, Path: "bpf_sock.protocol"},
			},
		},
		{
			ID:            85,
			Name:          "cgroup/post_bind6",
			SectionPrefix: "cgroup/post_bind6",
			ProgType:      eb.CGroupSock,
			AttachType:    eb.AttachCGroupInet6PostBind,
			ContextName:   "Sock",
			ContextBTF:    "bpf_sock",
			Flags:         ContractHasAttachType | ContractOpaqueCtx,
			Verdicts:      VerdictsBinary,
			Fields: []ContextField{
				{Method: "Family", Member: "family", Offset: 4, Size: asm.Word, Path: "bpf_sock.family"},
				{Method: "Type", Member: "type", Offset: 8, Size: asm.Word, Path: "bpf_sock.type"},
				{Method: "Protocol", Member: "protocol", Offset: 12, Size: asm.Word, Path: "bpf_sock.protocol"},
			},
		},
		{
			ID:            86,
			Name:          "cgroup/bind4",
			SectionPrefix: "cgroup/bind4",
			ProgType:      eb.CGroupSockAddr,
			AttachType:    eb.AttachCGroupInet4Bind,
			ContextName:   "SockAddr",
			ContextBTF:    "bpf_sock_addr",
			Flags:         ContractHasAttachType | ContractOpaqueCtx,
			Verdicts:      VerdictsBinary,
			Fields: []ContextField{
				{Method: "Family", Member: "family", Offset: 28, Size: asm.Word, Path: "bpf_sock_addr.family"},
				{Method: "Type", Member: "type", Offset: 32, Size: asm.Word, Path: "bpf_sock_addr.type"},
				{Method: "Protocol", Member: "protocol", Offset: 36, Size: asm.Word, Path: "bpf_sock_addr.protocol"},
			},
		},
		{
			ID:            87,
			Name:          "cgroup/bind6",
			SectionPrefix: "cgroup/bind6",
			ProgType:      eb.CGroupSockAddr,
			AttachType:    eb.AttachCGroupInet6Bind,
			ContextName:   "SockAddr",
			ContextBTF:    "bpf_sock_addr",
			Flags:         ContractHasAttachType | ContractOpaqueCtx,
			Verdicts:      VerdictsBinary,
			Fields: []ContextField{
				{Method: "Family", Member: "family", Offset: 28, Size: asm.Word, Path: "bpf_sock_addr.family"},
				{Method: "Type", Member: "type", Offset: 32, Size: asm.Word, Path: "bpf_sock_addr.type"},
				{Method: "Protocol", Member: "protocol", Offset: 36, Size: asm.Word, Path: "bpf_sock_addr.protocol"},
			},
		},
		{
			ID:            88,
			Name:          "cgroup/connect4",
			SectionPrefix: "cgroup/connect4",
			ProgType:      eb.CGroupSockAddr,
			AttachType:    eb.AttachCGroupInet4Connect,
			ContextName:   "SockAddr",
			ContextBTF:    "bpf_sock_addr",
			Flags:         ContractHasAttachType | ContractOpaqueCtx,
			Verdicts:      VerdictsBinary,
			Fields: []ContextField{
				{Method: "Family", Member: "family", Offset: 28, Size: asm.Word, Path: "bpf_sock_addr.family"},
				{Method: "Type", Member: "type", Offset: 32, Size: asm.Word, Path: "bpf_sock_addr.type"},
				{Method: "Protocol", Member: "protocol", Offset: 36, Size: asm.Word, Path: "bpf_sock_addr.protocol"},
			},
		},
		{
			ID:            89,
			Name:          "cgroup/connect6",
			SectionPrefix: "cgroup/connect6",
			ProgType:      eb.CGroupSockAddr,
			AttachType:    eb.AttachCGroupInet6Connect,
			ContextName:   "SockAddr",
			ContextBTF:    "bpf_sock_addr",
			Flags:         ContractHasAttachType | ContractOpaqueCtx,
			Verdicts:      VerdictsBinary,
			Fields: []ContextField{
				{Method: "Family", Member: "family", Offset: 28, Size: asm.Word, Path: "bpf_sock_addr.family"},
				{Method: "Type", Member: "type", Offset: 32, Size: asm.Word, Path: "bpf_sock_addr.type"},
				{Method: "Protocol", Member: "protocol", Offset: 36, Size: asm.Word, Path: "bpf_sock_addr.protocol"},
			},
		},
		{
			ID:            90,
			Name:          "cgroup/getpeername4",
			SectionPrefix: "cgroup/getpeername4",
			ProgType:      eb.CGroupSockAddr,
			AttachType:    eb.AttachCgroupInet4GetPeername,
			ContextName:   "SockAddr",
			ContextBTF:    "bpf_sock_addr",
			Flags:         ContractHasAttachType | ContractOpaqueCtx,
			Verdicts:      VerdictsBinary,
			Fields: []ContextField{
				{Method: "Family", Member: "family", Offset: 28, Size: asm.Word, Path: "bpf_sock_addr.family"},
				{Method: "Type", Member: "type", Offset: 32, Size: asm.Word, Path: "bpf_sock_addr.type"},
				{Method: "Protocol", Member: "protocol", Offset: 36, Size: asm.Word, Path: "bpf_sock_addr.protocol"},
			},
		},
		{
			ID:            91,
			Name:          "cgroup/getpeername6",
			SectionPrefix: "cgroup/getpeername6",
			ProgType:      eb.CGroupSockAddr,
			AttachType:    eb.AttachCgroupInet6GetPeername,
			ContextName:   "SockAddr",
			ContextBTF:    "bpf_sock_addr",
			Flags:         ContractHasAttachType | ContractOpaqueCtx,
			Verdicts:      VerdictsBinary,
			Fields: []ContextField{
				{Method: "Family", Member: "family", Offset: 28, Size: asm.Word, Path: "bpf_sock_addr.family"},
				{Method: "Type", Member: "type", Offset: 32, Size: asm.Word, Path: "bpf_sock_addr.type"},
				{Method: "Protocol", Member: "protocol", Offset: 36, Size: asm.Word, Path: "bpf_sock_addr.protocol"},
			},
		},
		{
			ID:            92,
			Name:          "cgroup/getsockname4",
			SectionPrefix: "cgroup/getsockname4",
			ProgType:      eb.CGroupSockAddr,
			AttachType:    eb.AttachCgroupInet4GetSockname,
			ContextName:   "SockAddr",
			ContextBTF:    "bpf_sock_addr",
			Flags:         ContractHasAttachType | ContractOpaqueCtx,
			Verdicts:      VerdictsBinary,
			Fields: []ContextField{
				{Method: "Family", Member: "family", Offset: 28, Size: asm.Word, Path: "bpf_sock_addr.family"},
				{Method: "Type", Member: "type", Offset: 32, Size: asm.Word, Path: "bpf_sock_addr.type"},
				{Method: "Protocol", Member: "protocol", Offset: 36, Size: asm.Word, Path: "bpf_sock_addr.protocol"},
			},
		},
		{
			ID:            93,
			Name:          "cgroup/getsockname6",
			SectionPrefix: "cgroup/getsockname6",
			ProgType:      eb.CGroupSockAddr,
			AttachType:    eb.AttachCgroupInet6GetSockname,
			ContextName:   "SockAddr",
			ContextBTF:    "bpf_sock_addr",
			Flags:         ContractHasAttachType | ContractOpaqueCtx,
			Verdicts:      VerdictsBinary,
			Fields: []ContextField{
				{Method: "Family", Member: "family", Offset: 28, Size: asm.Word, Path: "bpf_sock_addr.family"},
				{Method: "Type", Member: "type", Offset: 32, Size: asm.Word, Path: "bpf_sock_addr.type"},
				{Method: "Protocol", Member: "protocol", Offset: 36, Size: asm.Word, Path: "bpf_sock_addr.protocol"},
			},
		},
		{
			ID:            94,
			Name:          "cgroup/sendmsg4",
			SectionPrefix: "cgroup/sendmsg4",
			ProgType:      eb.CGroupSockAddr,
			AttachType:    eb.AttachCGroupUDP4Sendmsg,
			ContextName:   "SockAddr",
			ContextBTF:    "bpf_sock_addr",
			Flags:         ContractHasAttachType | ContractOpaqueCtx,
			Verdicts:      VerdictsBinary,
			Fields: []ContextField{
				{Method: "Family", Member: "family", Offset: 28, Size: asm.Word, Path: "bpf_sock_addr.family"},
				{Method: "Type", Member: "type", Offset: 32, Size: asm.Word, Path: "bpf_sock_addr.type"},
				{Method: "Protocol", Member: "protocol", Offset: 36, Size: asm.Word, Path: "bpf_sock_addr.protocol"},
			},
		},
		{
			ID:            95,
			Name:          "cgroup/sendmsg6",
			SectionPrefix: "cgroup/sendmsg6",
			ProgType:      eb.CGroupSockAddr,
			AttachType:    eb.AttachCGroupUDP6Sendmsg,
			ContextName:   "SockAddr",
			ContextBTF:    "bpf_sock_addr",
			Flags:         ContractHasAttachType | ContractOpaqueCtx,
			Verdicts:      VerdictsBinary,
			Fields: []ContextField{
				{Method: "Family", Member: "family", Offset: 28, Size: asm.Word, Path: "bpf_sock_addr.family"},
				{Method: "Type", Member: "type", Offset: 32, Size: asm.Word, Path: "bpf_sock_addr.type"},
				{Method: "Protocol", Member: "protocol", Offset: 36, Size: asm.Word, Path: "bpf_sock_addr.protocol"},
			},
		},
		{
			ID:            96,
			Name:          "cgroup/recvmsg4",
			SectionPrefix: "cgroup/recvmsg4",
			ProgType:      eb.CGroupSockAddr,
			AttachType:    eb.AttachCGroupUDP4Recvmsg,
			ContextName:   "SockAddr",
			ContextBTF:    "bpf_sock_addr",
			Flags:         ContractHasAttachType | ContractOpaqueCtx,
			Verdicts:      VerdictsBinary,
			Fields: []ContextField{
				{Method: "Family", Member: "family", Offset: 28, Size: asm.Word, Path: "bpf_sock_addr.family"},
				{Method: "Type", Member: "type", Offset: 32, Size: asm.Word, Path: "bpf_sock_addr.type"},
				{Method: "Protocol", Member: "protocol", Offset: 36, Size: asm.Word, Path: "bpf_sock_addr.protocol"},
			},
		},
		{
			ID:            97,
			Name:          "cgroup/recvmsg6",
			SectionPrefix: "cgroup/recvmsg6",
			ProgType:      eb.CGroupSockAddr,
			AttachType:    eb.AttachCGroupUDP6Recvmsg,
			ContextName:   "SockAddr",
			ContextBTF:    "bpf_sock_addr",
			Flags:         ContractHasAttachType | ContractOpaqueCtx,
			Verdicts:      VerdictsBinary,
			Fields: []ContextField{
				{Method: "Family", Member: "family", Offset: 28, Size: asm.Word, Path: "bpf_sock_addr.family"},
				{Method: "Type", Member: "type", Offset: 32, Size: asm.Word, Path: "bpf_sock_addr.type"},
				{Method: "Protocol", Member: "protocol", Offset: 36, Size: asm.Word, Path: "bpf_sock_addr.protocol"},
			},
		},
		{
			ID:            98,
			Name:          "cgroup/connect_unix",
			SectionPrefix: "cgroup/connect_unix",
			ProgType:      eb.CGroupSockAddr,
			AttachType:    eb.AttachCgroupUnixConnect,
			ContextName:   "SockAddr",
			ContextBTF:    "bpf_sock_addr",
			Flags:         ContractHasAttachType | ContractOpaqueCtx,
			Verdicts:      VerdictsBinary,
			Fields: []ContextField{
				{Method: "Family", Member: "family", Offset: 28, Size: asm.Word, Path: "bpf_sock_addr.family"},
				{Method: "Type", Member: "type", Offset: 32, Size: asm.Word, Path: "bpf_sock_addr.type"},
				{Method: "Protocol", Member: "protocol", Offset: 36, Size: asm.Word, Path: "bpf_sock_addr.protocol"},
			},
		},
		{
			ID:            99,
			Name:          "cgroup/sendmsg_unix",
			SectionPrefix: "cgroup/sendmsg_unix",
			ProgType:      eb.CGroupSockAddr,
			AttachType:    eb.AttachCgroupUnixSendmsg,
			ContextName:   "SockAddr",
			ContextBTF:    "bpf_sock_addr",
			Flags:         ContractHasAttachType | ContractOpaqueCtx,
			Verdicts:      VerdictsBinary,
			Fields: []ContextField{
				{Method: "Family", Member: "family", Offset: 28, Size: asm.Word, Path: "bpf_sock_addr.family"},
				{Method: "Type", Member: "type", Offset: 32, Size: asm.Word, Path: "bpf_sock_addr.type"},
				{Method: "Protocol", Member: "protocol", Offset: 36, Size: asm.Word, Path: "bpf_sock_addr.protocol"},
			},
		},
		{
			ID:            100,
			Name:          "cgroup/recvmsg_unix",
			SectionPrefix: "cgroup/recvmsg_unix",
			ProgType:      eb.CGroupSockAddr,
			AttachType:    eb.AttachCgroupUnixRecvmsg,
			ContextName:   "SockAddr",
			ContextBTF:    "bpf_sock_addr",
			Flags:         ContractHasAttachType | ContractOpaqueCtx,
			Verdicts:      VerdictsBinary,
			Fields: []ContextField{
				{Method: "Family", Member: "family", Offset: 28, Size: asm.Word, Path: "bpf_sock_addr.family"},
				{Method: "Type", Member: "type", Offset: 32, Size: asm.Word, Path: "bpf_sock_addr.type"},
				{Method: "Protocol", Member: "protocol", Offset: 36, Size: asm.Word, Path: "bpf_sock_addr.protocol"},
			},
		},
		{
			ID:            101,
			Name:          "cgroup/getpeername_unix",
			SectionPrefix: "cgroup/getpeername_unix",
			ProgType:      eb.CGroupSockAddr,
			AttachType:    eb.AttachCgroupUnixGetpeername,
			ContextName:   "SockAddr",
			ContextBTF:    "bpf_sock_addr",
			Flags:         ContractHasAttachType | ContractOpaqueCtx,
			Verdicts:      VerdictsBinary,
			Fields: []ContextField{
				{Method: "Family", Member: "family", Offset: 28, Size: asm.Word, Path: "bpf_sock_addr.family"},
				{Method: "Type", Member: "type", Offset: 32, Size: asm.Word, Path: "bpf_sock_addr.type"},
				{Method: "Protocol", Member: "protocol", Offset: 36, Size: asm.Word, Path: "bpf_sock_addr.protocol"},
			},
		},
		{
			ID:            102,
			Name:          "cgroup/getsockname_unix",
			SectionPrefix: "cgroup/getsockname_unix",
			ProgType:      eb.CGroupSockAddr,
			AttachType:    eb.AttachCgroupUnixGetsockname,
			ContextName:   "SockAddr",
			ContextBTF:    "bpf_sock_addr",
			Flags:         ContractHasAttachType | ContractOpaqueCtx,
			Verdicts:      VerdictsBinary,
			Fields: []ContextField{
				{Method: "Family", Member: "family", Offset: 28, Size: asm.Word, Path: "bpf_sock_addr.family"},
				{Method: "Type", Member: "type", Offset: 32, Size: asm.Word, Path: "bpf_sock_addr.type"},
				{Method: "Protocol", Member: "protocol", Offset: 36, Size: asm.Word, Path: "bpf_sock_addr.protocol"},
			},
		},
	}
}

func cloneC(c ContractSpec) ContractSpec { c.Fields = slices.Clone(c.Fields); return c }

func ContractSpecs() []ContractSpec {
	out := slices.Clone(contractSpecTable)
	for i := range out {
		out[i].Fields = slices.Clone(out[i].Fields)
	}
	return out
}

func LookupContractBySection(sec string) (z ContractSpec, _ bool) {
	if sec == "" || st.TrimSpace(sec) != sec || st.ContainsAny(sec, "\x00\r\n") {
		return z, false
	}
	if sec == "tc" {
		sec = "classifier"
	} else if sec == "cgroup/sock" {
		sec = "cgroup/sock_create"
	}
	if c, ok := findSpec(contractSpecTable, func(c ContractSpec) bool {
		return c.SectionPrefix == sec && (c.Match == MatchExact || c.Flags&ContractAllowBare != 0)
	}); ok {
		return cloneC(c), true
	}
	for _, c := range contractSpecTable {
		if c.Match == MatchExact || !st.HasPrefix(sec, c.SectionPrefix+"/") {
			continue
		}
		t := sec[len(c.SectionPrefix)+1:]
		if t == "" {
			return z, false
		}
		if c.SectionPrefix == "tracepoint" || c.SectionPrefix == "tracepoint.s" {
			cat, ev, ok := st.Cut(t, "/")
			if !ok || cat == "" || ev == "" || st.ContainsRune(ev, '/') {
				return z, false
			}
		} else if c.Match == MatchPrefixColon {
			if i := st.LastIndexByte(t, ':'); i <= 0 || i == len(t)-1 {
				return z, false
			}
		} else if c.Flags&ContractAllowTargetSlash == 0 && st.ContainsRune(t, '/') {
			return z, false
		}
		return cloneC(c), true
	}
	return z, false
}

func LookupContractByName(n string) (z ContractSpec, _ bool) {
	if n == "" {
		return z, false
	}
	if c, ok := findSpec(contractSpecTable, func(c ContractSpec) bool { return c.Name == n }); ok {
		return cloneC(c), true
	}
	c, ok := findSpec(contractSpecTable, func(c ContractSpec) bool { return c.SectionPrefix == n })
	return cloneC(c), ok
}

// ValidateFreplaceTarget enforces freplace attach guards.
func ValidateFreplaceTarget(target ContractSpec) error {
	if target.Flags&ContractSleepable != 0 {
		return ef("freplace: cannot attach to sleepable target %s", target.Name)
	}
	if target.ProgType == eb.RawTracepointWritable {
		return ef("freplace: cannot attach to writable raw_tp target %s", target.Name)
	}
	if target.AttachType == eb.AttachTraceIter {
		return ef("freplace: cannot attach to iterator target %s", target.Name)
	}
	return nil
}

func VerdictABIValue(spec ContractSpec, v uint8) (int32, bool) {
	if !spec.Verdicts.Allows(v) {
		return 0, false
	}
	switch spec.Verdicts &^ 0xff {
	case verdictABIBinary:
		return int32(v), true
	case verdictABIXDP:
		return [6]int32{1, 2, 0, 3, 4, 0}[v], true
	case verdictABITC:
		return [7]int32{2, 0, -1, 0, 7, 0, 0}[v], true
	case verdictABIFlowDissector:
		return [7]int32{0, 1, 0, 0, 0, 0, 129}[v], true
	}
	return 0, false
}

func fvar(n string, t ty.Type) *ty.Var { return ty.NewField(token.NoPos, nil, n, t, false) }

func unT(t ty.Type) ty.Type { return ty.Unalias(t).Underlying() }

func ef(f string, a ...any) error { return diag.Errorf(f, a...) }

func eqT(a, b ty.Type) bool { return ty.Identical(ty.Unalias(a), ty.Unalias(b)) }

func tupTypes(t *ty.Tuple) []ty.Type {
	if t == nil || t.Len() == 0 {
		return nil
	}
	o := make([]ty.Type, t.Len())
	for i := range o {
		o[i] = t.At(i).Type()
	}
	return o
}

func sigArgs(s *ty.Signature) []ty.Type {
	if s == nil {
		return nil
	}
	if r := s.Recv(); r != nil {
		return append([]ty.Type{r.Type()}, tupTypes(s.Params())...)
	}
	return tupTypes(s.Params())
}

func TrampolineBasicKind(t btf.Type) ty.BasicKind {
	iv, ok := btf.UnderlyingType(t).(*btf.Int)
	if !ok {
		return ty.Invalid
	}
	if iv.Encoding == btf.Bool && iv.Size == 1 {
		return ty.Bool
	}
	ks := [4]ty.BasicKind{ty.Uint8, ty.Uint16, ty.Uint32, ty.Uint64}
	if iv.Encoding == btf.Signed {
		ks = [4]ty.BasicKind{ty.Int8, ty.Int16, ty.Int32, ty.Int64}
	} else if iv.Encoding != btf.Unsigned {
		return ty.Invalid
	}
	for i, sz := range [4]uint32{1, 2, 4, 8} {
		if iv.Size == sz {
			return ks[i]
		}
	}
	return ty.Invalid
}

func IsBTFStructPointerNamed(t btf.Type, n string) bool {
	p, ok := btf.UnderlyingType(t).(*btf.Pointer)
	if !ok {
		return false
	}
	s, ok := btf.UnderlyingType(p.Target).(*btf.Struct)
	return ok && s.Name == n
}

func FixedWidthBasicKind(t ty.Type) ty.BasicKind {
	if b, ok := unT(t).(*ty.Basic); ok {
		if k := b.Kind(); k == ty.Bool || k >= ty.Int8 && k <= ty.Int64 || k >= ty.Uint8 && k <= ty.Uint64 {
			return k
		}
	}
	return ty.Invalid
}

type ABIKind uint8

const (
	RegABI ABIKind = iota
	FrameABI
)

type (
	SliceFrameLayout  struct{ DataOffset, LenOffset, CapOffset int64 }
	StringFrameLayout struct{ DataOffset, LenOffset int64 }
	ABIField          struct {
		Name                    string
		SourceType, Storage     ty.Type
		Offset, Size, Alignment int64
		Slice                   *SliceFrameLayout
		String                  *StringFrameLayout
		Function                *FunctionValueFrameLayout
	}
	FunctionValueFrameLayout struct {
		TargetIR      *Func
		TagOffset     int64
		CaptureFields []ABIField
	}
	ABIFrame struct {
		Type            *ty.Struct
		Fields          []ABIField
		Size, Alignment int
	}
	CallLayout struct {
		Kind                                            ABIKind
		Arguments, Results                              ABIFrame
		HasResults, HasAsyncFailure                     bool
		RegPair16                                       bool
		AsyncFailureIndex, SourceArgCount, CaptureCount int
	}
	SubprogramResultLayout struct {
		Type            ty.Type
		Offsets         []int64
		Size, Alignment int
	}
)

// PlanSubprogramABI plans the BPF calling convention for fn using the default target.
func PlanSubprogramABI(fn *Func, sz ty.Sizes, async bool, fnP map[*Value]FunctionParameterPlan, ifm map[*Value]ty.Type) (CallLayout, error) {
	return PlanSubprogramABIForTarget(fn, sz, nil, async, fnP, ifm)
}

// PlanSubprogramABIForTarget plans the BPF calling convention for fn under target.
// When target enables HasRegPairRet16, <=16B value structs may pass in registers
// and 16-byte pairs/structs (string, (T, error), 2x64b struct) return in R0:R2.
func PlanSubprogramABIForTarget(fn *Func, sz ty.Sizes, target *isa.Target, async bool, fnP map[*Value]FunctionParameterPlan, ifm map[*Value]ty.Type) (z CallLayout, _ error) {
	if fn == nil || sz == nil || fn.Signature == nil {
		return z, ef("subprogram ABI requires a typed IR function and target sizes")
	}
	cb, fp := map[int]FunctionParameterPlan{}, map[int]bool{}
	for p, pl := range fnP {
		if p == nil || p.Function != fn || pl.Parameter != p || pl.Target == nil || pl.Index < 0 || pl.Index >= len(fn.Params) || fn.Value(fn.Params[pl.Index]) != p {
			return z, ef("function parameter IR ABI plan is incomplete")
		}
		if len(pl.FreeVars) != len(pl.Target.FreeVars) {
			return z, ef("function parameter IR ABI plan has an incomplete callback capture layout")
		}
		cb[pl.Index], fp[pl.Index] = pl, true
	}
	for i, id := range fn.Params {
		if p := fn.Value(id); p != nil && ifm[p] != nil {
			fp[i] = true
		}
	}
	fvs := make([]ty.Type, len(fn.FreeVars))
	for i, id := range fn.FreeVars {
		fv := fn.Value(id)
		if fv == nil || fv.Type == nil {
			return z, ef("closure capture in %s has no type", fn.Name)
		}
		fvs[i] = fv.Type
	}
	return PlanSubprogramABISignatureForTarget(fn.Signature, fvs, sz, target, async, cb, fp, IsBoundMethodThunk(fn))
}

// PlanSubprogramABISignature plans the BPF calling convention for sig using the default target.
func PlanSubprogramABISignature(sig *ty.Signature, fvs []ty.Type, sz ty.Sizes, async bool, cb map[int]FunctionParameterPlan, fp map[int]bool, force ...bool) (CallLayout, error) {
	return PlanSubprogramABISignatureForTarget(sig, fvs, sz, nil, async, cb, fp, force...)
}

// PlanSubprogramABISignatureForTarget plans the BPF calling convention for sig
// under target.
func PlanSubprogramABISignatureForTarget(sig *ty.Signature, fvs []ty.Type, sz ty.Sizes, target *isa.Target, async bool, cb map[int]FunctionParameterPlan, fp map[int]bool, force ...bool) (z CallLayout, err error) {
	if sig == nil || sz == nil {
		return z, ef("subprogram ABI requires a typed function signature and target sizes")
	}
	if err = ValidateSubprogramSignature(isa.Current.Subprogram, sig, fp); err != nil {
		return z, err
	}
	regPairTarget := target != nil && target.HasRegPairRet16
	retPair16 := regPairTarget && SupportsRegPairRet16(sig, sz)
	args := append(sigArgs(sig), fvs...)
	regs := SignatureArgumentRegisterCountForTarget(sig, sz, regPairTarget) + len(fvs)
	if async {
		regs++
	}
	if !retPair16 && SubprogramUsesIndirectResult(sig) {
		regs++
	}
	hasStringBlockingRegABI := SignatureHasStringValue(sig)
	if retPair16 {
		hasStringBlockingRegABI = slices.ContainsFunc(sigArgs(sig), IsStringType)
	}
	l := CallLayout{
		Kind:              RegABI,
		HasResults:        sig.Results().Len() != 0,
		HasAsyncFailure:   async,
		RegPair16:         retPair16,
		AsyncFailureIndex: len(args),
		SourceArgCount:    SignatureArgumentCount(sig),
		CaptureCount:      len(fvs),
	}
	forceFrame := (len(force) != 0 && force[0]) || sig.Variadic() || regs > len(isa.Current.Subprogram.ArgumentRegisters) || SignatureHasPointerParameter(sig) || hasStringBlockingRegABI || len(fp) != 0
	if !forceFrame {
		if async {
			l.AsyncFailureIndex = regs - 1
		}
		return l, nil
	}
	l.Kind = FrameABI
	l.RegPair16 = false
	if async {
		args = append(args, ty.NewPointer(ty.Typ[ty.Uint32]))
	}
	if l.Arguments, err = MakeABIFrame("arg", args, sz, cb); err != nil {
		return z, diag.Wrap("argument frame", err)
	}
	if l.HasResults {
		if l.Results, err = MakeABIFrame("result", tupTypes(sig.Results()), sz, nil); err != nil {
			return z, diag.Wrap("result frame", err)
		}
	}
	return l, nil
}

func MakeABIFrame(pfx string, srcs []ty.Type, sz ty.Sizes, fnP map[int]FunctionParameterPlan) (z ABIFrame, err error) {
	fs, stors, fls := make([]*ty.Var, len(srcs)), make([]ty.Type, len(srcs)), map[int]*FunctionValueFrameLayout{}
	for i, src := range srcs {
		if src == nil {
			return z, ef("field %d has no source type", i)
		}
		t := ABIStorageType(src)
		if cb, ok := fnP[i]; ok {
			if t, fls[i], err = FunctionValueStorage(cb, sz); err != nil {
				return z, diag.Wrap(fmt.Sprintf("field %d callback descriptor", i+1), err)
			}
		}
		if t == nil {
			return z, ef("field %d of type %s has no frame representation", i+1, src)
		}
		stors[i], fs[i] = t, fvar(pfx+strconv.Itoa(i), t)
	}
	return MakeABIFrameLayout(srcs, stors, fs, fls, sz)
}

func MakeABIFrameLayout(srcs, stors []ty.Type, fs []*ty.Var, fls map[int]*FunctionValueFrameLayout, sz ty.Sizes) (z ABIFrame, _ error) {
	s := ty.NewStruct(fs, nil)
	size, align := sz.Sizeof(s), sz.Alignof(s)
	if size < 0 || size > isa.MaxStackBytes || align <= 0 || align > 8 {
		return z, ef("frame has unsupported size %d or alignment %d", size, align)
	}
	offs, fr := sz.Offsetsof(fs), ABIFrame{
		Type:      s,
		Fields:    make([]ABIField, len(fs)),
		Size:      int(size),
		Alignment: int(align),
	}
	for i, src := range srcs {
		off, fsz, fal := offs[i], sz.Sizeof(stors[i]), sz.Alignof(stors[i])
		if off < 0 || fsz < 0 || fal <= 0 || fal > 8 || off > size || fsz > size-off {
			return z, ef("field %d is outside the frame layout", i+1)
		}
		f := &fr.Fields[i]
		*f = ABIField{
			Name:       fs[i].Name(),
			SourceType: src,
			Storage:    stors[i],
			Offset:     off,
			Size:       fsz,
			Alignment:  fal,
			Function:   fls[i],
		}
		if sl, isS := SupportedSliceParameterType(src), IsStringType(src); sl || isS {
			n, k := 2, "string"
			if sl {
				n, k = 3, "slice"
			}
			ds, ok := unT(stors[i]).(*ty.Struct)
			if !ok {
				return z, ef("%s descriptor field %d is not a struct", k, i+1)
			}
			o := sz.Offsetsof(StructFields(ds))
			if len(o) != n {
				return z, ef("%s descriptor field %d has an invalid layout", k, i+1)
			}
			if sl {
				f.Slice = &SliceFrameLayout{o[0], o[1], o[2]}
			} else {
				f.String = &StringFrameLayout{o[0], o[1]}
			}
		}
	}
	return fr, nil
}

func FunctionValueStorage(pl FunctionParameterPlan, sz ty.Sizes) (ty.Type, *FunctionValueFrameLayout, error) {
	if pl.Target == nil || len(pl.FreeVars) != len(pl.Target.FreeVars) || sz == nil {
		return nil, nil, ef("callback target or capture layout is incomplete")
	}
	fs := []*ty.Var{fvar("target", ty.Typ[ty.Uint32])}
	for i, fv := range pl.FreeVars {
		if fv == nil || fv.Type == nil {
			return nil, nil, ef("capture %d has no type", i+1)
		}
		fs = append(fs, fvar("capture"+strconv.Itoa(i), fv.Type))
	}
	s, offs := ty.NewStruct(fs, nil), sz.Offsetsof(fs)
	if len(offs) != len(fs) {
		return nil, nil, ef("capture descriptor has an invalid target layout")
	}
	l := &FunctionValueFrameLayout{pl.Target, offs[0], make([]ABIField, len(pl.FreeVars))}
	for i, fv := range pl.FreeVars {
		t := fv.Type
		l.CaptureFields[i] = ABIField{
			Name:       fs[i+1].Name(),
			SourceType: t,
			Storage:    t,
			Offset:     offs[i+1],
			Size:       sz.Sizeof(t),
			Alignment:  sz.Alignof(t),
		}
	}
	return s, l, nil
}

func ABIStorageType(src ty.Type) ty.Type {
	if IsMapParameterType(src) || IsChannelType(src) || IsErrorType(src) || IsInterfaceType(src) {
		return ty.Typ[ty.Uint64]
	}
	if SupportedSliceParameterType(src) {
		if s, ok := unT(src).(*ty.Slice); ok {
			return ty.NewStruct([]*ty.Var{fvar("data", ty.NewPointer(s.Elem())), fvar("len", ty.Typ[ty.Int]), fvar("cap", ty.Typ[ty.Int])}, nil)
		}
	}
	if IsStringType(src) {
		return ty.NewStruct([]*ty.Var{fvar("data", ty.NewPointer(ty.Typ[ty.Byte])), fvar("len", ty.Typ[ty.Int])}, nil)
	}
	return src
}

func SignatureHasStringValue(s *ty.Signature) bool {
	return s != nil && (slices.ContainsFunc(sigArgs(s), IsStringType) || slices.ContainsFunc(tupTypes(s.Results()), IsStringType))
}

func ResolveStaticFunctionArgument(fn *Func, id ValueID) (*Func, []ValueID, bool) {
	v := fn.Value(id)
	if v == nil {
		return nil, nil, false
	}
	if v.Kind == ValFunc {
		if t := v.Callee; t != nil && t.Signature != nil && len(t.FreeVars) == 0 {
			return t, nil, true
		}
	} else if v.Kind == ValInstr && v.Def != nil {
		if a := v.Def.Args; v.Def.Operation == OpChangeType && len(a) == 1 {
			return ResolveStaticFunctionArgument(fn, a[0])
		} else if v.Def.Operation == OpMakeClosure && len(a) > 0 {
			if c := fn.Value(a[0]); c != nil && c.Kind == ValFunc && c.Callee != nil && c.Callee.Signature != nil && len(a)-1 == len(c.Callee.FreeVars) {
				return c.Callee, slices.Clone(a[1:]), true
			}
		}
	}
	return nil, nil, false
}

func ClosureCaptureNeedsNullGuard(fn *Func, fv *Value) bool {
	if fn == nil || fv == nil || fv.Type == nil || IsBoundMethodThunk(fn) && IsScalar(fv.Type) {
		return false
	}
	p, ok := unT(fv.Type).(*ty.Pointer)
	return ok && IsMemoryType(p.Elem())
}

func IsBoundMethodThunk(fn *Func) bool {
	if fn == nil || fn.Signature == nil || !st.HasPrefix(fn.Synthetic, "bound method wrapper for func ") ||
		fn.Signature.Recv() != nil || len(fn.TypeArgs) != 0 || len(fn.FreeVars) != 1 || len(fn.Blocks) != 1 || fn.Blocks[0] == nil || len(fn.Blocks[0].Instructions) != 2 {
		return false
	}
	fv, call, ret := fn.Value(fn.FreeVars[0]), fn.Blocks[0].Instructions[0], fn.Blocks[0].Instructions[1]
	if fv == nil || fv.Type == nil || call == nil || call.Operation != OpCall || call.Call == nil || call.Call.IsInvoke || len(call.Call.Args) != len(fn.Params)+1 || call.Call.Args[0] != fv.ID {
		return false
	}
	if p, ok := unT(fv.Type).(*ty.Pointer); ok && !IsMemoryType(p.Elem()) || !ok && !IsScalar(ty.Unalias(fv.Type)) {
		return false
	}
	c := call.Call.StaticCallee
	if c == nil || c.Signature == nil || c.Signature.Recv() == nil || c.Signature.TypeParams() != nil || len(c.TypeArgs) != 0 || len(c.FreeVars) != 0 || fn.PkgPath != c.PkgPath {
		return false
	}
	fp, cp, fr, cr := fn.Signature.Params(), c.Signature.Params(), fn.Signature.Results(), c.Signature.Results()
	if fp.Len() != cp.Len() || fr.Len() != cr.Len() || !ty.AssignableTo(fv.Type, c.Signature.Recv().Type()) {
		return false
	}
	for i, pid := range fn.Params {
		if p := fn.Value(pid); p == nil || call.Call.Args[i+1] != pid || !ty.AssignableTo(p.Type, cp.At(i).Type()) || !eqT(fp.At(i).Type(), cp.At(i).Type()) {
			return false
		}
	}
	for i := range fr.Len() {
		if !eqT(fr.At(i).Type(), cr.At(i).Type()) {
			return false
		}
	}
	return ret != nil && ret.Operation == OpReturn && (len(ret.Args) == 0 && fr.Len() == 0 || len(ret.Args) == 1 && ret.Args[0] == call.ID)
}

func ValidateKernelProjectionSignature(sig *ty.Signature, pkg string) error {
	if sig == nil {
		return nil
	}
	chk := func(ts []ty.Type, msg string) error {
		for _, t := range ts {
			if t != nil {
				if _, isP := unT(t).(*ty.Pointer); !isP {
					if _, ok := obj.KernelTypeRootName(ty.NewPointer(t), pkg); ok {
						return ef(msg, t)
					}
				}
			}
		}
		return nil
	}
	if r := sig.Recv(); r != nil {
		if err := chk([]ty.Type{r.Type()}, "KernelType projection receiver %s must be a pointer"); err != nil {
			return err
		}
	}
	if err := chk(tupTypes(sig.Params()), "KernelType projection parameter %s must be a pointer"); err != nil {
		return err
	}
	return chk(tupTypes(sig.Results()), "KernelType projection result %s cannot be returned by value")
}

func ValidateSubprogramSignature(_ isa.CallConvention, sig *ty.Signature, fp map[int]bool) error {
	if sig == nil || TypeContainsTypeParam(sig, map[ty.Type]bool{}) {
		return ef("called functions must be non-generic")
	}
	if err := ValidateKernelProjectionSignature(sig, "ruraq.dev"); err != nil {
		return err
	}
	isKernelIterElemPtr := func(t ty.Type) bool {
		ptr, ok := unT(t).(*ty.Pointer)
		if !ok {
			return false
		}
		named, ok := unT(ptr.Elem()).(*ty.Named)
		if !ok || named.Obj() == nil || named.Obj().Pkg() == nil || named.Obj().Pkg().Path() != "ruraq.dev" {
			return false
		}
		switch named.Obj().Name() {
		case "Task", "KernelVMA", "Cgroup", "KmemCache", "DMABuf":
			return true
		}
		return false
	}
	base := func(t ty.Type) bool { return IsScalar(t) || IsAggregateType(t) || IsStringType(t) }
	okV := func(t ty.Type) bool {
		return base(t) || SupportedSliceParameterType(t) || IsChannelType(t) || SupportedStackPointerParameter(t) || isKernelIterElemPtr(t)
	}
	idx := 0
	if r := sig.Recv(); r != nil {
		if !okV(r.Type()) {
			return ef("method receiver must be a supported value or pointer-to-local type")
		}
		idx = 1
	}
	const badP = "called function parameters must be supported scalars, fixed aggregates, scalar slices, bounded strings, or statically resolved channels; local pointers require proven non-nil stack storage"
	for _, pt := range tupTypes(sig.Params()) {
		if !IsErrorType(pt) && !IsMapParameterType(pt) {
			switch unT(pt).(type) {
			case *ty.Interface:
				if !fp[idx] {
					return diag.WrapCode(diag.CodeUnsupported, ef("interface-valued subprogram parameters require call-site specialization over a closed concrete type set"))
				}
			case *ty.Signature:
				if !fp[idx] {
					return ef(badP)
				}
			default:
				if !okV(pt) {
					if _, ok := unT(pt).(*ty.Pointer); ok {
						return ef("pointer argument must reference proven non-nil local stack storage")
					}
					return ef(badP)
				}
			}
		}
		idx++
	}
	rs := tupTypes(sig.Results())
	if len(rs) == 1 {
		if r := rs[0]; !base(r) && !IsChannelType(r) && !IsErrorType(r) {
			if IsSliceType(r) {
				return ef("called functions may not return slices because packet-backed slices cannot escape")
			}
			return ef("called functions may return one supported scalar, fixed aggregate, bounded string, or statically resolved channel")
		}
		return nil
	}
	for _, r := range rs {
		if !base(r) && !IsErrorType(r) {
			return ef("multiple return values must be supported scalars, fixed aggregates, or bounded strings")
		}
	}
	return nil
}

func SupportedStackPointerParameter(t ty.Type) bool {
	if t == nil {
		return false
	}
	p, ok := unT(t).(*ty.Pointer)
	return ok && (IsMemoryType(p.Elem()) || IsLocalAllocStructType(p.Elem()))
}

func SignatureHasPointerParameter(s *ty.Signature) bool {
	return s != nil && slices.ContainsFunc(tupTypes(s.Params()), SupportedStackPointerParameter)
}

func SubprogramUsesIndirectResult(s *ty.Signature) bool {
	return s != nil && (s.Results().Len() > 1 || s.Results().Len() == 1 && IsAggregateType(s.Results().At(0).Type()))
}

func SubprogramIndirectResultType(s *ty.Signature) (ty.Type, bool) {
	if !SubprogramUsesIndirectResult(s) {
		return nil, false
	}
	rs := tupTypes(s.Results())
	if len(rs) == 1 {
		return rs[0], true
	}
	fs := make([]*ty.Var, len(rs))
	for i, r := range rs {
		fs[i] = fvar("result"+strconv.Itoa(i), r)
	}
	return ty.NewStruct(fs, nil), true
}

func LayoutSubprogramResults(s *ty.Signature, sz ty.Sizes) (z SubprogramResultLayout, _ error) {
	if !SubprogramUsesIndirectResult(s) || sz == nil {
		return z, ef("function has no indirect result layout")
	}
	typ, ok := SubprogramIndirectResultType(s)
	if !ok {
		return z, ef("function has no indirect result type")
	}
	rs := tupTypes(s.Results())
	l := SubprogramResultLayout{
		Type:      typ,
		Offsets:   make([]int64, len(rs)),
		Size:      int(sz.Sizeof(typ)),
		Alignment: int(sz.Alignof(typ)),
	}
	if ds, ok := typ.(*ty.Struct); ok && len(rs) > 1 {
		l.Offsets = sz.Offsetsof(StructFields(ds))
	}
	if l.Size < 0 || l.Alignment <= 0 || l.Alignment > 8 {
		return z, ef("indirect result has an unsupported size or alignment")
	}
	for i, off := range l.Offsets {
		if rsz := sz.Sizeof(rs[i]); off < 0 || off > int64(l.Size) || rsz < 0 || rsz > int64(l.Size)-off {
			return z, ef("indirect result field %d exceeds its result layout", i)
		}
	}
	return l, nil
}

func SupportedSliceParameterType(t ty.Type) bool {
	if t == nil {
		return false
	}
	s, ok := unT(t).(*ty.Slice)
	return ok && IsScalar(s.Elem())
}

// ValueStructRegisterCount reports how many 64-bit argument registers a
// <= 16-byte aggregate value occupies under the register-pair return ABI.
func ValueStructRegisterCount(t ty.Type, sz ty.Sizes) (int, bool) {
	if t == nil || sz == nil || !IsAggregateType(t) {
		return 0, false
	}
	size := sz.Sizeof(t)
	if size <= 0 || size > 16 {
		return 0, false
	}
	return int((size + 7) / 8), true
}

// SupportsRegPairRet16 reports whether sig's results fit in the register-pair
// R0:R2 16-byte return register pair (string, <= 16B aggregate, or two
// single-register scalar/error results).
func SupportsRegPairRet16(sig *ty.Signature, sz ty.Sizes) bool {
	if sig == nil || sz == nil {
		return false
	}
	rs := tupTypes(sig.Results())
	switch len(rs) {
	case 1:
		if IsStringType(rs[0]) {
			return true
		}
		_, ok := ValueStructRegisterCount(rs[0], sz)
		return ok
	case 2:
		regWord := func(t ty.Type) bool {
			return IsScalar(t) || IsErrorType(t)
		}
		return regWord(rs[0]) && regWord(rs[1])
	default:
		return false
	}
}

func ArgumentRegisterCount(t ty.Type) int {
	return ArgumentRegisterCountForTarget(t, nil, false)
}

// ArgumentRegisterCountForTarget returns the number of BPF argument registers
// consumed by a parameter of type t.
func ArgumentRegisterCountForTarget(t ty.Type, sz ty.Sizes, regPair16 bool) int {
	if SupportedSliceParameterType(t) {
		return 3
	}
	if regPair16 {
		if words, ok := ValueStructRegisterCount(t, sz); ok {
			return words
		}
	}
	return 1
}

// SignatureArgumentRegisterCount returns the argument register count for s under the default target.
func SignatureArgumentRegisterCount(s *ty.Signature) int {
	return SignatureArgumentRegisterCountForTarget(s, nil, false)
}

// SignatureArgumentRegisterCountForTarget returns the total argument register
// count for s under the given register-pair ABI setting.
func SignatureArgumentRegisterCountForTarget(s *ty.Signature, sz ty.Sizes, regPair16 bool) (n int) {
	for _, t := range sigArgs(s) {
		n += ArgumentRegisterCountForTarget(t, sz, regPair16)
	}
	return n
}

// SignatureArgumentRegisterOffset returns the starting argument register index for parameter idx of s.
func SignatureArgumentRegisterOffset(s *ty.Signature, idx int) (int, error) {
	return SignatureArgumentRegisterOffsetForTarget(s, idx, nil, false)
}

// SignatureArgumentRegisterOffsetForTarget returns the starting argument
// register index for parameter idx of s.
func SignatureArgumentRegisterOffsetForTarget(s *ty.Signature, idx int, sz ty.Sizes, regPair16 bool) (off int, _ error) {
	args := sigArgs(s)
	if idx < 0 || idx >= len(args) {
		return 0, ef("argument %d has no matching parameter", idx+1)
	}
	for i, t := range args[:idx] {
		if t == nil {
			return 0, ef("argument %d has no matching parameter", i+1)
		}
		off += ArgumentRegisterCountForTarget(t, sz, regPair16)
	}
	return off, nil
}

func ValidateCall(c isa.CallConvention, s *ty.Signature, n int) error {
	return ValidateCallWithFunctionParameters(c, s, n, nil)
}

func ValidateCallWithFunctionParameters(c isa.CallConvention, s *ty.Signature, n int, fp map[int]bool) error {
	if err := ValidateSubprogramSignature(c, s, fp); err != nil {
		return err
	}
	if n != SignatureArgumentCount(s) {
		return ef("call has %d arguments for a signature with %d parameters", n, SignatureArgumentCount(s))
	}
	return nil
}

func SignatureArgumentCount(s *ty.Signature) int {
	if s == nil {
		return 0
	}
	if s.Recv() != nil {
		return s.Params().Len() + 1
	}
	return s.Params().Len()
}

func SignatureArgumentType(s *ty.Signature, i int) ty.Type {
	if a := sigArgs(s); i >= 0 && i < len(a) {
		return a[i]
	}
	return nil
}

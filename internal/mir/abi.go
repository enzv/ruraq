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

func parseFields(root, spec string) (out []ContextField) {
	for _, it := range st.Fields(spec) {
		sz := asm.Word
		if it[0] == '*' {
			it, sz = it[1:], asm.DWord
		}
		p := st.Split(it, ":")
		off, _ := strconv.ParseInt(p[2], 10, 16)
		path := ""
		if root != "" && p[1] != "" {
			path = root + "." + p[1]
		}
		out = append(out, ContextField{
			Method: p[0],
			Member: p[1],
			Offset: int16(off),
			Size:   sz,
			Path:   path,
		})
	}
	return out
}

func buildContractSpecs() []ContractSpec {
	const (
		fP, fC, fA, fO, fF = ContractPacketDirect, ContractAllowTailCall, ContractHasAttachType, ContractOpaqueCtx, ContractXDPFrags
		mE, mS, mC         = MatchExact, MatchPrefixSlash, MatchPrefixColon
		vB, vX             = VerdictsBinary, VerdictsXDP
	)
	pf, cf := parseFields, func(s string) ContractFlags { return ContractFlags(decBits("SPCAOFBTR", s)) }
	var out []ContractSpec
	add := func(sec string, m SectionMatchKind, pt eb.ProgramType, at eb.AttachType, ctx, btfN string, fl ContractFlags, v VerdictMask, fs []ContextField) {
		if at != 0 {
			fl |= fA
		}
		n := sec
		if sec == "classifier" {
			n = "tc"
		} else if sec == ".text" {
			n = "export"
		}
		out = append(out, ContractSpec{
			ID:            ContractID(len(out) + 1),
			Name:          n,
			SectionPrefix: sec,
			Match:         m,
			ProgType:      pt,
			AttachType:    at,
			ContextName:   ctx,
			ContextBTF:    btfN,
			Flags:         fl,
			Verdicts:      v,
			Fields:        fs,
		})
	}
	const ab = "abcdefghijklmnopqrstuvwxyzAB"
	ptL := [28]eb.ProgramType{
		eb.TracePoint, eb.PerfEvent, eb.RawTracepoint, eb.RawTracepointWritable,
		eb.SocketFilter, eb.CGroupSKB, eb.CGroupDevice, eb.CGroupSysctl,
		eb.CGroupSockopt, eb.SockOps, eb.SkLookup, eb.FlowDissector,
		eb.LircMode2, eb.Syscall, eb.Netfilter, eb.Tracing, eb.Extension,
		eb.SchedCLS, eb.SchedACT, eb.LWTIn, eb.LWTOut, eb.LWTXmit,
		eb.LWTSeg6Local, eb.SkReuseport, eb.SkSKB, eb.SkMsg, eb.LSM, eb.StructOps,
	}
	atL := [29]eb.AttachType{
		0, eb.AttachCGroupInetIngress, eb.AttachCGroupInetEgress, eb.AttachCGroupDevice,
		eb.AttachCGroupSysctl, eb.AttachCGroupGetsockopt, eb.AttachCGroupSetsockopt,
		eb.AttachCGroupSockOps, eb.AttachSkLookup, eb.AttachFlowDissector, eb.AttachLircMode2,
		eb.AttachNetfilter, eb.AttachTraceIter, eb.AttachTCXIngress, eb.AttachTCXEgress,
		eb.AttachNetkitPrimary, eb.AttachNetkitPeer, eb.AttachSkReuseportSelect,
		eb.AttachSkReuseportSelectOrMigrate, eb.AttachSkSKBStreamParser, eb.AttachSkSKBStreamVerdict,
		eb.AttachSkSKBVerdict, eb.AttachSkMsgVerdict, eb.AttachTraceFEntry, eb.AttachTraceFExit,
		eb.AttachModifyReturn, eb.AttachTraceRawTp, eb.AttachLSMMac, eb.AttachLSMCgroup,
	}
	fM := map[string][]ContextField{
		"a": pf("", "*SamplePeriod:sample_period:0"), "b": pf("bpf_cgroup_dev_ctx", "Minor:minor:8"),
		"c": pf("bpf_sysctl", "Position:file_pos:4"), "d": pf("bpf_sockopt", "Level:level:24 Option:optname:28 RetVal:retval:36"),
		"e": pf("bpf_sock_ops", "Operation:op:0 LocalPort:local_port:68"),
		"f": pf("bpf_sk_lookup", "LocalPort:local_port:60"), "g": pf("", "Sample::0"),
	}
	vT := [6]VerdictMask{0, vB, VerdictsTC, VerdictsTCX, VerdictsLWT, VerdictsFlowDissector}
	for _, r := range st.Split(`*tracepoint|a||COB|Tracepoint
perf_event|b||CO|PerfEvent|bpf_perf_event_data||a
*raw_tp|c||COB|RawTracepoint
*raw_tp.w|d||CO|RawTracepoint
socket|e||CO|SocketFilter
cgroup_skb/ingress|f|a|CO|CgroupSKB||B
cgroup_skb/egress|f|b|CO|CgroupSKB||B
cgroup/dev|g|c|O|CgroupDevice|bpf_cgroup_dev_ctx|B|b
cgroup/sysctl|h|d|O|Sysctl|bpf_sysctl|B|c
cgroup/getsockopt|i|e|O|SockOpt|bpf_sockopt|B|d
cgroup/setsockopt|i|f|O|SockOpt|bpf_sockopt|B|d
sockops|j|g|CO|SockOps|bpf_sock_ops|B|e
sk_lookup|k|h|CO|SocketLookup|bpf_sk_lookup|B|f
flow_dissector|l|i|PO|FlowDissector||F
lirc_mode2|m|j|O|LIRCMode2|||g
syscall|n||S|Syscall
netfilter|o|k|O|Netfilter||B
iter/task|p|l|O|TaskIter
iter.s/task|p|l|OS|TaskIter
iter/tcp|p|l|O||bpf_iter__tcp
iter.s/tcp|p|l|OS||bpf_iter__tcp
iter/udp|p|l|O||bpf_iter__udp
iter.s/udp|p|l|OS||bpf_iter__udp
iter/unix|p|l|O||bpf_iter__unix
iter.s/unix|p|l|OS||bpf_iter__unix
iter/cgroup|p|l|O||bpf_iter__cgroup
iter.s/cgroup|p|l|OS||bpf_iter__cgroup
iter/ksym|p|l|O||bpf_iter__ksym
iter.s/ksym|p|l|OS||bpf_iter__ksym
iter/bpf_link|p|l|O||bpf_iter__bpf_link
iter.s/bpf_link|p|l|OS||bpf_iter__bpf_link
.text|q||
classifier|r||PCO|TC||T
action|s||PCO|TC||T
tcx/ingress|r|m|PCO|TC||2
tcx/egress|r|n|PCO|TC||2
netkit/primary|r|o|PCO|TC||2
netkit/peer|r|p|PCO|TC||2
lwt_in|t||PCO|LWT||L
lwt_out|u||PCO|LWT||L
lwt_xmit|v||PCO|LWT||T
lwt_seg6local|w||PCO|LWT||L
sk_reuseport|x|q|PCO|ReusePort||B
sk_reuseport/migrate|x|r|PCO|ReusePort||B
sk_skb/stream_parser|y|s|PCO|SKSKB
sk_skb/stream_verdict|y|t|PCO|SKSKB||B
sk_skb/verdict|y|u|PCO|SKSKB||B
sk_msg|z|v|PCO|SocketMessage||B
*fentry|p|w|
*fexit|p|x|
*fentry.s|p|w|S
*fexit.s|p|x|S
*fmod_ret|p|y|
*fmod_ret.s|p|y|S
*tp_btf|p|z|
*lsm|A|A|R
*lsm.s|A|A|SR
*lsm_cgroup|A|B|R
*freplace|q||
*struct_ops|B||B
*struct_ops.s|B||SB`, "\n") {
		p := st.Split(r, "|")
		sec, m := p[0], mE
		if sec[0] == '*' {
			sec, m = sec[1:], mS
		}
		add(sec, m, ptL[decEnum(ab, p[1])], atL[decEnum(" "+ab, p[2])], fld(p, 4), fld(p, 5), cf(p[3]), vT[decEnum(" BT2LF", fld(p, 6))], fM[fld(p, 7)])
	}
	ptRet, km, um := pf("", "*ReturnValue:ax:0"), eb.AttachTraceKprobeMulti, eb.AttachTraceUprobeMulti
	for i, it := range st.Fields("kprobe:B kretprobe:1B ksyscall: kretsyscall:1 uprobe:BT uretprobe:1BT uprobe.s:ST uretprobe.s:1ST usdt:cT usdt.s:cST kprobe.multi: kretprobe.multi:1 uprobe.multi:T uretprobe.multi:1T") {
		sec, fl, _ := st.Cut(it, ":")
		m, ctx, fs := mS, "Probe", []ContextField(nil)
		if st.ContainsRune(fl, 'c') {
			m = mC
		}
		if st.ContainsRune(fl, '1') {
			ctx, fs = "RetProbe", ptRet
		}
		add(sec, m, eb.Kprobe, [14]eb.AttachType{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, km, km, um, um}[i], ctx, "bpf_user_pt_regs_t", fC|fO|cf(fl), 0, fs)
	}
	aX, aXD, aXC := eb.AttachXDP, eb.AttachXDPDevMap, eb.AttachXDPCPUMap
	for i, s := range st.Fields("xdp xdp.frags xdp/devmap xdp/cpumap xdp.frags/devmap xdp.frags/cpumap") {
		fl := fP | fC | fO
		if st.Contains(s, ".frags") {
			fl |= fF
		}
		add(s, mE, eb.XDP, [6]eb.AttachType{aX, aX, aXD, aXC, aXD, aXC}[i], "XDP", "", fl, vX, nil)
	}
	sockF := pf("bpf_sock", "Family:family:4 Type:type:8 Protocol:protocol:12")
	for i, s := range st.Fields("sock_create sock_release post_bind4 post_bind6") {
		add("cgroup/"+s, mE, eb.CGroupSock, [4]eb.AttachType{eb.AttachCGroupInetSockCreate, eb.AttachCgroupInetSockRelease, eb.AttachCGroupInet4PostBind, eb.AttachCGroupInet6PostBind}[i], "Sock", "bpf_sock", fO, vB, sockF)
	}
	addrF := pf("bpf_sock_addr", "Family:family:28 Type:type:32 Protocol:protocol:36")
	caAt := [17]eb.AttachType{
		eb.AttachCGroupInet4Bind, eb.AttachCGroupInet6Bind, eb.AttachCGroupInet4Connect, eb.AttachCGroupInet6Connect,
		eb.AttachCgroupInet4GetPeername, eb.AttachCgroupInet6GetPeername, eb.AttachCgroupInet4GetSockname, eb.AttachCgroupInet6GetSockname,
		eb.AttachCGroupUDP4Sendmsg, eb.AttachCGroupUDP6Sendmsg, eb.AttachCGroupUDP4Recvmsg, eb.AttachCGroupUDP6Recvmsg,
		eb.AttachCgroupUnixConnect, eb.AttachCgroupUnixSendmsg, eb.AttachCgroupUnixRecvmsg, eb.AttachCgroupUnixGetpeername, eb.AttachCgroupUnixGetsockname,
	}
	for i, s := range st.Fields("bind4 bind6 connect4 connect6 getpeername4 getpeername6 getsockname4 getsockname6 sendmsg4 sendmsg6 recvmsg4 recvmsg6 connect_unix sendmsg_unix recvmsg_unix getpeername_unix getsockname_unix") {
		add("cgroup/"+s, mE, eb.CGroupSockAddr, caAt[i], "SockAddr", "bpf_sock_addr", fO, vB, addrF)
	}
	return out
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
		if c.SectionPrefix == "tracepoint" {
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

// ValidateFreplaceTarget enforces Linux 7.4 freplace attach guards.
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
	base := func(t ty.Type) bool { return IsScalar(t) || IsAggregateType(t) || IsStringType(t) }
	okV := func(t ty.Type) bool {
		return base(t) || SupportedSliceParameterType(t) || IsChannelType(t) || SupportedStackPointerParameter(t)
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
// <= 16-byte aggregate value occupies under the Linux 7.4 register-pair ABI.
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

// SupportsRegPairRet16 reports whether sig's results fit in the Linux 7.4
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

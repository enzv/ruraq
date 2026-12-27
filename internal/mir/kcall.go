// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package mir

import (
	"encoding/json"
	"go/types"
	"slices"
	st "strings"

	eb "github.com/cilium/ebpf"
	ba "github.com/cilium/ebpf/asm"
)

const (
	BPFIterNumNewKfunc     = "bpf_iter_num_new"
	BPFIterNumNextKfunc    = "bpf_iter_num_next"
	BPFIterNumDestroyKfunc = "bpf_iter_num_destroy"
	BPFIterNumStructName   = "bpf_iter_num"
)

type (
	OpCategory           uint8
	OpFlags              uint16
	LifecycleKind        uint8
	ResourceKind         uint8
	ArgKind              uint8
	RetKind              uint8
	KfuncFlag            uint32
	KfuncOwnershipEffect uint8
	KernelCallKind       uint8
	ResourceOwnership    uint8
	KernelCallFlag       uint16
)

const (
	HelperCall OpCategory = iota
	KfuncCall
	CtxField
	ISAIntrinsic
	EnvZero
)

const (
	RequireGPL OpFlags = 1 << iota
	RequireSleepable
	InvalidatesPkt
	ForbidUnderLock
	Pure
	OpRetNull
	OpRCU
	OpDestructive
	OpArenaArg
	OpAllowInWQ
)

const (
	LifecycleNone LifecycleKind = iota
	LifecycleAcquire
	LifecycleBorrow
	LifecycleRelease
	LifecycleInitSlot
	LifecycleReleaseSlot
)

const (
	ResNone ResourceKind = iota
	ResTask
	ResKptr
	ResArena
	ResSpinLock
	ResDynptr
	ResIterNum
	ResWQ
	ResKsock
	ResKey
	ResConntrack
)

const (
	ArgNone ArgKind = iota
	ArgScalar
	ArgCtx
	ArgPtr
	ArgBuf
	ArgBufSize
	ArgMap
	ArgKey
	ArgVal
	ArgFlags
	ArgFunc
	ArgSlot
	ArgConst
	ArgTrusted
	ArgArena
	ArgStruct
)

const (
	RetVoid RetKind = iota
	RetScalar
	RetErr
	RetPtr
	RetPtrNull
	RetBool
	RetVerdict
	RetSlice
	RetStruct
)

// OpSpec is the master declarative descriptor for a helper, kfunc, context field, ISA intrinsic, or stdlib op.
type OpSpec struct {
	GoSym        string
	Category     OpCategory
	Helper       ba.BuiltinFunc
	Kfunc        string
	AllowedKinds uint64
	Flags        OpFlags
	Lifecycle    LifecycleKind
	Resource     ResourceKind
	Args         [5]ArgKind
	Ret          RetKind
}

func ProgTypeMask(pts ...eb.ProgramType) uint64 {
	var m uint64
	for _, pt := range pts {
		if uint(pt) < 64 {
			m |= 1 << uint(pt)
		}
	}
	return m
}

func (op OpSpec) AllowsProgType(pt eb.ProgramType) bool {
	return op.AllowedKinds == 0 || (uint(pt) < 64 && op.AllowedKinds&(1<<uint(pt)) != 0)
}

func decArgs(s string) (a [5]ArgKind) {
	for i := 0; i < len(s) && i < 5; i++ {
		if j := st.IndexByte("scpbzmkvfnlotag", s[i]); j >= 0 {
			a[i] = ArgKind(j + 1)
		}
	}
	return a
}

func decBits(tab, s string) (m uint16) {
	for i := range len(s) {
		if j := st.IndexByte(tab, s[i]); j >= 0 {
			m |= 1 << uint(j)
		}
	}
	return m
}

func decFlags(s string) OpFlags { return OpFlags(decBits("GSILPNRDAW", s)) }

func decEnum(tab, s string) uint8 {
	if s != "" {
		if i := st.IndexByte(tab, s[0]); i >= 0 {
			return uint8(i)
		}
	}
	return 0
}

func fld(p []string, i int) string {
	if i < len(p) {
		return p[i]
	}
	return ""
}

func findSpec[T any](s []T, pred func(T) bool) (T, bool) {
	for _, x := range s {
		if pred(x) {
			return x, true
		}
	}
	var z T
	return z, false
}

var opSpecTable = buildOpSpecTable()

func buildOpSpecTable() []OpSpec {
	m := ProgTypeMask
	cC, cA, sy, ls, sk, xd, cg, lx := eb.SchedCLS, eb.SchedACT, eb.Syscall, eb.LSM, eb.SkSKB, eb.XDP, eb.CGroupSKB, eb.LWTXmit
	mL := [...]uint64{
		0, m(xd), m(cC, cA), m(cC, cA, eb.Netfilter, cg, sk), m(sk), m(eb.SkMsg), m(sy), m(ls), m(sy, ls),
		m(xd, cC, cA), m(cC, cA, lx), m(eb.CGroupSock), m(eb.CGroupSockAddr), m(eb.CGroupSockopt),
		m(cg), m(eb.SockOps), m(eb.CGroupDevice), m(eb.CGroupSysctl), m(eb.Kprobe), m(eb.PerfEvent),
		m(eb.LircMode2), m(eb.Netfilter), m(eb.FlowDissector), m(eb.SkLookup), m(eb.RawTracepoint, eb.RawTracepointWritable),
		m(eb.Tracing), m(eb.SocketFilter), m(eb.SkReuseport), m(eb.LWTIn, eb.LWTOut, lx, eb.LWTSeg6Local),
	}
	mk := func(s string) uint64 { return mL[decEnum("0XTKSMYLZRWabcdeghijknpqrtuvw", s)] }
	exp := func(s string) string {
		return st.ReplaceAll(st.ReplaceAll(s, "~", "(*ruraq."), "@", "ruraq.")
	}
	const lcT, resT, retT = "NABRID", "NTKASDIWXEC", "VSEPNBDLG"
	sp := st.Split
	var ops []OpSpec
	add := func(cat OpCategory, sym string, fn ba.BuiltinFunc, kf, mS, flS, lcS, rS, aS, retS string) {
		ops = append(ops, OpSpec{
			GoSym:        sym,
			Category:     cat,
			Helper:       fn,
			Kfunc:        kf,
			AllowedKinds: mk(mS),
			Flags:        decFlags(flS),
			Lifecycle:    LifecycleKind(decEnum(lcT, lcS)),
			Resource:     ResourceKind(decEnum(resT, rS)),
			Args:         decArgs(aS),
			Ret:          RetKind(decEnum(retT, retS)),
		})
	}
	for _, r := range sp(`task_acquire|N|t|GRN|A|T||~Task).Acquire
task_release|V|t|GD|R|T||~Task).Close
rcu_read_lock|V||G
rcu_read_unlock|V||G
ksock_create|N|psp|GSLN|A|X|Y|@ksockCreate
ksock_connect|E|tps|GSLW|B|X|Y|@ksockConnect
ksock_acquire|N|t|GRN|A|X|Z|@ksockAcquire
ksock_send|E|tbz|GSLW|B|X|Z|@ksockSend
ksock_sendto|E|tbzps|GSLW|B|X|Z|(*net.UDPConn).WriteToUDPAddrPort
ksock_release|V|t|GD|R|X|Z|@ksockRelease
dynptr_from_file|E|tfl|GSL|I|D|L|@fileDynptrFromFile
dynptr_file_discard|E|l|GLD|D|D|L|@fileDynptrDiscard
dynptr_from_xdp|E|cfl||I|D|X
dynptr_from_skb|E|cfl||I|D|K
iter_num_new|E|lss|G|I|I
iter_num_next|N|l|GN|B|I
iter_num_destroy|V|l|GD|D|I
obj_new_impl|N|op|GN|A|K
obj_drop_impl|V|tp|GD|R|K
arena_alloc_pages|N|apssf|GNA|A|A||@Arena.Alloc
arena_free_pages|V|aps|GDA|R|A||@Arena.Free
res_spin_lock_irqsave|E|pp|G|A|S
res_spin_unlock_irqrestore|V|pp|GD|R|S
wq_init|E|pmf|G|I|W
wq_set_callback|E|pnf|G||W
wq_set_callback_impl|E|pnfp|G||W
wq_start|E|pf|GS||W
lookup_user_key|N|sf|GSLN|A|E
lookup_system_key|N|s|GN|A|E
key_put|V|t|GD|R|E
verify_pkcs7_signature|E|lltf|GSL
tcp_raw_gen_syncookie_ipv4|S|ppss||R
tcp_raw_check_syncookie_ipv4|E|pp||R
tcp_raw_gen_syncookie_ipv6|S|ppss||R
tcp_raw_check_syncookie_ipv6|E|pp||R
xdp_ct_lookup|N|cpsps|N|A|C|X
xdp_ct_alloc|N|cpsps|N|A|C|X
skb_ct_lookup|N|cpsps|N|A|C|T
skb_ct_alloc|N|cpsps|N|A|C|T
ct_insert_entry|N|t|N|A|C|R
ct_release|V|t|D|R|C|R
ct_set_timeout|V|ts||B|C|R
ct_change_timeout|E|ts||B|C|R
ct_set_status|E|ts||B|C|R
ct_change_status|E|ts||B|C|R
ct_set_nat_info|E|tps||B|C|R`, "\n") {
		p := sp(r, "|")
		kf, sym := "bpf_"+p[0], exp(fld(p, 7))
		if sym == "" {
			sym = kf
		}
		add(KfuncCall, sym, 0, kf, fld(p, 6), fld(p, 3), fld(p, 4), fld(p, 5), p[2], p[1])
	}
	hFns := []ba.BuiltinFunc{
		ba.FnTracePrintk, ba.FnGetCurrentPidTgid, ba.FnGetCurrentPidTgid, ba.FnKtimeGetNs,
		ba.FnGetSmpProcessorId, ba.FnGetCurrentUidGid, ba.FnGetCurrentUidGid, ba.FnGetCurrentComm,
		ba.FnGetPrandomU32, ba.FnProbeReadKernel, ba.FnProbeReadUser, ba.FnGetStackid, ba.FnGetStack,
		ba.FnGetCurrentTaskBtf, ba.FnTaskPtRegs, ba.FnTaskStorageGet, ba.FnTaskStorageDelete,
		ba.FnMapLookupElem, ba.FnMapLookupPercpuElem, ba.FnMapUpdateElem, ba.FnMapDeleteElem,
		ba.FnMapPushElem, ba.FnMapPopElem, ba.FnMapPeekElem, ba.FnForEachMapElem,
		ba.FnSpinLock, ba.FnSpinUnlock, ba.FnTimerInit, ba.FnTimerSetCallback, ba.FnTimerStart,
		ba.FnRingbufOutput, ba.FnRingbufReserve, ba.FnRingbufSubmit, ba.FnRingbufDiscard,
		ba.FnPerfEventOutput, ba.FnTailCall, ba.FnSendSignal, ba.FnRedirect, ba.FnRedirect,
		ba.FnRedirectMap, ba.FnSkRedirectMap, ba.FnSkRedirectHash, ba.FnMsgRedirectMap, ba.FnMsgRedirectHash,
		ba.FnXdpAdjustHead, ba.FnXdpAdjustTail, ba.FnXdpAdjustMeta, ba.FnXdpGetBuffLen,
		ba.FnSkbStoreBytes, ba.FnSkbChangeTail, ba.FnKptrXchg, ba.FnDynptrRead,
		ba.FnGetAttachCookie, ba.FnGetFuncIp, ba.FnGetNetnsCookie,
		ba.FnGetsockopt, ba.FnSetsockopt,
		ba.FnLoop, ba.FnUserRingbufDrain, ba.FnDynptrData,
		ba.FnKtimeGetTaiNs, ba.FnStrtol, ba.FnStrtoul, ba.FnStrncmp, ba.FnTraceVprintk,
		ba.FnCopyFromUserTask, ba.FnFindVma, ba.FnKallsymsLookupName, ba.FnGetBranchSnapshot,
		ba.FnGetRetval, ba.FnSetRetval,
		ba.FnGetFuncArg, ba.FnGetFuncRet, ba.FnGetFuncArgCnt,
		ba.FnSkcToUnixSock, ba.FnSkcToMptcpSock, ba.FnImaFileHash,
	}
	hRows := sp(`E|bzsss||G
S||os.Getpid
S||golang.org/x/sys/unix.Gettid
S||time.Now
S||@CurrentCPU
S||os.Getuid
S||os.Getgid
E|bz|~Task).Comm
S||math/rand/v2.Uint32
E|bzp|@ProbeReadKernel|G
E|bzp|@ProbeReadUser|G
S|cmf
S|cbzf
P||@CurrentTask|G||B|T
P|t|~Task).Registers|G||B|T
N|mtvf||G|||T
E|mt||G|||T
N|mk
N|mks
E|mkvf
E|mk
E|mvf
E|mv
E|mv
S|mnpf
V|p|(*sync.Mutex).Lock|||A|S
V|p|(*sync.Mutex).Unlock|D||R|S
E|pmf||L||I
E|pn||L
E|psf|time.AfterFunc|L
E|mbzf||L
N|mzf||LN||A
V|pf||LD||R
V|pf||LD||R
E|cmfbz||L
V|cms||L
E|s
D|sf|~XDP).Redirect||R
D|sf|~TC).Redirect||T
D|msf|||X
D|cmsf|~SKSKB).Redirect||S
D|cmkf|||S
D|cmsf|~SocketMessage).Redirect||M
D|cmkf|||M
E|cs|~XDP).AdjustHead|I|X
E|cs|~XDP).AdjustTail|I|X
E|cs||I|X
S|c||P|X
E|csbzf||I|W
E|csf||I|T
N|pp||N||A|K
E|bzlsf||||B|D
S|c|@AttachCookie
S|c|@TracedFuncIP
S|c|bpf_get_netns_cookie
E|cssbz|(*ruraq.SockOps).SockOpt
E|cssbz|(*ruraq.SockOps).SetSockOpt
S|sfnf
S|mnpf
N|lss
S||@TAITime
S|bzfp
S|bzfp
S|bzp
E|bzps|G
E|tbzpf|~Task).ReadUser|GSL
E|tsnpf|G
E|bzff|G
S|bzf|G
S|c
E|cs
E|csp|~Tracing).FuncArg
E|cp|~Tracing).FuncRet
S|c|~Tracing).FuncArgCount
N|p
N|p
S|pbz|GSL`, "\n")
	for i, fn := range hFns {
		p := sp(hRows[i], "|")
		sym := exp(fld(p, 2))
		if sym == "" {
			sym = fn.String()
		}
		add(HelperCall, sym, fn, "", fld(p, 4), fld(p, 3), fld(p, 5), fld(p, 6), fld(p, 1), p[0])
	}
	batch := func(cat OpCategory, pfx string, mask uint64, fl OpFlags, ret RetKind, a, names string) {
		da := decArgs(a)
		for _, s := range st.Fields(names) {
			ops = append(ops, OpSpec{
				GoSym:        pfx + s,
				Category:     cat,
				AllowedKinds: mask,
				Flags:        fl,
				Args:         da,
				Ret:          ret,
			})
		}
	}
	for _, it := range st.Fields("XDP:X TC:T CgroupSKB:d SocketFilter:u LWT:w SKSKB:S SocketMessage:M ReusePort:v FlowDissector:n SockOpt:c") {
		r, k, _ := st.Cut(it, ":")
		ops = append(ops, OpSpec{
			GoSym:        "(*ruraq." + r + ").Bytes",
			Category:     CtxField,
			AllowedKinds: mk(k),
			Flags:        Pure,
			Args:         decArgs("c"),
			Ret:          RetSlice,
		})
	}
	for _, it := range st.Fields("SocketFilter:u CgroupSKB:d Sock:a SockAddr:b SockOps:e SockOpt:c SocketMessage:M SKSKB:S") {
		r, k, _ := st.Cut(it, ":")
		ops = append(ops, OpSpec{
			GoSym:        "(*ruraq." + r + ").NetnsCookie",
			Category:     HelperCall,
			Helper:       ba.FnGetNetnsCookie,
			AllowedKinds: mk(k),
			Flags:        Pure,
			Args:         decArgs("c"),
			Ret:          RetScalar,
		})
	}
	for _, it := range st.Fields("Probe:i Tracepoint:0 PerfEvent:j") {
		r, k, _ := st.Cut(it, ":")
		mask := mk(k)
		if r == "Tracepoint" {
			mask = m(eb.TracePoint)
		}
		ops = append(ops, OpSpec{
			GoSym:        "(*ruraq." + r + ").Cookie",
			Category:     HelperCall,
			Helper:       ba.FnGetAttachCookie,
			AllowedKinds: mask,
			Flags:        Pure,
			Args:         decArgs("c"),
			Ret:          RetScalar,
		})
	}
	ops = append(ops, OpSpec{
		GoSym:        "(*ruraq.Probe).FuncIP",
		Category:     HelperCall,
		Helper:       ba.FnGetFuncIp,
		AllowedKinds: m(eb.Kprobe),
		Flags:        Pure,
		Args:         decArgs("c"),
		Ret:          RetScalar,
	})
	ops = append(ops,
		OpSpec{
			GoSym:        "(*ruraq.SockOpt).SockOpt",
			Category:     HelperCall,
			Helper:       ba.FnGetsockopt,
			AllowedKinds: m(eb.CGroupSockopt),
			Args:         decArgs("cssbz"),
			Ret:          RetErr,
		},
		OpSpec{
			GoSym:        "(*ruraq.SockOpt).SetSockOpt",
			Category:     HelperCall,
			Helper:       ba.FnSetsockopt,
			AllowedKinds: m(eb.CGroupSockopt),
			Args:         decArgs("cssbz"),
			Ret:          RetErr,
		},
	)
	for _, r := range sp(`Sock|Family Type Protocol|a
SockAddr|Family Type Protocol|b
SockOpt|Level Option RetVal|c
SockOps|Operation LocalPort|e
CgroupDevice|Minor|g
Sysctl|Position|h
RetProbe|ReturnValue|i
PerfEvent|SamplePeriod|j
LIRCMode2|Sample|k
XDP|ReadAt|X||E|cbs
Netfilter|ReadAt|l|G|E|cbs
BinaryParameters|ReadAt|L|GS|E|tbs
CgroupSKB|ReportCongestion|d||V|c
FlowDissector|SetFlow|n||V|cssgg
SockAddr|AddrPort|b|P|G|c
SockAddr|SetAddrPort|b||E|cg
SockAddr|BypassCap|b||V|c
SockOpt|SetBytes|c||E|cb
SockOpt|SetRetVal|c||E|cs
SocketLookup|AddrPort|p|P|G|c
RawTracepoint|Arg|q|P|S|co
Probe|Registers|i|P|P|c
TaskIter|Task|r|PN|N|c`, "\n") {
		p := sp(r, "|")
		fl, rt, ar := "P", "S", "c"
		if len(p) > 3 {
			fl, rt, ar = p[3], p[4], p[5]
		}
		batch(CtxField, "(*ruraq."+p[0]+").", mk(p[2]), decFlags(fl), RetKind(decEnum(retT, rt)), ar, p[1])
	}
	pfx := ""
	for _, r := range sp(`@|FieldExists|P|B|o
@|TypeMatches|P|B|
=|Arena.Alloc|GNA|N|a
=|CPUMap.Redirect XSKMap.Redirect||D|mss
encoding/binary.|BigEndian.Uint16 BigEndian.Uint32 BigEndian.Uint64 LittleEndian.Uint16 LittleEndian.Uint32 LittleEndian.Uint64|P|S|b
bytes.|Equal HasPrefix HasSuffix Contains|P|B|bb
=|Compare Count|P|S|bb
=|IndexByte LastIndexByte|P|S|bs
=|TrimRight|P|L|bb
strings.|HasPrefix HasSuffix Contains|P|B|bb
=|IndexByte|P|S|bs
=|CutPrefix CutSuffix|P|G|bb
internal/bytealg.|Equal|P|B|bb
=|Compare Index IndexString Count CountString|P|S|bb
=|IndexByte IndexByteString LastIndexByte|P|S|bs
=|MakeNoZero|P|L|s
math/rand/v2.|Uint64 Int32 Int64||S|
=|IntN UintN Int32N Uint32N Int64N Uint64N||S|s
time.|Since||S|g
time.Time.|Sub|P|S|gg
=|Add|P|G|gs
=|Before After Equal|P|B|gg
time.Duration.|Nanoseconds Microseconds Milliseconds|P|S|s
net/netip.|MustParseAddr MustParseAddrPort MustParsePrefix|P|G|o
=|AddrFrom4 AddrFrom16|P|G|g
=|AddrPortFrom PrefixFrom|P|G|gs
hash/fnv.|New32a New64a|P|G|
hash/maphash.|Comparable|P|S|sv
=|WriteComparable||V|pv
=|runtime_rand||S|
=|runtime_memhash|P|S|pss
|unique.Make|P|G|v
maps.|All Keys Values||G|m
log/slog.|Debug Info Warn Error|L|V|b
=|Log LogAttrs|L|V|csb
|crypto/internal/fips140/subtle.XORBytes||S|bbb`, "\n") {
		p := sp(r, "|")
		if p[0] != "=" {
			pfx = exp(p[0])
		}
		batch(ISAIntrinsic, pfx, 0, decFlags(p[2]), RetKind(decEnum(retT, p[3])), p[4], p[1])
	}
	for _, r := range sp(`G||context.Background context.TODO
V|v|runtime.KeepAlive
S|v|internal/abi.Escape
P|p|internal/abi.NoEscape weak.runtime_registerWeakPointer weak.runtime_makeStrongFromWeak log/slog.New
B||runtime/secret.Enabled
V|n|runtime/secret.Do
V|p|log/slog.SetDefault`, "\n") {
		p := sp(r, "|")
		batch(EnvZero, "", 0, Pure, RetKind(decEnum(retT, p[0])), p[1], p[2])
	}
	return ops
}

func OpSpecs() []OpSpec { return slices.Clone(opSpecTable) }

func LookupOpSpec(s string) (OpSpec, bool) {
	if s == "" {
		return OpSpec{}, false
	}
	if op, ok := findSpec(opSpecTable, func(o OpSpec) bool { return o.GoSym == s }); ok {
		return op, true
	}
	return findSpec(opSpecTable, func(o OpSpec) bool { return o.Kfunc == s })
}

func LookupOpByKfunc(n string) (OpSpec, bool) {
	if n == "" {
		return OpSpec{}, false
	}
	return findSpec(opSpecTable, func(o OpSpec) bool { return o.Category == KfuncCall && o.Kfunc == n })
}

func LookupOpByHelper(fn ba.BuiltinFunc) (OpSpec, bool) {
	if fn == 0 {
		return OpSpec{}, false
	}
	return findSpec(opSpecTable, func(o OpSpec) bool { return o.Category == HelperCall && o.Helper == fn })
}

const (
	KfAcquire KfuncFlag = 1 << iota
	KfRelease
	KfRetNull
	KfSleepable
	KfRCU
)

const (
	KfuncOwnershipNone KfuncOwnershipEffect = iota
	KfuncOwnershipAcquire
	KfuncOwnershipBorrow
	KfuncOwnershipRelease
	KfuncOwnershipInitSlot
	KfuncOwnershipReleaseSlot
)

const (
	KernelCallHelper KernelCallKind = iota
	KernelCallKfunc
)

const (
	OwnershipNone ResourceOwnership = iota
	OwnershipAcquire
	OwnershipRelease
	OwnershipTrustedArg
)

const (
	CallSleepable KernelCallFlag = 1 << iota
	CallRCU
	CallDestructive
	CallNullableReturn
	CallInvalidatesPacket
	CallArenaArg
)

type (
	MemoryEffects        struct{ WritePacket bool }
	KfuncExecutionPolicy struct {
		AllowedKinds     []eb.ProgramType
		AllowedHooks     []string
		RequireSleepable bool
		ForbiddenHooks   []string
		ForbidInRCU      bool
	}
	KernelResourceContract struct {
		GoTypeName, BTFStructName  string
		KernelManaged, StackOnly   bool
		KptrSupported              bool
		AcquireKfunc, ReleaseKfunc string
		RequiresRCUOnKptrAcq       bool
		OpaqueNonAllocatable       bool
		ABIVariant                 string
	}
	KernelOperationContract struct {
		Symbol, Resource               string
		Flags                          KfuncFlag
		Ownership                      KfuncOwnershipEffect
		MemoryEffect                   string
		Execution                      KfuncExecutionPolicy
		RequiresGPL, RequiresKernelBTF bool
		ParamCount                     int
		ReturnsPointer, ReturnsVoid    bool
		ABIVariant                     string
	}
	KernelCallSpec struct {
		GoReceiver string                  `json:"goReceiver,omitempty"`
		GoName     string                  `json:"goName"`
		Kind       KernelCallKind          `json:"kind"`
		Helper     ba.BuiltinFunc          `json:"helper,omitempty"`
		BTFSymbol  string                  `json:"btfSymbol,omitempty"`
		Ownership  ResourceOwnership       `json:"ownership"`
		Resource   string                  `json:"resource,omitempty"`
		ReleaseBy  string                  `json:"releaseBy,omitempty"`
		Flags      KernelCallFlag          `json:"flags,omitempty"`
		Effects    MemoryEffects           `json:"-"`
		Programs   []eb.ProgramType        `json:"programs,omitempty"`
		ResultKind types.BasicKind         `json:"resultKind,omitempty"`
		Operation  KernelOperationContract `json:"-"`
	}
)

func (s KernelCallSpec) MarshalJSON() ([]byte, error) {
	k, h := "helper", s.Helper.String()
	if s.Kind == KernelCallKfunc {
		k, h = "kfunc", ""
	}
	var fl []string
	for i, n := range [6]string{"sleepable", "rcu", "destructive", "nullable-return", "invalidates-packet", "arena-argument"} {
		if s.Flags&(1<<i) != 0 {
			fl = append(fl, n)
		}
	}
	pr := make([]string, len(s.Programs))
	for i, p := range s.Programs {
		pr[i] = p.String()
	}
	return json.Marshal(map[string]any{
		"goReceiver": s.GoReceiver, "goName": s.GoName, "kind": k, "helper": h, "btfSymbol": s.BTFSymbol,
		"ownership": [4]string{"none", "acquire", "release", "trusted-argument"}[s.Ownership],
		"resource":  s.Resource, "releaseBy": s.ReleaseBy, "flags": fl, "programs": pr,
	})
}

var kernelResourceCatalog = map[string]KernelResourceContract{
	"Task":         {"Task", "task_struct", true, false, true, "bpf_task_acquire", "bpf_task_release", false, false, "linux-task-v1"},
	"KernelSocket": {"KernelSocket", "bpf_ksock", true, false, true, "bpf_ksock_acquire", "bpf_ksock_release", true, true, "linux-7.3-ksock-v1"},
	"fileDynptr":   {"fileDynptr", "bpf_dynptr", true, true, false, "", "bpf_dynptr_file_discard", false, true, "linux-7.3-file-dynptr-v1"},
	"iterNum":      {"iterNum", BPFIterNumStructName, true, true, false, "", BPFIterNumDestroyKfunc, false, true, "linux-6.4-iter-num-v1"},
	"Key":          {"Key", "bpf_key", true, false, false, "", "bpf_key_put", false, false, "bpf-key-v1"},
	"Conntrack":    {"Conntrack", "nf_conn", true, false, false, "", "bpf_ct_release", false, false, "bpf-conntrack-v1"},
}

var kernelCallTable = buildKernelCallTable()

func buildKernelCallTable() []KernelCallSpec {
	sy, ls, fb := eb.Syscall, eb.LSM, []string{"socket_sendmsg"}
	execs := [5]KfuncExecutionPolicy{
		{},
		{[]eb.ProgramType{sy}, nil, true, fb, true},
		{[]eb.ProgramType{sy, ls}, nil, false, fb, false},
		{[]eb.ProgramType{sy, ls}, nil, true, fb, true},
		{[]eb.ProgramType{ls}, []string{"bprm_check_security"}, true, nil, true},
	}
	opM := map[string][2]string{}
	for it := range st.FieldsSeq("task_acquire:read_trusted_ref:0 task_release:consume_owned_ref:0 rcu_read_lock:enter_rcu_read:0 rcu_read_unlock:exit_rcu_read:0 ksock_create:read_opts_write_errno:1 ksock_connect:read_addr_union:1 ksock_acquire:read_protected_ref:2 ksock_send:read_payload_buffer:3 ksock_sendto:read_payload_and_addr:3 ksock_release:consume_owned_ref:2 dynptr_from_file:init_file_dynptr_slot:4 dynptr_file_discard:consume_file_dynptr_slot:4 iter_num_new:init_iter_num_slot:0 iter_num_next:advance_iter_num_slot:0 iter_num_destroy:consume_iter_num_slot:0") {
		p := st.Split(it, ":")
		opM["bpf_"+p[0]] = [2]string{p[1], p[2]}
	}
	resN := [11]string{"", "Task", "object", "arena_allocation", "resource_spin_lock", "fileDynptr", "iterNum", "workqueue", "KernelSocket", "Key", "Conntrack"}
	relBy := map[string]string{
		"bpf_obj_new_impl":          "bpf_obj_drop_impl",
		"bpf_arena_alloc_pages":     "bpf_arena_free_pages",
		"bpf_res_spin_lock_irqsave": "bpf_res_spin_unlock_irqrestore",
		"bpf_lookup_user_key":       "bpf_key_put",
		"bpf_lookup_system_key":     "bpf_key_put",
		"bpf_xdp_ct_lookup":         "bpf_ct_release",
		"bpf_xdp_ct_alloc":          "bpf_ct_release",
		"bpf_skb_ct_lookup":         "bpf_ct_release",
		"bpf_skb_ct_alloc":          "bpf_ct_release",
		"bpf_ct_insert_entry":       "bpf_ct_release",
	}
	seenH := map[ba.BuiltinFunc]bool{}
	var specs []KernelCallSpec
	for _, op := range opSpecTable {
		if op.Category == KfuncCall {
			s := KernelCallSpec{GoName: op.Kfunc, Kind: KernelCallKfunc, BTFSymbol: op.Kfunc, Resource: resN[op.Resource]}
			for i, b := range [6]OpFlags{RequireSleepable, OpRCU, OpDestructive, OpRetNull, InvalidatesPkt, OpArenaArg} {
				if op.Flags&b != 0 {
					s.Flags |= 1 << uint(i)
				}
			}
			if m, ok := opM[op.Kfunc]; ok {
				kfl := [6]KfuncFlag{0, KfAcquire, 0, KfRelease, 0, KfRelease}[op.Lifecycle]
				for i, b := range [3]OpFlags{OpRetNull, RequireSleepable, OpRCU} {
					if op.Flags&b != 0 {
						kfl |= KfRetNull << uint(i)
					}
				}
				pc, abi := 0, "linux-rcu-v1"
				for _, a := range op.Args {
					if a != ArgNone {
						pc++
					}
				}
				if r, ok := kernelResourceCatalog[s.Resource]; ok {
					abi = r.ABIVariant
				}
				ex, ko := execs[m[1][0]-'0'], KfuncOwnershipEffect(op.Lifecycle)
				s.Programs = slices.Clone(ex.AllowedKinds)
				s.Operation = KernelOperationContract{
					Symbol:            op.Kfunc,
					Resource:          s.Resource,
					Flags:             kfl,
					Ownership:         ko,
					MemoryEffect:      m[0],
					Execution:         ex,
					RequiresGPL:       true,
					RequiresKernelBTF: true,
					ParamCount:        pc,
					ReturnsPointer:    op.Ret == RetPtr || op.Ret == RetPtrNull,
					ReturnsVoid:       op.Ret == RetVoid,
					ABIVariant:        abi,
				}
				s.Ownership = [6]ResourceOwnership{0, OwnershipAcquire, OwnershipTrustedArg, OwnershipRelease, OwnershipTrustedArg, OwnershipRelease}[ko]
				if s.Ownership == OwnershipAcquire {
					s.ReleaseBy = kernelResourceCatalog[s.Resource].ReleaseKfunc
				} else if s.Ownership == OwnershipRelease {
					s.Flags |= CallDestructive
				}
			} else {
				if op.Kfunc == "bpf_dynptr_from_xdp" {
					s.Resource = "xdp_dynptr"
				} else if op.Kfunc == "bpf_dynptr_from_skb" {
					s.Resource = "skb_dynptr"
				}
				s.ReleaseBy, s.Ownership = relBy[op.Kfunc], [6]ResourceOwnership{0, OwnershipAcquire, 0, OwnershipRelease}[op.Lifecycle]
			}
			specs = append(specs, s)
		} else if op.Category == HelperCall && !seenH[op.Helper] {
			seenH[op.Helper] = true
			s := KernelCallSpec{GoName: op.Helper.String(), Kind: KernelCallHelper, Helper: op.Helper}
			switch op.Helper {
			case ba.FnGetSmpProcessorId:
				s.GoName, s.ResultKind = "CurrentCPU", types.Uint32
			case ba.FnGetAttachCookie:
				s.GoName, s.ResultKind = "AttachCookie", types.Uint64
			case ba.FnGetFuncIp:
				s.GoName, s.ResultKind = "TracedFuncIP", types.Uintptr
			case ba.FnXdpAdjustHead:
				s.GoReceiver, s.GoName, s.Flags, s.Effects = "XDP", "AdjustHead", CallInvalidatesPacket, MemoryEffects{true}
			case ba.FnXdpAdjustTail:
				s.GoReceiver, s.GoName, s.Flags, s.Effects = "XDP", "AdjustTail", CallInvalidatesPacket, MemoryEffects{true}
			}
			specs = append(specs, s)
		}
	}
	return specs
}

func KernelCallSpecs() []KernelCallSpec { return slices.Clone(kernelCallTable) }

func LookupKernelCallByHelper(h ba.BuiltinFunc) (KernelCallSpec, bool) {
	return findSpec(kernelCallTable, func(c KernelCallSpec) bool { return c.Kind == KernelCallHelper && c.Helper == h })
}

func LookupKernelCallByName(n string) (KernelCallSpec, bool) {
	if n == "" {
		return KernelCallSpec{}, false
	}
	return findSpec(kernelCallTable, func(c KernelCallSpec) bool { return c.GoName == n || c.BTFSymbol == n })
}

func LookupKernelCallByGoName(r, n string) (KernelCallSpec, bool) {
	return findSpec(kernelCallTable, func(c KernelCallSpec) bool { return c.GoReceiver == r && c.GoName == n })
}

func LookupKernelCallByBTF(s string) (KernelCallSpec, bool) {
	return findSpec(kernelCallTable, func(c KernelCallSpec) bool { return c.Kind == KernelCallKfunc && c.BTFSymbol == s })
}

func LookupKernelResourceContract(n string) (KernelResourceContract, bool) {
	c, ok := kernelResourceCatalog[n]
	return c, ok
}

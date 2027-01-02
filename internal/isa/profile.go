// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package isa

import (
	"bytes"
	"encoding/binary"
	"math/bits"
	"net/netip"
	"slices"
	"strings"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/asm"
	"github.com/cilium/ebpf/btf"

	"ruraq.dev/internal/diag"
)

const (
	// MaxStackBytes is the standard portable eBPF per-frame stack limit.
	MaxStackBytes = 512
	// MaxExtendedStackBytes is the extended eBPF stack limit on newer kernels.
	MaxExtendedStackBytes = 2048
	// VMMemBase is the virtual base address for non-stack memory regions in the VM.
	VMMemBase uint64 = 0x100000

	// AtomicLoadAcq is the BPF_ATOMIC immediate for load-acquire (BPF_LOAD_ACQ).
	AtomicLoadAcq int64 = 0x100
	// AtomicStoreRel is the BPF_ATOMIC immediate for store-release (BPF_STORE_REL).
	AtomicStoreRel int64 = 0x110

	signBit64 uint64 = 1 << 63
	maxUint64        = ^uint64(0)
	u32              = uint64(^uint32(0))
	minInt64         = -1 << 63
	maxInt64         = 1<<63 - 1
)

const (
	// PtrUninit represents an uninitialized register or value.
	PtrUninit PtrClass = iota
	// PtrScalar represents a plain scalar integer value.
	PtrScalar
	// PtrStack represents a pointer into the eBPF stack frame.
	PtrStack
	// PtrMapVal represents a pointer to an eBPF map value.
	PtrMapVal
	// PtrCtx represents a pointer to the program context struct.
	PtrCtx
	// PtrPkt represents a pointer into packet data.
	PtrPkt
	// PtrPktEnd represents the end-of-packet sentinel pointer.
	PtrPktEnd
	// PtrBTF represents a BTF-typed kernel pointer.
	PtrBTF
	// PtrArena represents a pointer into a BPF arena.
	PtrArena
	// PtrUnknown represents a pointer whose provenance is unknown.
	PtrUnknown
)

const (
	// FlagNonNil indicates a pointer known to be non-nil.
	FlagNonNil ValFlags = 1 << iota
	// FlagOffsetKnown indicates a pointer whose byte offset is statically known.
	FlagOffsetKnown
	// FlagConst indicates a scalar value known to be a single constant.
	FlagConst
	// FlagTrusted indicates a pointer verified against packet bounds or trusted BTF.
	FlagTrusted
)

var (
	errInvalidISA  = diag.Errorf("isa: invalid")
	errVMFault     = diag.Errorf("vm: fault")
	errUninitStack = diag.Errorf("vm: uninit stack")

	// TnumUnknown is the tristate number representing a completely unknown 64-bit value.
	TnumUnknown = Tnum{Mask: maxUint64}

	bottomVal = Val{
		Class:  PtrScalar,
		UMin:   1,
		SMin:   1,
		VCount: 0xff,
	}

	callerArgMask   = RegMaskBit(asm.R1) | RegMaskBit(asm.R2) | RegMaskBit(asm.R3) | RegMaskBit(asm.R4) | RegMaskBit(asm.R5)
	callerSavedMask = RegMaskBit(asm.R0) | callerArgMask

	standardCallConvention = CallConvention{
		ResultRegister: asm.R0,
		ArgumentRegisters: []asm.Register{
			asm.R1, asm.R2, asm.R3, asm.R4, asm.R5,
		},
		ClobberedRegisters: []asm.Register{
			asm.R0, asm.R1, asm.R2, asm.R3, asm.R4, asm.R5,
		},
	}

	// Current describes the baseline portable eBPF target ISA supported by Ruraq.
	Current = Target{
		ByteOrder: binary.LittleEndian,
		Instructions: InstructionForms{
			ALUOperations: []asm.ALUOp{
				asm.Add,
				asm.Sub,
				asm.Mul,
				asm.Div,
				asm.SDiv,
				asm.Mod,
				asm.SMod,
				asm.Neg,
				asm.Or,
				asm.And,
				asm.LSh,
				asm.RSh,
				asm.ArSh,
				asm.Xor,
				asm.Mov,
				asm.MovSX8,
				asm.MovSX16,
				asm.MovSX32,
				asm.Swap,
			},
			JumpOperations: []asm.JumpOp{
				asm.JEq,
				asm.JNE,
				asm.JLT,
				asm.JLE,
				asm.JGT,
				asm.JGE,
				asm.JSLT,
				asm.JSLE,
				asm.JSGT,
				asm.JSGE,
			},
			MemorySizes: []asm.Size{
				asm.Byte,
				asm.Half,
				asm.Word,
				asm.DWord,
			},
			AtomicOperations: []asm.AtomicOp{
				asm.CmpXchg,
				asm.AddAtomic,
				asm.FetchAdd,
				asm.AndAtomic,
				asm.FetchAnd,
				asm.OrAtomic,
				asm.FetchOr,
				asm.Xchg,
			},
			HelperFunctions: []asm.BuiltinFunc{
				asm.FnTracePrintk,
				asm.FnGetCurrentPidTgid,
				asm.FnKtimeGetNs,
				asm.FnGetSmpProcessorId,
				asm.FnGetCurrentUidGid,
				asm.FnGetCurrentComm,
				asm.FnGetPrandomU32,
				asm.FnProbeReadKernel,
				asm.FnProbeReadUser,
				asm.FnGetStackid,
				asm.FnGetCurrentTaskBtf,
				asm.FnTaskPtRegs,
				asm.FnTaskStorageGet,
				asm.FnTaskStorageDelete,
				asm.FnCgrpStorageGet,
				asm.FnCgrpStorageDelete,
				asm.FnGetCurrentCgroupId,
				asm.FnPerCpuPtr,
				asm.FnThisCpuPtr,
				asm.FnMapLookupElem,
				asm.FnMapUpdateElem,
				asm.FnMapDeleteElem,
				asm.FnMapPushElem,
				asm.FnMapPopElem,
				asm.FnMapPeekElem,
				asm.FnSpinLock,
				asm.FnSpinUnlock,
				asm.FnTimerInit,
				asm.FnTimerSetCallback,
				asm.FnTimerStart,
				asm.FnRingbufOutput,
				asm.FnRingbufReserve,
				asm.FnRingbufSubmit,
				asm.FnRingbufDiscard,
				asm.FnPerfEventOutput,
				asm.FnTailCall,
				asm.FnRedirect,
				asm.FnGetStack,
				asm.FnRedirectMap,
				asm.FnSkRedirectMap,
				asm.FnSkRedirectHash,
				asm.FnMsgRedirectMap,
				asm.FnMsgRedirectHash,
				asm.FnXdpAdjustHead,
				asm.FnXdpGetBuffLen,
				asm.FnXdpAdjustTail,
				asm.FnKptrXchg,
				asm.FnDynptrRead,
				asm.FnGetAttachCookie,
				asm.FnGetFuncIp,
				asm.FnGetNetnsCookie,
				asm.FnGetsockopt,
				asm.FnSetsockopt,
				asm.FnLoop,
				asm.FnUserRingbufDrain,
				asm.FnDynptrData,
				asm.FnKtimeGetTaiNs,
				asm.FnStrtol,
				asm.FnStrtoul,
				asm.FnStrncmp,
				asm.FnTraceVprintk,
				asm.FnCopyFromUserTask,
				asm.FnFindVma,
				asm.FnKallsymsLookupName,
				asm.FnGetBranchSnapshot,
				asm.FnMapLookupPercpuElem,
				asm.FnGetRetval,
				asm.FnSetRetval,
				asm.FnGetFuncArg,
				asm.FnGetFuncRet,
				asm.FnGetFuncArgCnt,
				asm.FnSkcToUnixSock,
				asm.FnSkcToMptcpSock,
				asm.FnImaFileHash,
			},
			WideImmediateLoads: true,
			FunctionReferences: true,
			MapPointerLoads:    true,
			HelperCalls:        true,
			SubprogramCalls:    true,
			Exit:               true,
		},
		Entry: CallConvention{
			ResultRegister:    asm.R0,
			ArgumentRegisters: []asm.Register{asm.R1},
		},
		Helper:        standardCallConvention,
		Subprogram:    standardCallConvention,
		MaxStackBytes: MaxStackBytes,
		MaxCallFrames: 8,
	}
)

// ProbedFeatures holds capabilities that BTF cannot establish. Leave a flag
// unset unless the target accepts that instruction family or verifier rule.
type ProbedFeatures struct {
	HasMOVSX             bool
	HasMEMSX             bool
	HasBSWAP             bool
	HasSDIV              bool
	HasGOTOL             bool
	HasSleepableSpinLock bool
}

// Target describes the eBPF ISA, calling conventions, and kernel feature flags
// available for code generation and verification.
type Target struct {
	ProbedFeatures
	ByteOrder             binary.ByteOrder
	Instructions          InstructionForms
	Entry                 CallConvention
	Helper                CallConvention
	Subprogram            CallConvention
	MaxStackBytes         int16
	HasBPFLoop            bool
	HasEnum64             bool
	HasUserRingBuf        bool
	HasCgroupStorage      bool
	HasNetnsCookie        bool
	HasKfuncMod           bool
	HasIterNum            bool
	HasDynptrSlice        bool
	HasDynptrCopy         bool
	HasDynptrSkbMeta      bool
	HasXDPPullData        bool
	HasXDPRXMetadata      bool
	HasSockAddrSetSunPath bool
	HasMapElemCount       bool
	HasGlobalArgTags      bool
	HasMayGoto            bool
	HasBPFThrow           bool
	HasFastcall           bool
	HasPercpuKptr         bool
	HasSessionProbe       bool
	HasUniversalPidTgid   bool
	HasLoadAcqStoreRel    bool
	HasSignedArenaLoad    bool
	HasStringKfuncs       bool
	HasProgStream         bool
	HasPrivateStack       bool
	HasArrayNullElision   bool
	HasUptr               bool
	HasImplicitArgs       bool
	HasStackArgsR11       bool
	HasByValue16Args      bool
	HasVoidGlobalFunc     bool
	MaxCallFrames         uint8
	HasCallX              bool
	HasGotoX              bool
	HasResizableHash      bool
	HasGlobalPerCPUData   bool
	HasArenaData          bool
	HasRingbufOverwrite   bool
	HasBTFLoc             bool
	HasRegPairRet16       bool
	HasArenaTags          bool
	HasKsockWQAndSendto   bool
	HasUnwindInsns        bool
	HasSCEV               bool
}

// Profile records ISA feature availability derived from a Linux kernel version.
type Profile struct {
	HasAtomicBitwise bool
	HasMOVSX         bool
	HasBSWAP         bool
	HasSignedDivMod  bool
	HasGOTOL         bool
}

// CallConvention defines the register usage of a BPF call boundary.
type CallConvention struct {
	ResultRegister     asm.Register
	ArgumentRegisters  []asm.Register
	ClobberedRegisters []asm.Register
}

// InstructionForms specifies the set of eBPF instructions accepted by a Target.
type InstructionForms struct {
	ALUOperations      []asm.ALUOp
	JumpOperations     []asm.JumpOp
	MemorySizes        []asm.Size
	AtomicOperations   []asm.AtomicOp
	HelperFunctions    []asm.BuiltinFunc
	WideImmediateLoads bool
	FunctionReferences bool
	MapPointerLoads    bool
	HelperCalls        bool
	SubprogramCalls    bool
	Exit               bool
}

// InsnEffect summarizes the register, memory, and control-flow effects of a
// single eBPF instruction.
type InsnEffect struct {
	MemSize             uint8
	ReadsDst            bool
	ReadsSrc            bool
	WritesDst           bool
	WritesSrc           bool
	WritesR0            bool
	ReadsR0             bool
	Is32Bit             bool
	IsMemoryLoad        bool
	IsMemoryStore       bool
	IsAtomic            bool
	IsBranch            bool
	IsJump              bool
	IsCall              bool
	IsExit              bool
	ClobbersCallerSaved bool
}

// Tnum is a tristate number tracking known bit values and unknown bit masks.
type Tnum struct {
	Val  uint64
	Mask uint64
}

// PtrClass classifies the abstract pointer or scalar kind of a Val.
type PtrClass uint8

// ValFlags holds bit flags describing abstract value properties.
type ValFlags uint8

// Val represents an abstract eBPF register value with bounds, tristate bits,
// pointer provenance, and a small finite value set.
type Val struct {
	Class  PtrClass
	Align  uint8
	Flags  ValFlags
	ID     uint32
	Off    int32
	UMin   uint64
	UMax   uint64
	SMin   int64
	SMax   int64
	Bits   Tnum
	VSet   [4]uint64
	VCount uint8
}

// VMState holds the register file, stack memory, linear memory, and step count
// for Interpret.
type VMState struct {
	Regs  [11]uint64
	Stack [MaxStackBytes]byte
	Mem   []byte
	Steps int
}

// VMMap represents an in-memory eBPF map used by InterpretObject.
type VMMap struct {
	Type       ebpf.MapType
	Data       map[string][]byte
	List       [][]byte
	Raw        []byte
	lru        []string
	KeySize    uint32
	ValueSize  uint32
	MaxEntries uint32
}

// VMContext configures execution inputs and collects outputs for InterpretObject.
type VMContext struct {
	MaxSteps        int
	Steps           int
	MaxStackBytes   int16
	HasRegPairRet16 bool
	RetHigh         uint64
	AttachCookie    uint64
	FuncIP          uint64
	NetnsCookie     uint64
	Target          *Target
	Data            []byte
	Ctx             []byte
	Maps            map[string]*VMMap
	Helper          func(fn asm.BuiltinFunc, r1, r2, r3, r4, r5 uint64) (uint64, bool)
	Kfunc           func(name string, r1, r2, r3, r4, r5 uint64, mem func(addr uint64, size int) ([]byte, bool)) (uint64, bool)
}

type vmRegion struct {
	base     uint64
	data     []byte
	readOnly bool
	aligned  bool
	ringbuf  *VMMap
}

type vmFrame struct {
	returnPC      int
	minWrite      int
	savedRegs     [4]uint64
	savedStackPtr [4]bool
	savedSP       uint64
}

type vm struct {
	state      *VMState
	ctx        *VMContext
	strict     bool
	minWrite   int
	maxStack   int
	stack      []byte
	isStackPtr [11]bool
	nextAddr   uint64
	stackInit  [MaxExtendedStackBytes / 64]uint64
	frames     []vmFrame
	regions    []vmRegion
	mapAddrs   map[string][2]uint64
	handleMaps map[uint64]*VMMap
	iterators  map[uint64]*[2]int32
	dynptrs    map[uint64]*vmDynptr
	xdpDataIdx int
	xdpCtxIdx  int
}

type vmDynptr struct {
	regionIdx int
	off       uint32
	size      uint32
	rdonly    bool
}

func loadSpec(b []byte) (*ebpf.CollectionSpec, error) {
	return ebpf.LoadCollectionSpecFromReader(bytes.NewReader(b))
}

func hasArenaTag(spec *btf.Spec) bool {
	for t, err := range spec.All() {
		if err != nil {
			break
		}
		if tt, ok := t.(*btf.TypeTag); ok && (tt.Value == "arena" || tt.Value == "__arena" || tt.Value == "bpf_arena") {
			return true
		}
	}
	return false
}

func hasEnum64(spec *btf.Spec) bool {
	for t, err := range spec.All() {
		if err != nil {
			break
		}
		if e, ok := t.(*btf.Enum); ok && e.Size == 8 {
			return true
		}
	}
	return false
}

func hasEnumValue(spec *btf.Spec, enumName, valName string) bool {
	t, err := spec.AnyTypeByName(enumName)
	if err != nil {
		return false
	}
	e, ok := btf.As[*btf.Enum](t)
	if !ok {
		return false
	}
	for _, v := range e.Values {
		if v.Name == valName {
			return true
		}
	}
	return false
}

func hasAnyEnumValue(spec *btf.Spec, valName string) bool {
	for t, err := range spec.All() {
		if err != nil {
			break
		}
		e, ok := t.(*btf.Enum)
		if !ok {
			continue
		}
		for _, v := range e.Values {
			if v.Name == valName {
				return true
			}
		}
	}
	return false
}

// TargetForBTF derives a Target from kernel BTF capabilities, starting from
// Current (portable 512-byte stack) and enabling features detected in spec.
// Directly observable BTF capabilities (map types, helper enum values, kfunc
// symbols, and FuncProto arity) are never inferred from unrelated symbols.
func TargetForBTF(spec *btf.Spec) Target {
	t := Current
	if spec == nil {
		return t
	}
	hasName := func(name string) bool {
		_, err := spec.AnyTypeByName(name)
		return err == nil
	}
	// Directly proven BTF capabilities.
	t.HasIterNum = hasName("bpf_iter_num_new") && hasName("bpf_iter_num_next") && hasName("bpf_iter_num_destroy")
	t.HasBPFLoop = hasEnumValue(spec, "bpf_func_id", "BPF_FUNC_loop") || hasName("bpf_loop") || t.HasIterNum
	t.HasEnum64 = hasEnum64(spec)
	t.HasUserRingBuf = hasEnumValue(spec, "bpf_map_type", "BPF_MAP_TYPE_USER_RINGBUF")
	t.HasCgroupStorage = hasEnumValue(spec, "bpf_map_type", "BPF_MAP_TYPE_CGRP_STORAGE")
	t.HasNetnsCookie = hasEnumValue(spec, "bpf_func_id", "BPF_FUNC_get_netns_cookie")
	t.HasKfuncMod = hasName("btf_kfunc_id_set") || t.HasUserRingBuf || t.HasIterNum
	t.HasDynptrSlice = hasName("bpf_dynptr_slice")
	t.HasDynptrCopy = hasName("bpf_dynptr_copy") && hasName("bpf_dynptr_memset")
	t.HasDynptrSkbMeta = hasName("bpf_dynptr_from_skb_meta")
	t.HasXDPPullData = hasName("bpf_xdp_pull_data")
	t.HasXDPRXMetadata = hasName("bpf_xdp_metadata_rx_timestamp") && hasName("bpf_xdp_metadata_rx_hash") && hasName("bpf_xdp_metadata_rx_vlan_tag")
	t.HasSockAddrSetSunPath = hasName("bpf_sock_addr_set_sun_path") && hasEnumValue(spec, "bpf_attach_type", "BPF_CGROUP_UNIX_CONNECT")
	t.HasMapElemCount = hasName("bpf_map_sum_elem_count")
	t.HasBPFThrow = hasName("bpf_throw")
	t.HasSessionProbe = hasName("bpf_session_is_return") || hasName("bpf_session_cookie")
	t.HasStringKfuncs = hasName("bpf_strcasecmp") || hasName("bpf_strcmp")
	t.HasProgStream = hasName("bpf_stream_vprintk")
	t.HasKsockWQAndSendto = hasName("bpf_ksock_sendto")
	t.HasArenaTags = hasName("bpf_arena_alloc_pages") && hasArenaTag(spec)
	hasWQImplicitArgs := false
	if typ, err := spec.AnyTypeByName("bpf_wq_set_callback_impl"); err == nil {
		if fn, ok := typ.(*btf.Func); ok {
			if proto, ok := fn.Type.(*btf.FuncProto); ok && len(proto.Params) == 3 {
				hasWQImplicitArgs = true
			}
		}
	}
	t.HasImplicitArgs = hasWQImplicitArgs
	t.HasResizableHash = hasEnumValue(spec, "bpf_map_type", "BPF_MAP_TYPE_RHASH")
	t.HasGotoX = hasEnumValue(spec, "bpf_map_type", "BPF_MAP_TYPE_INSN_ARRAY")
	t.HasRingbufOverwrite = hasAnyEnumValue(spec, "BPF_F_RB_OVERWRITE")

	// Inferred ISA and verifier capabilities without standalone BTF markers.
	hasExtendedABI := t.HasKsockWQAndSendto || t.HasImplicitArgs || t.HasResizableHash || t.HasGotoX
	hasAcquireReleaseISA := hasExtendedABI || t.HasStringKfuncs || t.HasProgStream ||
		hasName("bpf_task_work_schedule_resume") || t.HasDynptrSkbMeta ||
		t.HasXDPPullData || hasName("bpf_arena_reserve_pages") ||
		hasName("bpf_local_irq_save") || hasName("bpf_load_acq_store_rel")
	hasDynamicControlISA := hasAcquireReleaseISA || t.HasBPFThrow || t.HasSessionProbe ||
		hasName("bpf_iter_bits_new") || hasName("bpf_preempt_disable") ||
		hasName("bpf_crypto_ctx_create") || hasName("bpf_xdp_flow_lookup") ||
		hasName("bpf_global_arg_tags")
	if hasDynamicControlISA {
		t.HasGlobalArgTags = true
		t.HasMayGoto = true
		t.HasFastcall = true
		t.HasPercpuKptr = true
		t.HasUniversalPidTgid = true
	}
	if hasAcquireReleaseISA {
		t.HasLoadAcqStoreRel = true
		t.HasSignedArenaLoad = true
		t.HasPrivateStack = true
		t.HasArrayNullElision = true
		t.HasUptr = true
	}
	if hasName("bpf_may_goto") {
		t.HasMayGoto = true
	}
	if hasName("bpf_fastcall") {
		t.HasFastcall = true
	}
	if hasName("bpf_percpu_kptr") {
		t.HasPercpuKptr = true
	}
	if hasName("bpf_universal_pid_tgid") {
		t.HasUniversalPidTgid = true
	}
	if hasExtendedABI {
		t.HasStackArgsR11 = true
		t.HasByValue16Args = true
		t.HasVoidGlobalFunc = true
		t.MaxCallFrames = 16
		t.HasCallX = true
		t.HasGlobalPerCPUData = true
		t.HasArenaData = true
		t.HasBTFLoc = true
		t.HasRegPairRet16 = true
		t.HasUnwindInsns = true
		t.HasSCEV = true
		t.MaxStackBytes = MaxExtendedStackBytes
	}
	if hasName("bpf_reg_pair_ret16") {
		t.HasRegPairRet16 = true
	}
	if hasName("bpf_unwind") || hasName("bpf_prog_unwind") {
		t.HasUnwindInsns = true
	}
	if hasName("bpf_verifier_scev") || hasName("bpf_scev") {
		t.HasSCEV = true
	}
	if hasName("bpf_stack_2048") || hasName("bpf_max_stack_2048") {
		t.MaxStackBytes = MaxExtendedStackBytes
	}
	return t
}

// ForKernel returns the ISA feature Profile supported by Linux kernel maj.min.
func ForKernel(maj, min int) Profile {
	v4 := maj > 6 || (maj == 6 && min >= 6)
	return Profile{
		HasAtomicBitwise: maj > 5 || (maj == 5 && min >= 12),
		HasMOVSX:         v4,
		HasBSWAP:         v4,
		HasSignedDivMod:  v4,
		HasGOTOL:         v4,
	}
}

// Arguments returns the first n argument registers of the calling convention.
func (c CallConvention) Arguments(n int) ([]asm.Register, error) {
	if n < 0 || n > len(c.ArgumentRegisters) {
		return nil, errInvalidISA
	}
	return c.ArgumentRegisters[:n], nil
}

// ArgumentRegister returns the i-th argument register of the calling convention.
func (c CallConvention) ArgumentRegister(i int) (asm.Register, error) {
	if a, err := c.Arguments(i + 1); err == nil && i >= 0 {
		return a[i], nil
	}
	return 0, errInvalidISA
}

// ValidateEffects verifies that all argument registers and the result register
// are included in ClobberedRegisters.
func (c CallConvention) ValidateEffects() error {
	for _, r := range c.ArgumentRegisters {
		if !slices.Contains(c.ClobberedRegisters, r) {
			return errInvalidISA
		}
	}
	if !slices.Contains(c.ClobberedRegisters, c.ResultRegister) {
		return errInvalidISA
	}
	return nil
}

// LoadAcq builds a BPF_ATOMIC load-acquire instruction: dst = load_acq(*(size *)(src + off)).
func LoadAcq(dst, src asm.Register, offset int16, size asm.Size) asm.Instruction {
	return asm.Instruction{
		OpCode:   asm.OpCode(asm.StXClass).SetMode(asm.AtomicMode).SetSize(size),
		Dst:      dst,
		Src:      src,
		Offset:   offset,
		Constant: AtomicLoadAcq,
	}
}

// StoreRel builds a BPF_ATOMIC store-release instruction: store_rel(*(size *)(dst + off), src).
func StoreRel(dst asm.Register, offset int16, src asm.Register, size asm.Size) asm.Instruction {
	return asm.Instruction{
		OpCode:   asm.OpCode(asm.StXClass).SetMode(asm.AtomicMode).SetSize(size),
		Dst:      dst,
		Src:      src,
		Offset:   offset,
		Constant: AtomicStoreRel,
	}
}

// IsLoadAcq reports whether i is a BPF_LOAD_ACQ atomic load instruction.
func IsLoadAcq(i asm.Instruction) bool {
	return i.OpCode.Class() == asm.StXClass && i.OpCode.Mode() == asm.AtomicMode && i.Constant == AtomicLoadAcq
}

// IsStoreRel reports whether i is a BPF_STORE_REL atomic store instruction.
func IsStoreRel(i asm.Instruction) bool {
	return i.OpCode.Class() == asm.StXClass && i.OpCode.Mode() == asm.AtomicMode && i.Constant == AtomicStoreRel
}

// CallX builds an indirect subprogram call instruction (BPF_JMP | BPF_CALL | BPF_X).
func CallX(reg asm.Register) asm.Instruction {
	return asm.Instruction{
		OpCode: asm.OpCode(asm.JumpClass).SetJumpOp(asm.Call).SetSource(asm.RegSource),
		Dst:    reg,
	}
}

// GotoX builds an indirect jump instruction (BPF_JMP | BPF_JA | BPF_X).
func GotoX(reg asm.Register) asm.Instruction {
	return asm.Instruction{
		OpCode: asm.OpCode(asm.JumpClass).SetJumpOp(asm.Ja).SetSource(asm.RegSource),
		Dst:    reg,
	}
}

// IsCallX reports whether i is an indirect callx instruction.
func IsCallX(i asm.Instruction) bool {
	return i.OpCode.Class() == asm.JumpClass && i.OpCode.JumpOp() == asm.Call && i.OpCode.Source() == asm.RegSource
}

// IsGotoX reports whether i is an indirect gotox instruction.
func IsGotoX(i asm.Instruction) bool {
	return i.OpCode.Class() == asm.JumpClass && i.OpCode.JumpOp() == asm.Ja && i.OpCode.Source() == asm.RegSource
}

// Validate checks whether instruction i is permitted by InstructionForms f.
func (f InstructionForms) Validate(i asm.Instruction) error {
	op := i.OpCode
	cls, sz, mode := op.Class(), op.Size(), op.Mode()
	ok := false
	switch cls {
	case asm.ALUClass, asm.ALU64Class:
		aluOp := op.ALUOp()
		ok = slices.Contains(f.ALUOperations, aluOp) &&
			(aluOp != asm.Swap || i.Constant == 16 || i.Constant == 32 || i.Constant == 64)
	case asm.JumpClass, asm.Jump32Class:
		jumpOp := op.JumpOp()
		switch {
		case slices.Contains(f.JumpOperations, jumpOp):
			ok = true
		case (cls == asm.JumpClass || cls == asm.Jump32Class) && jumpOp == asm.Ja:
			ok = true
		case cls == asm.JumpClass && jumpOp == asm.JCOND:
			ok = true
		case cls == asm.JumpClass && jumpOp == asm.Exit:
			ok = f.Exit
		case cls == asm.JumpClass && jumpOp == asm.Call:
			if op.Source() == asm.RegSource {
				ok = f.SubprogramCalls
			} else if i.Reference() != "" {
				ok = f.SubprogramCalls
			} else {
				ok = f.HelperCalls && slices.Contains(f.HelperFunctions, asm.BuiltinFunc(i.Constant))
			}
		}
	case asm.LdClass:
		ok = mode == asm.ImmMode && sz == asm.DWord &&
			((i.IsLoadFromMap() && f.MapPointerLoads) ||
				(f.FunctionReferences && i.IsFunctionReference() && i.Src == asm.PseudoFunc) ||
				(f.WideImmediateLoads && i.IsConstantLoad(asm.DWord)))
	case asm.LdXClass, asm.StClass, asm.StXClass:
		isMem := mode == asm.MemMode || (cls == asm.LdXClass && mode == asm.MemSXMode && sz != asm.DWord)
		isAcqRel := IsLoadAcq(i) || IsStoreRel(i)
		isAtomic := cls == asm.StXClass && mode == asm.AtomicMode &&
			(isAcqRel || ((sz == asm.Word || sz == asm.DWord) &&
				slices.Contains(f.AtomicOperations, op.AtomicOp())))
		ok = slices.Contains(f.MemorySizes, sz) && (isMem || isAtomic)
	}
	if !ok {
		return errInvalidISA
	}
	return nil
}

func isAtomicFetch(ao asm.AtomicOp) bool {
	switch ao {
	case asm.FetchAdd, asm.FetchAnd, asm.FetchOr, asm.FetchXor, asm.Xchg, asm.CmpXchg:
		return true
	default:
		return false
	}
}

func atomicBaseALUOp(ao asm.AtomicOp) asm.ALUOp {
	switch ao {
	case asm.AddAtomic, asm.FetchAdd:
		return asm.Add
	case asm.AndAtomic, asm.FetchAnd:
		return asm.And
	case asm.OrAtomic, asm.FetchOr:
		return asm.Or
	case asm.XorAtomic, asm.FetchXor:
		return asm.Xor
	default:
		return asm.InvalidALUOp
	}
}

// Effect computes the register, memory, and control-flow effects of instruction i.
func (f InstructionForms) Effect(i asm.Instruction) InsnEffect {
	op := i.OpCode
	cls := op.Class()
	isRegSrc := op.Source() == asm.RegSource

	var eff InsnEffect
	switch cls {
	case asm.ALUClass, asm.ALU64Class:
		aluOp := op.ALUOp()
		eff.WritesDst = true
		eff.Is32Bit = cls == asm.ALUClass
		eff.ReadsDst = aluOp != asm.Mov && aluOp != asm.MovSX8 && aluOp != asm.MovSX16 && aluOp != asm.MovSX32
		eff.ReadsSrc = aluOp != asm.Neg && aluOp != asm.Swap && isRegSrc
	case asm.LdClass:
		eff.WritesDst = true
	case asm.LdXClass:
		eff.MemSize = uint8(op.Size().Sizeof())
		eff.IsMemoryLoad = true
		eff.WritesDst = true
		eff.ReadsSrc = true
	case asm.StClass, asm.StXClass:
		eff.MemSize = uint8(op.Size().Sizeof())
		if IsLoadAcq(i) {
			eff.IsAtomic = true
			eff.IsMemoryLoad = true
			eff.WritesDst = true
			eff.ReadsSrc = true
			break
		}
		if IsStoreRel(i) {
			eff.IsAtomic = true
			eff.IsMemoryStore = true
			eff.ReadsDst = true
			eff.ReadsSrc = true
			break
		}
		eff.IsMemoryStore = true
		eff.ReadsDst = true
		eff.ReadsSrc = cls == asm.StXClass
		if cls == asm.StXClass && op.Mode() == asm.AtomicMode {
			eff.IsAtomic = true
			eff.IsMemoryLoad = true
			ao := op.AtomicOp()
			if ao == asm.CmpXchg {
				eff.ReadsR0 = true
				eff.WritesR0 = true
			} else if isAtomicFetch(ao) {
				eff.WritesSrc = true
			}
		}
	case asm.JumpClass, asm.Jump32Class:
		switch op.JumpOp() {
		case asm.Exit:
			eff.IsExit = true
			eff.ReadsR0 = true
		case asm.Call:
			eff.IsCall = true
			eff.ReadsDst = isRegSrc
			eff.WritesR0 = true
			eff.ClobbersCallerSaved = true
		case asm.Ja:
			eff.IsJump = true
			eff.ReadsDst = isRegSrc
		case asm.JCOND:
			eff.IsBranch = true
		default:
			eff.IsBranch = true
			eff.ReadsDst = true
			eff.Is32Bit = cls == asm.Jump32Class
			eff.ReadsSrc = isRegSrc
		}
	}
	return eff
}

// RegMaskBit returns the bitmask position for register r, or 0 if out of range.
func RegMaskBit(r asm.Register) uint16 {
	if r <= asm.R10 {
		return 1 << uint(r)
	}
	return 0
}

// InsnReadMask returns the bitmask of registers read by instruction i.
func InsnReadMask(i asm.Instruction) uint16 {
	e := Current.Instructions.Effect(i)
	var mask uint16
	if e.ReadsDst {
		mask |= RegMaskBit(i.Dst)
	}
	if e.ReadsSrc {
		mask |= RegMaskBit(i.Src)
	}
	if e.ReadsR0 {
		mask |= RegMaskBit(asm.R0)
	}
	if e.IsCall {
		mask |= callerArgMask
	}
	return mask
}

// InsnWriteMask returns the bitmask of registers written or clobbered by i.
func InsnWriteMask(i asm.Instruction) uint16 {
	e := Current.Instructions.Effect(i)
	var mask uint16
	if e.WritesDst {
		mask |= RegMaskBit(i.Dst)
	}
	if e.WritesSrc {
		mask |= RegMaskBit(i.Src)
	}
	if e.WritesR0 {
		mask |= RegMaskBit(asm.R0)
	}
	if e.ClobbersCallerSaved {
		mask |= callerSavedMask
	}
	return mask
}

// TnumConst constructs a tristate number with exact known constant value v.
func TnumConst(v uint64) Tnum { return Tnum{Val: v} }

// TnumRange returns a tristate number covering all values in [lo, hi].
func TnumRange(lo, hi uint64) Tnum {
	if n := 64 - bits.LeadingZeros64(lo^hi); lo <= hi && n <= 63 {
		d := uint64(1)<<n - 1
		return Tnum{Val: lo &^ d, Mask: d}
	}
	return TnumUnknown
}

// IsConst reports whether all 64 bits of a are known.
func (a Tnum) IsConst() bool { return a.Mask == 0 }

// Contains reports whether concrete value v matches the known bits of a.
func (a Tnum) Contains(v uint64) bool { return v&^a.Mask == a.Val }

// Trunc32 clears the upper 32 bits of both Val and Mask.
func (a Tnum) Trunc32() Tnum { return Tnum{Val: a.Val & u32, Mask: a.Mask & u32} }

// Lsh shifts a left by s bits.
func (a Tnum) Lsh(s uint8) Tnum { return Tnum{Val: a.Val << s, Mask: a.Mask << s} }

// Rsh logically shifts a right by s bits.
func (a Tnum) Rsh(s uint8) Tnum { return Tnum{Val: a.Val >> s, Mask: a.Mask >> s} }

// Arsh arithmetically shifts a right by s bits.
func (a Tnum) Arsh(s uint8) Tnum {
	s = min(s, 63)
	return Tnum{
		Val:  uint64(int64(a.Val) >> s),
		Mask: uint64(int64(a.Mask) >> s),
	}
}

// Add computes the tristate sum of a and b.
func (a Tnum) Add(b Tnum) Tnum {
	s := a.Val + b.Val
	m := ((a.Mask + b.Mask + s) ^ s) | a.Mask | b.Mask
	return Tnum{Val: s &^ m, Mask: m}
}

// Sub computes the tristate difference a - b.
func (a Tnum) Sub(b Tnum) Tnum {
	d := a.Val - b.Val
	m := ((d + a.Mask) ^ (d - b.Mask)) | a.Mask | b.Mask
	return Tnum{Val: d &^ m, Mask: m}
}

// And computes the bitwise AND of tristate numbers a and b.
func (a Tnum) And(b Tnum) Tnum {
	return Tnum{
		Val:  a.Val & b.Val,
		Mask: (a.Val | a.Mask) & (b.Val | b.Mask) &^ (a.Val & b.Val),
	}
}

// Or computes the bitwise OR of tristate numbers a and b.
func (a Tnum) Or(b Tnum) Tnum {
	return Tnum{
		Val:  a.Val | b.Val,
		Mask: (a.Mask | b.Mask) &^ (a.Val | b.Val),
	}
}

// Xor computes the bitwise XOR of tristate numbers a and b.
func (a Tnum) Xor(b Tnum) Tnum {
	return Tnum{
		Val:  (a.Val ^ b.Val) &^ (a.Mask | b.Mask),
		Mask: a.Mask | b.Mask,
	}
}

// Union returns the least upper bound of tristate numbers a and b.
func (a Tnum) Union(b Tnum) Tnum {
	m := a.Mask | b.Mask | (a.Val ^ b.Val)
	return Tnum{Val: a.Val &^ m, Mask: m}
}

// Intersect returns the greatest lower bound of a and b and whether it is non-empty.
func (a Tnum) Intersect(b Tnum) (Tnum, bool) {
	m := a.Mask & b.Mask
	return Tnum{Val: (a.Val | b.Val) &^ m, Mask: m}, (a.Val^b.Val)&^(a.Mask|b.Mask) == 0
}

// Mul computes the tristate product of a and b.
func (a Tnum) Mul(b Tnum) Tnum {
	v := a.Val * b.Val
	m := Tnum{}
	for ; a.Val|a.Mask != 0; a, b = a.Rsh(1), b.Lsh(1) {
		if a.Val&1 != 0 {
			m = m.Add(Tnum{Mask: b.Mask})
		} else if a.Mask&1 != 0 {
			m = m.Add(Tnum{Mask: b.Val | b.Mask})
		}
	}
	return TnumConst(v).Add(m)
}

// ValConst constructs an abstract scalar Val representing exact constant v.
func ValConst(v uint64) Val {
	return Val{
		Class:  PtrScalar,
		Flags:  FlagConst,
		UMin:   v,
		UMax:   v,
		SMin:   int64(v),
		SMax:   int64(v),
		Bits:   TnumConst(v),
		VSet:   [4]uint64{v},
		VCount: 1,
	}
}

// ValUnknownScalar constructs an unconstrained abstract scalar Val.
func ValUnknownScalar() Val {
	return Val{
		Class:  PtrScalar,
		UMax:   maxUint64,
		SMin:   minInt64,
		SMax:   maxInt64,
		Bits:   TnumUnknown,
		VCount: 0xff,
	}
}

// ValRange constructs an abstract scalar Val bounded by [u0, u1] and [s0, s1].
func ValRange(u0, u1 uint64, s0, s1 int64) Val {
	return Val{
		Class:  PtrScalar,
		UMin:   u0,
		UMax:   u1,
		SMin:   s0,
		SMax:   s1,
		Bits:   TnumUnknown,
		VCount: 0xff,
	}.Normalize()
}

// ValPtr constructs an abstract pointer Val with class c, identifier id, byte
// offset off, and flags f.
func ValPtr(c PtrClass, id uint32, off int32, f ValFlags) Val {
	v := ValUnknownScalar()
	v.Class = c
	v.Flags = f
	v.ID = id
	v.Off = off
	if f&FlagOffsetKnown != 0 {
		v.UMax = 0
		v.SMin = 0
		v.SMax = 0
		v.Bits = Tnum{}
	}
	return v
}

// IsConst reports whether v is a known scalar constant and returns its value.
func (v Val) IsConst() (uint64, bool) {
	if v.Class != PtrScalar {
		return 0, false
	}
	if v.UMin == v.UMax {
		return v.UMin, true
	}
	if v.Bits.IsConst() {
		return v.Bits.Val, true
	}
	if v.VCount == 1 {
		return v.VSet[0], true
	}
	return 0, false
}

// Normalize tightens scalar bounds, tristate bits, and finite value sets in v.
func (v Val) Normalize() Val {
	if v.Class != PtrScalar {
		return v
	}
	if v.VCount > 0 && v.VCount <= 4 {
		var n uint8
		r := Val{
			Class: PtrScalar,
			UMin:  maxUint64,
			SMin:  maxInt64,
			SMax:  minInt64,
		}
		for _, x := range v.VSet[:v.VCount] {
			sx := int64(x)
			if x >= v.UMin && x <= v.UMax && sx >= v.SMin && sx <= v.SMax && v.Bits.Contains(x) && !slices.Contains(r.VSet[:n], x) {
				r.VSet[n] = x
				n++
				r.UMin = min(r.UMin, x)
				r.UMax = max(r.UMax, x)
				r.SMin = min(r.SMin, sx)
				r.SMax = max(r.SMax, sx)
				if n == 1 {
					r.Bits = TnumConst(x)
				} else {
					r.Bits = r.Bits.Union(TnumConst(x))
				}
			}
		}
		r.VCount = n
		if n == 1 {
			r.Flags = FlagConst
		}
		if n == 0 {
			return bottomVal
		}
		return r
	}
	b := v.Bits
	s := v.Bits.Mask & signBit64
	u0 := max(v.UMin, b.Val)
	u1 := min(v.UMax, b.Val|b.Mask)
	s0 := max(v.SMin, int64(b.Val|s))
	s1 := min(v.SMax, int64((b.Val|b.Mask)&^s))
	if s0 >= 0 || s1 < 0 {
		u0 = max(u0, uint64(s0))
		u1 = min(u1, uint64(s1))
	}
	if u1 <= maxInt64 || u0 >= signBit64 {
		s0 = max(s0, int64(u0))
		s1 = min(s1, int64(u1))
	}
	nb, ok := b.Intersect(TnumRange(u0, u1))
	if u0 > u1 || s0 > s1 || !ok {
		return bottomVal
	}
	u0 = max(u0, nb.Val)
	u1 = min(u1, nb.Val|nb.Mask)
	if u0 == u1 {
		return ValConst(u0)
	}
	if s0 == s1 {
		return ValConst(uint64(s0))
	}
	return Val{
		Class:  PtrScalar,
		UMin:   u0,
		UMax:   u1,
		SMin:   s0,
		SMax:   s1,
		Bits:   nb,
		VCount: 0xff,
	}
}

// Trunc32 truncates v to an unsigned 32-bit scalar value.
func (v Val) Trunc32() Val {
	if v.Class != PtrScalar {
		return ValRange(0, u32, 0, int64(u32))
	}
	if v.UMin>>32 == v.UMax>>32 {
		v.UMin &= u32
		v.UMax &= u32
	} else {
		v.UMin = 0
		v.UMax = u32
	}
	v.SMin = 0
	v.SMax = int64(u32)
	v.Bits = v.Bits.Trunc32()
	if v.VCount <= 4 {
		for i := range v.VCount {
			v.VSet[i] &= u32
		}
	}
	return v.Normalize()
}

func evalALU(op asm.ALUOp, d, s uint64, is32, le bool) (uint64, bool) {
	shiftMask := uint64(63)
	if is32 {
		shiftMask = 31
		d &= u32
		s &= u32
	}
	sh := s & shiftMask

	var r uint64
	switch op {
	case asm.Add:
		r = d + s
	case asm.Sub:
		r = d - s
	case asm.Mul:
		r = d * s
	case asm.Div:
		if s != 0 {
			r = d / s
		}
	case asm.SDiv:
		if s != 0 {
			if is32 {
				ds, ss := int32(d), int32(s)
				if ds == -1<<31 && ss == -1 {
					r = uint64(uint32(ds))
				} else {
					r = uint64(uint32(ds / ss))
				}
			} else {
				ds, ss := int64(d), int64(s)
				if ds == minInt64 && ss == -1 {
					r = uint64(ds)
				} else {
					r = uint64(ds / ss)
				}
			}
		}
	case asm.Mod:
		if s != 0 {
			r = d % s
		}
	case asm.SMod:
		if s != 0 {
			if is32 {
				ds, ss := int32(d), int32(s)
				if ds == -1<<31 && ss == -1 {
					r = 0
				} else {
					r = uint64(uint32(ds % ss))
				}
			} else {
				ds, ss := int64(d), int64(s)
				if ds == minInt64 && ss == -1 {
					r = 0
				} else {
					r = uint64(ds % ss)
				}
			}
		}
	case asm.Neg:
		r = -d
	case asm.Or:
		r = d | s
	case asm.And:
		r = d & s
	case asm.LSh:
		r = d << sh
	case asm.RSh:
		r = d >> sh
	case asm.ArSh:
		if is32 {
			r = uint64(uint32(int32(d) >> sh))
		} else {
			r = uint64(int64(d) >> sh)
		}
	case asm.Xor:
		r = d ^ s
	case asm.Mov:
		r = s
	case asm.MovSX8:
		r = uint64(int64(int8(s)))
	case asm.MovSX16:
		r = uint64(int64(int16(s)))
	case asm.MovSX32:
		r = uint64(int64(int32(s)))
	case asm.Swap:
		if s != 16 && s != 32 && s != 64 {
			return 0, false
		}
		if le {
			return d & (maxUint64 >> (64 - s)), true
		}
		return bits.ReverseBytes64(d) >> (64 - s), true
	default:
		return 0, false
	}
	if is32 {
		return r & u32, true
	}
	return r, true
}

// ALU applies the abstract ALU operation op to v and rhs.
func (v Val) ALU(op asm.ALUOp, rhs Val, is32 bool) (Val, error) {
	isUnary := op == asm.Neg || op == asm.Swap
	if op == asm.Mov {
		if rhs.Class == PtrUninit {
			return Val{}, errInvalidISA
		}
		if is32 {
			return rhs.Trunc32(), nil
		}
		return rhs, nil
	}
	if op == asm.MovSX8 || op == asm.MovSX16 || op == asm.MovSX32 {
		if rhs.Class != PtrScalar {
			return Val{}, errInvalidISA
		}
		if c, ok := rhs.IsConst(); ok {
			if r, ok := evalALU(op, 0, c, is32, false); ok {
				return ValConst(r), nil
			}
		}
		if is32 {
			return ValRange(0, u32, 0, int64(u32)), nil
		}
		var smin, smax int64
		switch op {
		case asm.MovSX8:
			smin, smax = -1<<7, 1<<7-1
		case asm.MovSX16:
			smin, smax = -1<<15, 1<<15-1
		default:
			smin, smax = -1<<31, 1<<31-1
		}
		return ValRange(0, maxUint64, smin, smax), nil
	}
	if v.Class == PtrUninit || (!isUnary && rhs.Class == PtrUninit) {
		return Val{}, errInvalidISA
	}
	if v.Class != PtrScalar || (!isUnary && rhs.Class != PtrScalar) {
		if is32 || (op != asm.Add && op != asm.Sub) {
			return Val{}, errInvalidISA
		}
		if op == asm.Add && v.Class == PtrScalar {
			v, rhs = rhs, v
		}
		if v.Class >= PtrStack && rhs.Class == PtrScalar {
			c, ok := rhs.IsConst()
			delta := int64(c)
			if op == asm.Sub {
				delta = -delta
			}
			if o := int64(v.Off) + delta; ok && v.Flags&FlagOffsetKnown != 0 && int64(int32(o)) == o {
				v.Off = int32(o)
			} else {
				v.Flags &^= FlagOffsetKnown
			}
			return v, nil
		}
		if op == asm.Sub && v.Class == rhs.Class && v.Class >= PtrStack && v.ID == rhs.ID {
			if v.Flags&rhs.Flags&FlagOffsetKnown != 0 {
				return ValConst(uint64(int64(v.Off) - int64(rhs.Off))), nil
			}
			return ValUnknownScalar(), nil
		}
		return Val{}, errInvalidISA
	}
	a, b := v.Normalize(), rhs.Normalize()
	if op == asm.Neg {
		op = asm.Sub
		b = a
		a = ValConst(0)
	}
	if is32 {
		a = a.Trunc32()
		if op != asm.Swap {
			b = b.Trunc32()
		}
	}
	if (op == asm.Div || op == asm.Mod || op == asm.SDiv || op == asm.SMod) && b.UMin == 0 {
		return Val{}, errInvalidISA
	}
	if x, k1 := a.IsConst(); k1 {
		if y, k2 := b.IsConst(); k2 {
			if r, ok := evalALU(op, x, y, is32, false); ok {
				return ValConst(r), nil
			}
		}
	}
	r := ValUnknownScalar()
	switch op {
	case asm.Add:
		r.Bits = a.Bits.Add(b.Bits)
		if a.UMax <= maxUint64-b.UMax {
			r.UMin = a.UMin + b.UMin
			r.UMax = a.UMax + b.UMax
		}
	case asm.Sub:
		r.Bits = a.Bits.Sub(b.Bits)
		if a.UMin >= b.UMax {
			r.UMin = a.UMin - b.UMax
			r.UMax = a.UMax - b.UMin
		}
	case asm.Mul:
		r.Bits = a.Bits.Mul(b.Bits)
		if hi, lo := bits.Mul64(a.UMax, b.UMax); hi == 0 {
			r.UMin = a.UMin * b.UMin
			r.UMax = lo
		}
	case asm.Div:
		r.UMin = a.UMin / b.UMax
		r.UMax = a.UMax / b.UMin
	case asm.SDiv, asm.SMod:
		// Signed division/modulo bounds stay conservative over the full scalar domain.
	case asm.Mod:
		if a.UMax < b.UMin {
			r.UMin = a.UMin
		} else {
			r.UMin = 0
		}
		r.UMax = min(a.UMax, b.UMax-1)
	case asm.And:
		r.Bits = a.Bits.And(b.Bits)
		r.UMax = min(a.UMax, b.UMax)
	case asm.Or:
		r.Bits = a.Bits.Or(b.Bits)
		r.UMin = max(a.UMin, b.UMin)
	case asm.Xor:
		r.Bits = a.Bits.Xor(b.Bits)
	case asm.LSh, asm.RSh, asm.ArSh:
		if s, ok := b.IsConst(); ok {
			shiftMask := uint64(63)
			if is32 {
				shiftMask = 31
			}
			sh := uint8(s & shiftMask)
			switch {
			case op == asm.LSh:
				r.Bits = a.Bits.Lsh(sh)
				if a.UMax <= maxUint64>>sh {
					r.UMin = a.UMin << sh
					r.UMax = a.UMax << sh
				}
			case op == asm.RSh || (is32 && a.UMax <= 0x7fffffff):
				r.Bits = a.Bits.Rsh(sh)
				r.UMin = a.UMin >> sh
				r.UMax = a.UMax >> sh
			case !is32:
				r.Bits = a.Bits.Arsh(sh)
				r.SMin = a.SMin >> sh
				r.SMax = a.SMax >> sh
			}
		}
	case asm.Swap:
		if w, ok := b.IsConst(); ok && w < 64 {
			r.UMax = 1<<w - 1
		}
	default:
		return Val{}, errInvalidISA
	}
	if is32 {
		return r.Trunc32(), nil
	}
	return r.Normalize(), nil
}

// Join merges abstract value o into v, optionally widening bounds when widen is true.
// It returns the joined value and whether it differs from v.
func (v Val) Join(o Val, widen bool) (Val, bool) {
	if v.Class == PtrUninit {
		return o, o.Class != PtrUninit
	}
	if o.Class == PtrUninit || v == o {
		return v, false
	}
	if v.Class != o.Class {
		p, s := v, o
		if v.Class == PtrScalar {
			p, s = o, v
		}
		if c, ok := s.IsConst(); p.Class >= PtrStack && ok && c == 0 {
			p.Flags &^= FlagNonNil | FlagConst
			return p, p != v
		}
		r := ValUnknownScalar()
		r.Class = PtrUnknown
		return r, r != v
	}
	id := uint32(0)
	if o.ID == v.ID {
		id = v.ID
	}
	r := Val{
		Class:  v.Class,
		Align:  min(v.Align, o.Align),
		Flags:  v.Flags & o.Flags,
		ID:     id,
		Off:    v.Off,
		UMin:   min(v.UMin, o.UMin),
		UMax:   max(v.UMax, o.UMax),
		SMin:   min(v.SMin, o.SMin),
		SMax:   max(v.SMax, o.SMax),
		Bits:   v.Bits.Union(o.Bits),
		VCount: 0xff,
	}
	if v.Class != PtrScalar && o.Off != v.Off {
		r.Flags &^= FlagOffsetKnown
	} else if v.Class == PtrScalar && !widen && v.VCount > 0 && v.VCount <= 4 && o.VCount > 0 && o.VCount <= 4 {
		r.VSet = v.VSet
		r.VCount = v.VCount
		for _, x := range o.VSet[:o.VCount] {
			if !slices.Contains(r.VSet[:r.VCount], x) {
				if r.VCount == 4 {
					r.VCount = 0xff
					break
				}
				r.VSet[r.VCount] = x
				r.VCount++
			}
		}
	}
	if widen {
		if o.UMin < v.UMin {
			r.UMin = 0
		}
		if o.UMax > v.UMax {
			r.UMax = maxUint64
		}
		if o.SMin < v.SMin {
			r.SMin = minInt64
		}
		if o.SMax > v.SMax {
			r.SMax = maxInt64
		}
		if r.Bits != v.Bits {
			r.Bits = TnumUnknown
		}
	}
	r = r.Normalize()
	return r, r != v
}

func isSignedJump(op asm.JumpOp) bool {
	switch op {
	case asm.JSGT, asm.JSGE, asm.JSLT, asm.JSLE:
		return true
	default:
		return false
	}
}

func invertJumpOp(op asm.JumpOp) (asm.JumpOp, bool) {
	switch op {
	case asm.Ja, asm.JSet, asm.Call, asm.Exit:
		return op, true
	case asm.JEq:
		return asm.JNE, true
	case asm.JNE:
		return asm.JEq, true
	case asm.JGT:
		return asm.JLE, true
	case asm.JGE:
		return asm.JLT, true
	case asm.JLT:
		return asm.JGE, true
	case asm.JLE:
		return asm.JGT, true
	case asm.JSGT:
		return asm.JSLE, true
	case asm.JSGE:
		return asm.JSLT, true
	case asm.JSLT:
		return asm.JSGE, true
	case asm.JSLE:
		return asm.JSGT, true
	default:
		return asm.InvalidJumpOp, false
	}
}

func swapJumpOp(op asm.JumpOp) asm.JumpOp {
	switch op {
	case asm.JEq:
		return asm.JEq
	case asm.JNE:
		return asm.JNE
	case asm.JSet:
		return asm.JSet
	case asm.JGT:
		return asm.JLT
	case asm.JGE:
		return asm.JLE
	case asm.JLT:
		return asm.JGT
	case asm.JLE:
		return asm.JGE
	case asm.JSGT:
		return asm.JSLT
	case asm.JSGE:
		return asm.JSLE
	case asm.JSLT:
		return asm.JSGT
	case asm.JSLE:
		return asm.JSGE
	default:
		return op
	}
}

// RefineBranch narrows abstract values l and r along the taken or fallthrough
// edge of a conditional jump op, returning the refined values and reachability.
func RefineBranch(op asm.JumpOp, is32, taken bool, l, r Val) (Val, Val, bool) {
	invOp, known := invertJumpOp(op)
	if !known {
		return l, r, true
	}
	if (r.Class == PtrPkt && l.Class == PtrPktEnd) || (r.Class >= PtrStack && l.Class == PtrScalar) {
		nr, nl, ok := RefineBranch(swapJumpOp(op), is32, taken, r, l)
		return nl, nr, ok
	}
	eff := op
	if !taken && op != asm.JSet {
		eff = invOp
	}
	if l.Class == PtrPkt && r.Class == PtrPktEnd {
		if eff == asm.JLE || eff == asm.JLT {
			l.Flags |= FlagNonNil | FlagTrusted
		}
		return l, r, true
	}
	if l.Class >= PtrStack {
		if c, ok := r.IsConst(); ok && c == 0 {
			if eff == asm.JEq || eff == asm.JLE {
				return ValConst(0), r, l.Flags&FlagNonNil == 0
			}
			if eff == asm.JNE || eff == asm.JGT {
				l.Flags |= FlagNonNil
			}
			return l, r, eff != asm.JLT
		}
		return l, r, true
	}
	if l.Class != PtrScalar || r.Class != PtrScalar {
		return l, r, true
	}
	if is32 {
		a, b := l.Trunc32(), r.Trunc32()
		if isSignedJump(op) {
			x, kx := a.IsConst()
			y, ky := b.IsConst()
			return l, r, !(kx && ky) || evalJump(op, true, x, y) == taken
		}
		nl, nr, ok := RefineBranch(op, false, taken, a, b)
		if l.UMax > u32 {
			nl = l
		}
		if r.UMax > u32 {
			nr = r
		}
		return nl, nr, ok
	}
	if eff == asm.JLT || eff == asm.JLE || eff == asm.JSLT || eff == asm.JSLE {
		nr, nl, ok := RefineBranch(swapJumpOp(eff), false, true, r, l)
		return nl, nr, ok
	}
	l, r = l.Normalize(), r.Normalize()
	ok := true
	switch eff {
	case asm.JSet:
		if ab := l.Bits.And(r.Bits); (taken && ab.Val|ab.Mask == 0) || (!taken && ab.Val != 0) {
			return l, r, false
		}
		if c, k := r.IsConst(); taken && k && bits.OnesCount64(c) == 1 {
			l.Bits, ok = l.Bits.Intersect(Tnum{Val: c, Mask: ^c})
		} else if !taken && r.Bits.Val != 0 {
			l.Bits, ok = l.Bits.Intersect(Tnum{Mask: ^r.Bits.Val})
		}
	case asm.JEq:
		l.Bits, ok = l.Bits.Intersect(r.Bits)
		l.UMin = max(l.UMin, r.UMin)
		l.UMax = min(l.UMax, r.UMax)
		l.SMin = max(l.SMin, r.SMin)
		l.SMax = min(l.SMax, r.SMax)
		if l.VCount > 4 {
			l.VSet = r.VSet
			l.VCount = r.VCount
		} else if r.VCount <= 4 {
			var n uint8
			for _, x := range l.VSet[:l.VCount] {
				if slices.Contains(r.VSet[:r.VCount], x) {
					l.VSet[n] = x
					n++
				}
			}
			l.VCount = n
			ok = ok && n > 0
		}
		r = l
	case asm.JNE:
		for range 2 {
			if c, k := r.IsConst(); k {
				if l.UMin == c && l.UMax == c {
					return l, r, false
				}
				if l.UMin == c {
					l.UMin++
				}
				if l.UMax == c {
					l.UMax--
				}
				if l.SMin == int64(c) {
					l.SMin++
				}
				if l.SMax == int64(c) {
					l.SMax--
				}
				if l.VCount <= 4 {
					if i := slices.Index(l.VSet[:l.VCount], c); i >= 0 {
						l.VCount--
						l.VSet[i] = l.VSet[l.VCount]
						ok = ok && l.VCount > 0
					}
				}
			}
			l, r = r, l
		}
	case asm.JGT, asm.JGE:
		var delta uint64
		if eff == asm.JGT {
			delta = 1
		}
		if r.UMin > maxUint64-delta || l.UMax < r.UMin+delta {
			return l, r, false
		}
		l.UMin = max(l.UMin, r.UMin+delta)
		r.UMax = min(r.UMax, l.UMax-delta)
	case asm.JSGT, asm.JSGE:
		var delta int64
		if eff == asm.JSGT {
			delta = 1
		}
		if r.SMin > maxInt64-delta || l.SMax < r.SMin+delta {
			return l, r, false
		}
		l.SMin = max(l.SMin, r.SMin+delta)
		r.SMax = min(r.SMax, l.SMax-delta)
	}
	l, r = l.Normalize(), r.Normalize()
	return l, r, ok && l.UMin <= l.UMax && r.UMin <= r.UMax
}

func evalJump(op asm.JumpOp, is32 bool, d, s uint64) bool {
	if is32 {
		d &= u32
		s &= u32
	}
	switch op {
	case asm.JEq:
		return d == s
	case asm.JNE:
		return d != s
	case asm.JGT:
		return d > s
	case asm.JGE:
		return d >= s
	case asm.JLT:
		return d < s
	case asm.JLE:
		return d <= s
	case asm.JSet:
		return d&s != 0
	case asm.JSGT:
		if is32 {
			return int32(d) > int32(s)
		}
		return int64(d) > int64(s)
	case asm.JSGE:
		if is32 {
			return int32(d) >= int32(s)
		}
		return int64(d) >= int64(s)
	case asm.JSLT:
		if is32 {
			return int32(d) < int32(s)
		}
		return int64(d) < int64(s)
	case asm.JSLE:
		if is32 {
			return int32(d) <= int32(s)
		}
		return int64(d) <= int64(s)
	default:
		return false
	}
}

// ResolveAddr maps a VM address (base + off) of size sz to a slice of stack or
// linear memory in VMState s.
func (s *VMState) ResolveAddr(base uint64, off int16, sz int) ([]byte, error) {
	if a := int64(base) + int64(off); a >= 0 && a+int64(sz) <= MaxStackBytes {
		return s.Stack[a : a+int64(sz)], nil
	} else if r := a - int64(VMMemBase); r >= 0 && r+int64(sz) <= int64(len(s.Mem)) {
		return s.Mem[r : r+int64(sz)], nil
	}
	return nil, errVMFault
}

// ReadLE decodes a little-endian unsigned integer from b.
func ReadLE(b []byte) (v uint64) {
	for i := len(b) - 1; i >= 0; i-- {
		v = v<<8 | uint64(b[i])
	}
	return v
}

// WriteLE encodes v as a little-endian unsigned integer into b.
func WriteLE(b []byte, v uint64) {
	for i := range b {
		b[i] = byte(v >> (8 * i))
	}
}

func (e *vm) registerRegion(b []byte, readOnly, aligned bool, ringbuf *VMMap) uint64 {
	for _, r := range e.regions {
		if len(b) > 0 && len(r.data) == len(b) && &r.data[0] == &b[0] {
			return r.base
		}
	}
	p := e.nextAddr
	e.regions = append(e.regions, vmRegion{
		base:     p,
		data:     b,
		readOnly: readOnly,
		aligned:  aligned,
		ringbuf:  ringbuf,
	})
	e.nextAddr = (p + uint64(max(len(b), 1)) + 0x1fff) &^ 0xfff
	return p
}

func (e *vm) resolve(base uint64, off int16, sz int, write, atomic bool) ([]byte, error) {
	if !e.strict {
		return e.state.ResolveAddr(base, off, sz)
	}
	a := int64(base) + int64(off)
	stkLim := int64(e.maxStack)
	if a < 0 || (atomic || a+int64(sz) <= stkLim) && sz > 1 && a%int64(sz) != 0 {
		return nil, errVMFault
	}
	if a+int64(sz) <= stkLim {
		for i := int(a); i < int(a)+sz; i++ {
			bit := uint64(1) << uint(i&63)
			if write {
				e.stackInit[i>>6] |= bit
			} else if e.stackInit[i>>6]&bit == 0 {
				return nil, errUninitStack
			}
		}
		if write {
			e.minWrite = min(e.minWrite, int(a))
		}
		return e.stack[a : a+int64(sz)], nil
	}
	for i := range e.regions {
		r := &e.regions[i]
		u := uint64(a)
		if u >= r.base && u+uint64(sz) <= r.base+uint64(len(r.data)) &&
			(!write || !r.readOnly) &&
			(!r.aligned || sz <= 1 || (u-r.base)%uint64(sz) == 0) {
			return r.data[u-r.base : u-r.base+uint64(sz)], nil
		}
	}
	return nil, errVMFault
}

func (e *vm) callExt(in asm.Instruction) (uint64, error) {
	r := &e.state.Regs
	if in.IsKfuncCall() {
		if e.ctx.Kfunc != nil {
			if v, ok := e.ctx.Kfunc(in.Reference(), r[asm.R1], r[asm.R2], r[asm.R3], r[asm.R4], r[asm.R5], func(addr uint64, size int) ([]byte, bool) {
				b, err := e.resolve(addr, 0, size, true, false)
				return b, err == nil
			}); ok {
				return v, nil
			}
		}
		p := r[asm.R1]
		switch in.Reference() {
		case "bpf_iter_num_new":
			if _, err := e.resolve(p, 0, 8, true, false); err != nil || p+8 > uint64(e.maxStack) {
				return 0, errVMFault
			}
			if s, en := int32(r[asm.R2]), int32(r[asm.R3]); s > en || int64(en)-int64(s) > 8<<20 {
				delete(e.iterators, p)
				return ^uint64(21), nil
			}
			e.iterators[p] = &[2]int32{int32(r[asm.R2]), int32(r[asm.R3])}
		case "bpf_iter_num_next":
			if it := e.iterators[p]; it != nil && it[0] < it[1] {
				WriteLE(e.stack[p:p+4], uint64(uint32(it[0])))
				it[0]++
				return p, nil
			}
		case "bpf_iter_num_destroy":
			delete(e.iterators, p)
		case "bpf_dynptr_from_xdp", "bpf_dynptr_from_skb":
			dpAddr := r[asm.R3]
			if _, err := e.resolve(dpAddr, 0, 16, true, false); err != nil {
				return 0, errVMFault
			}
			if e.xdpDataIdx < 0 {
				delete(e.dynptrs, dpAddr)
				return ^uint64(21), nil
			}
			e.dynptrs[dpAddr] = &vmDynptr{
				regionIdx: e.xdpDataIdx,
				off:       0,
				size:      uint32(len(e.regions[e.xdpDataIdx].data)),
			}
			return 0, nil
		case "bpf_dynptr_copy":
			dst := e.dynptrs[r[asm.R1]]
			dstOff := uint32(r[asm.R2])
			src := e.dynptrs[r[asm.R3]]
			srcOff := uint32(r[asm.R4])
			sz := uint32(r[asm.R5])
			if dst == nil || src == nil || dst.rdonly {
				return ^uint64(21), nil
			}
			if uint64(dstOff)+uint64(sz) > uint64(dst.size) || uint64(srcOff)+uint64(sz) > uint64(src.size) {
				return ^uint64(6), nil // -E2BIG
			}
			dData := e.regions[dst.regionIdx].data
			sData := e.regions[src.regionIdx].data
			copy(dData[dst.off+dstOff:dst.off+dstOff+sz], sData[src.off+srcOff:src.off+srcOff+sz])
			return 0, nil
		case "bpf_dynptr_memset":
			dst := e.dynptrs[r[asm.R1]]
			off := uint32(r[asm.R2])
			sz := uint32(r[asm.R3])
			val := byte(r[asm.R4])
			if dst == nil || dst.rdonly {
				return ^uint64(21), nil
			}
			if uint64(off)+uint64(sz) > uint64(dst.size) {
				return ^uint64(6), nil
			}
			dData := e.regions[dst.regionIdx].data
			for i := uint32(0); i < sz; i++ {
				dData[dst.off+off+i] = val
			}
			return 0, nil
		case "bpf_dynptr_size":
			dp := e.dynptrs[r[asm.R1]]
			if dp == nil {
				return ^uint64(21), nil
			}
			return uint64(dp.size), nil
		case "bpf_dynptr_is_null":
			if e.dynptrs[r[asm.R1]] == nil {
				return 1, nil
			}
			return 0, nil
		case "bpf_dynptr_adjust":
			dp := e.dynptrs[r[asm.R1]]
			start, end := uint32(r[asm.R2]), uint32(r[asm.R3])
			if dp == nil || start > end || end > dp.size {
				return ^uint64(21), nil
			}
			dp.off += start
			dp.size = end - start
			return 0, nil
		case "bpf_dynptr_slice", "bpf_dynptr_slice_rdwr":
			dp := e.dynptrs[r[asm.R1]]
			off := uint32(r[asm.R2])
			sz := uint32(r[asm.R4])
			if dp == nil || (in.Reference() == "bpf_dynptr_slice_rdwr" && dp.rdonly) || uint64(off)+uint64(sz) > uint64(dp.size) {
				return 0, nil
			}
			return e.regions[dp.regionIdx].base + uint64(dp.off+off), nil
		case "bpf_strcmp", "bpf_strcasecmp":
			readCStr := func(addr uint64) (string, error) {
				var out []byte
				for i := 0; i < 4096; i++ {
					b, err := e.resolve(addr+uint64(i), 0, 1, false, false)
					if err != nil {
						return "", err
					}
					if b[0] == 0 {
						return string(out), nil
					}
					out = append(out, b[0])
				}
				return "", errVMFault
			}
			s1, err := readCStr(r[asm.R1])
			if err != nil {
				return 0, err
			}
			s2, err := readCStr(r[asm.R2])
			if err != nil {
				return 0, err
			}
			if in.Reference() == "bpf_strcasecmp" {
				s1 = strings.ToLower(s1)
				s2 = strings.ToLower(s2)
			}
			cmp := strings.Compare(s1, s2)
			return uint64(int64(cmp)), nil
		case "bpf_strnchr":
			addr, limit, target := r[asm.R1], uint32(r[asm.R2]), byte(r[asm.R3])
			for i := uint32(0); i < limit; i++ {
				b, err := e.resolve(addr+uint64(i), 0, 1, false, false)
				if err != nil {
					return 0, err
				}
				if b[0] == target {
					return uint64(i), nil
				}
				if b[0] == 0 {
					break
				}
			}
			return ^uint64(1), nil // -ENOENT
		case "bpf_strnstr":
			readCStrN := func(addr uint64, maxN int) (string, error) {
				var out []byte
				for i := 0; i < maxN; i++ {
					b, err := e.resolve(addr+uint64(i), 0, 1, false, false)
					if err != nil {
						return "", err
					}
					if b[0] == 0 {
						return string(out), nil
					}
					out = append(out, b[0])
				}
				return string(out), nil
			}
			hay, err := readCStrN(r[asm.R1], int(uint32(r[asm.R3])))
			if err != nil {
				return 0, err
			}
			needle, err := readCStrN(r[asm.R2], 4096)
			if err != nil {
				return 0, err
			}
			idx := strings.Index(hay, needle)
			if idx < 0 {
				return ^uint64(1), nil // -ENOENT
			}
			return uint64(idx), nil
		case "bpf_strnlen":
			addr, limit := r[asm.R1], uint32(r[asm.R2])
			for i := uint32(0); i < limit; i++ {
				b, err := e.resolve(addr+uint64(i), 0, 1, false, false)
				if err != nil {
					return 0, err
				}
				if b[0] == 0 {
					return uint64(i), nil
				}
			}
			return uint64(limit), nil
		default:
			return 0, errVMFault
		}
		return 0, nil
	}
	fn := asm.BuiltinFunc(in.Constant)
	if e.ctx.Helper != nil {
		if v, ok := e.ctx.Helper(fn, r[asm.R1], r[asm.R2], r[asm.R3], r[asm.R4], r[asm.R5]); ok {
			return v, nil
		}
	}
	m := e.handleMaps[r[asm.R1]]
	if m == nil {
		switch fn {
		case asm.FnMapLookupElem, asm.FnRingbufReserve:
			return 0, nil
		case asm.FnUnspec, asm.FnMapUpdateElem, asm.FnMapDeleteElem,
			asm.FnMapPushElem, asm.FnMapPopElem, asm.FnMapPeekElem,
			asm.FnRingbufOutput:
			return maxUint64, nil
		default:
		}
	}
	rd := func(a uint64, n uint32, w bool) ([]byte, error) { return e.resolve(a, 0, int(n), w, false) }
	touchLRU := func(k string, add bool) {
		if i := slices.Index(m.lru, k); i >= 0 {
			m.lru = slices.Delete(m.lru, i, i+1)
		}
		if add && (m.Type == ebpf.LRUHash || m.Type == ebpf.LRUCPUHash) {
			m.lru = append(m.lru, k)
		}
	}
	switch fn {
	case asm.FnKptrXchg:
		slot, err := rd(r[asm.R1], 8, true)
		if err != nil {
			return 0, err
		}
		old := ReadLE(slot)
		WriteLE(slot, r[asm.R2])
		return old, nil
	case asm.FnMapLookupElem, asm.FnMapUpdateElem, asm.FnMapDeleteElem:
		k, err := rd(r[asm.R2], m.KeySize, false)
		if err != nil {
			return 0, err
		}
		if len(m.Raw) > 0 {
			vs, idx := uint64(m.ValueSize), ReadLE(k)
			if vs == 0 || idx >= uint64(len(m.Raw))/vs || fn == asm.FnMapDeleteElem || (fn == asm.FnMapUpdateElem && r[asm.R4] == 1) {
				if fn == asm.FnMapLookupElem {
					return 0, nil
				}
				return maxUint64, nil
			}
			o := idx * vs
			if fn == asm.FnMapLookupElem {
				return e.registerRegion(m.Raw[o:o+vs], false, false, nil), nil
			}
			v, err := rd(r[asm.R3], m.ValueSize, false)
			if err != nil {
				return maxUint64, err
			}
			copy(m.Raw[o:o+vs], v)
			return 0, nil
		}
		sk := string(k)
		cur, ex := m.Data[sk]
		if fn == asm.FnMapLookupElem {
			if m.Type == ebpf.LPMTrie && len(k) >= 4 {
				qp, best := int(ReadLE(k[:4])), -1
				ex = false
				for ek, ev := range m.Data {
					if ep := int(ReadLE([]byte(ek[:min(4, len(ek))]))); len(ek) >= 4 && ep <= qp && ep > best && ep <= min(len(k), len(ek))*8-32 {
						b := 0
						for ; b < ep && (ek[4+b/8]^k[4+b/8])&(0x80>>uint(b&7)) == 0; b++ {
						}
						if b == ep {
							best, cur, ex = ep, ev, true
						}
					}
				}
			}
			if !ex {
				return 0, nil
			}
			touchLRU(sk, true)
			return e.registerRegion(cur, false, false, nil), nil
		}
		if fn == asm.FnMapDeleteElem {
			delete(m.Data, sk)
			touchLRU(sk, false)
			if ex {
				return 0, nil
			}
			return maxUint64, nil
		}
		v, err := rd(r[asm.R3], m.ValueSize, false)
		if err != nil || (r[asm.R4] == 1 && ex) || (r[asm.R4] == 2 && !ex) {
			return maxUint64, err
		}
		if !ex && m.MaxEntries > 0 && uint32(len(m.Data)) >= m.MaxEntries {
			if len(m.lru) == 0 {
				return maxUint64, nil
			}
			delete(m.Data, m.lru[0])
			m.lru = m.lru[1:]
		}
		m.Data[sk] = slices.Clone(v)
		touchLRU(sk, true)
	case asm.FnMapPushElem, asm.FnRingbufOutput:
		size := uint32(r[asm.R3])
		if fn == asm.FnMapPushElem {
			size = m.ValueSize
		}
		v, err := rd(r[asm.R2], size, false)
		if err != nil || (fn == asm.FnMapPushElem && m.MaxEntries > 0 && uint32(len(m.List)) >= m.MaxEntries && (r[asm.R3]&2 == 0 || len(m.List) == 0)) {
			return maxUint64, err
		}
		if fn == asm.FnMapPushElem && m.MaxEntries > 0 && uint32(len(m.List)) >= m.MaxEntries {
			m.List = m.List[1:]
		}
		m.List = append(m.List, slices.Clone(v))
	case asm.FnMapPopElem, asm.FnMapPeekElem:
		if len(m.List) == 0 {
			return maxUint64, nil
		}
		idx := 0
		if m.Type == ebpf.Stack {
			idx = len(m.List) - 1
		}
		d, err := rd(r[asm.R2], m.ValueSize, true)
		if err != nil {
			return maxUint64, err
		}
		copy(d, m.List[idx])
		if fn == asm.FnMapPopElem {
			m.List = slices.Delete(m.List, idx, idx+1)
		}
	case asm.FnRingbufReserve:
		if r[asm.R2] == 0 {
			return 0, nil
		}
		return e.registerRegion(make([]byte, r[asm.R2]), false, false, m), nil
	case asm.FnRingbufSubmit, asm.FnRingbufDiscard:
		for i := range e.regions {
			if g := &e.regions[i]; g.base == r[asm.R1] && g.ringbuf != nil {
				if fn == asm.FnRingbufSubmit {
					g.ringbuf.List = append(g.ringbuf.List, g.data)
				}
				g.data = nil
				g.ringbuf = nil
			}
		}
	case asm.FnXdpAdjustHead:
		if e.xdpDataIdx < 0 || e.xdpCtxIdx < 0 {
			return ^uint64(21), nil // -EINVAL
		}
		delta := int64(int32(r[asm.R2]))
		dr := &e.regions[e.xdpDataIdx]
		cr := &e.regions[e.xdpCtxIdx]
		newLen := int64(len(dr.data)) - delta
		if newLen <= 0 || newLen > 65535 {
			return ^uint64(21), nil
		}
		if delta > 0 {
			dr.base += uint64(delta)
			dr.data = dr.data[delta:]
		} else if delta < 0 {
			grow := int(-delta)
			buf := make([]byte, grow+len(dr.data))
			copy(buf[grow:], dr.data)
			dr.data = buf
			dr.base = e.nextAddr
			e.nextAddr += (uint64(len(buf)) + 0xfff) &^ 0xfff
		}
		WriteLE(cr.data[0:4], dr.base)
		WriteLE(cr.data[4:8], dr.base+uint64(len(dr.data)))
		return 0, nil
	case asm.FnXdpAdjustTail:
		if e.xdpDataIdx < 0 || e.xdpCtxIdx < 0 {
			return ^uint64(21), nil // -EINVAL
		}
		delta := int64(int32(r[asm.R2]))
		dr := &e.regions[e.xdpDataIdx]
		cr := &e.regions[e.xdpCtxIdx]
		newLen := int64(len(dr.data)) + delta
		if newLen <= 0 || newLen > 65535 {
			return ^uint64(21), nil
		}
		if delta < 0 {
			dr.data = dr.data[:newLen]
		} else if delta > 0 {
			buf := make([]byte, newLen)
			copy(buf, dr.data)
			dr.data = buf
			dr.base = e.nextAddr
			e.nextAddr += (uint64(len(buf)) + 0xfff) &^ 0xfff
		}
		WriteLE(cr.data[0:4], dr.base)
		WriteLE(cr.data[4:8], dr.base+uint64(len(dr.data)))
		return 0, nil
	case asm.FnXdpGetBuffLen:
		if e.xdpDataIdx < 0 {
			return 0, nil
		}
		return uint64(len(e.regions[e.xdpDataIdx].data)), nil
	case asm.FnRedirect:
		if e.xdpCtxIdx >= 0 {
			return 4, nil // XDP_REDIRECT
		}
		return 7, nil // TC_ACT_REDIRECT / BPF_REDIRECT
	case asm.FnGetAttachCookie:
		return e.ctx.AttachCookie, nil
	case asm.FnGetFuncIp:
		return e.ctx.FuncIP, nil
	case asm.FnGetNetnsCookie:
		return e.ctx.NetnsCookie, nil
	default:
		return 0, errVMFault
	}
	return 0, nil
}

const vmFuncAddrBase uint64 = 0x80000000

func (e *vm) exec(ins asm.Instructions, lim int) error {
	lbl := map[string]int{}
	rawPos := make([]int, len(ins))
	rawIdx := map[int]int{}
	for i, w := 0, 0; i < len(ins); i++ {
		rawPos[i] = w
		rawIdx[w] = i
		w += int(ins[i].Width())
		if s := ins[i].Symbol(); s != "" {
			lbl[s] = i
		}
	}
	return e.execRange(ins, 0, 0, lbl, rawPos, rawIdx, lim)
}

func (e *vm) execRange(ins asm.Instructions, startPC, stopFrameDepth int, lbl map[string]int, rawPos []int, rawIdx map[int]int, lim int) error {
	e.isStackPtr[asm.R10] = true
	var mayGotoCount map[int]int
	for pc, r := startPC, &e.state.Regs; pc >= 0 && pc < len(ins); {
		if e.state.Steps++; e.state.Steps > lim {
			return errVMFault
		}
		in := ins[pc]
		op := in.OpCode
		cls := op.Class()
		if in.Dst > asm.R10 || in.Src > asm.R10 ||
			((cls == asm.LdClass || cls == asm.LdXClass || cls == asm.ALUClass || cls == asm.ALU64Class) && in.Dst > asm.R9) {
			return errVMFault
		}
		sv := uint64(int64(int32(in.Constant)))
		if op.Source() == asm.RegSource {
			sv = r[in.Src]
		}
		switch cls {
		case asm.ALUClass, asm.ALU64Class:
			le := cls == asm.ALUClass && op.Endianness() == asm.LE
			v, ok := evalALU(op.ALUOp(), r[in.Dst], sv, cls == asm.ALUClass, le)
			if !ok {
				return errVMFault
			}
			r[in.Dst] = v
			// Track R10-derived stack pointers so uninitialized caller out-parameter
			// buffers passed to subprograms reserve caller frame depth, matching
			// Linux's static subprog->stack_depth reservation.
			if cls == asm.ALU64Class {
				switch op.ALUOp() {
				case asm.Mov:
					e.isStackPtr[in.Dst] = op.Source() == asm.RegSource && e.isStackPtr[in.Src]
				case asm.Add, asm.Sub:
					dstIsPtr := e.isStackPtr[in.Dst]
					srcIsPtr := op.Source() == asm.RegSource && e.isStackPtr[in.Src]
					if op.ALUOp() == asm.Sub && dstIsPtr && srcIsPtr {
						e.isStackPtr[in.Dst] = false
					} else {
						e.isStackPtr[in.Dst] = dstIsPtr || (op.ALUOp() == asm.Add && srcIsPtr)
					}
					if e.isStackPtr[in.Dst] && v < r[asm.R10] && int(v) < e.minWrite {
						e.minWrite = int(v)
					}
				default:
					e.isStackPtr[in.Dst] = false
				}
			} else {
				e.isStackPtr[in.Dst] = false
			}
			pc++
		case asm.LdClass:
			e.isStackPtr[in.Dst] = false
			v := uint64(in.Constant)
			if e.strict && in.Src == asm.PseudoFunc {
				t, ok := lbl[in.Reference()]
				if in.Reference() == "" {
					t, ok = rawIdx[rawPos[pc]+1+int(in.Constant)]
				}
				if !ok {
					return errVMFault
				}
				v = vmFuncAddrBase | uint64(t)
			} else if e.strict && (in.Src == asm.PseudoMapFD || in.Src == asm.PseudoMapValue) {
				addrs := e.mapAddrs[in.Reference()]
				if in.Src == asm.PseudoMapValue {
					if addrs[1] == 0 {
						return errVMFault
					}
					v = addrs[1] + uint64(uint32(v>>32))
				} else {
					if addrs[0] == 0 {
						return errVMFault
					}
					v = addrs[0]
				}
			}
			r[in.Dst] = v
			pc++
		case asm.LdXClass, asm.StClass, asm.StXClass:
			sz := op.Size().Sizeof()
			acq := IsLoadAcq(in)
			rel := IsStoreRel(in)
			atom := cls == asm.StXClass && op.Mode() == asm.AtomicMode
			addrBase := r[in.Dst]
			if cls == asm.LdXClass || acq {
				addrBase = r[in.Src]
			}
			b, err := e.resolve(addrBase, in.Offset, sz, cls != asm.LdXClass && !acq, atom)
			if err != nil {
				return err
			}
			switch {
			case acq:
				r[in.Dst] = ReadLE(b)
			case rel:
				WriteLE(b, r[in.Src])
			case cls == asm.LdXClass:
				val := ReadLE(b)
				if op.Mode() == asm.MemSXMode {
					switch sz {
					case 1:
						val = uint64(int64(int8(val)))
					case 2:
						val = uint64(int64(int16(val)))
					case 4:
						val = uint64(int64(int32(val)))
					}
				}
				r[in.Dst] = val
				e.isStackPtr[in.Dst] = false
			case !atom:
				val := r[in.Src]
				if cls == asm.StClass {
					val = uint64(int64(int32(in.Constant)))
				}
				WriteLE(b, val)
			default:
				old := ReadLE(b)
				av := r[in.Src]
				ao := op.AtomicOp()
				mk := maxUint64
				if sz == 4 {
					mk = u32
				}
				nx := av & mk
				ok := true
				if ao == asm.CmpXchg {
					if old&mk != r[asm.R0]&mk {
						nx = old
					}
					r[asm.R0] = old & mk
				} else if ao != asm.Xchg {
					nx, ok = evalALU(atomicBaseALUOp(ao), old, av, sz == 4, false)
				}
				if !ok {
					return errVMFault
				}
				if isAtomicFetch(ao) && ao != asm.CmpXchg {
					r[in.Src] = old & mk
				}
				WriteLE(b, nx)
			}
			pc++
		case asm.JumpClass, asm.Jump32Class:
			switch j := op.JumpOp(); j {
			case asm.Exit:
				if len(e.frames) == stopFrameDepth {
					return nil
				}
				f := e.frames[len(e.frames)-1]
				e.frames = e.frames[:len(e.frames)-1]
				for i := range min(int(r[asm.R10]), e.maxStack) {
					e.stackInit[i>>6] &^= 1 << uint(i&63)
				}
				r[asm.R6] = f.savedRegs[0]
				r[asm.R7] = f.savedRegs[1]
				r[asm.R8] = f.savedRegs[2]
				r[asm.R9] = f.savedRegs[3]
				r[asm.R10] = f.savedSP
				for reg := asm.R0; reg <= asm.R5; reg++ {
					e.isStackPtr[reg] = false
				}
				e.isStackPtr[asm.R6] = f.savedStackPtr[0]
				e.isStackPtr[asm.R7] = f.savedStackPtr[1]
				e.isStackPtr[asm.R8] = f.savedStackPtr[2]
				e.isStackPtr[asm.R9] = f.savedStackPtr[3]
				e.isStackPtr[asm.R10] = true
				e.minWrite = f.minWrite
				pc = f.returnPC
			case asm.Call:
				if !e.strict {
					return errVMFault
				}
				if in.IsFunctionCall() {
					t, ok := lbl[in.Reference()]
					if in.Reference() == "" {
						t, ok = rawIdx[rawPos[pc]+1+int(in.Constant)]
					}
					if !ok || len(e.frames) >= 8 {
						return errVMFault
					}
					top := e.minWrite &^ 7
					e.frames = append(e.frames, vmFrame{
						returnPC:      pc + 1,
						minWrite:      e.minWrite,
						savedRegs:     [4]uint64{r[asm.R6], r[asm.R7], r[asm.R8], r[asm.R9]},
						savedStackPtr: [4]bool{e.isStackPtr[asm.R6], e.isStackPtr[asm.R7], e.isStackPtr[asm.R8], e.isStackPtr[asm.R9]},
						savedSP:       r[asm.R10],
					})
					for reg := asm.R6; reg <= asm.R9; reg++ {
						e.isStackPtr[reg] = false
					}
					e.minWrite = top
					r[asm.R10] = uint64(top)
					pc = t
				} else if in.Src == 0 && asm.BuiltinFunc(in.Constant) == asm.FnLoop {
					nrLoops := r[asm.R1]
					cbAddr := r[asm.R2]
					cbCtx := r[asm.R3]
					flags := r[asm.R4]
					if flags != 0 || nrLoops > 1<<23 {
						r[asm.R0] = ^uint64(21) // -EINVAL
						pc++
						continue
					}
					if cbAddr&vmFuncAddrBase == 0 {
						return errVMFault
					}
					cbPC := int(cbAddr &^ vmFuncAddrBase)
					if cbPC < 0 || cbPC >= len(ins) || len(e.frames) >= 8 {
						return errVMFault
					}
					var executed uint64
					for idx := uint64(0); idx < nrLoops; idx++ {
						baseDepth := len(e.frames)
						top := e.minWrite &^ 7
						e.frames = append(e.frames, vmFrame{
							returnPC:  pc + 1,
							minWrite:  e.minWrite,
							savedRegs: [4]uint64{r[asm.R6], r[asm.R7], r[asm.R8], r[asm.R9]},
							savedSP:   r[asm.R10],
						})
						e.minWrite = top
						r[asm.R10] = uint64(top)
						r[asm.R1] = idx
						r[asm.R2] = cbCtx
						if err := e.execRange(ins, cbPC, baseDepth+1, lbl, rawPos, rawIdx, lim); err != nil {
							return err
						}
						// Pop the callback frame manually since execRange stopped at Exit.
						f := e.frames[len(e.frames)-1]
						e.frames = e.frames[:len(e.frames)-1]
						for i := range min(int(r[asm.R10]), e.maxStack) {
							e.stackInit[i>>6] &^= 1 << uint(i&63)
						}
						r[asm.R6] = f.savedRegs[0]
						r[asm.R7] = f.savedRegs[1]
						r[asm.R8] = f.savedRegs[2]
						r[asm.R9] = f.savedRegs[3]
						r[asm.R10] = f.savedSP
						e.minWrite = f.minWrite
						executed++
						if r[asm.R0] == 1 {
							break
						}
						if r[asm.R0] != 0 {
							return errVMFault
						}
					}
					r[asm.R0] = executed
					pc++
				} else if ret, err := e.callExt(in); err != nil {
					return err
				} else {
					for reg := asm.R0; reg <= asm.R5; reg++ {
						e.isStackPtr[reg] = false
					}
					r[asm.R0] = ret
					pc++
				}
			default:
				off := int(in.Offset)
				if cls == asm.Jump32Class && j == asm.Ja {
					off = int(int32(in.Constant))
				}
				t := pc + 1 + off
				if ref := in.Reference(); ref != "" {
					var ok bool
					if t, ok = lbl[ref]; !ok {
						return errVMFault
					}
				} else if idx, ok := rawIdx[rawPos[pc]+int(in.Width())+off]; ok {
					t = idx
				}
				if j == asm.JCOND {
					if mayGotoCount == nil {
						mayGotoCount = make(map[int]int)
					}
					mayGotoCount[pc]++
					if mayGotoCount[pc] > 1024 {
						pc = t
					} else {
						pc++
					}
				} else if j == asm.Ja || evalJump(j, cls == asm.Jump32Class, r[in.Dst], sv) {
					pc = t
				} else {
					pc++
				}
			}
		default:
			return errVMFault
		}
	}
	return nil
}

// Interpret executes a flat instruction stream against st up to lim steps.
func Interpret(ins asm.Instructions, st *VMState, lim int) error {
	if st == nil {
		return errVMFault
	}
	if lim <= 0 {
		lim = 10000
	}
	machine := &vm{
		state:    st,
		minWrite: MaxStackBytes,
		maxStack: MaxStackBytes,
		stack:    st.Stack[:],
	}
	return machine.exec(ins, lim)
}

// InterpretObject loads an ELF object, executes entry program en in the strict
// eBPF VM with ctx, and returns the R0 exit value.
func InterpretObject(elf []byte, en string, ctx *VMContext) (uint64, error) {
	sp, err := loadSpec(elf)
	if err != nil {
		return 0, err
	}
	p := sp.Programs[en]
	if p == nil {
		return 0, errVMFault
	}
	if ctx == nil {
		ctx = &VMContext{}
	}
	if ctx.Maps == nil {
		ctx.Maps = map[string]*VMMap{}
	}
	maxStk := MaxStackBytes
	if ctx.Target != nil && ctx.Target.MaxStackBytes > 0 {
		maxStk = int(ctx.Target.MaxStackBytes)
	}
	if ctx.MaxStackBytes > 0 {
		maxStk = int(ctx.MaxStackBytes)
	}
	if maxStk > MaxExtendedStackBytes {
		return 0, errVMFault
	}
	retPair16 := ctx.HasRegPairRet16 || (ctx.Target != nil && ctx.Target.HasRegPairRet16)
	st := &VMState{Regs: [11]uint64{asm.R10: uint64(maxStk)}}
	e := vm{
		state:      st,
		ctx:        ctx,
		strict:     true,
		minWrite:   maxStk,
		maxStack:   maxStk,
		stack:      make([]byte, maxStk),
		nextAddr:   VMMemBase,
		mapAddrs:   map[string][2]uint64{},
		handleMaps: map[uint64]*VMMap{},
		iterators:  map[uint64]*[2]int32{},
		dynptrs:    map[uint64]*vmDynptr{},
		xdpDataIdx: -1,
		xdpCtxIdx:  -1,
	}
	cb := ctx.Ctx
	xdp := p.Type == ebpf.XDP
	if cb == nil {
		ctxSize := 256
		if xdp {
			ctxSize = 24
		}
		cb = make([]byte, ctxSize)
		if dl := uint64(len(ctx.Data)); dl > 0 {
			db := e.registerRegion(ctx.Data, false, false, nil)
			if xdp {
				e.xdpDataIdx = len(e.regions) - 1
				WriteLE(cb[0:4], db)
				WriteLE(cb[4:8], db+dl)
				WriteLE(cb[8:12], db)
			} else {
				WriteLE(cb[76:80], db)
				WriteLE(cb[80:84], db+dl)
				WriteLE(cb[0:4], dl)
			}
		}
	} else if len(ctx.Data) > 0 {
		e.registerRegion(ctx.Data, false, false, nil)
		if xdp {
			e.xdpDataIdx = len(e.regions) - 1
		}
	}
	st.Regs[asm.R1] = e.registerRegion(cb, false, true, nil)
	if xdp {
		e.xdpCtxIdx = len(e.regions) - 1
	}
	hid := uint64(1 << 31)
	for name, ms := range sp.Maps {
		if ms == nil {
			continue
		}
		m := ctx.Maps[name]
		if m == nil {
			m = &VMMap{
				Type:       ms.Type,
				KeySize:    ms.KeySize,
				ValueSize:  ms.ValueSize,
				MaxEntries: ms.MaxEntries,
			}
			ctx.Maps[name] = m
		}
		if m.Data == nil {
			m.Data = map[string][]byte{}
		}
		isArrayLike := ms.Type == ebpf.Arena || ms.Type == ebpf.Array || ms.Type == ebpf.PerCPUArray
		if len(m.Raw) == 0 && isArrayLike {
			sz := int(max(ms.MaxEntries, 1)) * int(ms.ValueSize)
			if ms.Type == ebpf.Arena {
				sz = max(sz, 4096)
			}
			m.Raw = make([]byte, sz)
		}
		for _, kv := range ms.Contents {
			v, _ := kv.Value.([]byte)
			if k, ok := kv.Key.(uint32); ok && isArrayLike {
				o := int(k) * int(ms.ValueSize)
				if o+len(v) > len(m.Raw) {
					m.Raw = append(m.Raw, make([]byte, o+len(v)-len(m.Raw))...)
				}
				copy(m.Raw[o:], v)
			} else if kb, ok := kv.Key.([]byte); ok {
				m.Data[string(kb)] = slices.Clone(v)
			}
		}
		va := uint64(0)
		if len(m.Raw) > 0 {
			va = e.registerRegion(m.Raw, strings.HasPrefix(name, ".rodata"), false, nil)
		}
		e.mapAddrs[name] = [2]uint64{hid, va}
		e.handleMaps[hid] = m
		hid += 0x1000
	}
	maxSteps := ctx.MaxSteps
	if maxSteps <= 0 {
		maxSteps = 100000
	}
	err = e.exec(p.Instructions, maxSteps)
	if xdp && e.xdpDataIdx >= 0 {
		ctx.Data = e.regions[e.xdpDataIdx].data
	}
	ctx.Steps = st.Steps
	if retPair16 {
		ctx.RetHigh = st.Regs[asm.R2]
	} else {
		ctx.RetHigh = 0
	}
	return st.Regs[asm.R0], err
}

// EncodeSockCtx marshals a Linux UAPI struct bpf_sock context buffer for VM or BPF_PROG_RUN tests.
func EncodeSockCtx(family, sockType, protocol uint32) []byte {
	buf := make([]byte, 80)
	binary.LittleEndian.PutUint32(buf[4:8], family)
	binary.LittleEndian.PutUint32(buf[8:12], sockType)
	binary.LittleEndian.PutUint32(buf[12:16], protocol)
	return buf
}

// EncodeSockAddrCtx marshals a Linux UAPI struct bpf_sock_addr buffer from addr and socket metadata.
func EncodeSockAddrCtx(family, sockType, protocol uint32, addr netip.AddrPort) []byte {
	buf := make([]byte, 72)
	binary.LittleEndian.PutUint32(buf[0:4], family)
	if addr.IsValid() {
		if addr.Addr().Is4() {
			a4 := addr.Addr().As4()
			copy(buf[4:8], a4[:])
		} else {
			a6 := addr.Addr().As16()
			copy(buf[8:24], a6[:])
		}
		// user_port is stored in network byte order in the low 16 bits of the u32 field.
		binary.BigEndian.PutUint16(buf[24:26], addr.Port())
	}
	binary.LittleEndian.PutUint32(buf[28:32], family)
	binary.LittleEndian.PutUint32(buf[32:36], sockType)
	binary.LittleEndian.PutUint32(buf[36:40], protocol)
	return buf
}

// DecodeSockAddrCtx unmarshals the IP address and port from a UAPI struct bpf_sock_addr buffer.
func DecodeSockAddrCtx(buf []byte) netip.AddrPort {
	if len(buf) < 40 {
		return netip.AddrPort{}
	}
	family := binary.LittleEndian.Uint32(buf[28:32])
	port := binary.BigEndian.Uint16(buf[24:26])
	switch family {
	case 2: // AF_INET
		var a4 [4]byte
		copy(a4[:], buf[4:8])
		return netip.AddrPortFrom(netip.AddrFrom4(a4), port)
	case 10: // AF_INET6
		var a6 [16]byte
		copy(a6[:], buf[8:24])
		return netip.AddrPortFrom(netip.AddrFrom16(a6), port)
	default:
		return netip.AddrPort{}
	}
}

// EncodeSockOptCtx marshals a Linux UAPI struct bpf_sockopt context buffer.
func EncodeSockOptCtx(level, optname, retval int32, optval []byte) []byte {
	buf := make([]byte, 40)
	binary.LittleEndian.PutUint32(buf[24:28], uint32(level))
	binary.LittleEndian.PutUint32(buf[28:32], uint32(optname))
	binary.LittleEndian.PutUint32(buf[32:36], uint32(len(optval)))
	binary.LittleEndian.PutUint32(buf[36:40], uint32(retval))
	return buf
}

// DecodeSockOptCtx extracts (optlen, retval) from a UAPI struct bpf_sockopt buffer.
func DecodeSockOptCtx(buf []byte) (optlen, retval int32) {
	if len(buf) < 40 {
		return 0, 0
	}
	return int32(binary.LittleEndian.Uint32(buf[32:36])), int32(binary.LittleEndian.Uint32(buf[36:40]))
}

// EncodeNetfilterCtx marshals a minimal Linux UAPI struct bpf_nf_ctx buffer.
func EncodeNetfilterCtx() []byte { return make([]byte, 16) }

// EncodeFlowDissectorCtx marshals a minimal Linux UAPI struct __sk_buff buffer
// sized for flow dissector execution.
func EncodeFlowDissectorCtx() []byte { return make([]byte, 256) }

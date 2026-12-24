// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

// # Instruction encoding
//
// ruraq targets the standard 64-bit little-endian BPF ISA defined by RFC 9669. Emitted
// code uses 64-bit basic instructions and 128-bit wide instructions.
//
// A basic instruction occupies 64 bits. On a little-endian host, dst_reg occupies the
// low four bits of byte 1 and src_reg occupies the high four bits.
//
// The 64 bits contain these fields:
//
//	class      bits 0..2   instruction class, 0x00 through 0x07
//	specific   bits 3..7   class-specific operation, source, or size modifier
//	dst_reg    bits 8..11  destination register number, 0 through 10
//	src_reg    bits 12..15 source register number, 0 through 10, or LDDW modifier
//	off        bits 16..31 signed byte offset for memory, jump, or address-space cast
//	imm        bits 32..63 signed 32-bit immediate value
//
// A wide instruction appends a second 64-bit word immediately following a basic LDDW
// (0x18) instruction for 128 bits total. Bits 64..95 are reserved (0) and bits
// 96..127 hold next_imm. Wide instructions are used exclusively for 64-bit immediate
// loads, map file descriptor pointer loads, and function pointer references.
//
// # Instruction classes and conformance groups
//
// Programs emitted by ruraq require the RFC 9669 conformance groups base32, base64,
// divmul32, and divmul64. Programs using asynchronous workqueue items additionally
// require atomic32 or atomic64 for compare-and-exchange state transitions.
//
// The instruction classes cover loads, stores, arithmetic, jumps, and 64-bit arithmetic:
//
//	BPF_LD     (0x00) emits wide LDDW instructions for immediates, map pointers,
//	                   and function references.
//	BPF_LDX    (0x01) loads register-indirect values of width B, H, W, or DW.
//	BPF_ST     (0x02) stores immediate values.
//	BPF_STX    (0x03) stores register values and supports atomic CMPXCHG.
//	BPF_ALU    (0x04) emits 32-bit arithmetic and conversion operations. END may
//	                   also operate on 16-bit or 64-bit values.
//	BPF_JMP    (0x05) emits 64-bit comparisons, unconditional jumps, calls, and exits.
//	BPF_JMP32  (0x06) emits 32-bit comparisons.
//	BPF_ALU64  (0x07) emits 64-bit arithmetic and bitwise operations.
//
// Deprecated classic BPF packet-load instructions (LD_ABS, LD_IND) are never
// emitted. Arena address-space casts emit the Linux-reserved instruction formed
// from BPF_ALU64, BPF_MOV, and BPF_X, with offset = 1.
package mir

import (
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"

	"github.com/cilium/ebpf"
)

// SourcePackage carries pure Go stdlib package metadata attached to MIR
// functions without retaining any go/packages or go/ssa dependency.
type SourcePackage struct {
	PkgPath         string
	Name            string
	Dir             string
	ModulePath      string
	ModuleDir       string
	GoFiles         []string
	Fset            *token.FileSet
	Syntax          []*ast.File
	Types           *types.Package
	TypesInfo       *types.Info
	TypesSizes      types.Sizes
	ModuleGoVersion string
	FileVersions    map[*ast.File]string
	Root            bool
}

// FileGoVersion returns the Go language version for file, if recorded.
func (s *SourcePackage) FileGoVersion(file *ast.File) (string, bool) {
	if s == nil {
		return "", false
	}
	version, ok := s.FileVersions[file]
	return version, ok
}

// FileGoVersionForNode returns the Go language version for the file containing node.
func (s *SourcePackage) FileGoVersionForNode(node ast.Node) (string, bool) {
	if s == nil || node == nil {
		return "", false
	}
	for _, file := range s.Syntax {
		if file != nil && file.Pos() <= node.Pos() && node.Pos() <= file.End() {
			return s.FileGoVersion(file)
		}
	}
	return "", false
}

// Module is the typed representation of the reachable source module used by
// validation, planning, and code generation. It contains no frontend SSA
// identities.
type Module struct {
	Entry               *Func
	Functions           []*Func
	Globals             []*Global
	CallEdges           []*CallEdge
	FunctionParameterIR map[*Value]FunctionParameterPlan
	InterfaceParamIR    map[*Value]types.Type
	BoundedRecursionIR  map[*Inst]BoundedRecursiveCall
	Proofs              []ProofWitness
	EscapeSummaries     map[*Func]EscapeSummary
	Ownership           any
	Arena               any
	FusedLPMLookups     map[*Inst]bool
	ClosedWorldTypeIDs  map[string]uint64
	ClosedWorldTypes    []types.Type
	SourcePackagePath   string
}

// MapDirectiveBinding records compiler directives attached to a package-level
// map variable declaration.
type MapDirectiveBinding struct {
	VarObj *types.Var
	LRU    bool
	PerCPU bool
	Queue  bool
	Perf   bool
	Bloom  bool
	Pos    token.Pos
}

// BoundedRecursiveCall is a finite specialization of one recursive call site.
// Every input in [MinInput, MinInput+len(Results)) was evaluated with Go's
// integer rules before lowering, and the call's argument range is proven to
// stay inside that interval.
type BoundedRecursiveCall struct {
	MinInput int64
	Results  []constant.Value
	MaxDepth int
}

// Global describes one package-level variable referenced by the module.
type Global struct {
	Name          string
	PkgPath       string
	Type          types.Type
	Object        *types.Var
	Pos           token.Pos
	MapDirective  *MapDirectiveBinding
	NativeMapKind ebpf.MapType
}

// ExternalFunc identifies a statically referenced function which is not part
// of the compiled module, such as a standard-library intrinsic.
type ExternalFunc struct {
	PkgPath    string
	Name       string
	RelName    string
	Signature  *types.Signature
	Object     *types.Func
	Origin     *ExternalFunc
	TypeArgs   []types.Type
	TypeParams *types.TypeParamList
	Synthetic  string
}

// ValueID identifies a value within one function. NoValue represents an
// absent value, such as an omitted slice bound or a void instruction result.
type ValueID uint32

// NoValue is the sentinel ValueID representing an absent value.
const NoValue ValueID = 0

// ValueKind classifies the origin of a function-local MIR value.
type ValueKind uint8

const (
	ValInvalid ValueKind = iota
	ValParam
	ValFreeVar
	ValConst
	ValGlobal
	ValFunc
	ValBuiltin
	ValInstr
)

// Op identifies the SSA operation family consumed by compiler passes.
type Op uint8

const (
	OpUnknown Op = iota
	OpAlloc
	OpPhi
	OpCall
	OpGo
	OpDefer
	OpRunDefers
	OpStore
	OpUnOp
	OpBinOp
	OpConvert
	OpChangeType
	OpField
	OpFieldAddr
	OpIndex
	OpIndexAddr
	OpSlice
	OpMakeSlice
	OpMakeMap
	OpMakeChan
	OpMakeClosure
	OpSend
	OpSelect
	OpLookup
	OpMapUpdate
	OpRange
	OpNext
	OpIf
	OpJump
	OpReturn
	OpPanic
	OpExtract
	OpChangeInterface
	OpMakeInterface
	OpTypeAssert
	OpTypeSwitch
	OpMultiConvert
	OpSliceToArrayPointer
)

// CallKind distinguishes ordinary calls from operations with different
// lifetime and effect rules.
type CallKind uint8

const (
	CallDirect CallKind = iota
	CallDeferred
	CallAsynchronous
	CallInterface
)

// CallResolutionKind classifies how a static call target is handled during
// discovery, analysis, and lowering.
type CallResolutionKind uint8

const (
	CallResolveOrdinaryBody CallResolutionKind = iota
	CallResolveMandatoryBoundary
	CallResolveNecessarySpecialization
	CallResolveUnavailableExternal
)

// ExactCallContract identifies a compiler-recognized external call boundary.
type ExactCallContract uint8

const (
	// ExactContractNone denotes an ordinary Go call compiled from its reachable SSA body.
	ExactContractNone ExactCallContract = iota
	// ExactContractCompilerIntrinsic binds ruraq.dev kernel helpers, kfuncs, maps, and context methods.
	ExactContractCompilerIntrinsic
	// ExactContractSemanticOp binds sync/atomic, sync.Mutex, and time.AfterFunc concurrency/memory boundaries.
	ExactContractSemanticOp
	// ExactContractMathRandV2 binds math/rand/v2 to bpf_get_prandom_u32 (kernel PRNG boundary).
	ExactContractMathRandV2
	// ExactContractTimeStdlib binds time.Now and monotonic clock ops to bpf_ktime_get_ns (kernel clock boundary).
	ExactContractTimeStdlib
	// ExactContractTaskIdentity binds os.Getpid/Getuid/Getgid and unix.Gettid to bpf_get_current_pid_tgid/uid_gid.
	ExactContractTaskIdentity
	// ExactContractSlog binds log/slog to BPF ringbuf/trace observability output.
	ExactContractSlog
	// ExactContractContextBackground binds context.Background as the static sentinel for slog.LogAttrs.
	ExactContractContextBackground
	// ExactContractUnsafe binds unsafe pointer/slice/string compiler primitives.
	ExactContractUnsafe
	// ExactContractMathFloatBits binds math.Float32bits/Float64bits unsafe bit-reinterpretation leaves.
	ExactContractMathFloatBits
	// ExactContractBoolToUint8 binds Go 1.27's compiler-intrinsicifying crypto/internal/constanttime.boolToUint8.
	ExactContractBoolToUint8
	// ExactContractFIPSIndicator binds Go 1.27's linkname FIPS service-indicator hooks.
	ExactContractFIPSIndicator
	// ExactContractWriteString binds io.WriteString for *ruraq.KernelSocket (bpf_ksock_send leaf).
	ExactContractWriteString
	// ExactContractByteAlgLeaf binds bodyless Go assembly leaves in internal/bytealg.
	ExactContractByteAlgLeaf
	// ExactContractErrorsIs binds errors.Is whose Go 1.27 body invokes internal/reflectlite reflection.
	ExactContractErrorsIs
	// ExactContractFNV binds hash/fnv constructors whose Go 1.27 bodies heap-allocate escaping hash.Hash interfaces.
	ExactContractFNV
	// ExactContractNetip binds net/netip value-type constructors/methods backed by unique.Handle and ruraq ABI types.
	ExactContractNetip
	// ExactContractRuntimeCallers binds runtime.Callers to bpf_get_stack.
	ExactContractRuntimeCallers
	// ExactContractNetUDPAddr binds net.UDPAddrFromAddrPort for net.DialUDP lowering.
	ExactContractNetUDPAddr
	// ExactContractPtraceRegsPC binds (*unix.PtraceRegs).PC to CO-RE pt_regs IP read.
	ExactContractPtraceRegsPC
)

// CallResolution records the classification and exact contract for a call target.
type CallResolution struct {
	Kind     CallResolutionKind
	Contract ExactCallContract
	Reason   string
}

// VisitsBody reports whether the compiler should traverse and lower the callee's Go body.
func (r CallResolution) VisitsBody() bool {
	return r.Kind == CallResolveOrdinaryBody
}

// IsNonRetainingContract reports whether the call contract does not retain
// pointer arguments past the call.
func (r CallResolution) IsNonRetainingContract() bool {
	switch r.Contract {
	case ExactContractMathRandV2,
		ExactContractTimeStdlib,
		ExactContractTaskIdentity,
		ExactContractSlog,
		ExactContractContextBackground,
		ExactContractMathFloatBits,
		ExactContractBoolToUint8,
		ExactContractFIPSIndicator,
		ExactContractByteAlgLeaf,
		ExactContractErrorsIs,
		ExactContractFNV,
		ExactContractNetip,
		ExactContractRuntimeCallers,
		ExactContractNetUDPAddr,
		ExactContractPtraceRegsPC:
		return true
	default:
		return false
	}
}

// CallCommon records call operands, static targets, and resolution contracts.
type CallCommon struct {
	IsInvoke          bool
	Value             ValueID
	Method            *types.Func
	CallSignature     *types.Signature
	TypeArgs          []types.Type
	StaticCallee      *Func
	StaticExt         *ExternalFunc
	StaticResolution  CallResolution
	StaticTargets     []*Func
	ExternalTargets   []*ExternalFunc
	TargetResolutions []CallResolution
	Builtin           string
	Args              []ValueID
	Pos               token.Pos
}

// Signature returns the static callee's Go function signature, if known.
func (call *CallCommon) Signature() *types.Signature {
	if call == nil {
		return nil
	}
	if call.StaticCallee != nil {
		return call.StaticCallee.Signature
	}
	if call.StaticExt != nil {
		return call.StaticExt.Signature
	}
	return nil
}

// ExternalFunction returns the ExternalFunc descriptor for call's static target.
func (call *CallCommon) ExternalFunction() *ExternalFunc {
	return ExternalFunctionForCall(call)
}

// PhiEdge pairs an incoming predecessor block with its SSA value.
type PhiEdge struct {
	Pred  *Block
	Value ValueID
}

// SelectData holds channel select cases and blocking mode.
type SelectData struct {
	Blocking bool
	States   []SelectState
}

// SelectState describes one channel arm of a select instruction.
type SelectState struct {
	Dir  types.ChanDir
	Chan ValueID
	Send ValueID
	Pos  token.Pos
}

// CallEdge records one statically known call target. A closed interface call
// has one edge per possible target; a target outside the compiled module is
// marked External and is handled by intrinsic or standard-library resolution.
type CallEdge struct {
	Caller            *Func
	Callee            *Func
	CallSite          *Inst
	Kind              CallKind
	Arguments         []ValueID
	Captures          []ValueID
	External          bool
	TargetName        string
	Position          token.Pos
	FunctionParameter *Value
}

// FunctionParameterPlan is the sealed IR form of a statically resolved
// synchronous function parameter. It contains no frontend identities.
type FunctionParameterPlan struct {
	Parameter *Value
	Index     int
	Target    *Func
	FreeVars  []*Value
	Calls     []*Inst
}

// EffectSummary is a conservative summary of memory and control effects for a
// function. Parameter and capture indices are expressed in the callee's IR
// order, which lets a call site substitute its own region identities.
type EffectSummary struct {
	ReadRegions     map[MemoryRegion]struct{}
	WriteRegions    map[MemoryRegion]struct{}
	ReadParameters  map[int]struct{}
	WriteParameters map[int]struct{}
	ReadCaptures    map[int]struct{}
	WriteCaptures   map[int]struct{}
	ReadAccesses    map[MemoryAccess]struct{}
	WriteAccesses   map[MemoryAccess]struct{}
	EscapesValues   bool
	MayBlock        bool
	MayGo           bool
	MayPanic        bool
	Unknown         bool
}

// EscapeSink identifies the lifetime boundary crossed by a reference-bearing
// value. It describes source semantics; it is not a runtime allocation tag.
type EscapeSink uint8

const (
	EscapeReturn EscapeSink = iota + 1
	EscapePersistentStore
	EscapeAsyncLaunch
	EscapeChannelSend
	EscapeUnknownCall
	EscapeCallee
)

// EscapeFact connects an escaping IR value to its storage origin and the
// instruction that extends its lifetime.
type EscapeFact struct {
	Origin   *Value
	Function *Func
	Value    ValueID
	Region   MemoryRegion
	Position token.Pos
	Sink     EscapeSink
	Reason   string
}

// EscapeSummary describes values whose lifetime crosses a function boundary.
// Parameter and capture indices use the function's IR parameter ordering.
type EscapeSummary struct {
	Parameters          map[int]struct{}
	Captures            map[int]struct{}
	Regions             map[MemoryRegion]struct{}
	Facts               map[EscapeFact]struct{}
	Values              bool
	Unknown             bool
	UnknownUnattributed bool
}

// ProofKind names the property established by a compiler proof pass.
type ProofKind uint8

const (
	ProofStaticCallTarget ProofKind = iota + 1
	ProofStableRegionIdentity
	ProofPointerClassPreserved
	ProofBoundedResource
	ProofSubprogramABI
	ProofMemoryRegion
	ProofMemoryRange
	ProofMemoryUnknown
	ProofPointerClass
	ProofEscapeAnalysis
	ProofRepeatedDeferBound
	ProofPanicRecovery
	ProofOwnership
)

// ProofWitness retains the source site and reason for an established fact.
type ProofWitness struct {
	Rule            ProofKind
	Function        string
	Position        token.Pos
	Subject         string
	Reason          string
	Origin          *Value
	OriginID        ValueID
	AccessMode      MemoryAccessMode
	MemoryAccess    MemoryAccess
	HasMemoryAccess bool
	Target          string
}

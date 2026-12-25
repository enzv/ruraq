// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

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
	IterNumLoops        map[*Block]*IterNumLoop
	UsesIterNum         bool
}

// IterNumLoop describes a MIR counted loop selected for open-coded
// bpf_iter_num lowering (bpf_iter_num_new, bpf_iter_num_next, and
// bpf_iter_num_destroy).
type IterNumLoop struct {
	Header       *Block
	Preheader    *Block
	Body         *Block
	Exit         *Block
	Latch        *Block
	IndexValue   ValueID
	IndexType    types.Type
	Start        ValueID
	End          ValueID
	EndInclusive bool
	CondInst     *Inst
	StepInst     *Inst
	BodyBlocks   map[*Block]bool
}

// FunctionIterNumLoops returns the planned bpf_iter_num loops belonging to fn,
// keyed by loop header block, or nil if fn has none.
func (m *Module) FunctionIterNumLoops(fn *Func) map[*Block]*IterNumLoop {
	if m == nil || fn == nil || len(m.IterNumLoops) == 0 {
		return nil
	}
	var out map[*Block]*IterNumLoop
	for header, loop := range m.IterNumLoops {
		if header != nil && header.Function == fn && loop != nil {
			if out == nil {
				out = make(map[*Block]*IterNumLoop)
			}
			out[header] = loop
		}
	}
	return out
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
	Pin    bool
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
	// ExactContractEnvTelemetry binds pure environment/telemetry observer calls
	// in internal/godebug, internal/race, internal/asan, internal/msan, and
	// crypto/internal/fips140 to zero/no-op defaults in eBPF.
	ExactContractEnvTelemetry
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
		ExactContractEnvTelemetry,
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

// IsEnvTelemetryPackage reports whether pkgPath is one of the closed set of
// Go runtime/environment telemetry packages whose observer functions have
// safe zero/no-op defaults in eBPF. Subpackages are intentionally excluded.
func IsEnvTelemetryPackage(pkgPath string) bool {
	switch pkgPath {
	case "internal/godebug", "internal/race", "internal/asan", "internal/msan", "crypto/internal/fips140":
		return true
	default:
		return false
	}
}

// IsEnvTelemetrySignature reports whether a function or method in pkgPath with
// signature sig is a pure environment/telemetry observer eligible for
// ExactContractEnvTelemetry. Unrecognized signatures fail closed.
func IsEnvTelemetrySignature(pkgPath string, sig *types.Signature) bool {
	if !IsEnvTelemetryPackage(pkgPath) || sig == nil {
		return false
	}
	results := sig.Results()
	if results.Len() == 0 {
		return true
	}
	if results.Len() != 1 {
		return false
	}
	resType := types.Unalias(results.At(0).Type())
	if basic, ok := resType.Underlying().(*types.Basic); ok && basic.Kind() == types.Bool {
		return true
	}
	if pkgPath == "internal/godebug" {
		if basic, ok := resType.(*types.Basic); ok && basic.Kind() == types.String {
			return true
		}
		if ptr, ok := resType.(*types.Pointer); ok {
			if named, ok := types.Unalias(ptr.Elem()).(*types.Named); ok {
				obj := named.Obj()
				if obj != nil && obj.Pkg() != nil && obj.Pkg().Path() == "internal/godebug" && obj.Name() == "Setting" {
					return true
				}
			}
		}
	}
	return false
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

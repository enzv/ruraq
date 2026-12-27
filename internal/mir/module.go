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

// SourcePackage carries stdlib package metadata attached to MIR functions.
type SourcePackage struct {
	PkgPath         string
	Name, Dir       string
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

// SessionCaptureField describes one captured value packed into the 8-byte session cookie.
type SessionCaptureField struct {
	FreeVarIndex int
	Offset       int
	Size         int
	Type         types.Type
}

// SessionClosureTarget describes one statically resolved session return closure.
type SessionClosureTarget struct {
	Tag       uint8
	Callee    *Func
	Captures  []SessionCaptureField
	UsedBytes int
}

// SessionProbePlan records the validated entry/return split for a session probe.
type SessionProbePlan struct {
	HasDiscriminator bool
	Targets          []SessionClosureTarget
	ReturnTargets    map[*Inst]*SessionClosureTarget
	ReturnClosures   map[*Inst]*Inst
	TargetByFunc     map[*Func]*SessionClosureTarget
}

// IsTarget reports whether fn is a session return closure owned by this plan.
func (p *SessionProbePlan) IsTarget(fn *Func) bool {
	if p == nil || fn == nil {
		return false
	}
	_, ok := p.TargetByFunc[fn]
	return ok
}

// Module is the typed representation of the reachable source module.
type Module struct {
	Entry               *Func
	Functions           []*Func
	Globals             []*Global
	CallEdges           []*CallEdge
	SessionProbe        *SessionProbePlan
	FunctionParameterIR map[*Value]FunctionParameterPlan
	InterfaceParamIR    map[*Value]types.Type
	BoundedRecursionIR  map[*Inst]BoundedRecursiveCall
	Proofs              []ProofWitness
	EscapeSummaries     map[*Func]EscapeSummary
	Ownership, Arena    any
	FusedLPMLookups     map[*Inst]bool
	ClosedWorldTypeIDs  map[string]uint64
	ClosedWorldTypes    []types.Type
	SourcePackagePath   string
	IterNumLoops        map[*Block]*IterNumLoop
	UsesIterNum         bool
	UsesBPFLoop         bool
}

type IterNumLoop struct {
	Header       *Block
	Preheader    *Block
	Body, Exit   *Block
	Latch        *Block
	IndexValue   ValueID
	IndexType    types.Type
	Start, End   ValueID
	EndInclusive bool
	UseBPFLoop   bool
	CondInst     *Inst
	StepInst     *Inst
	BodyBlocks   map[*Block]bool
}

type MapDirectiveBinding struct {
	VarObj      *types.Var
	LRU, PerCPU bool
	Queue, Perf bool
	Bloom, Pin  bool
	Exclusive   bool
	Overwrite   bool
	RHash       bool
	Pos         token.Pos
}

type BoundedRecursiveCall struct {
	MinInput int64
	Results  []constant.Value
	MaxDepth int
}

type Global struct {
	Name, PkgPath string
	Type          types.Type
	Object        *types.Var
	Pos           token.Pos
	MapDirective  *MapDirectiveBinding
	NativeMapKind ebpf.MapType
	KsymSymbol    string
	KsymWeak      bool
}

type ExternalFunc struct {
	PkgPath, Name string
	RelName       string
	Signature     *types.Signature
	Object        *types.Func
	Origin        *ExternalFunc
	TypeArgs      []types.Type
	TypeParams    *types.TypeParamList
	Synthetic     string
}

type CallResolution struct {
	Kind     CallResolutionKind
	Contract ExactCallContract
	Reason   string
}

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

type PhiEdge struct {
	Pred  *Block
	Value ValueID
}

type SelectData struct {
	Blocking bool
	States   []SelectState
}

type SelectState struct {
	Dir        types.ChanDir
	Chan, Send ValueID
	Pos        token.Pos
}

type CallEdge struct {
	Caller, Callee    *Func
	CallSite          *Inst
	Kind              CallKind
	Arguments         []ValueID
	Captures          []ValueID
	External          bool
	TargetName        string
	Position          token.Pos
	FunctionParameter *Value
}

type FunctionParameterPlan struct {
	Parameter *Value
	Index     int
	Target    *Func
	FreeVars  []*Value
	Calls     []*Inst
}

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
	MayBlock, MayGo bool
	MayPanic        bool
	Unknown         bool
}

type EscapeFact struct {
	Origin   *Value
	Function *Func
	Value    ValueID
	Region   MemoryRegion
	Position token.Pos
	Sink     EscapeSink
	Reason   string
}

type EscapeSummary struct {
	Parameters          map[int]struct{}
	Captures            map[int]struct{}
	Regions             map[MemoryRegion]struct{}
	Facts               map[EscapeFact]struct{}
	Values, Unknown     bool
	UnknownUnattributed bool
}

type ProofWitness struct {
	Rule            ProofKind
	Function        string
	Position        token.Pos
	Subject, Reason string
	Origin          *Value
	OriginID        ValueID
	AccessMode      MemoryAccessMode
	MemoryAccess    MemoryAccess
	HasMemoryAccess bool
	Target          string
}

type (
	ValueID            uint32
	ValueKind          uint8
	Op                 uint8
	CallKind           uint8
	CallResolutionKind uint8
	ExactCallContract  uint8
	EscapeSink         uint8
	ProofKind          uint8
)

const NoValue ValueID = 0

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

const (
	CallDirect CallKind = iota
	CallDeferred
	CallAsynchronous
	CallInterface
)

const (
	CallResolveOrdinaryBody CallResolutionKind = iota
	CallResolveMandatoryBoundary
	CallResolveNecessarySpecialization
	CallResolveUnavailableExternal
)

const (
	ExactContractNone ExactCallContract = iota
	ExactContractCompilerIntrinsic
	ExactContractSemanticOp
	ExactContractMathRandV2
	ExactContractTimeStdlib
	ExactContractTaskIdentity
	ExactContractSlog
	ExactContractContextBackground
	ExactContractUnsafe
	ExactContractMathFloatBits
	ExactContractBoolToUint8
	ExactContractEnvTelemetry
	ExactContractWriteString
	ExactContractByteAlgLeaf
	ExactContractErrorsIs
	ExactContractFNV
	ExactContractNetip
	ExactContractRuntimeCallers
	ExactContractNetUDPAddr
	ExactContractPtraceRegsPC
)

const (
	EscapeReturn EscapeSink = iota + 1
	EscapePersistentStore
	EscapeAsyncLaunch
	EscapeChannelSend
	EscapeUnknownCall
	EscapeCallee
)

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

func (s *SourcePackage) FileGoVersion(f *ast.File) (string, bool) {
	if s == nil {
		return "", false
	}
	v, ok := s.FileVersions[f]
	return v, ok
}

func (s *SourcePackage) FileGoVersionForNode(n ast.Node) (string, bool) {
	if s == nil || n == nil {
		return "", false
	}
	for _, f := range s.Syntax {
		if f != nil && f.Pos() <= n.Pos() && n.Pos() <= f.End() {
			return s.FileGoVersion(f)
		}
	}
	return "", false
}

func (m *Module) FunctionIterNumLoops(fn *Func) (out map[*Block]*IterNumLoop) {
	if m == nil || fn == nil || len(m.IterNumLoops) == 0 {
		return nil
	}
	for h, loop := range m.IterNumLoops {
		if h != nil && h.Function == fn && loop != nil {
			if out == nil {
				out = map[*Block]*IterNumLoop{}
			}
			out[h] = loop
		}
	}
	return out
}

func (b *MapDirectiveBinding) Flags() (m MapFlagMask) {
	if b == nil {
		return 0
	}
	for i, on := range [...]bool{b.LRU, b.PerCPU, b.Queue, b.Perf, b.Bloom, b.Pin} {
		if on {
			m |= 1 << i
		}
	}
	return m
}

func (r CallResolution) VisitsBody() bool { return r.Kind == CallResolveOrdinaryBody }

func (r CallResolution) IsNonRetainingContract() bool {
	if r.Contract <= ExactContractSemanticOp || r.Contract > ExactContractPtraceRegsPC {
		return false
	}
	return r.Contract != ExactContractUnsafe && r.Contract != ExactContractWriteString
}

func IsEnvTelemetryPackage(pkg string) bool {
	switch pkg {
	case "internal/godebug", "internal/race", "internal/asan", "internal/msan", "crypto/internal/fips140":
		return true
	}
	return false
}

func IsEnvTelemetrySignature(pkg string, sig *types.Signature) bool {
	if !IsEnvTelemetryPackage(pkg) || sig == nil {
		return false
	}
	res := sig.Results()
	if res.Len() == 0 {
		return true
	}
	if res.Len() != 1 {
		return false
	}
	rt := types.Unalias(res.At(0).Type())
	if b, ok := rt.Underlying().(*types.Basic); ok && b.Kind() == types.Bool {
		return true
	}
	if pkg == "internal/godebug" {
		if b, ok := rt.(*types.Basic); ok && b.Kind() == types.String {
			return true
		}
		return IsNamedPointerType(rt, "internal/godebug", "Setting")
	}
	return false
}

func (c *CallCommon) Signature() *types.Signature {
	if c == nil {
		return nil
	}
	if c.StaticCallee != nil {
		return c.StaticCallee.Signature
	}
	if c.StaticExt != nil {
		return c.StaticExt.Signature
	}
	return nil
}

func (c *CallCommon) ExternalFunction() *ExternalFunc { return ExternalFunctionForCall(c) }

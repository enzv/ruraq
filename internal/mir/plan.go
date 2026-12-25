// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package mir

import (
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"maps"
	"math/big"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/asm"
	"github.com/cilium/ebpf/btf"

	"ruraq.dev/internal/diag"
	"ruraq.dev/internal/isa"
	"ruraq.dev/internal/obj"
)

// RejectionReason classifies why semantic validation rejected an operation.
type RejectionReason uint8

const (
	RejectRuntime RejectionReason = iota + 1
	RejectImplementation
	RejectTarget
	RejectProof
)

func (reason RejectionReason) String() string {
	specs := diag.Specs()
	index := int(reason) - 1
	if index >= 0 && index < len(specs) {
		return specs[index].Category
	}
	return "is unsupported"
}

// Contract and program-type enum constants shared by internal/check and internal/bpf.
const (
	ContractCgroupBind4 = iota + 1
	ContractCgroupBind6
	ContractCgroupConnect4
	ContractCgroupConnect6
	ContractCgroupSendMsg4
	ContractCgroupSendMsg6
	ContractCgroupRecvMsg4
	ContractCgroupRecvMsg6
	ContractCgroupGetSockOpt
	ContractCgroupGetSockName6
	ContractCgroupGetPeerName6
)

const (
	ContextNone = iota
	ContextXDP
	ContextSKB
	ContextNetfilter
	ContextReusePort
	ContextSkMsg
	ContextFlowDissector
)

const (
	ReturnAny = iota
	ReturnSocketFilter
	ReturnCgroupAllowDeny
	ReturnCgroupEgress
	ReturnCgroupBind
	ReturnStreamParser
	ReturnSocketVerdict
	ReturnFlowDissector
	ReturnLSMMac
	ReturnLSMCgroup
	ReturnFmodret
)

const (
	ExternalABIContext = iota
	ExternalABITrampoline
	ExternalABIDirectRegister
	ExternalABIStructOps
)

const (
	TargetNone = iota
	TargetFreplace
)

// ParameterRole describes the role of an entry-point parameter in a bound ABI.
type ParameterRole uint8

const (
	ParamRoleContext ParameterRole = iota
	ParamRoleArgument
	ParamRoleTargetResult
	ParamRolePriorVerdict
	ParamRoleVariadic
)

// ExternalLocation describes where an entry parameter arrives in BPF registers or slots.
type ExternalLocation uint8

const (
	LocationContextR1 ExternalLocation = iota
	LocationDirectRegister
	LocationTrampolineSlot
)

// ContextFieldRead describes a verifier-approved read in a fixed context ABI.
type ContextFieldRead struct {
	Method string
	Member string
	Offset int16
	Size   asm.Size
	Path   string
}

// EntryParameter describes one bound entry-point parameter.
type EntryParameter struct {
	SourceIndex   int
	SlotIndex     int
	Role          ParameterRole
	Location      ExternalLocation
	Typ           types.Type
	BasicKind     types.BasicKind
	Reference     btf.Type
	VariadicCount int
	KernelPointer string
	Projection    *obj.KernelProjection
	Nullable      bool
}

// ReturnPlan describes an entry-point return ABI.
type ReturnPlan struct {
	VoidObserver bool
	Kind         types.BasicKind
}

// EntryABIPlan describes the resolved entry ABI for trampoline/struct_ops/direct-register hooks.
type EntryABIPlan struct {
	External      int
	Params        []EntryParameter
	Result        ReturnPlan
	HasContext    bool
	PriorVerdict  int
	VariadicIndex int
	SlotCount     int
	SlotKinds     []types.BasicKind
}

// ContractView exposes program contract metadata needed by semantic analysis
// and BPF lowering without depending on root internal/compile.go private types.
type ContractView struct {
	ID              int
	Kind            ebpf.ProgramType
	AttachType      ebpf.AttachType
	Name            string
	Context         string
	ContextClass    int
	Returns         int
	ABI             int
	TargetKind      int
	TargetName      string
	Section         string
	AttachTo        string
	Flags           uint32
	PreserveContext bool
	Observes        bool
	ReturnsErrno    bool
	HasEntryABI     bool
	EntryABI        []types.BasicKind
	ABIPlan         *EntryABIPlan
	ContextFields   []ContextFieldRead
	VerdictType     string
	PriorVerdict    int // >= 0 when ABIPlan has an explicit PriorVerdict index, else -1
	VerdictABIMap   map[int64]int32
	Raw             any
}

// StaticSliceLayout describes a statically proven slice backing and bounds.
type StaticSliceLayout struct {
	Backing  ValueID
	Element  types.Type
	Offset   int64
	Length   int64
	Capacity int64
}

// StaticAppendLayout describes a statically lowered append expression.
type StaticAppendLayout struct {
	Base   StaticSliceLayout
	Result StaticSliceLayout
}

// LocalSliceMemoryLayout describes a stack/local slice element layout.
type LocalSliceMemoryLayout struct {
	Element types.Type
}

// PacketView describes a proven packet slice view in MIR.
type PacketView struct {
	Root   ValueID
	Region RegionKind
	Start  int64
	End    int64
}

// PacketGuard describes a dominating packet bounds guard in MIR.
type PacketGuard struct {
	Root    ValueID
	Size    int64
	Success int
}

// ExplicitPanicRecoveryPlan summarizes a proven local panic/recover unwind.
type ExplicitPanicRecoveryPlan struct {
	Panic   *Inst
	Recover *Inst
	Defers  []*Inst
}

// RepeatedDeferPlan summarizes a bounded repeated defer loop.
type RepeatedDeferPlan struct {
	MaxCalls int
	Raw      any
}

// KernelOperation describes a kernel helper projection call.
type KernelOperation struct {
	Receiver        *obj.KernelProjection
	Result          *obj.KernelProjection
	Trusted         bool
	ContextReceiver bool
}

// IntegerRange represents a closed integer interval [Min, Max].
type IntegerRange struct {
	Min *big.Int
	Max *big.Int
}

// ValueOrderIR records a proven ordering Left < Right between two MIR values.
type ValueOrderIR struct {
	Left  ValueID
	Right ValueID
}

// MemoryLocationIR identifies a fixed-offset slice of a proven allocation.
type MemoryLocationIR struct {
	Allocation ValueID
	Origin     ValueID
	Offset     int64
	Size       int64
	Typ        types.Type
}

// DynamicSliceProofIR records proven bounds for a dynamically indexed slice.
type DynamicSliceProofIR struct {
	Backing       ValueID
	Element       types.Type
	Low           IntegerRange
	Length        IntegerRange
	Capacity      IntegerRange
	CapacityUpper int64
	StartOffset   IntegerRange
	BackingEnd    IntegerRange
}

// DynamicAppendProofIR records proven bounds for a dynamically lowered append.
type DynamicAppendProofIR struct {
	Base          DynamicSliceProofIR
	Result        DynamicSliceProofIR
	AppendSize    int64
	Source        StaticSliceLayout
	FromSlice     bool
	FromString    bool
	StringVal     string
	NeedsCapCheck bool
}

// PointerKind classifies the memory region targeted by a PointerFactIR.
type PointerKind uint8

const (
	PointerUnknown PointerKind = iota
	PointerStack
	PointerGlobalData
	PointerMapValue
	PointerContext
	PointerOwnedObject
	PointerArena
	PointerKernel
)

// PointerFactIR records provenance and bounds for a pointer value in MIR.
type PointerFactIR struct {
	Kind             PointerKind
	Allocation       ValueID
	Global           *Global
	AllocationExtent int64
	ExternalStack    bool
	MapGlobal        *Global
	Origin           ValueID
	Invalidated      bool
	Offset           IntegerRange
	Extent           int64
	Alignment        int
	Kernel           *obj.KernelProjection
	Trusted          bool
	ReadOnly         bool
	IsScratch        bool
}

// KernelPointerProof describes a proven kernel projection parameter.
type KernelPointerProof struct {
	Projection *obj.KernelProjection
	Trusted    bool
	NonNil     bool
}

// FlowStateIR map-sharing bitmask flags for copy-on-write snapshots.
const (
	FlowShareRanges uint8 = 1 << iota
	FlowShareOrders
	FlowShareNonZero
	FlowSharePointers
	FlowShareNonNil
	FlowShareMemory
	FlowShareNonZeroMemory
	FlowShareInvalidMemory
	FlowShareAll uint8 = 0xff
)

// FlowStateIR holds abstract flow facts at a single program point in MIR.
type FlowStateIR struct {
	Function      *Func
	Ranges        map[ValueID]IntegerRange
	Orders        map[ValueOrderIR]bool
	NonZero       map[ValueID]bool
	Pointers      map[ValueID]PointerFactIR
	NonNil        map[ValueID]bool
	Memory        map[MemoryLocationIR]IntegerRange
	NonZeroMemory map[MemoryLocationIR]bool
	InvalidMemory map[ValueID]bool
	Shared        uint8
}

// StaticTypeAssertPlanIR describes a statically resolved scalar type assertion.
type StaticTypeAssertPlanIR struct {
	AssertedType types.Type
	Concrete     []types.Type
	Matches      []bool
	TagPhi       *Inst
}

// AlwaysSucceeds reports whether every static concrete alternative matches the asserted type.
func (plan *StaticTypeAssertPlanIR) AlwaysSucceeds() bool {
	if plan == nil || len(plan.Matches) == 0 {
		return false
	}
	for _, match := range plan.Matches {
		if !match {
			return false
		}
	}
	return true
}

// AlwaysFails reports whether no static concrete alternative matches the asserted type.
func (plan *StaticTypeAssertPlanIR) AlwaysFails() bool {
	if plan == nil || len(plan.Matches) == 0 {
		return false
	}
	for _, match := range plan.Matches {
		if match {
			return false
		}
	}
	return true
}

// TagMatches returns the tag indices of matching static concrete alternatives.
func (plan *StaticTypeAssertPlanIR) TagMatches() []int {
	var indices []int
	for index, match := range plan.Matches {
		if match {
			indices = append(indices, index)
		}
	}
	return indices
}

// FunctionAnalysis holds all flow, range, pointer, packet, and slice proofs
// computed for a single MIR function.
type FunctionAnalysis struct {
	PacketArgumentsIR       map[*Value]bool
	PacketsIR               map[ValueID]PacketView
	PacketGuardsIR          map[*Inst]PacketGuard
	PackagePath             string
	Sizes                   types.Sizes
	Globals                 *GlobalLayout
	ParameterSliceProofsIR  map[*Value]DynamicSliceProofIR
	KernelParametersIR      map[*Value]KernelPointerProof
	KernelFieldsIR          map[*Inst]any
	KernelProjections       map[types.Type]*obj.KernelProjection
	KernelPhisIR            map[*Inst]bool
	FunctionParameterIR     map[*Value]FunctionParameterPlan
	IrFunction              *Func
	InterfaceParamTypesIR   map[*Value]types.Type
	ParameterStringBoundsIR map[ValueID]int64
	DeferLoopPlansIR        map[*Inst]RepeatedDeferPlan
	IndexProofsIR           map[*Inst]bool
	IndexRangesIR           map[*Inst]IntegerRange
	IndexValueProofsIR      map[*Inst]bool
	MakeSliceBoundsIR       map[*Inst]int64
	DynamicSliceBoundsIR    map[*Inst]DynamicSliceProofIR
	DynamicPhiSlicesIR      map[*Inst]DynamicSliceProofIR
	DynamicAppendBoundsIR   map[*Inst]DynamicAppendProofIR
	SafeDereferencesIR      map[*Inst]bool
	StateBeforeIR           map[*Inst]FlowStateIR
	OmittedRangeInstrsIR    map[*Inst]bool
}

// RangeBeforeIR returns the proven integer range of id immediately before instruction.
func (analysis *FunctionAnalysis) RangeBeforeIR(instruction *Inst, id ValueID) IntegerRange {
	if analysis == nil || analysis.IrFunction == nil || instruction == nil {
		return IntegerRange{}
	}
	value := analysis.IrFunction.Value(id)
	if value == nil {
		return IntegerRange{}
	}
	state, ok := analysis.StateBeforeIR[instruction]
	if !ok {
		return IntegerRange{}
	}
	return RangeOfValueIR(analysis.IrFunction, id, state)
}

// RangeOfValueIR returns the proven integer range of id in state.
func RangeOfValueIR(function *Func, id ValueID, state FlowStateIR) IntegerRange {
	if id == NoValue || function == nil {
		return IntegerRange{Min: new(big.Int), Max: new(big.Int)}
	}
	value := function.Value(id)
	if value == nil {
		return IntegerRange{}
	}
	if value.IsConst() && value.Const != nil && value.Const.Kind() == constant.Int {
		if integer, ok := new(big.Int).SetString(value.Const.ExactString(), 0); ok {
			return IntegerRange{Min: new(big.Int).Set(integer), Max: new(big.Int).Set(integer)}
		}
	}
	if known, ok := state.Ranges[id]; ok {
		if known.Min == nil || known.Max == nil {
			return IntegerRange{}
		}
		return IntegerRange{Min: new(big.Int).Set(known.Min), Max: new(big.Int).Set(known.Max)}
	}
	return FullRange(value.Type)
}

// FullRange returns the full representable integer range for a scalar Go type.
func FullRange(typ types.Type) IntegerRange {
	if typ == nil {
		return IntegerRange{}
	}
	basic, ok := types.Unalias(typ).Underlying().(*types.Basic)
	if !ok {
		return IntegerRange{}
	}
	if basic.Info()&types.IsBoolean != 0 {
		return IntegerRange{Min: new(big.Int), Max: big.NewInt(1)}
	}
	width := planScalarWidth(basic)
	if basic.Info()&types.IsUnsigned == 0 && basic.Info()&types.IsInteger != 0 {
		limit := new(big.Int).Lsh(big.NewInt(1), uint(width-1))
		return IntegerRange{Min: new(big.Int).Neg(limit), Max: new(big.Int).Sub(limit, big.NewInt(1))}
	}
	maxVal := new(big.Int).Sub(new(big.Int).Lsh(big.NewInt(1), uint(width)), big.NewInt(1))
	return IntegerRange{Min: new(big.Int), Max: maxVal}
}

func planScalarWidth(basic *types.Basic) int {
	switch basic.Kind() {
	case types.Bool, types.Int8, types.Uint8:
		return 8
	case types.Int16, types.Uint16:
		return 16
	case types.Int32, types.Uint32, types.Float32:
		return 32
	default:
		return 64
	}
}

// PointerAtIR returns the proven pointer fact for value at instruction.
func (analysis *FunctionAnalysis) PointerAtIR(value *Value, instruction *Inst) (PointerFactIR, bool) {
	if analysis == nil || value == nil || instruction == nil {
		return PointerFactIR{}, false
	}
	state, ok := analysis.StateBeforeIR[instruction]
	if !ok {
		return PointerFactIR{}, false
	}
	fact, ok := state.Pointers[value.ID]
	return fact, ok
}

// RecordBeforePointerFactIR records a derived pointer fact (and optional
// non-nil proof) into analysis.StateBeforeIR[instruction], cloning any
// copy-on-write shared maps before mutation so sibling snapshots stay isolated.
func (analysis *FunctionAnalysis) RecordBeforePointerFactIR(instruction *Inst, valueID ValueID, fact PointerFactIR, nonNil bool) {
	if analysis == nil || instruction == nil {
		return
	}
	state, ok := analysis.StateBeforeIR[instruction]
	if !ok {
		return
	}
	if state.Shared&FlowSharePointers != 0 {
		state.Pointers = maps.Clone(state.Pointers)
		state.Shared &^= FlowSharePointers
	}
	if state.Pointers == nil {
		state.Pointers = make(map[ValueID]PointerFactIR)
	}
	state.Pointers[valueID] = fact
	if nonNil {
		if state.Shared&FlowShareNonNil != 0 {
			state.NonNil = maps.Clone(state.NonNil)
			state.Shared &^= FlowShareNonNil
		}
		if state.NonNil == nil {
			state.NonNil = make(map[ValueID]bool)
		}
		state.NonNil[valueID] = true
	}
	analysis.StateBeforeIR[instruction] = state
}

// HasStackPointerIR reports whether value is proven to point into a valid stack allocation.
func (analysis *FunctionAnalysis) HasStackPointerIR(value *Value, instruction *Inst, accessSize int64) bool {
	pointer, ok := analysis.PointerAtIR(value, instruction)
	if !ok || pointer.Kind != PointerStack || pointer.Allocation == NoValue && !pointer.ExternalStack ||
		pointer.Offset.Min == nil || pointer.Offset.Min.Sign() < 0 || pointer.Extent < accessSize ||
		pointer.AllocationExtent <= 0 || accessSize <= 0 || pointer.Offset.Max == nil {
		return false
	}
	end := new(big.Int).Add(pointer.Offset.Max, big.NewInt(accessSize))
	return end.Cmp(big.NewInt(pointer.AllocationExtent)) <= 0
}

// HasGlobalPointerIR reports whether value is proven to point into a valid global data object.
func (analysis *FunctionAnalysis) HasGlobalPointerIR(value *Value, instruction *Inst, accessSize int64) bool {
	pointer, ok := analysis.PointerAtIR(value, instruction)
	if !ok || pointer.Kind != PointerGlobalData || pointer.Global == nil || pointer.Offset.Min == nil || pointer.Offset.Max == nil ||
		pointer.Offset.Min.Sign() < 0 || pointer.Extent < accessSize || pointer.AllocationExtent <= 0 || accessSize <= 0 {
		return false
	}
	end := new(big.Int).Add(pointer.Offset.Max, big.NewInt(accessSize))
	return end.Cmp(big.NewInt(pointer.AllocationExtent)) <= 0
}

// HasAddressPointerIR reports whether value is proven to be a dereferenceable address pointer.
func (analysis *FunctionAnalysis) HasAddressPointerIR(value *Value, instruction *Inst, accessSize int64) bool {
	if analysis == nil || value == nil || instruction == nil || accessSize <= 0 {
		return false
	}
	if analysis.HasStackPointerIR(value, instruction, accessSize) || analysis.HasGlobalPointerIR(value, instruction, accessSize) {
		return true
	}
	pointer, ok := analysis.PointerAtIR(value, instruction)
	if !ok || pointer.Invalidated || (pointer.Kind != PointerMapValue && pointer.Kind != PointerOwnedObject && pointer.Kind != PointerArena) ||
		pointer.Extent < accessSize || pointer.Offset.Min == nil || pointer.Offset.Max == nil || pointer.Offset.Min.Sign() < 0 ||
		pointer.AllocationExtent < accessSize || pointer.Offset.Max.Cmp(big.NewInt(pointer.AllocationExtent-accessSize)) > 0 {
		return false
	}
	state := analysis.StateBeforeIR[instruction]
	if !state.NonNil[value.ID] && (pointer.Origin == NoValue || !state.NonNil[pointer.Origin]) {
		return false
	}
	return true
}

// --- Map planning types ---

// MapOpKind identifies a BPF map operation.
type MapOpKind uint8

const (
	MapOpNone MapOpKind = iota
	MapOpLookup
	MapOpUpdate
	MapOpDelete
	MapOpPerfOutput
	MapOpAllocPages
	MapOpFreePages
	MapOpRedirect
	MapOpPush
	MapOpPop
	MapOpPeek
	MapOpBloomInsert
	MapOpBloomContains
	MapOpStackCapture
	MapOpSockRedirectSKB
	MapOpSockRedirectMsg
	MapOpTaskStorageLookup
	MapOpTaskStorageLoadOrStore
	MapOpTaskStorageDelete
)

// BPFFlagCurrentCPU is the BPF_F_CURRENT_CPU constant for perf event output.
const BPFFlagCurrentCPU int64 = 0xffffffff

// MapKindContract describes a ruraq BPF map wrapper type.
type MapKindContract struct {
	Name           string
	Kind           ebpf.MapType
	TypeArgs       int
	CapacityField  string
	DefaultFlags   uint32
	FixedUint32Key bool
	Keyless        bool
	OmitBTFKey     bool
	OmitBTFValue   bool
	OmitMaxEntries bool
	AllowKptr      bool
	AllowDelete    bool
	NoCapacity     bool
}

// MapOperationContract describes one method on a BPF map type.
type MapOperationContract struct {
	Kind              MapKindContract
	Op                MapOpKind
	ReadsMap          bool
	WritesMap         bool
	NeedsKeyScratch   bool
	NeedsValueScratch bool
	Helper            asm.BuiltinFunc
}

// MapResource describes a compiled BPF map descriptor.
type MapResource struct {
	Name                   string
	DataSection            bool
	Kind                   ebpf.MapType
	ChannelIdentity        string
	ChannelDiagnosticSites map[uint32]string
	Sizes                  types.Sizes
	KeyType                types.Type
	ValueType              types.Type
	EventType              types.Type
	KeySize                int
	ValueSize              int
	EventSize              int
	LPMMaxPrefixBits       uint32
	MaxEntries             uint32
	MapExtra               uint64
	MapFlags               uint32
	CompilerManaged        bool
	PointerValue           bool
	TimeValue              bool
	HasKptr                bool
	IsGlobalKptr           bool
	KptrElemType           types.Type
	OmitBTFKey             bool
	OmitBTFValue           bool
	OmitMaxEntries         bool
	InnerMap               *MapResource
	KeyBTF                 btf.Type
	ValueBTF               btf.Type
}

// StackPushPlan records a fused Queue/Stack Push lowering site.
type StackPushPlan struct {
	Global *Global
	Value  ValueID
}

// StackPopPeekPlan records a fused Queue/Stack Pop/Peek lowering site.
type StackPopPeekPlan struct {
	Global   *Global
	IsPop    bool
	ElemLoad *Inst
}

// RedirectFusionPlan records a fused map redirect lowering site.
type RedirectFusionPlan struct {
	Global    *Global
	Key       ValueID
	Fallback  ValueID
	Ingress   ValueID
	IsMsg     bool
	IsDev     bool
	RedirCall *Inst
	FalseDrop bool
}

// PersistentResourcePlan separates global BPF identities from invocation-local Go maps.
type PersistentResourcePlan struct {
	PackagePath     string
	HasOuterMaps    bool
	IdentitiesIR    map[*Value]*Global
	ParameterIR     map[*Value]*Global
	AmbiguousIR     map[*Value]bool
	OperationsIR    map[*Inst]*Global
	OmittedIR       map[*Inst]bool
	InnerIR         map[*Inst]*Inst
	DeltasIR        map[*Inst]*Inst
	FusedLPMLookups map[*Inst]bool
	StackPushes     map[*Inst]StackPushPlan
	StackPopPeeks   map[*Inst]StackPopPeekPlan
	StackElemLoads  map[*Inst]*Inst
	RedirectFusions map[*Inst]RedirectFusionPlan
}

// --- Dynamic object, kptr, socket, file, and arena ownership types ---

// TaskReleaseKfunc is the kernel kfunc releasing a task_struct reference.
const TaskReleaseKfunc = "bpf_task_release"

// ObjectCallee summarizes a resolved call target for ownership and intrinsic checks.
type ObjectCallee struct {
	PkgPath    string
	Name       string
	OriginName string
	Signature  *types.Signature
	Object     *types.Func
	TypeArgs   []types.Type
}

// KptrSlotTarget describes a validated persistent Kptr[T] slot.
type KptrSlotTarget struct {
	IsGlobal   bool
	MapName    string
	ObjectType types.Type
	Resource   KernelResourceContract
	IsKernel   bool
	FieldIndex int
}

// DynamicObjectCallKind classifies a dynamic-object / kptr / socket / file operation.
type DynamicObjectCallKind uint8

const (
	DynamicObjectAllocate DynamicObjectCallKind = iota + 1
	DynamicObjectRelease
	DynamicObjectKptrAcquire
	DynamicObjectKptrSwap
	DynamicObjectKptrStore
	DynamicObjectKptrSet
	DynamicObjectKptrClear
	DynamicObjectDialUDP
	DynamicObjectSocketWrite
	DynamicObjectSocketRelease
	DynamicObjectFragmentReader
	DynamicObjectBinaryFile
	DynamicObjectFileReadAt
)

// DynamicObjectCall records one planned ownership or kptr operation.
type DynamicObjectCall struct {
	Kind         DynamicObjectCallKind
	Object       types.Type
	BTF          btf.Type
	Origin       *Inst
	Kfunc        string
	Slot         KptrSlotTarget
	PtrExtractIR *Inst
	ErrExtractIR *Inst
	InputNil     bool
}

// ObjectOwnershipFunctionPlan records ownership proofs and lowering sites for one function.
type ObjectOwnershipFunctionPlan struct {
	CallsIR            map[*Inst]DynamicObjectCall
	DeferredReleasesIR map[*Inst]DynamicObjectCall
	Allocations        []*Inst
	Proofs             []ProofWitness
	MaxLive            int
	KsockLayout        any
	FileLayout         any
}

// Call returns the planned dynamic object operation for call, if any.
func (plan *ObjectOwnershipFunctionPlan) Call(call *Inst) (DynamicObjectCall, bool) {
	if plan == nil {
		return DynamicObjectCall{}, false
	}
	operation, ok := plan.CallsIR[call]
	return operation, ok
}

// DeferredRelease returns the planned deferred release for call, if any.
func (plan *ObjectOwnershipFunctionPlan) DeferredRelease(call *Inst) (DynamicObjectCall, bool) {
	if plan == nil {
		return DynamicObjectCall{}, false
	}
	operation, ok := plan.DeferredReleasesIR[call]
	return operation, ok
}

// DynamicObjectCompilation aggregates dynamic object plans for a module.
type DynamicObjectCompilation struct {
	FunctionIRs       map[*Func]*ObjectOwnershipFunctionPlan
	HasTaskOwnership  bool
	HasKernelSocket   bool
	HasFileReader     bool
	HasFragmentReader bool
	HasRCU            bool
	KsockLayout       any
	FileLayout        any
}

// ArenaOperationKind classifies a BPF arena operation.
type ArenaOperationKind uint8

const (
	ArenaAllocatePages ArenaOperationKind = iota + 1
	ArenaFree
)

// ArenaOperation records one planned arena allocation or free.
type ArenaOperation struct {
	Kind        ArenaOperationKind
	MapName     string
	MapGlobal   *Global
	ValueType   types.Type
	Pages       uint32
	Origin      *Inst
	Instruction *Inst
}

// ArenaFunctionPlan records arena operations and proofs for one function.
type ArenaFunctionPlan struct {
	Function    *Func
	Calls       map[*Inst]ArenaOperation
	Defers      map[*Inst]ArenaOperation
	Allocations []*Inst
	Proofs      []ProofWitness
}

// Call returns the planned arena operation for call, if any.
func (plan *ArenaFunctionPlan) Call(call *Inst) (ArenaOperation, bool) {
	if plan == nil {
		return ArenaOperation{}, false
	}
	operation, ok := plan.Calls[call]
	return operation, ok
}

// ArenaCompilation aggregates arena plans across a module.
type ArenaCompilation struct {
	Functions map[*Func]*ArenaFunctionPlan
}

// --- Channel and async workqueue/timer planning types ---

const (
	ChannelHeadOffset          = 4
	ChannelTailOffset          = 8
	ChannelCountOffset         = 12
	ChannelSlotsOffset         = 16
	LocalChannelClosedOffset   = 16
	LocalChannelCapacityOffset = 0
	LocalChannelSlotsOffset    = 20
	MaxChannelBufferBytes      = 1 << 20

	MaxWorkqueueItems       = 16
	AsyncWorkItemCount      = MaxWorkqueueItems
	AsyncStateOffset        = 16
	AsyncStateUninitialized = 0
	AsyncStateInitializing  = 1
	AsyncStateIdle          = 2
	AsyncStateBusy          = 3
	AsyncStateDead          = 4

	BPFResLockKfunc       = "bpf_res_spin_lock_irqsave"
	BPFResUnlockKfunc     = "bpf_res_spin_unlock_irqrestore"
	BPFWQInitKfunc        = "bpf_wq_init"
	BPFWQSetCallbackKfunc = "bpf_wq_set_callback"
	BPFWQSetCallbackImpl  = "bpf_wq_set_callback_impl"
	BPFWQStartKfunc       = "bpf_wq_start"
)

// ChannelDeclaration records a package-level channel variable declaration.
type ChannelDeclaration struct {
	Object      *types.Var
	Initializer ast.Expr
	Pkg         *SourcePackage
}

// ChannelMutation records a non-constant mutation of a channel variable.
type ChannelMutation struct {
	Pkg *SourcePackage
	Pos token.Pos
}

// ChannelResource describes one persistent kernel-map-backed channel.
type ChannelResource struct {
	Global       *types.Var
	IdentityKey  string
	Identity     uint64
	Capacity     uint32
	Element      types.Type
	ElementSize  int
	ElementAlign int
	MapResource  MapResource
}

// LocalChannelResource describes one invocation-owned stack-backed channel.
type LocalChannelResource struct {
	IrMake       *Inst
	IrFunction   *Func
	Identity     uint64
	Capacity     uint32
	Minimum      uint32
	Dynamic      bool
	Element      types.Type
	ElementSize  int
	ElementAlign int
}

// ChannelResolution identifies the channel backing an operation.
type ChannelResolution struct {
	Resource *ChannelResource
	Local    *LocalChannelResource
	Nil      bool
	Ok       bool
}

// ChannelCase describes one communication case in a select statement.
type ChannelCase struct {
	Channel      ChannelResolution
	State        SelectState
	Value        types.Type
	CaseIndex    int
	ReceiveIndex int
}

// ChannelSelect describes a planned select statement over channels.
type ChannelSelect struct {
	Cases      []ChannelCase
	HasDefault bool
}

// ChannelCompilation aggregates channel plans across a module.
type ChannelCompilation struct {
	ModuleIR         *Module
	SourcePath       string
	ByGlobal         map[*types.Var]*ChannelResource
	ByLocalIR        map[*Inst]*LocalChannelResource
	SelectsIR        map[*Inst]ChannelSelect
	RangeReceivesIR  map[*Inst]ChannelResolution
	ReadySendsIR     map[*Inst]ChannelResolution
	PanicSendsIR     map[*Inst]ChannelResolution
	ReadyReceivesIR  map[*Inst]ChannelResolution
	LengthsIR        map[*Inst]ChannelResolution
	CloseOpsIR       map[*Inst]ChannelResolution
	ClosedReceivesIR map[*Inst]ChannelResolution
	Decls            map[*types.Var]ChannelDeclaration
	Mutations        map[*types.Var]ChannelMutation
	IndexedPackages  map[*types.Package]bool
	Sources          map[*types.Package]*SourcePackage
	FunctionsIR      []*Func
	Resolving        map[*types.Var]bool
	Resolved         map[*types.Var]ChannelResolution
	ResolutionErrors map[*types.Var]error
	UsedNames        map[string]*types.Var
	DiagnosticMap    *MapResource
	DiagnosticIDsIR  map[*Inst]uint32
	DiagnosticSites  map[uint32]string
}

// AsyncArgument describes one captured or passed argument of an async callback.
type AsyncArgument struct {
	ValueID ValueID
	Typ     types.Type
	Offset  int16
	Capture bool
}

// AsyncSiteKind distinguishes workqueue (`go`) from timer (`time.AfterFunc`) sites.
type AsyncSiteKind uint8

const (
	AsyncWorkqueueSite AsyncSiteKind = iota
	AsyncTimerSite
)

// AsyncSite describes one planned asynchronous launch site.
type AsyncSite struct {
	Kind                  AsyncSiteKind
	LaunchIR              *Inst
	TimerCallIR           *Inst
	ParentIR              *Func
	TargetIR              *Func
	CallbackArgumentCount int
	DelayNanos            int64
	MapName               string
	CallbackSymbol        string
	Arguments             []AsyncArgument
	MapResource           MapResource
	MapSpec               *ebpf.MapSpec
	ValueType             *btf.Struct
	ValueSize             int
}

// Position returns the source position of the async launch or timer call.
func (site *AsyncSite) Position() token.Pos {
	if site == nil {
		return token.NoPos
	}
	if site.LaunchIR != nil {
		return site.LaunchIR.Position
	}
	if site.TimerCallIR != nil {
		return site.TimerCallIR.Position
	}
	return token.NoPos
}

// AsyncCompilation aggregates async launch sites across a module.
type AsyncCompilation struct {
	Sites              []*AsyncSite
	ByLaunchIR         map[*Inst]*AsyncSite
	ByTimerCallIR      map[*Inst]*AsyncSite
	CapturedValues     map[*Value]struct{}
	FailureFunctionsIR map[*Func]bool
}

// AsyncKfuncIDs holds resolved kernel BTF type IDs for workqueue kfuncs.
type AsyncKfuncIDs struct {
	Init            btf.TypeID
	SetCallback     btf.TypeID
	SetCallbackName string
	Start           btf.TypeID
}

// --- Scratchpad, budget, and loop planning types ---

const (
	MaxScratchpadValueSize = 32 << 10
	ScratchFrameBudget     = 384

	MaxCallDepth      = 8
	MaxFunctions      = 256
	MaxRecursionDepth = 8
)

// ScratchpadLocal describes one local allocation placed inside a per-CPU
// scratchpad map value.
type ScratchpadLocal struct {
	Offset int
	Size   int
}

// ScratchpadFunction describes the per-CPU scratchpad map backing promoted
// locals for one function.
type ScratchpadFunction struct {
	MapName     string
	ValueSize   int
	Allocations map[*Inst]ScratchpadLocal
}

// ScratchpadCompilation maps compiled functions to their planned per-CPU
// scratchpad layouts.
type ScratchpadCompilation struct {
	Functions map[*Func]*ScratchpadFunction
}

// Function returns the scratchpad plan for fn, or nil if fn has none.
func (compilation *ScratchpadCompilation) Function(function *Func) *ScratchpadFunction {
	if compilation == nil || function == nil {
		return nil
	}
	return compilation.Functions[function]
}

// FunctionBudget is the target-facing resource contract for one source
// function.
type FunctionBudget struct {
	StackLimit               int
	InstructionLimit         int
	CallDepthLimit           int
	CallDepth                int
	ReservedGeneralRegisters int
	CommittedStackBytes      int
	RepeatedDeferBytes       int
	MeasuredStackBytes       int
	MeasuredInstructionCount int
	Measured                 bool
}

// Validate checks that the function's static reservations, call depth, and
// measured codegen usage satisfy its planned resource limits.
func (b FunctionBudget) Validate(name string) error {
	if name == "" {
		name = "<anonymous>"
	}
	if b.StackLimit < 0 {
		return diag.Errorf("ruraq: %s has negative stack limit %d", name, b.StackLimit)
	}
	if b.InstructionLimit < 0 {
		return diag.Errorf("ruraq: %s has negative instruction limit %d", name, b.InstructionLimit)
	}
	if b.CallDepthLimit < 0 {
		return diag.Errorf("ruraq: %s has negative call depth limit %d", name, b.CallDepthLimit)
	}
	if b.CallDepth < 0 {
		return diag.Errorf("ruraq: %s has negative call depth %d", name, b.CallDepth)
	}
	if b.CommittedStackBytes < 0 {
		return diag.Errorf("ruraq: %s has negative committed stack use %d", name, b.CommittedStackBytes)
	}
	if b.MeasuredStackBytes < 0 {
		return diag.Errorf("ruraq: %s has negative measured stack use %d", name, b.MeasuredStackBytes)
	}
	if b.MeasuredInstructionCount < 0 {
		return diag.Errorf("ruraq: %s has negative measured instruction count %d", name, b.MeasuredInstructionCount)
	}

	callDepthLimit := b.CallDepthLimit
	if callDepthLimit == 0 {
		callDepthLimit = MaxCallDepth
	}
	if b.CallDepth > callDepthLimit {
		return diag.Errorf("ruraq: %s call depth %d exceeds planned limit %d", name, b.CallDepth, callDepthLimit)
	}

	if b.StackLimit > 0 {
		if b.CommittedStackBytes > b.StackLimit {
			return diag.Errorf("ruraq: %s committed stack use %d exceeds planned limit %d", name, b.CommittedStackBytes, b.StackLimit)
		}
		if b.MeasuredStackBytes > b.StackLimit {
			return diag.Errorf("ruraq: %s measured stack use %d exceeds planned limit %d", name, b.MeasuredStackBytes, b.StackLimit)
		}
	}
	if b.Measured && b.MeasuredStackBytes < b.CommittedStackBytes {
		return diag.Errorf("ruraq: %s measured stack use %d is below committed reservation %d", name, b.MeasuredStackBytes, b.CommittedStackBytes)
	}

	if b.InstructionLimit > 0 && b.MeasuredInstructionCount > b.InstructionLimit {
		return diag.Errorf("ruraq: %s measured instruction use %d exceeds planned limit %d", name, b.MeasuredInstructionCount, b.InstructionLimit)
	}

	return nil
}

// CallSiteIRPlan is the lowering contract for one statically resolved call.
type CallSiteIRPlan struct {
	Site              *Inst
	Callee            *Func
	Arguments         []ValueID
	Captures          []ValueID
	Layout            CallLayout
	FunctionParameter *Value
}

// CallSitePlan is the resource planner's IR call-edge contract for backend
// lowering.
type CallSitePlan struct {
	Kind   CallKind
	Layout CallLayout

	IR                  CallSiteIRPlan
	CallSiteIR          *Inst
	CalleeIR            *Func
	ArgumentsIR         []ValueID
	CapturesIR          []ValueID
	FunctionParameterIR *Value
}

// FunctionPlan binds one function's verified IR, effects, lifetime facts,
// calling convention, and resource budget.
type FunctionPlan struct {
	Function             *Func
	Entry                bool
	Effects              EffectSummary
	Escapes              EscapeSummary
	Proofs               []ProofWitness
	ABI                  CallLayout
	HasABI               bool
	CallSites            []CallSitePlan
	FunctionParameters   map[*Value]FunctionParameterPlan
	Ownership            any
	Arena                any
	Budget               FunctionBudget
	RequiredCapabilities []isa.Requirement
}

// LoopPlan records the termination proof shared by semantic validation
// and resource planners.
type LoopPlan struct {
	MaximumIterations int
	HasStaticMaximum  bool
}

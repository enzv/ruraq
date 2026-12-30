// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package mir

import (
	"cmp"
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"maps"
	"math"
	"reflect"
	"strings"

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
	ParamRoleCurrentTask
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

// BPFFlagXDPHasFrags is the BPF_F_XDP_HAS_FRAGS program load flag.
const BPFFlagXDPHasFrags uint32 = 1 << 5

// Contract exposes program contract metadata needed by semantic analysis
// and BPF lowering.
type Contract struct {
	ID                  int
	Kind                ebpf.ProgramType
	AttachType          ebpf.AttachType
	Name                string
	Context             string
	ContextClass        int
	ResultKind          types.BasicKind
	Returns             int
	ABI                 int
	TargetKind          int
	TargetName          string
	Section             string
	AttachTo            string
	Flags               uint32
	PreserveContext     bool
	Observes            bool
	ReturnsErrno        bool
	HasEntryABI         bool
	EntryABI            []types.BasicKind
	ABIPlan             *EntryABIPlan
	HasCurrentTaskParam bool
	CurrentTaskParam    int
	ContextFields       []ContextFieldRead
	VerdictType         string
	PriorVerdict        int // >= 0 when ABIPlan has an explicit PriorVerdict index, else -1
	VerdictABIMap       map[int64]int32
	Raw                 any
}

// IsRURAQType reports whether typ is the named type name declared in packagePath.
func IsRURAQType(typ types.Type, packagePath, name string) bool {
	if typ == nil {
		return false
	}
	named, ok := types.Unalias(typ).(*types.Named)
	return ok && named.Obj() != nil && named.Obj().Pkg() != nil &&
		named.Obj().Pkg().Path() == packagePath && named.Obj().Name() == name
}

// AcceptsResult reports whether result is an accepted return type for c.
func (c Contract) AcceptsResult(result types.Type, path string) bool {
	if c.ReturnsErrno {
		return result != nil && types.Identical(types.Unalias(result), types.Universe.Lookup("error").Type())
	}
	if c.VerdictType != "" {
		return IsRURAQType(result, path, c.VerdictType)
	}
	switch c.Returns {
	case ReturnFlowDissector:
		return types.Identical(result, types.Typ[types.Bool])
	case ReturnCgroupAllowDeny, ReturnCgroupEgress, ReturnCgroupBind:
		return types.Identical(result, types.Typ[types.Bool]) || IsRURAQType(result, path, "Verdict")
	case ReturnSocketVerdict:
		return types.Identical(result, types.Typ[types.Bool])
	case ReturnSocketFilter, ReturnStreamParser:
		return types.Identical(result, types.Typ[types.Int])
	}
	return types.Identical(result, types.Typ[c.ResultKind])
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
	Root     ValueID
	Region   RegionKind
	Start    int64
	End      int64
	TailTrim int64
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

// IntegerRange represents a closed 64-bit integer interval.
// The zero value has Valid == false (unknown/unset).
// Canonical representation:
//   - Valid && !Unsigned: signed int64 interval [Min, Max] (empty when Min > Max).
//   - Valid && Unsigned: unsigned uint64 interval [UMin, UMax] with UMin <= UMax and UMax > math.MaxInt64.
//
// Any non-negative non-empty interval with max <= math.MaxInt64 is canonicalized to Unsigned == false.
type IntegerRange struct {
	Min      int64
	Max      int64
	UMin     uint64
	UMax     uint64
	Unsigned bool
	Valid    bool
}

// IntRange constructs a valid signed 64-bit integer interval [lo, hi].
func IntRange(lo, hi int64) IntegerRange {
	if lo > hi {
		return EmptyRange()
	}
	return IntegerRange{Min: lo, Max: hi, Valid: true}
}

// UintRange constructs a valid unsigned 64-bit integer interval [lo, hi],
// canonicalized to signed int64 whenever hi <= math.MaxInt64.
func UintRange(lo, hi uint64) IntegerRange {
	if lo > hi {
		return EmptyRange()
	}
	if hi <= math.MaxInt64 {
		return IntegerRange{Min: int64(lo), Max: int64(hi), Valid: true}
	}
	return IntegerRange{UMin: lo, UMax: hi, Unsigned: true, Valid: true}
}

// ExactIntRange constructs a singleton interval [v, v].
func ExactIntRange(v int64) IntegerRange {
	return IntegerRange{Min: v, Max: v, Valid: true}
}

// ExactUintRange constructs a singleton interval [v, v].
func ExactUintRange(v uint64) IntegerRange {
	return UintRange(v, v)
}

// EmptyRange constructs a valid empty interval.
func EmptyRange() IntegerRange {
	return IntegerRange{Min: 1, Max: 0, Valid: true}
}

// ExactConstRange converts a go/constant integer value to a singleton IntegerRange.
func ExactConstRange(c constant.Value) (IntegerRange, bool) {
	if c == nil || c.Kind() != constant.Int {
		return IntegerRange{}, false
	}
	if v, ok := constant.Int64Val(c); ok {
		return ExactIntRange(v), true
	}
	if v, ok := constant.Uint64Val(c); ok {
		return ExactUintRange(v), true
	}
	return IntegerRange{}, false
}

// IsEmpty reports whether r is a valid empty interval.
func (r IntegerRange) IsEmpty() bool {
	if !r.Valid {
		return false
	}
	if r.Unsigned {
		return r.UMin > r.UMax
	}
	return r.Min > r.Max
}

// IsInt64 reports whether r is valid and both bounds fit in int64.
func (r IntegerRange) IsInt64() bool {
	return r.Valid && !r.Unsigned
}

// IsUint64 reports whether r is valid and both bounds fit in uint64.
func (r IntegerRange) IsUint64() bool {
	return r.Valid && (r.Unsigned || r.Min >= 0)
}

// IsNonNeg reports whether r is valid and its lower bound is >= 0.
func (r IntegerRange) IsNonNeg() bool {
	return r.Valid && (r.Unsigned || r.Min >= 0)
}

// IsZero reports whether r is the singleton [0, 0].
func (r IntegerRange) IsZero() bool {
	return r.Valid && !r.Unsigned && r.Min == 0 && r.Max == 0
}

// IsExact reports whether r is a singleton interval.
func (r IntegerRange) IsExact() bool {
	if !r.Valid {
		return false
	}
	if r.Unsigned {
		return r.UMin == r.UMax
	}
	return r.Min == r.Max
}

// ExactInt64 returns the singleton int64 value if r is an exact int64 range.
func (r IntegerRange) ExactInt64() (int64, bool) {
	if r.Valid && !r.Unsigned && r.Min == r.Max {
		return r.Min, true
	}
	return 0, false
}

// MinInt64 returns the lower bound as int64 if it fits.
func (r IntegerRange) MinInt64() (int64, bool) {
	if !r.Valid {
		return 0, false
	}
	if !r.Unsigned {
		return r.Min, true
	}
	if r.UMin <= math.MaxInt64 {
		return int64(r.UMin), true
	}
	return 0, false
}

// MaxInt64 returns the upper bound as int64 if it fits.
func (r IntegerRange) MaxInt64() (int64, bool) {
	if r.Valid && !r.Unsigned {
		return r.Max, true
	}
	return 0, false
}

// MinUint64 returns the lower bound as uint64 if it fits.
func (r IntegerRange) MinUint64() (uint64, bool) {
	if !r.Valid {
		return 0, false
	}
	if r.Unsigned {
		return r.UMin, true
	}
	if r.Min >= 0 {
		return uint64(r.Min), true
	}
	return 0, false
}

// MaxUint64 returns the upper bound as uint64 if it fits.
func (r IntegerRange) MaxUint64() (uint64, bool) {
	if !r.Valid {
		return 0, false
	}
	if r.Unsigned {
		return r.UMax, true
	}
	if r.Max >= 0 {
		return uint64(r.Max), true
	}
	return 0, false
}

// Equal reports whether r and other represent the same interval.
func (r IntegerRange) Equal(other IntegerRange) bool {
	if !r.Valid || !other.Valid {
		return !r.Valid && !other.Valid
	}
	if r.IsEmpty() && other.IsEmpty() {
		return true
	}
	return r == other
}

// String formats r as "[min, max]" or "unknown".
func (r IntegerRange) String() string {
	if !r.Valid {
		return "unknown"
	}
	if r.Unsigned {
		return fmt.Sprintf("[%d, %d]", r.UMin, r.UMax)
	}
	return fmt.Sprintf("[%d, %d]", r.Min, r.Max)
}

type rangeBound struct {
	s        int64
	u        uint64
	unsigned bool
}

func signedBound(v int64) rangeBound { return rangeBound{s: v} }

func unsignedBound(v uint64) rangeBound {
	if v <= math.MaxInt64 {
		return rangeBound{s: int64(v)}
	}
	return rangeBound{u: v, unsigned: true}
}

func (r IntegerRange) loBound() rangeBound {
	if r.Unsigned {
		return unsignedBound(r.UMin)
	}
	return signedBound(r.Min)
}

func (r IntegerRange) hiBound() rangeBound {
	if r.Unsigned {
		return unsignedBound(r.UMax)
	}
	return signedBound(r.Max)
}

func cmpBound(a, b rangeBound) int {
	if a.unsigned != b.unsigned {
		if a.unsigned {
			return 1
		}
		return -1
	}
	if a.unsigned {
		return cmp.Compare(a.u, b.u)
	}
	return cmp.Compare(a.s, b.s)
}

// CmpMaxToMin compares r.Max against other.Min as mathematical integers.
// Both r and other must be Valid.
func (r IntegerRange) CmpMaxToMin(other IntegerRange) int {
	return cmpBound(r.hiBound(), other.loBound())
}

// CmpMinToMax compares r.Min against other.Max as mathematical integers.
// Both r and other must be Valid.
func (r IntegerRange) CmpMinToMax(other IntegerRange) int {
	return cmpBound(r.loBound(), other.hiBound())
}

// CmpMin compares r.Min against other.Min as mathematical integers.
func (r IntegerRange) CmpMin(other IntegerRange) int {
	return cmpBound(r.loBound(), other.loBound())
}

// CmpMax compares r.Max against other.Max as mathematical integers.
func (r IntegerRange) CmpMax(other IntegerRange) int {
	return cmpBound(r.hiBound(), other.hiBound())
}

// MaxPlusLessEqual reports whether r is valid, fits in int64, and r.Max + delta <= limit without overflow.
func (r IntegerRange) MaxPlusLessEqual(delta, limit int64) bool {
	if !r.Valid || r.Unsigned {
		return false
	}
	sum, ok := addInt64Checked(r.Max, delta)
	return ok && sum <= limit
}

func addInt64Checked(a, b int64) (int64, bool) {
	sum := a + b
	if (b > 0 && sum < a) || (b < 0 && sum > a) {
		return 0, false
	}
	return sum, true
}

func subInt64Checked(a, b int64) (int64, bool) {
	diff := a - b
	if (b > 0 && diff > a) || (b < 0 && diff < a) {
		return 0, false
	}
	return diff, true
}

func mulInt64Checked(a, b int64) (int64, bool) {
	if a == 0 || b == 0 {
		return 0, true
	}
	if (a == math.MinInt64 && b == -1) || (b == math.MinInt64 && a == -1) {
		return 0, false
	}
	prod := a * b
	if prod/b != a {
		return 0, false
	}
	return prod, true
}

// AddExactOffset shifts an int64 IntegerRange by offset without overflow.
func AddExactOffset(value IntegerRange, offset int64) IntegerRange {
	if !value.Valid || value.Unsigned {
		return IntegerRange{}
	}
	lo, ok1 := addInt64Checked(value.Min, offset)
	hi, ok2 := addInt64Checked(value.Max, offset)
	if !ok1 || !ok2 {
		return IntegerRange{}
	}
	return IntRange(lo, hi)
}

// AddExactRanges adds two int64 IntegerRanges without overflow.
func AddExactRanges(left, right IntegerRange) IntegerRange {
	if !left.Valid || left.Unsigned || !right.Valid || right.Unsigned {
		return IntegerRange{}
	}
	lo, ok1 := addInt64Checked(left.Min, right.Min)
	hi, ok2 := addInt64Checked(left.Max, right.Max)
	if !ok1 || !ok2 {
		return IntegerRange{}
	}
	return IntRange(lo, hi)
}

// SubExactRanges computes [high.Min - low.Max, high.Max - low.Min] for int64 ranges without overflow.
func SubExactRanges(high, low IntegerRange) IntegerRange {
	if !high.Valid || high.Unsigned || !low.Valid || low.Unsigned {
		return IntegerRange{}
	}
	lo, ok1 := subInt64Checked(high.Min, low.Max)
	hi, ok2 := subInt64Checked(high.Max, low.Min)
	if !ok1 || !ok2 {
		return IntegerRange{}
	}
	return IntRange(lo, hi)
}

// MultiplyRange scales an int64 IntegerRange by factor without overflow.
func MultiplyRange(value IntegerRange, factor int64) IntegerRange {
	if !value.Valid || value.Unsigned {
		return IntegerRange{}
	}
	lo, ok1 := mulInt64Checked(value.Min, factor)
	hi, ok2 := mulInt64Checked(value.Max, factor)
	if !ok1 || !ok2 {
		return IntegerRange{}
	}
	return IntRange(min(lo, hi), max(lo, hi))
}

// IntersectRange returns the intersection of two valid IntegerRanges.
func IntersectRange(left, right IntegerRange) IntegerRange {
	if !left.Valid || !right.Valid {
		return IntegerRange{}
	}
	lo := left.loBound()
	if cmpBound(right.loBound(), lo) > 0 {
		lo = right.loBound()
	}
	hi := left.hiBound()
	if cmpBound(right.hiBound(), hi) < 0 {
		hi = right.hiBound()
	}
	if cmpBound(lo, hi) > 0 {
		return EmptyRange()
	}
	if !hi.unsigned {
		return IntRange(lo.s, hi.s)
	}
	var uLo uint64
	if lo.unsigned {
		uLo = lo.u
	} else {
		uLo = uint64(lo.s)
	}
	return UintRange(uLo, hi.u)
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

// HalvingLoopGuard records a verifier-visible trip-count guard for a proven
// halving, doubling, or Kernighan bit-clear loop (at most 64 iterations).
type HalvingLoopGuard struct {
	Preheader *Block
	ExitBlock *Block
	MaxTrips  int32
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
	FunctionParameterIR     map[*Value]FunctionParameterPlan
	IrFunction              *Func
	InterfaceParamTypesIR   map[*Value]types.Type
	ParameterStringBoundsIR map[ValueID]int64
	DeferLoopPlansIR        map[*Inst]RepeatedDeferPlan
	HalvingLoopGuardsIR     map[*Block]HalvingLoopGuard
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
		return ExactIntRange(0)
	}
	value := function.Value(id)
	if value == nil {
		return IntegerRange{}
	}
	if value.IsConst() && value.Const != nil && value.Const.Kind() == constant.Int {
		if r, ok := ExactConstRange(value.Const); ok {
			return r
		}
	}
	if known, ok := state.Ranges[id]; ok {
		if !known.Valid {
			return IntegerRange{}
		}
		return known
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
		return IntRange(0, 1)
	}
	width := planScalarWidth(basic)
	if basic.Info()&types.IsUnsigned == 0 && basic.Info()&types.IsInteger != 0 {
		if width >= 64 {
			return IntRange(math.MinInt64, math.MaxInt64)
		}
		hi := int64(1)<<(width-1) - 1
		return IntRange(-hi-1, hi)
	}
	if width >= 64 {
		return UintRange(0, math.MaxUint64)
	}
	return UintRange(0, (uint64(1)<<width)-1)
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
		!pointer.Offset.IsNonNeg() || pointer.Extent < accessSize ||
		pointer.AllocationExtent <= 0 || accessSize <= 0 {
		return false
	}
	return pointer.Offset.MaxPlusLessEqual(accessSize, pointer.AllocationExtent)
}

// HasGlobalPointerIR reports whether value is proven to point into a valid global data object.
func (analysis *FunctionAnalysis) HasGlobalPointerIR(value *Value, instruction *Inst, accessSize int64) bool {
	pointer, ok := analysis.PointerAtIR(value, instruction)
	if !ok || pointer.Kind != PointerGlobalData || pointer.Global == nil || !pointer.Offset.IsNonNeg() ||
		pointer.Extent < accessSize || pointer.AllocationExtent <= 0 || accessSize <= 0 {
		return false
	}
	return pointer.Offset.MaxPlusLessEqual(accessSize, pointer.AllocationExtent)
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
		pointer.Extent < accessSize || !pointer.Offset.IsNonNeg() ||
		pointer.AllocationExtent < accessSize || !pointer.Offset.MaxPlusLessEqual(accessSize, pointer.AllocationExtent) {
		return false
	}
	state := analysis.StateBeforeIR[instruction]
	if !state.NonNil[value.ID] && (pointer.Origin == NoValue || !state.NonNil[pointer.Origin]) {
		return false
	}
	return true
}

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
	AcquireKfunc string
	ReleaseKfunc string
	Slot         KptrSlotTarget
	PtrExtractIR *Inst
	ErrExtractIR *Inst
	InputNil     bool
	AutoRelease  bool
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
	ModuleIR            *Module
	SourcePath          string
	ByGlobal            map[*types.Var]*ChannelResource
	ByLocalIR           map[*Inst]*LocalChannelResource
	SelectsIR           map[*Inst]ChannelSelect
	RangeReceivesIR     map[*Inst]ChannelResolution
	UserRingBufRangesIR map[*Inst]string
	ReadySendsIR        map[*Inst]ChannelResolution
	PanicSendsIR        map[*Inst]ChannelResolution
	ReadyReceivesIR     map[*Inst]ChannelResolution
	LengthsIR           map[*Inst]ChannelResolution
	CloseOpsIR          map[*Inst]ChannelResolution
	ClosedReceivesIR    map[*Inst]ChannelResolution
	Decls               map[*types.Var]ChannelDeclaration
	Mutations           map[*types.Var]ChannelMutation
	IndexedPackages     map[*types.Package]bool
	Sources             map[*types.Package]*SourcePackage
	FunctionsIR         []*Func
	Resolving           map[*types.Var]bool
	Resolved            map[*types.Var]ChannelResolution
	ResolutionErrors    map[*types.Var]error
	UsedNames           map[string]*types.Var
	DiagnosticMap       *MapResource
	DiagnosticIDsIR     map[*Inst]uint32
	DiagnosticSites     map[uint32]string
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
	MapName       string
	ValueSize     int
	BarrierOffset int
	Allocations   map[*Inst]ScratchpadLocal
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
	Facts                *Facts
}

// LoopPlan records the termination proof shared by semantic validation
// and resource planners.
type LoopPlan struct {
	MaximumIterations int
	HasStaticMaximum  bool
}

// ValuePage holds 64 abstract values for copy-on-write flow-state paging.
type ValuePage [64]isa.Val

// ValFlowState tracks per-value abstract state using copy-on-write 64-entry pages.
type ValFlowState struct {
	Pages        []*ValuePage
	SharedMask   uint64
	PktValidated int32
	ActiveRes    uint64
	HeldLocks    uint8
}

// Clone returns a copy-on-write snapshot of s sharing all allocated pages.
func (s *ValFlowState) Clone() ValFlowState {
	if s == nil {
		return ValFlowState{}
	}
	var mask uint64
	for i, p := range s.Pages {
		if p != nil && i < 64 {
			mask |= 1 << uint(i)
		}
	}
	s.SharedMask |= mask
	pages := make([]*ValuePage, len(s.Pages))
	copy(pages, s.Pages)
	return ValFlowState{
		Pages:        pages,
		SharedMask:   s.SharedMask,
		PktValidated: s.PktValidated,
		ActiveRes:    s.ActiveRes,
		HeldLocks:    s.HeldLocks,
	}
}

// Get returns the abstract value for id, or the zero isa.Val if unset.
func (s *ValFlowState) Get(id ValueID) isa.Val {
	if s == nil || id == NoValue {
		return isa.Val{}
	}
	p, off := int(id>>6), int(id&63)
	if p >= len(s.Pages) || s.Pages[p] == nil {
		return isa.Val{}
	}
	return s.Pages[p][off]
}

// Set updates the abstract value for id, copying the page on write if shared.
func (s *ValFlowState) Set(id ValueID, v isa.Val) {
	if s == nil || id == NoValue {
		return
	}
	p, off := int(id>>6), int(id&63)
	if p < len(s.Pages) && s.Pages[p] != nil && s.Pages[p][off] == v {
		return
	}
	if p >= len(s.Pages) {
		if v == (isa.Val{}) {
			return
		}
		grown := make([]*ValuePage, p+1)
		copy(grown, s.Pages)
		s.Pages = grown
	}
	page := s.Pages[p]
	if page == nil {
		if v == (isa.Val{}) {
			return
		}
		page = new(ValuePage)
		s.Pages[p] = page
	} else if p >= 64 || s.SharedMask&(1<<uint(p)) != 0 {
		cp := *page
		page = &cp
		s.Pages[p] = page
		if p < 64 {
			s.SharedMask &^= 1 << uint(p)
		}
	}
	page[off] = v
}

// Join merges other into s in place (widening when widen is true) and reports
// whether s changed. Identical COW pages are skipped in O(1).
func (s *ValFlowState) Join(other *ValFlowState, widen bool) bool {
	if s == nil || other == nil {
		return false
	}
	var changed bool
	n := len(other.Pages)
	if len(s.Pages) < n {
		grown := make([]*ValuePage, n)
		copy(grown, s.Pages)
		s.Pages = grown
	}
	for p := range n {
		op := other.Pages[p]
		sp := s.Pages[p]
		if sp == op || op == nil {
			continue
		}
		if sp == nil {
			var nonZero bool
			for i := range op {
				if op[i] != (isa.Val{}) {
					nonZero = true
					break
				}
			}
			if !nonZero {
				continue
			}
			s.Pages[p] = op
			if p < 64 {
				bit := uint64(1) << uint(p)
				s.SharedMask |= bit
				other.SharedMask |= bit
			}
			changed = true
			continue
		}
		for i := range 64 {
			joined, ch := sp[i].Join(op[i], widen)
			if !ch {
				continue
			}
			if p >= 64 || s.SharedMask&(1<<uint(p)) != 0 {
				cp := *sp
				sp = &cp
				s.Pages[p] = sp
				if p < 64 {
					s.SharedMask &^= 1 << uint(p)
				}
			}
			sp[i] = joined
			changed = true
		}
	}
	if other.PktValidated < s.PktValidated {
		s.PktValidated = other.PktValidated
		changed = true
	}
	if next := s.ActiveRes | other.ActiveRes; next != s.ActiveRes {
		s.ActiveRes = next
		changed = true
	}
	if next := s.HeldLocks | other.HeldLocks; next != s.HeldLocks {
		s.HeldLocks = next
		changed = true
	}
	return changed
}

// UnwindKind classifies a deferred cleanup action active at a program point.
type UnwindKind uint8

const (
	UnwindDefer UnwindKind = iota + 1
	UnwindUnlock
	UnwindRelease
)

// UnwindAction records one active cleanup action (defer, lock release, or drop).
type UnwindAction struct {
	Kind   UnwindKind
	Inst   *Inst
	Target ValueID
}

// MapOpPlan records the resolved map resource and contract for one map call.
type MapOpPlan struct {
	Resource *MapResource
	Contract MapOperationContract
	Global   *Global
}

// Facts holds dense O(1) analysis facts indexed by ValueID or Inst.Idx.
type Facts struct {
	Values             []isa.Val
	MapGlobals         []*Global
	NonEscaping        []bool
	BeforePkt          []int32
	StringCopyElidable []bool
	ActiveUnwind       [][]UnwindAction
	Loops              map[*Block]*LoopPlan
	MapOps             map[*Inst]*MapOpPlan
}

// NewFacts allocates dense fact tables sized for fn.
func NewFacts(fn *Func) *Facts {
	var nVal, nInst int
	if fn != nil {
		nVal = int(fn.MaxValueID()) + 1
		nInst = fn.IndexInsts()
	}
	return &Facts{
		Values:             make([]isa.Val, nVal),
		MapGlobals:         make([]*Global, nVal),
		NonEscaping:        make([]bool, nVal),
		BeforePkt:          make([]int32, nInst),
		StringCopyElidable: make([]bool, nVal),
		ActiveUnwind:       make([][]UnwindAction, nInst),
		Loops:              make(map[*Block]*LoopPlan),
		MapOps:             make(map[*Inst]*MapOpPlan),
	}
}

// LargeLocalStackThreshold is the byte size above which a non-escaping local
// allocation is classified as scratchpad storage rather than stack storage.
const LargeLocalStackThreshold = isa.MaxStackBytes

// RegionKind identifies a storage lifetime or kernel-owned storage class.
type RegionKind uint8

const (
	RegionUnknown RegionKind = iota
	RegionStack
	RegionBorrowed
	RegionCaptured
	RegionGlobal
	RegionMapValue
	RegionLocalMap
	RegionChannel
	RegionSliceBacking
	RegionRegister
	RegionRodata
	RegionGlobalData
	RegionGlobalBSS
	RegionPacket
	RegionScratchpad
	RegionPacketRO
	RegionPacketRW
	RegionContext
	RegionOwnedObject
	RegionArena
	RegionKernel
)

// MemoryLifetimeKind identifies how long storage can remain valid. It is
// compiler metadata; it is never materialized as a runtime tag.
type MemoryLifetimeKind uint8

const (
	LifetimeUnknown MemoryLifetimeKind = iota
	LifetimeInstruction
	LifetimeFunction
	LifetimeBorrowed
	LifetimeCapture
	LifetimeProgram
	LifetimeMapValue
	LifetimeCallback
	LifetimeOwnedObject
)

// MemoryAccessMode classifies whether a memory access reads or writes storage.
type MemoryAccessMode uint8

const (
	MemoryRead MemoryAccessMode = iota + 1
	MemoryWrite
)

// MemoryOwner identifies the declaration or IR value that owns a memory region.
type MemoryOwner interface {
	Name() string
	Pos() token.Pos
	String() string
}

// IRMemoryOwner keeps region identity in the sealed module without retaining
// a frontend value as an owner key.
type IRMemoryOwner struct {
	Function *Func
	ID       ValueID
}

func (owner IRMemoryOwner) Name() string { return owner.String() }

func (owner IRMemoryOwner) Pos() token.Pos {
	if owner.Function == nil {
		return token.NoPos
	}
	value := owner.Function.Value(owner.ID)
	if value == nil {
		return owner.Function.Pos
	}
	return value.Pos
}

func (owner IRMemoryOwner) String() string {
	if owner.Function == nil {
		return "<unknown>"
	}
	value := owner.Function.Value(owner.ID)
	if value == nil {
		return owner.Function.QualifiedName()
	}
	return owner.Function.QualifiedName() + ":" + value.String()
}

// MemoryLifetime records the owner whose lifetime bounds a memory reference.
type MemoryLifetime struct {
	Kind       MemoryLifetimeKind
	Owner      any
	Function   *Func
	OwnerID    ValueID
	FunctionIR *Func
}

// MemoryRegion is one possible backing object for a memory reference.
type MemoryRegion struct {
	Kind           RegionKind
	Owner          MemoryOwner
	Global         *Global
	Function       *Func
	OwnerID        ValueID
	GlobalIR       *Global
	FunctionIR     *Func
	ParameterIndex int
	CaptureIndex   int
	Kernel         *obj.KernelProjection
	Trusted        bool
}

// MemoryAccessRange describes a byte interval relative to one region. ToEnd
// represents a slice access whose upper bound is the slice's runtime length.
// An unknown start or extent must be treated conservatively by consumers.
type MemoryAccessRange struct {
	Offset      int64
	Size        int64
	OffsetKnown bool
	SizeKnown   bool
	ToEnd       bool
	Align       uint8
}

// MemoryRef describes a typed access that may refer to one or more regions.
// An empty region set or Unknown=true means the analysis must assume aliases.
type MemoryRef struct {
	Origin       any
	OriginID     ValueID
	FunctionIR   *Func
	Regions      []MemoryRegion
	PointerClass isa.VerifierPointerClass
	Type         types.Type
	ValueType    types.Type
	Size         int64
	Range        MemoryAccessRange
	Alignment    int64
	Lifetime     MemoryLifetime
	Mutable      bool
	Nullable     bool
	Unknown      bool
}

// MemoryAccess ties one effect to a concrete region and byte interval.
type MemoryAccess struct {
	Region MemoryRegion
	Range  MemoryAccessRange
}

// MemRegion classifies the 8-region memory provenance lattice used across
// unsafe pointer/slice operations, Store, copy, clear, and subtle.XORBytes.
type MemRegion uint8

const (
	MemUnknown MemRegion = iota
	MemNull
	MemPacket
	MemRodata
	MemData
	MemMapVal
	MemStack
	MemScratch
)

// MemProvenance tracks the backing region, proven byte-offset bounds, total
// backing extent, and read-only status for a pointer, slice, or string value.
type MemProvenance struct {
	Region    MemRegion
	AllocID   int
	MinOff    int64
	MaxOff    int64
	MaxExtent int64
	ReadOnly  bool
}

// CanWriteProvenance reports whether writing width bytes at p is proven
// within bounds of a mutable backing region.
func CanWriteProvenance(p MemProvenance, width int64) bool {
	if p.ReadOnly || width < 0 || p.MinOff < 0 {
		return false
	}
	switch p.Region {
	case MemStack, MemScratch, MemData, MemMapVal:
		return p.MaxExtent > 0 && p.MaxOff+width <= p.MaxExtent
	default:
		return false
	}
}

// CanReadProvenance reports whether reading width bytes at p is proven
// within bounds of a readable backing region.
func CanReadProvenance(p MemProvenance, width int64) bool {
	if width < 0 || p.MinOff < 0 {
		return false
	}
	switch p.Region {
	case MemPacket:
		return true
	case MemStack, MemScratch, MemData, MemRodata, MemMapVal:
		return p.MaxExtent > 0 && p.MaxOff+width <= p.MaxExtent
	default:
		return false
	}
}

// RegionResolver maps function-local MIR values to storage identities. It
// preserves pointer classes through pointer-preserving operations and refuses
// to infer pointer provenance through integer conversions.
type RegionResolver struct {
	Module *Module
	Sizes  types.Sizes
}

// Reference resolves the backing memory regions and range metadata for value in fn.
func (resolver RegionResolver) Reference(function *Func, value ValueID) MemoryRef {
	unk := MemoryRef{Unknown: true, PointerClass: isa.VerifierUnknownPointer}
	if function == nil || value == NoValue {
		return unk
	}
	if function.Value(value) == nil {
		return MemoryRef{OriginID: value, FunctionIR: function, Unknown: true, PointerClass: isa.VerifierUnknownPointer}
	}
	return EvalValue(function, value, unk, func(v *Value, rec func(ValueID) MemoryRef) MemoryRef {
		return resolver.computeReference(function, v, rec)
	})
}

func isSizedTypeForSizeof(typ types.Type) bool {
	if typ == nil || TypeContainsTypeParam(typ, make(map[types.Type]bool)) {
		return false
	}
	switch u := types.Unalias(typ).Underlying().(type) {
	case *types.Basic:
		return u.Info()&types.IsUntyped == 0 && u.Kind() != types.Invalid
	case *types.Tuple:
		return false
	default:
		return true
	}
}

// IsMapPointerValueGlobal reports whether global is a package-level map whose
// element type is a non-map pointer (native BPF map returning a map value pointer).
func IsMapPointerValueGlobal(global *Global) bool {
	if global == nil || global.Object == nil {
		return false
	}
	m, ok := types.Unalias(global.Object.Type()).(*types.Map)
	if !ok {
		return false
	}
	if _, isInner := types.Unalias(m.Elem()).(*types.Map); isInner {
		return false
	}
	_, isPtr := types.Unalias(m.Elem()).(*types.Pointer)
	return isPtr
}

func (resolver RegionResolver) computeReference(function *Func, value *Value, rec func(ValueID) MemoryRef) MemoryRef {
	id := value.ID
	valueType := types.Unalias(value.Type)
	ref := MemoryRef{
		Origin: value, OriginID: id, FunctionIR: function,
		Type: MemoryElementType(valueType), ValueType: valueType,
	}
	if resolver.Sizes != nil && isSizedTypeForSizeof(ref.Type) {
		ref.Size = resolver.Sizes.Sizeof(ref.Type)
	}

	var regions []MemoryRegion
	var instruction *Inst
	if value.Kind == ValInstr {
		instruction = value.Def
	}
	switch {
	case value.Kind == ValGlobal:
		regions = []MemoryRegion{{
			Kind: RegionGlobal, Owner: IRMemoryOwner{Function: function, ID: value.ID}, Global: value.Global,
			OwnerID: value.ID, GlobalIR: value.Global, Function: function, FunctionIR: function,
		}}
		ref.Range = MemoryAccessRange{OffsetKnown: true, Size: ref.Size, SizeKnown: ref.Size >= 0}
	case value.Kind == ValParam:
		regions = []MemoryRegion{{
			Kind: RegionBorrowed, Owner: IRMemoryOwner{Function: function, ID: value.ID}, OwnerID: value.ID,
			Function: function, FunctionIR: function, ParameterIndex: value.Index,
		}}
		ref.Range = referenceRange(value.Type, ref.Size)
	case value.Kind == ValFreeVar:
		regions = []MemoryRegion{{
			Kind: RegionCaptured, Owner: IRMemoryOwner{Function: function, ID: value.ID}, OwnerID: value.ID,
			Function: function, FunctionIR: function, CaptureIndex: value.Index,
		}}
		ref.Range = referenceRange(value.Type, ref.Size)
	case instruction != nil && instruction.Operation == OpLookup:
		if len(instruction.Args) != 0 {
			if global := GlobalFromValue(function, instruction.Args[0], nil); IsMapPointerValueGlobal(global) {
				regions = []MemoryRegion{{
					Kind: RegionMapValue, Owner: IRMemoryOwner{Function: function, ID: instruction.Args[0]}, Global: global, GlobalIR: global,
					Function: function, FunctionIR: function,
				}}
			}
		}
	case instruction != nil && instruction.Operation == OpAlloc:
		kind := RegionStack
		if pointer, ok := valueType.Underlying().(*types.Pointer); ok && resolver.Sizes != nil &&
			resolver.Sizes.Sizeof(pointer.Elem()) > LargeLocalStackThreshold {
			kind = RegionScratchpad
		}
		regions = []MemoryRegion{irMemoryRegion(function, value, kind)}
		ref.Range = MemoryAccessRange{OffsetKnown: true, Size: ref.Size, SizeKnown: ref.Size >= 0}
	case instruction != nil && instruction.Operation == OpMakeSlice:
		regions = []MemoryRegion{irMemoryRegion(function, value, RegionSliceBacking)}
		ref.Range = MemoryAccessRange{OffsetKnown: true, ToEnd: true}
	case instruction != nil && instruction.Operation == OpMakeMap:
		regions = []MemoryRegion{irMemoryRegion(function, value, RegionLocalMap)}
	case instruction != nil && instruction.Operation == OpMakeChan:
		regions = []MemoryRegion{irMemoryRegion(function, value, RegionChannel)}
	case instruction != nil && instruction.Operation == OpPhi:
		firstRange := true
		for _, edge := range instruction.PhiEdges {
			edgeRef := rec(edge.Value)
			regions = append(regions, edgeRef.Regions...)
			if firstRange {
				ref.Range = edgeRef.Range
				firstRange = false
			} else if edgeRef.Range != ref.Range {
				ref.Range = MemoryAccessRange{}
			}
		}
	case instruction != nil && instruction.Operation == OpFieldAddr:
		base := rec(firstArg(instruction))
		regions = base.Regions
		if len(regions) == 0 || regions[0].Kernel == nil {
			ref.Range = resolver.fieldRange(function, instruction, base.Range)
		}
	case instruction != nil && instruction.Operation == OpIndexAddr:
		base := rec(firstArg(instruction))
		regions = base.Regions
		ref.Range = resolver.indexRange(function, instruction, base.Range)
	case instruction != nil && instruction.Operation == OpSlice:
		base := rec(firstArg(instruction))
		regions = base.Regions
		ref.Range = resolver.sliceRange(function, instruction, base.Range)
	case instruction != nil && instruction.Operation == OpChangeType:
		if source := function.Value(firstArg(instruction)); source != nil && PreservesMemoryRepresentation(source.Type, value.Type) {
			base := rec(source.ID)
			regions, ref.Range = base.Regions, base.Range
		}
	case instruction != nil && (instruction.Operation == OpConvert || instruction.Operation == OpMultiConvert):
		if source := function.Value(firstArg(instruction)); source != nil &&
			(PreservesMemoryRepresentation(source.Type, value.Type) || IsUnsafePointerConversion(source.Type, value.Type)) {
			base := rec(source.ID)
			regions, ref.Range = base.Regions, base.Range
		}
	case instruction != nil && instruction.Operation == OpCall:
		regions = resolver.callResultRegions(function, instruction, rec)
		if IsUnsafeSliceDataCall(instruction.Call) {
			ref.Range = MemoryAccessRange{}
		} else if IsUnsafeBuiltinCall(instruction.Call, "Add") {
			ref.Range = MemoryAccessRange{}
		} else if _, isSlice := valueType.Underlying().(*types.Slice); isSlice {
			ref.Range = MemoryAccessRange{OffsetKnown: len(regions) != 0, ToEnd: len(regions) != 0}
		} else {
			ref.Range = MemoryAccessRange{OffsetKnown: len(regions) != 0, Size: ref.Size, SizeKnown: len(regions) != 0 && ref.Size >= 0}
		}
	}

	ref.Regions = UniqueMemoryRegions(regions)
	ref.Unknown = len(ref.Regions) == 0
	ref.PointerClass = PointerClassForRegions(ref.Regions, value.Type)
	ref.Alignment = resolver.referenceAlignment(ref)
	ref.Lifetime = LifetimeForRegions(function, ref.Regions)
	ref.Mutable = MemoryRegionsMutable(ref.Regions)
	ref.Nullable = ValueMayBeNil(value)
	if instruction != nil && instruction.Operation == OpCall && len(ref.Regions) == 1 &&
		ref.Regions[0].Kind == RegionKernel && ref.Regions[0].OwnerID == value.ID {
		ref.Range = MemoryAccessRange{}
		ref.Nullable = false
	}
	return ref
}

// PopulateMemoryRefs resolves memory read/write annotations for every
// instruction in function and records the corresponding proof witnesses on module.
func PopulateMemoryRefs(module *Module, function *Func) {
	sizes := types.Sizes(nil)
	if function.Source != nil {
		sizes = function.Source.TypesSizes
	}
	resolver := RegionResolver{Module: module, Sizes: sizes}
	for _, block := range function.Blocks {
		for _, instruction := range block.Instructions {
			instruction.Reads = nil
			instruction.Writes = nil
			reads, writes := InstructionMemoryOperands(instruction)
			for _, value := range reads {
				ref := resolver.Reference(function, value)
				instruction.Reads = append(instruction.Reads, ref)
				AppendMemoryRefProofs(module, function, instruction, ref, MemoryRead)
			}
			for _, value := range writes {
				ref := resolver.Reference(function, value)
				instruction.Writes = append(instruction.Writes, ref)
				AppendMemoryRefProofs(module, function, instruction, ref, MemoryWrite)
			}
		}
	}
}

// InstructionMemoryOperands returns the ValueIDs read from and written to by instruction.
func InstructionMemoryOperands(instruction *Inst) (reads, writes []ValueID) {
	if instruction == nil {
		return nil, nil
	}
	switch instruction.Operation {
	case OpStore:
		if len(instruction.Args) > 0 {
			writes = append(writes, instruction.Args[0])
		}
	case OpUnOp:
		if len(instruction.Args) > 0 {
			switch instruction.Token {
			case token.MUL:
				reads = append(reads, instruction.Args[0])
			case token.ARROW:
				writes = append(writes, instruction.Args[0])
			}
		}
	case OpField, OpIndex, OpLookup:
		if len(instruction.Args) > 0 {
			reads = append(reads, instruction.Args[0])
		}
	case OpMapUpdate:
		if len(instruction.Args) > 0 {
			writes = append(writes, instruction.Args[0])
		}
	case OpSend:
		if len(instruction.Args) > 0 {
			reads = append(reads, instruction.Args[0])
			writes = append(writes, instruction.Args[0])
		}
	case OpSelect:
		if instruction.Select != nil {
			for _, state := range instruction.Select.States {
				reads = append(reads, state.Chan)
				writes = append(writes, state.Chan)
			}
		}
	}
	return reads, writes
}

func irMemoryRegion(function *Func, value *Value, kind RegionKind) MemoryRegion {
	if function == nil || value == nil {
		return MemoryRegion{Kind: kind}
	}
	return MemoryRegion{
		Kind: kind, Owner: IRMemoryOwner{Function: function, ID: value.ID}, OwnerID: value.ID,
		Function: function, FunctionIR: function,
	}
}

func firstArg(instruction *Inst) ValueID {
	if instruction == nil || len(instruction.Args) == 0 {
		return NoValue
	}
	return instruction.Args[0]
}

func stripTypeArgSuffix(name string) string {
	if bracket := strings.IndexByte(name, '['); bracket >= 0 {
		return name[:bracket]
	}
	return name
}

func (resolver RegionResolver) callResultRegions(function *Func, instruction *Inst, rec func(ValueID) MemoryRef) []MemoryRegion {
	call := instruction.Call
	if call == nil {
		return nil
	}
	pkgPath := ""
	if resolver.Module != nil {
		pkgPath = resolver.Module.SourcePackagePath
	}
	callee := ExternalFunctionForCall(call)
	if isPacketBytesExternal(callee, pkgPath) && len(call.Args) != 0 {
		argument := function.Value(call.Args[0])
		if argument != nil {
			region := irMemoryRegion(function, function.Value(instruction.ID), PacketRegion(argument.Type, pkgPath))
			return []MemoryRegion{region}
		}
	}
	if call.Builtin != "" {
		switch call.Builtin {
		case "SliceData":
			if len(call.Args) == 1 {
				return rec(call.Args[0]).Regions
			}
		case "Add":
			if len(call.Args) == 2 {
				return rec(call.Args[0]).Regions
			}
		case "Slice":
			if len(call.Args) == 2 {
				return rec(call.Args[0]).Regions
			}
		case "append":
			if len(call.Args) != 0 {
				return rec(call.Args[0]).Regions
			}
		}
	}
	if callee == nil {
		return nil
	}
	callValue := function.Value(instruction.ID)
	regionForCall := func(kind RegionKind) MemoryRegion {
		return irMemoryRegion(function, callValue, kind)
	}
	if projection, trusted, ok := kernelProjectionCallResult(callee, pkgPath); ok {
		region := regionForCall(RegionKernel)
		region.Kernel, region.Trusted = projection, trusted
		return []MemoryRegion{region}
	}
	if isTaskAcquireCall(callee, pkgPath) {
		region := regionForCall(RegionOwnedObject)
		region.Kernel, region.Trusted = &obj.TaskProjection, true
		return []MemoryRegion{region}
	}
	if IsUnsafeSliceDataCall(call) && len(call.Args) == 1 {
		return rec(call.Args[0]).Regions
	}
	if IsUnsafeSliceCall(call) && len(call.Args) == 2 {
		return rec(call.Args[0]).Regions
	}
	baseName := stripTypeArgSuffix(callee.Name)
	if baseName == "NewObject" && callee.PkgPath == pkgPath && callee.Signature != nil && callee.Signature.Recv() == nil {
		return []MemoryRegion{regionForCall(RegionOwnedObject)}
	}
	if isArenaAllocCall(callee, pkgPath) {
		return []MemoryRegion{regionForCall(RegionArena)}
	}
	return nil
}

func kernelProjectionCallResult(function *ExternalFunc, packagePath string) (*obj.KernelProjection, bool, bool) {
	if function == nil || function.Signature == nil || function.PkgPath != packagePath ||
		function.Signature.Params().Len() != 0 || function.Signature.Results().Len() != 1 {
		return nil, false, false
	}
	result := function.Signature.Results().At(0).Type()
	receiver := function.Signature.Recv()
	switch {
	case function.Name == "Registers" && receiver != nil &&
		(obj.TaskProjection.Identifies(receiver.Type(), packagePath) ||
			IsContextType(receiver.Type(), packagePath, "Probe") ||
			IsContextType(receiver.Type(), packagePath, "RetProbe")) &&
		obj.RegistersProjection.Identifies(result, packagePath):
		return &obj.RegistersProjection, true, true
	default:
		return nil, false, false
	}
}

func isTaskAcquireCall(function *ExternalFunc, packagePath string) bool {
	if function == nil || function.Name == "" || function.PkgPath != packagePath || function.Signature == nil ||
		function.Signature.Recv() == nil || !obj.TaskProjection.Identifies(function.Signature.Recv().Type(), packagePath) ||
		function.Signature.Params().Len() != 0 {
		return false
	}
	results := function.Signature.Results()
	return stripTypeArgSuffix(function.Name) == "Acquire" && results.Len() == 1 && obj.TaskProjection.Identifies(results.At(0).Type(), packagePath)
}

func isArenaAllocCall(function *ExternalFunc, packagePath string) bool {
	if function == nil || function.PkgPath != packagePath || function.Signature == nil || function.Signature.Recv() == nil {
		return false
	}
	name := stripTypeArgSuffix(function.Name)
	if name != "Alloc" {
		return false
	}
	typ := types.Unalias(function.Signature.Recv().Type())
	if ptr, ok := typ.(*types.Pointer); ok {
		typ = types.Unalias(ptr.Elem())
	}
	named, ok := typ.(*types.Named)
	return ok && named.Obj() != nil && named.Obj().Pkg() != nil &&
		named.Obj().Pkg().Path() == packagePath && named.Obj().Name() == "Arena"
}

// ExternalFunctionForCall returns the ExternalFunc descriptor for a static call.
func ExternalFunctionForCall(call *CallCommon) *ExternalFunc {
	if call == nil {
		return nil
	}
	if call.StaticExt != nil {
		return call.StaticExt
	}
	if function := call.StaticCallee; function != nil {
		return &ExternalFunc{
			PkgPath: function.PkgPath, Name: function.Name, RelName: function.RelName,
			Signature: function.Signature, Object: function.Object, Origin: function.OriginExt,
			TypeArgs: function.TypeArgs, TypeParams: function.TypeParams, Synthetic: function.Synthetic,
		}
	}
	return nil
}

func isPacketBytesExternal(function *ExternalFunc, packagePath string) bool {
	if function == nil || function.Name != "Bytes" || function.PkgPath != packagePath || function.Signature == nil || function.Signature.Recv() == nil {
		return false
	}
	return PacketRegion(function.Signature.Recv().Type(), packagePath) != RegionUnknown
}

// GlobalFromValue traces value through representation-preserving conversions
// and pointer dereferences to a package-level Global, if any.
func GlobalFromValue(function *Func, id ValueID, seen map[ValueID]bool) *Global {
	return EvalValue(function, id, (*Global)(nil), func(v *Value, rec func(ValueID) *Global) *Global {
		if seen != nil && seen[v.ID] {
			return nil
		}
		if v.Kind == ValGlobal {
			return v.Global
		}
		if v.Kind != ValInstr || v.Def == nil {
			return nil
		}
		switch v.Def.Operation {
		case OpChangeType, OpConvert, OpMultiConvert:
			return rec(firstArg(v.Def))
		case OpUnOp:
			if v.Def.Token == token.MUL {
				return rec(firstArg(v.Def))
			}
		}
		return nil
	})
}

// IsUnsafeBuiltinCall reports whether call invokes the named unsafe builtin.
func IsUnsafeBuiltinCall(call *CallCommon, name string) bool {
	return call != nil && call.Builtin == name
}

// IsUnsafeSliceDataCall reports whether call invokes unsafe.SliceData.
func IsUnsafeSliceDataCall(call *CallCommon) bool {
	if call == nil {
		return false
	}
	if IsUnsafeBuiltinCall(call, "SliceData") {
		return true
	}
	return IsUnsafeExternalCall(call.StaticExt, "SliceData") || IsUnsafeExternalCall(ExternalFunctionForCall(call), "SliceData")
}

// IsUnsafeSliceCall reports whether call invokes unsafe.Slice.
func IsUnsafeSliceCall(call *CallCommon) bool {
	if call == nil {
		return false
	}
	if IsUnsafeBuiltinCall(call, "Slice") {
		return true
	}
	return IsUnsafeExternalCall(call.StaticExt, "Slice") || IsUnsafeExternalCall(ExternalFunctionForCall(call), "Slice")
}

// IsUnsafeExternalCall reports whether function is unsafe.<name>.
func IsUnsafeExternalCall(function *ExternalFunc, name string) bool {
	return function != nil && function.PkgPath == "unsafe" && function.Name == name
}

// IsUnsafePointerConversion reports whether converting source to destination
// crosses between *T and unsafe.Pointer.
func IsUnsafePointerConversion(source, destination types.Type) bool {
	sourceUnsafe, targetUnsafe := IsUnsafePointerType(source), IsUnsafePointerType(destination)
	if sourceUnsafe == targetUnsafe {
		return false
	}
	other := source
	if sourceUnsafe {
		other = destination
	}
	_, isPointer := types.Unalias(other).Underlying().(*types.Pointer)
	return isPointer
}

// AppendMemoryRefProofs records region, range, and pointer-class proof witnesses for ref.
func AppendMemoryRefProofs(module *Module, function *Func, instruction *Inst, ref MemoryRef, mode MemoryAccessMode) {
	if module == nil {
		return
	}
	functionName := function.QualifiedName()
	modeName := "read"
	if mode == MemoryWrite {
		modeName = "write"
	}
	originValue := MemoryRefOriginValue(ref)
	origin := "<unknown IR value>"
	if originValue != nil {
		origin = originValue.String()
	}
	if ref.Unknown || len(ref.Regions) == 0 {
		module.Proofs = append(module.Proofs, ProofWitness{
			Rule:       ProofMemoryUnknown,
			Function:   functionName,
			Position:   instruction.Position,
			Subject:    fmt.Sprintf("%s through %s", modeName, origin),
			Reason:     "no stable backing region was resolved; alias-sensitive facts must be invalidated conservatively",
			Origin:     originValue,
			AccessMode: mode,
			Target:     "BPF verifier memory model",
		})
		return
	}
	for _, region := range ref.Regions {
		access := MemoryAccess{Region: region, Range: ref.Range}
		module.Proofs = append(module.Proofs,
			ProofWitness{
				Rule:            ProofMemoryRegion,
				Function:        functionName,
				Position:        instruction.Position,
				Subject:         fmt.Sprintf("%s through region %d", modeName, region.Kind),
				Reason:          fmt.Sprintf("%s resolves to stable SSA region owned by %s; pointerClass=%d, lifetime=%d, alignment=%d, mutable=%t, nullable=%t", origin, MemoryRegionOwnerName(region), ref.PointerClass, ref.Lifetime.Kind, ref.Alignment, ref.Mutable, ref.Nullable),
				Origin:          originValue,
				AccessMode:      mode,
				MemoryAccess:    access,
				HasMemoryAccess: true,
				Target:          "BPF verifier memory model",
			},
			ProofWitness{
				Rule:            ProofMemoryRange,
				Function:        functionName,
				Position:        instruction.Position,
				Subject:         fmt.Sprintf("%s range from %s", modeName, origin),
				Reason:          MemoryRangeWitnessReason(ref.Range),
				Origin:          originValue,
				AccessMode:      mode,
				MemoryAccess:    access,
				HasMemoryAccess: true,
				Target:          "BPF verifier memory model",
			},
		)
		if ref.PointerClass != isa.VerifierScalar && ref.PointerClass != isa.VerifierUnknownPointer {
			module.Proofs = append(module.Proofs, ProofWitness{
				Rule:            ProofPointerClass,
				Function:        functionName,
				Position:        instruction.Position,
				Subject:         fmt.Sprintf("%s pointer class", origin),
				Reason:          fmt.Sprintf("region preserves verifier pointer class %d", ref.PointerClass),
				Origin:          originValue,
				AccessMode:      mode,
				MemoryAccess:    access,
				HasMemoryAccess: true,
				Target:          "BPF verifier memory model",
			})
		}
	}
}

// MemoryRefOriginValue returns the MIR Value originating ref, if any.
func MemoryRefOriginValue(ref MemoryRef) *Value {
	if value, ok := ref.Origin.(*Value); ok && value != nil {
		return value
	}
	if ref.FunctionIR != nil && ref.OriginID != NoValue {
		return ref.FunctionIR.Value(ref.OriginID)
	}
	return nil
}

// MemoryRegionOwnerValue returns the MIR Value owning region, if any.
func MemoryRegionOwnerValue(region MemoryRegion) *Value {
	function := region.FunctionIR
	if function == nil {
		function = region.Function
	}
	ownerID := region.OwnerID
	if owner, ok := region.Owner.(IRMemoryOwner); ok {
		if function == nil {
			function = owner.Function
		}
		if ownerID == NoValue {
			ownerID = owner.ID
		}
	}
	if function == nil || ownerID == NoValue {
		return nil
	}
	return function.Value(ownerID)
}

// MemoryRegionOwnerName returns a human-readable owner name for region.
func MemoryRegionOwnerName(region MemoryRegion) string {
	if region.GlobalIR != nil {
		return region.GlobalIR.Name
	}
	if region.OwnerID != NoValue && region.FunctionIR != nil {
		if value := region.FunctionIR.Value(region.OwnerID); value != nil {
			return value.String()
		}
	}
	if region.Global != nil {
		return region.Global.Name
	}
	if region.Owner != nil {
		owner := reflect.ValueOf(region.Owner)
		if owner.Kind() == reflect.Pointer && owner.IsNil() {
			return "<unknown>"
		}
		if named, ok := region.Owner.(interface{ Name() string }); ok {
			if name := named.Name(); name != "" {
				return name
			}
		}
		return fmt.Sprintf("%T", region.Owner)
	}
	return "<unknown>"
}

// MemoryRangeWitnessReason formats a human-readable explanation of access.
func MemoryRangeWitnessReason(access MemoryAccessRange) string {
	if !access.OffsetKnown {
		return "byte offset is unknown; consumers must invalidate the whole candidate region and require an operation-specific bounds proof"
	}
	if access.SizeKnown {
		if access.Size > int64(^uint64(0)>>1)-access.Offset {
			return "byte offset and extent overflow the supported static range; consumers must invalidate the whole candidate region"
		}
		return fmt.Sprintf("byte interval [%d, %d) is statically known", access.Offset, access.Offset+access.Size)
	}
	if access.ToEnd {
		return fmt.Sprintf("byte offset %d is known and the upper bound is the runtime slice length", access.Offset)
	}
	return fmt.Sprintf("byte offset %d is known but the extent is not; consumers must invalidate the remaining candidate region", access.Offset)
}

// AppendUniqueMemoryProof appends candidate to module.Proofs if not already present.
func AppendUniqueMemoryProof(module *Module, candidate ProofWitness) {
	if module == nil {
		return
	}
	for _, existing := range module.Proofs {
		if existing.Rule == candidate.Rule && existing.Function == candidate.Function && existing.Position == candidate.Position &&
			existing.Subject == candidate.Subject && existing.Reason == candidate.Reason && existing.Origin == candidate.Origin &&
			existing.AccessMode == candidate.AccessMode && existing.HasMemoryAccess == candidate.HasMemoryAccess &&
			existing.MemoryAccess == candidate.MemoryAccess {
			return
		}
	}
	module.Proofs = append(module.Proofs, candidate)
}

func (resolver RegionResolver) referenceAlignment(ref MemoryRef) int64 {
	if resolver.Sizes == nil || ref.Type == nil {
		return 0
	}
	alignment := resolver.Sizes.Alignof(ref.Type)
	if alignment <= 0 || !ref.Range.OffsetKnown || ref.Range.Offset == 0 {
		return alignment
	}
	offset := ref.Range.Offset
	if offset < 0 {
		offset = -offset
	}
	for offset != 0 {
		alignment, offset = offset, alignment%offset
	}
	return alignment
}

// LifetimeForRegions computes the common lifetime bounding regions.
func LifetimeForRegions(function *Func, regions []MemoryRegion) MemoryLifetime {
	if len(regions) == 0 {
		return MemoryLifetime{Kind: LifetimeUnknown, Function: function, FunctionIR: function}
	}
	first := lifetimeForRegion(function, regions[0])
	for _, region := range regions[1:] {
		other := lifetimeForRegion(function, region)
		if first.Kind != other.Kind || first.FunctionIR != other.FunctionIR {
			return MemoryLifetime{Kind: LifetimeUnknown, Function: function, FunctionIR: function}
		}
		if first.OwnerID != other.OwnerID {
			first.Owner = nil
			first.OwnerID = NoValue
		}
	}
	return first
}

func lifetimeForRegion(function *Func, region MemoryRegion) MemoryLifetime {
	lifetime := MemoryLifetime{
		Owner: region.Owner, OwnerID: region.OwnerID,
		Function: function, FunctionIR: function,
	}
	switch region.Kind {
	case RegionStack, RegionScratchpad, RegionSliceBacking, RegionLocalMap, RegionChannel:
		lifetime.Kind = LifetimeFunction
	case RegionBorrowed, RegionKernel:
		lifetime.Kind = LifetimeBorrowed
	case RegionCaptured:
		lifetime.Kind = LifetimeCapture
	case RegionGlobal, RegionGlobalData, RegionGlobalBSS, RegionRodata:
		lifetime.Kind = LifetimeProgram
	case RegionMapValue:
		lifetime.Kind = LifetimeMapValue
	case RegionOwnedObject, RegionArena:
		lifetime.Kind = LifetimeOwnedObject
	case RegionPacket, RegionPacketRO, RegionPacketRW, RegionContext:
		lifetime.Kind = LifetimeInstruction
	default:
		lifetime.Kind = LifetimeUnknown
	}
	return lifetime
}

// MemoryRegionsMutable reports whether all regions are writable.
func MemoryRegionsMutable(regions []MemoryRegion) bool {
	if len(regions) == 0 {
		return false
	}
	for _, region := range regions {
		if region.Kernel != nil {
			return false
		}
		switch region.Kind {
		case RegionStack, RegionBorrowed, RegionCaptured, RegionGlobal, RegionGlobalData,
			RegionGlobalBSS, RegionMapValue, RegionScratchpad, RegionLocalMap, RegionChannel,
			RegionSliceBacking, RegionOwnedObject, RegionArena, RegionPacketRW:
		default:
			return false
		}
	}
	return true
}

// ValueMayBeNil reports whether value can be nil at runtime.
func ValueMayBeNil(value *Value) bool {
	if value == nil {
		return true
	}
	switch types.Unalias(value.Type).Underlying().(type) {
	case *types.Pointer, *types.Slice, *types.Map, *types.Chan, *types.Signature, *types.Interface:
	default:
		return false
	}
	if value.Kind == ValInstr && value.Def != nil {
		switch value.Def.Operation {
		case OpAlloc, OpMakeSlice, OpMakeMap, OpMakeChan:
			return false
		}
	}
	return true
}

// ConstantInt64 extracts an exact signed 64-bit integer constant from id in function.
func ConstantInt64(function *Func, id ValueID) (int64, bool) {
	value := function.Value(id)
	if value == nil || !value.IsConst() || value.Const == nil || value.Const.Kind() != constant.Int {
		return 0, false
	}
	return constant.Int64Val(value.Const)
}

func (resolver RegionResolver) fieldRange(function *Func, field *Inst, base MemoryAccessRange) MemoryAccessRange {
	if resolver.Sizes == nil || !base.OffsetKnown || field == nil || len(field.Args) == 0 {
		return MemoryAccessRange{}
	}
	baseValue := function.Value(field.Args[0])
	if baseValue == nil {
		return MemoryAccessRange{}
	}
	pointer, ok := types.Unalias(baseValue.Type).Underlying().(*types.Pointer)
	if !ok {
		return MemoryAccessRange{}
	}
	structure, ok := types.Unalias(pointer.Elem()).Underlying().(*types.Struct)
	if !ok || field.FieldIdx < 0 || field.FieldIdx >= structure.NumFields() {
		return MemoryAccessRange{}
	}
	offsets := resolver.Sizes.Offsetsof(StructFields(structure))
	if field.FieldIdx >= len(offsets) {
		return MemoryAccessRange{}
	}
	base.Offset += offsets[field.FieldIdx]
	base.Size = resolver.Sizes.Sizeof(structure.Field(field.FieldIdx).Type())
	base.SizeKnown = base.Size >= 0
	base.ToEnd = false
	return base
}

func (resolver RegionResolver) indexRange(function *Func, index *Inst, base MemoryAccessRange) MemoryAccessRange {
	if resolver.Sizes == nil || index == nil || !base.OffsetKnown || len(index.Args) < 2 {
		return MemoryAccessRange{}
	}
	indexValue, known := ConstantInt64(function, index.Args[1])
	if !known || indexValue < 0 {
		return MemoryAccessRange{}
	}
	baseValue := function.Value(index.Args[0])
	if baseValue == nil {
		return MemoryAccessRange{}
	}
	element, ok := IndexAddressElementType(baseValue.Type)
	if !ok {
		return MemoryAccessRange{}
	}
	stride := resolver.Sizes.Sizeof(element)
	if stride < 0 || indexValue > (int64(^uint64(0)>>1)-base.Offset)/max(int64(1), stride) {
		return MemoryAccessRange{}
	}
	base.Offset += indexValue * stride
	base.Size = stride
	base.SizeKnown = true
	base.ToEnd = false
	return base
}

func (resolver RegionResolver) sliceRange(function *Func, slice *Inst, base MemoryAccessRange) MemoryAccessRange {
	if resolver.Sizes == nil || slice == nil || !base.OffsetKnown || len(slice.Args) < 3 {
		return MemoryAccessRange{}
	}
	sliceType, ok := types.Unalias(slice.Type).Underlying().(*types.Slice)
	if !ok {
		return MemoryAccessRange{}
	}
	stride := resolver.Sizes.Sizeof(sliceType.Elem())
	if stride < 0 {
		return MemoryAccessRange{}
	}
	low := int64(0)
	if slice.Args[1] != NoValue {
		var known bool
		low, known = ConstantInt64(function, slice.Args[1])
		if !known || low < 0 {
			return MemoryAccessRange{}
		}
	}
	if stride != 0 && low > (int64(^uint64(0)>>1)-base.Offset)/stride {
		return MemoryAccessRange{}
	}
	base.Offset += low * stride
	base.ToEnd = false
	if slice.Args[2] != NoValue {
		high, known := ConstantInt64(function, slice.Args[2])
		if known && high >= low && (high-low) <= int64(^uint64(0)>>1)/max(int64(1), stride) {
			base.Size = (high - low) * stride
			base.SizeKnown = true
			return base
		}
		return MemoryAccessRange{}
	}
	if base.SizeKnown {
		base.Size -= low * stride
		if base.Size < 0 {
			return MemoryAccessRange{}
		}
		base.SizeKnown = true
		return base
	}
	base.ToEnd = true
	base.SizeKnown = false
	return base
}

func referenceRange(typ types.Type, size int64) MemoryAccessRange {
	rangeValue := MemoryAccessRange{OffsetKnown: true}
	if _, isSlice := types.Unalias(typ).Underlying().(*types.Slice); isSlice {
		rangeValue.ToEnd = true
		return rangeValue
	}
	rangeValue.Size = size
	rangeValue.SizeKnown = size >= 0
	return rangeValue
}

// IndexAddressElementType returns the element type of an array pointer or slice.
func IndexAddressElementType(typ types.Type) (types.Type, bool) {
	switch underlying := types.Unalias(typ).Underlying().(type) {
	case *types.Pointer:
		array, ok := types.Unalias(underlying.Elem()).Underlying().(*types.Array)
		if !ok {
			return nil, false
		}
		return array.Elem(), true
	case *types.Slice:
		return underlying.Elem(), true
	default:
		return nil, false
	}
}

// PacketRegion classifies a ruraq packet context type as read-only or read-write.
func PacketRegion(typ types.Type, path string) RegionKind {
	switch {
	case IsContextType(typ, path, "CgroupSKB"),
		IsContextType(typ, path, "SocketFilter"),
		IsContextType(typ, path, "LWT"),
		IsContextType(typ, path, "SKSKB"),
		IsContextType(typ, path, "FlowDissector"),
		IsContextType(typ, path, "ReusePort"),
		IsContextType(typ, path, "SocketMessage"):
		return RegionPacketRO
	case IsContextType(typ, path, "TC"), IsContextType(typ, path, "XDP"), IsContextType(typ, path, "SockOpt"):
		return RegionPacketRW
	}
	return RegionUnknown
}

// MemoryElementType returns the pointed-to or element type for reference types.
func MemoryElementType(typ types.Type) types.Type {
	switch underlying := typ.Underlying().(type) {
	case *types.Pointer:
		return underlying.Elem()
	case *types.Slice:
		return underlying.Elem()
	case *types.Array:
		return underlying.Elem()
	case *types.Map:
		return underlying.Elem()
	case *types.Chan:
		return underlying.Elem()
	default:
		return typ
	}
}

// PreservesMemoryRepresentation reports whether a type conversion preserves pointer/slice representation.
func PreservesMemoryRepresentation(source, destination types.Type) bool {
	source = types.Unalias(source)
	destination = types.Unalias(destination)
	if types.Identical(source, destination) {
		return true
	}
	if _, ok := source.Underlying().(*types.Pointer); ok {
		_, destinationPointer := destination.Underlying().(*types.Pointer)
		return destinationPointer && types.Identical(source.Underlying(), destination.Underlying())
	}
	if sourceSlice, ok := source.Underlying().(*types.Slice); ok {
		destinationSlice, destinationOK := destination.Underlying().(*types.Slice)
		return destinationOK && types.Identical(sourceSlice.Elem(), destinationSlice.Elem())
	}
	return false
}

// UniqueMemoryRegions deduplicates regions while preserving order.
func UniqueMemoryRegions(regions []MemoryRegion) []MemoryRegion {
	if len(regions) < 2 {
		return regions
	}
	seen := make(map[MemoryRegion]bool, len(regions))
	result := make([]MemoryRegion, 0, len(regions))
	for _, region := range regions {
		if !seen[region] {
			seen[region] = true
			result = append(result, region)
		}
	}
	return result
}

// PointerClassForRegions derives the verifier pointer class for a value of typ backed by regions.
func PointerClassForRegions(regions []MemoryRegion, typ types.Type) isa.VerifierPointerClass {
	switch types.Unalias(typ).Underlying().(type) {
	case *types.Pointer, *types.Slice:
	default:
		basic, ok := types.Unalias(typ).Underlying().(*types.Basic)
		if !ok || basic.Kind() != types.String {
			return isa.VerifierScalar
		}
	}
	if len(regions) == 0 {
		return isa.VerifierUnknownPointer
	}
	class := RegionPointerClass(regions[0].Kind)
	for _, region := range regions[1:] {
		if RegionPointerClass(region.Kind) != class {
			return isa.VerifierUnknownPointer
		}
	}
	return class
}

// RegionPointerClass maps a RegionKind to its BPF verifier pointer class.
func RegionPointerClass(kind RegionKind) isa.VerifierPointerClass {
	switch kind {
	case RegionStack, RegionSliceBacking:
		return isa.VerifierStackPointer
	case RegionScratchpad, RegionMapValue:
		return isa.VerifierMapValuePointer
	case RegionContext:
		return isa.VerifierContextPointer
	case RegionPacket, RegionPacketRO, RegionPacketRW:
		return isa.VerifierPacketPointer
	case RegionOwnedObject, RegionKernel:
		return isa.VerifierBTFPointer
	case RegionArena:
		return isa.VerifierArenaPointer
	case RegionGlobal, RegionGlobalData, RegionGlobalBSS, RegionRodata:
		return isa.VerifierMapValuePointer
	default:
		return isa.VerifierUnknownPointer
	}
}

// MemoryRegionsMayAlias conservatively reports whether left and right may refer to overlapping memory.
func MemoryRegionsMayAlias(left, right MemoryRegion) bool {
	if left.Kernel != nil && right.Kernel != nil {
		return true
	}
	if left.Kind == RegionUnknown || right.Kind == RegionUnknown {
		return true
	}
	if left.Kind == right.Kind && left.Owner != nil && right.Owner != nil && left.Owner == right.Owner {
		return true
	}
	if left.Kind == RegionBorrowed && right.Kind == RegionBorrowed && left.Function == right.Function && left.ParameterIndex != right.ParameterIndex {
		return true // Distinct parameters may still reference the same Go object.
	}
	if left.Kind == RegionCaptured && right.Kind == RegionCaptured && left.Function == right.Function && left.CaptureIndex != right.CaptureIndex {
		return true // Closure bindings may alias the same variable.
	}
	if disjointRegionKind(left.Kind) && disjointRegionKind(right.Kind) {
		return false
	}
	return true
}

func disjointRegionKind(kind RegionKind) bool {
	switch kind {
	case RegionStack, RegionScratchpad, RegionSliceBacking, RegionGlobal, RegionMapValue, RegionLocalMap, RegionChannel:
		return true
	default:
		return false
	}
}

// MemoryRefsMayAlias conservatively reports whether left and right may alias.
func MemoryRefsMayAlias(left, right MemoryRef) bool {
	if left.Unknown || right.Unknown || len(left.Regions) == 0 || len(right.Regions) == 0 {
		return true
	}
	for _, leftRegion := range left.Regions {
		for _, rightRegion := range right.Regions {
			if MemoryRegionsMayAlias(leftRegion, rightRegion) {
				return true
			}
		}
	}
	return false
}

// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

// # Memory regions and lifetimes
//
// Before emitting BPF bytecode, the validator runs static analyses over the reachable
// SSA graph. Region and lifetime facts describe where a value points, how it may be
// used, and when the verifier considers it valid. Packet views, stack storage, map
// values, kernel pointers, and owned objects have distinct provenance. Safety checks
// reject escapes, invalidated packet views, and memory accesses without a dominating
// bounds proof.
//
// # Memory regions and pointer provenance
//
// Every SSA pointer value is tracked to a memory region. Pointer arithmetic,
// dereferences, mutations, and escapes are checked against that region's rules.
//
// Entry contexts are opaque and can only be used through supported context methods.
// [ruraq.XDP.Bytes] and the equivalent packet methods allow bounded slice reads and
// writes; refresh the slice after [ruraq.XDP.AdjustHead] or [ruraq.XDP.AdjustTail].
//
// Local storage includes [ruraq.Arena.Alloc], new(T), fixed arrays, and structs. Access must
// be in
// bounds. Large non-escaping values may use a hidden per-CPU scratch map.
//
// Map values come from native map or slice indexing and from .data and .bss globals.
// Check the map lookup's ok result before using a value. Borrowed kernel objects from
// [ruraq.Task] and [ruraq.Task.Registers] allow read-only CO-RE field loads; mutation and escape
// are rejected.
//
// Owned handles from [ruraq.Kptr.Set], [ruraq.Task.Acquire], and [ruraq.Arena.Alloc]
// require a nil check and exactly one release through [ruraq.Kptr.Clear],
// [ruraq.Task.Close], or [ruraq.Arena.Free].
//
// # Slices
//
// Slices are valid when backed by fixed local arrays or bounded make([]T, n)
// allocations with proven non-negative length, finite maximum capacity, and non-escaping
// storage.
//
//	func accumulate(n uint32) uint32 {
//		var buf [8]uint32
//		s := buf[:0]
//		if n > 8 {
//			n = 8
//		}
//		for i := uint32(0); i < n; i++ {
//			s = append(s, i) // valid: length <= capacity 8 is proven
//		}
//		var sum uint32
//		for _, v := range s {
//			sum += v
//		}
//		return sum
//	}
//
// Dynamic reslice low offsets, unproved bounds, append growth beyond backing capacity,
// and escaping backing storage are rejected.
package internal

import (
	"fmt"
	"go/constant"
	"go/token"
	"go/types"
	"math/bits"
	"reflect"

	"github.com/cilium/ebpf/asm"
)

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
	regionPacketRO
	regionPacketRW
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

// MemoryLifetime records the owner whose lifetime bounds a memory reference.
type MemoryLifetime struct {
	Kind       MemoryLifetimeKind
	Owner      any
	Function   *FunctionIR
	OwnerID    ValueID
	FunctionIR *FunctionIR
}

type memoryOwner interface {
	Name() string
	Pos() token.Pos
	String() string
}

// irMemoryOwner keeps region identity in the sealed module without retaining
// a frontend value as an owner key.
type irMemoryOwner struct {
	function *FunctionIR
	id       ValueID
}

func (owner irMemoryOwner) Name() string { return owner.String() }

func (owner irMemoryOwner) Pos() token.Pos {
	if owner.function == nil {
		return token.NoPos
	}
	value := owner.function.Value(owner.id)
	if value == nil {
		return owner.function.Pos
	}
	return value.Pos
}

func (owner irMemoryOwner) String() string {
	if owner.function == nil {
		return "<unknown>"
	}
	value := owner.function.Value(owner.id)
	if value == nil {
		return qualifiedFunctionIR(owner.function)
	}
	return qualifiedFunctionIR(owner.function) + ":" + value.String()
}

// VerifierPointerClass records the BPF verifier class associated with a
// pointer proof. Scalar values never acquire pointer provenance through integer
// conversions.
type VerifierPointerClass uint8

const (
	VerifierScalar VerifierPointerClass = iota
	VerifierStackPointer
	VerifierMapValuePointer
	VerifierContextPointer
	VerifierUnknownPointer
	VerifierPacketPointer
	VerifierPacketEndPointer
	VerifierBTFPointer
	VerifierArenaPointer
)

// MemoryRegion is one possible backing object. Owner identifies its source
// value while the typed IR fields provide stable metadata to downstream passes.
type MemoryRegion struct {
	Kind           RegionKind
	Owner          memoryOwner
	Global         *GlobalIR
	Function       *FunctionIR
	OwnerID        ValueID
	GlobalIR       *GlobalIR
	FunctionIR     *FunctionIR
	ParameterIndex int
	CaptureIndex   int
	kernel         *kernelProjection
	trusted        bool
}

// MemoryRef describes a typed access that may refer to one or more regions.
// An empty region set or Unknown=true means the analysis must assume aliases.
type MemoryRef struct {
	Origin       any
	OriginID     ValueID
	FunctionIR   *FunctionIR
	Regions      []MemoryRegion
	PointerClass VerifierPointerClass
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

// stackByteState tracks initialization and provenance of a single BPF stack byte.
type stackByteState uint8

const (
	stackByteUninit stackByteState = iota
	stackByteZero
	stackByteScalar
	stackBytePtr
)

// knownBits encodes bit-level knowledge (tnum duality) for a 64-bit scalar.
// Invariant: knownZero & knownOne == 0. The zero value means all bits unknown.
type knownBits struct {
	knownZero uint64
	knownOne  uint64
}

func knownBitsConst(v uint64) knownBits {
	return knownBits{knownZero: ^v, knownOne: v}
}

func (k knownBits) isUpper32Zero() bool {
	return (k.knownZero >> 32) == 0xffffffff
}

func (k knownBits) join(other knownBits) knownBits {
	return knownBits{
		knownZero: k.knownZero & other.knownZero,
		knownOne:  k.knownOne & other.knownOne,
	}
}

func (k knownBits) zeroExtend(width uint) knownBits {
	if width >= 64 {
		return k
	}
	highMask := ^uint64(0) << width
	return knownBits{
		knownZero: (k.knownZero &^ highMask) | highMask,
		knownOne:  k.knownOne &^ highMask,
	}
}

func (k knownBits) and(other knownBits) knownBits {
	return knownBits{
		knownZero: k.knownZero | other.knownZero,
		knownOne:  k.knownOne & other.knownOne,
	}
}

func (k knownBits) or(other knownBits) knownBits {
	return knownBits{
		knownZero: k.knownZero & other.knownZero,
		knownOne:  k.knownOne | other.knownOne,
	}
}

func (k knownBits) xor(other knownBits) knownBits {
	return knownBits{
		knownZero: (k.knownZero & other.knownZero) | (k.knownOne & other.knownOne),
		knownOne:  (k.knownZero & other.knownOne) | (k.knownOne & other.knownZero),
	}
}

func (k knownBits) lsh(shift uint) knownBits {
	if shift >= 64 {
		return knownBitsConst(0)
	}
	lowZeros := (uint64(1) << shift) - 1
	return knownBits{
		knownZero: (k.knownZero << shift) | lowZeros,
		knownOne:  k.knownOne << shift,
	}
}

func (k knownBits) rsh(shift uint) knownBits {
	if shift >= 64 {
		return knownBitsConst(0)
	}
	highZeros := ^uint64(0) << (64 - shift)
	return knownBits{
		knownZero: (k.knownZero >> shift) | highZeros,
		knownOne:  k.knownOne >> shift,
	}
}

// alignAfterAdd computes guaranteed pointer alignment after adding delta.
func alignAfterAdd(baseAlign uint8, delta int64) uint8 {
	if baseAlign <= 1 {
		return 1
	}
	if delta == 0 {
		return baseAlign
	}
	tz := bits.TrailingZeros64(uint64(delta))
	var deltaAlign uint8
	if tz >= 3 {
		deltaAlign = 8
	} else {
		deltaAlign = uint8(1 << uint(tz))
	}
	return min(baseAlign, deltaAlign)
}

// stackLiveMask represents byte-level liveness of the 512-byte BPF stack frame
// with zero heap allocation. The zero value means no stack byte is live.
type stackLiveMask [MaxStackBytes / 64]uint64

func stackByteIndex(off int16) (int, bool) {
	idx := int(MaxStackBytes) + int(off)
	if idx < 0 || idx >= MaxStackBytes {
		return 0, false
	}
	return idx, true
}

func (m *stackLiveMask) setRange(off int16, size int) {
	start, ok := stackByteIndex(off)
	if !ok || size <= 0 {
		return
	}
	end := min(start+size, MaxStackBytes)
	for i := start; i < end; i++ {
		m[i/64] |= 1 << uint(i%64)
	}
}

func (m *stackLiveMask) clearRange(off int16, size int) {
	start, ok := stackByteIndex(off)
	if !ok || size <= 0 {
		return
	}
	end := min(start+size, MaxStackBytes)
	for i := start; i < end; i++ {
		m[i/64] &^= 1 << uint(i%64)
	}
}

func (m *stackLiveMask) anyInRange(off int16, size int) bool {
	start, ok := stackByteIndex(off)
	if !ok || size <= 0 {
		return true
	}
	end := min(start+size, MaxStackBytes)
	for i := start; i < end; i++ {
		if m[i/64]&(1<<uint(i%64)) != 0 {
			return true
		}
	}
	return false
}

func (m *stackLiveMask) orWith(other stackLiveMask) bool {
	var changed bool
	for i := range m {
		next := m[i] | other[i]
		if next != m[i] {
			m[i] = next
			changed = true
		}
	}
	return changed
}

func (m *stackLiveMask) setAll() {
	for i := range m {
		m[i] = ^uint64(0)
	}
}

// helperEffectKind classifies observable side effects of a BPF helper call
// (K2 §4.3, Appendix B) to enable safe GVN, LICM, stack DSE, and redundant
// map_lookup_elem elimination. Zero value (helperOpaque) is conservative.
type helperEffectKind uint8

const (
	helperOpaque helperEffectKind = iota
	helperPure
	helperReadOnly
	helperMapLookup
	helperMapUpdate
	helperMapDelete
)

func classifyHelperEffect(fn asm.BuiltinFunc) helperEffectKind {
	switch fn {
	case asm.FnGetSmpProcessorId, asm.FnGetCurrentPidTgid, asm.FnGetCurrentUidGid,
		asm.FnGetCurrentTask, asm.FnGetCurrentTaskBtf:
		return helperPure
	case asm.FnKtimeGetNs, asm.FnKtimeGetBootNs, asm.FnGetPrandomU32:
		return helperReadOnly
	case asm.FnMapLookupElem:
		return helperMapLookup
	case asm.FnMapUpdateElem:
		return helperMapUpdate
	case asm.FnMapDeleteElem:
		return helperMapDelete
	default:
		return helperOpaque
	}
}

func helperInvalidatesPacketPointers(fn asm.BuiltinFunc) bool {
	switch fn {
	case asm.FnXdpAdjustHead, asm.FnXdpAdjustTail, asm.FnXdpAdjustMeta,
		asm.FnSkbPullData, asm.FnSkbChangeHead, asm.FnSkbChangeTail,
		asm.FnSkbAdjustRoom, asm.FnSkbStoreBytes:
		return true
	default:
		return false
	}
}

// finiteValueSet stores up to 4 possible constant values for a scalar register
// at a CFG point (K2 §C.2). Zero value (count == 0) or overflow means unknown.
type finiteValueSet struct {
	vals     [4]uint64
	count    uint8
	overflow bool
}

func finiteValueSetConst(v uint64) finiteValueSet {
	return finiteValueSet{vals: [4]uint64{v}, count: 1}
}

func (s finiteValueSet) join(other finiteValueSet) finiteValueSet {
	if s.overflow || other.overflow || s.count == 0 || other.count == 0 {
		return finiteValueSet{overflow: true}
	}
	out := s
	for i := uint8(0); i < other.count; i++ {
		v := other.vals[i]
		found := false
		for j := uint8(0); j < out.count; j++ {
			if out.vals[j] == v {
				found = true
				break
			}
		}
		if found {
			continue
		}
		if int(out.count) == len(out.vals) {
			return finiteValueSet{overflow: true}
		}
		out.vals[out.count] = v
		out.count++
	}
	return out
}

// bpfRegAttr carries verifier-level provenance, alignment, known-bits,
// finite value set, and scalar range metadata for a single BPF register at a
// program point. Zero value denotes an uninitialized register.
type bpfRegAttr struct {
	initialized bool
	class       VerifierPointerClass
	mapID       uint32
	offsetKnown bool
	offset      int32
	align       uint8
	constKnown  bool
	constVal    uint64
	vset        finiteValueSet
	bits        knownBits
	minU, maxU  uint64
	minS, maxS  int64
}

func scalarRegAttr() bpfRegAttr {
	return bpfRegAttr{
		initialized: true,
		class:       VerifierScalar,
		vset:        finiteValueSet{overflow: true},
		minU:        0,
		maxU:        ^uint64(0),
		minS:        -1 << 63,
		maxS:        1<<63 - 1,
	}
}

func constScalarRegAttr(v uint64) bpfRegAttr {
	return bpfRegAttr{
		initialized: true,
		class:       VerifierScalar,
		constKnown:  true,
		constVal:    v,
		vset:        finiteValueSetConst(v),
		bits:        knownBitsConst(v),
		minU:        v,
		maxU:        v,
		minS:        int64(v),
		maxS:        int64(v),
	}
}

func pointerRegAttr(class VerifierPointerClass, offset int32, offsetKnown bool, align uint8) bpfRegAttr {
	if align == 0 {
		align = 1
	}
	return bpfRegAttr{
		initialized: true,
		class:       class,
		offsetKnown: offsetKnown,
		offset:      offset,
		align:       align,
	}
}

func (a bpfRegAttr) isPointer() bool {
	if !a.initialized {
		return false
	}
	switch a.class {
	case VerifierStackPointer, VerifierMapValuePointer, VerifierContextPointer,
		VerifierPacketPointer, VerifierPacketEndPointer, VerifierBTFPointer, VerifierArenaPointer:
		return true
	default:
		return false
	}
}

func joinRegAttr(a, b bpfRegAttr) bpfRegAttr {
	if !a.initialized {
		return b
	}
	if !b.initialized {
		return a
	}
	if a == b {
		return a
	}
	if a.class != b.class {
		return bpfRegAttr{
			initialized: true,
			class:       VerifierUnknownPointer,
			align:       1,
		}
	}
	if a.class == VerifierScalar {
		out := bpfRegAttr{
			initialized: true,
			class:       VerifierScalar,
			vset:        a.vset.join(b.vset),
			bits:        a.bits.join(b.bits),
			minU:        min(a.minU, b.minU),
			maxU:        max(a.maxU, b.maxU),
			minS:        min(a.minS, b.minS),
			maxS:        max(a.maxS, b.maxS),
		}
		if a.constKnown && b.constKnown && a.constVal == b.constVal {
			out.constKnown = true
			out.constVal = a.constVal
		}
		return out
	}
	out := bpfRegAttr{
		initialized: true,
		class:       a.class,
		align:       uint8(gcd(int(a.align), int(b.align))),
	}
	if out.align == 0 {
		out.align = 1
	}
	if a.mapID == b.mapID {
		out.mapID = a.mapID
	}
	if a.offsetKnown && b.offsetKnown && a.offset == b.offset {
		out.offsetKnown = true
		out.offset = a.offset
	}
	return out
}

func joinStackByte(a, b stackByteState) stackByteState {
	if a == b {
		return a
	}
	// Path-insensitive join uses may-initialized semantics so guarded
	// path-sensitive cleanup slots (e.g. defer) do not false-positive, while
	// completely unwritten bytes and partial-width writes are still caught.
	if a == stackByteUninit {
		return b
	}
	if b == stackByteUninit {
		return a
	}
	if a == stackBytePtr || b == stackBytePtr {
		return stackBytePtr
	}
	return stackByteScalar
}

// insnAttr transports per-instruction verifier attributes (register provenance,
// stack byte initialization, live-out register bitmask, and IR origin) across
// lowering, verification, bytecode optimization, and superoptimization.
type insnAttr struct {
	regs                 [11]bpfRegAttr
	stack                [MaxStackBytes]stackByteState
	liveOutRegs          uint16
	needHigh32           uint16
	liveOutStack         stackLiveMask
	packetValidatedBytes int32
}

// MemoryAccess ties one effect to a concrete region and byte interval.
type MemoryAccess struct {
	Region MemoryRegion
	Range  MemoryAccessRange
}

// memoryRegionResolver maps function-local IR values to storage identities. It
// preserves pointer classes through pointer-preserving operations and refuses
// to infer pointer provenance through integer conversions. Source SSA identities
// remain attached to proof facts for passes that have not migrated yet.
type memoryRegionResolver struct {
	module *ModuleIR
	sizes  types.Sizes
}

func (resolver memoryRegionResolver) referenceIR(function *FunctionIR, value ValueID) MemoryRef {
	return resolver.referenceIRSeen(function, value, make(map[ValueID]bool))
}

func isSizedTypeForSizeof(typ types.Type) bool {
	if typ == nil || typeContainsTypeParam(typ, make(map[types.Type]bool)) {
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

func (resolver memoryRegionResolver) referenceIRSeen(function *FunctionIR, id ValueID, seen map[ValueID]bool) MemoryRef {
	if function == nil || id == NoValue || seen[id] {
		return MemoryRef{Unknown: true, PointerClass: VerifierUnknownPointer}
	}
	value := function.Value(id)
	if value == nil {
		return MemoryRef{OriginID: id, FunctionIR: function, Unknown: true, PointerClass: VerifierUnknownPointer}
	}

	seen[id] = true
	defer delete(seen, id)

	valueType := types.Unalias(value.Type)
	ref := MemoryRef{
		Origin: value, OriginID: id, FunctionIR: function,
		Type: memoryElementType(valueType), ValueType: valueType,
	}
	if resolver.sizes != nil && isSizedTypeForSizeof(ref.Type) {
		ref.Size = resolver.sizes.Sizeof(ref.Type)
	}

	var regions []MemoryRegion
	var instruction *InstructionIR
	if value.Kind == ValInstr {
		instruction = value.Def
	}
	switch {
	case value.Kind == ValGlobal:
		regions = []MemoryRegion{{
			Kind: RegionGlobal, Owner: irMemoryOwner{function: function, id: value.ID}, Global: value.Global,
			OwnerID: value.ID, GlobalIR: value.Global, Function: function, FunctionIR: function,
		}}
		ref.Range = MemoryAccessRange{OffsetKnown: true, Size: ref.Size, SizeKnown: ref.Size >= 0}
	case value.Kind == ValParam:
		regions = []MemoryRegion{{
			Kind: RegionBorrowed, Owner: irMemoryOwner{function: function, id: value.ID}, OwnerID: value.ID,
			Function: function, FunctionIR: function, ParameterIndex: value.Index,
		}}
		ref.Range = referenceRange(value.Type, ref.Size)
	case value.Kind == ValFreeVar:
		regions = []MemoryRegion{{
			Kind: RegionCaptured, Owner: irMemoryOwner{function: function, id: value.ID}, OwnerID: value.ID,
			Function: function, FunctionIR: function, CaptureIndex: value.Index,
		}}
		ref.Range = referenceRange(value.Type, ref.Size)
	case instruction != nil && instruction.Operation == IROpLookup:
		if len(instruction.Args) != 0 {
			if global := globalIRFromValue(function, instruction.Args[0], make(map[ValueID]bool)); isMapPointerValueGlobal(global, resolver.module.SourcePackagePath) {
				regions = []MemoryRegion{{
					Kind: RegionMapValue, Owner: irMemoryOwner{function: function, id: instruction.Args[0]}, Global: global, GlobalIR: global,
					Function: function, FunctionIR: function,
				}}
			}
		}
	case instruction != nil && instruction.Operation == IROpAlloc:
		kind := RegionStack
		if pointer, ok := valueType.Underlying().(*types.Pointer); ok && resolver.sizes != nil &&
			resolver.sizes.Sizeof(pointer.Elem()) > largeLocalStackThreshold {
			kind = RegionScratchpad
		}
		regions = []MemoryRegion{irMemoryRegion(function, value, kind)}
		ref.Range = MemoryAccessRange{OffsetKnown: true, Size: ref.Size, SizeKnown: ref.Size >= 0}
	case instruction != nil && instruction.Operation == IROpMakeSlice:
		regions = []MemoryRegion{irMemoryRegion(function, value, RegionSliceBacking)}
		ref.Range = MemoryAccessRange{OffsetKnown: true, ToEnd: true}
	case instruction != nil && instruction.Operation == IROpMakeMap:
		regions = []MemoryRegion{irMemoryRegion(function, value, RegionLocalMap)}
	case instruction != nil && instruction.Operation == IROpMakeChan:
		regions = []MemoryRegion{irMemoryRegion(function, value, RegionChannel)}
	case instruction != nil && instruction.Operation == IROpPhi:
		firstRange := true
		for _, edge := range instruction.PhiEdges {
			edgeRef := resolver.referenceIRSeen(function, edge.Value, seen)
			regions = append(regions, edgeRef.Regions...)
			if firstRange {
				ref.Range = edgeRef.Range
				firstRange = false
			} else if edgeRef.Range != ref.Range {
				ref.Range = MemoryAccessRange{}
			}
		}
	case instruction != nil && instruction.Operation == IROpFieldAddr:
		base := resolver.referenceIRSeen(function, firstIRArg(instruction), seen)
		regions = base.Regions
		if len(regions) == 0 || regions[0].kernel == nil {
			ref.Range = resolver.fieldRange(function, instruction, base.Range)
		}
	case instruction != nil && instruction.Operation == IROpIndexAddr:
		base := resolver.referenceIRSeen(function, firstIRArg(instruction), seen)
		regions = base.Regions
		ref.Range = resolver.indexRange(function, instruction, base.Range)
	case instruction != nil && instruction.Operation == IROpSlice:
		base := resolver.referenceIRSeen(function, firstIRArg(instruction), seen)
		regions = base.Regions
		ref.Range = resolver.sliceRange(function, instruction, base.Range)
	case instruction != nil && instruction.Operation == IROpChangeType:
		if source := function.Value(firstIRArg(instruction)); source != nil && preservesMemoryRepresentation(source.Type, value.Type) {
			base := resolver.referenceIRSeen(function, source.ID, seen)
			regions, ref.Range = base.Regions, base.Range
		}
	case instruction != nil && (instruction.Operation == IROpConvert || instruction.Operation == IROpMultiConvert):
		if source := function.Value(firstIRArg(instruction)); source != nil &&
			(preservesMemoryRepresentation(source.Type, value.Type) || isUnsafePointerConversionIR(source.Type, value.Type)) {
			base := resolver.referenceIRSeen(function, source.ID, seen)
			regions, ref.Range = base.Regions, base.Range
		}
	case instruction != nil && instruction.Operation == IROpCall:
		regions = resolver.callResultRegionsIR(function, instruction, seen)
		if isUnsafeSliceDataCallIR(instruction.Call) {
			ref.Range = MemoryAccessRange{}
		} else if isUnsafeBuiltinCallIR(instruction.Call, "Add") {
			ref.Range = MemoryAccessRange{}
		} else if _, isSlice := valueType.Underlying().(*types.Slice); isSlice {
			ref.Range = MemoryAccessRange{OffsetKnown: len(regions) != 0, ToEnd: len(regions) != 0}
		} else {
			ref.Range = MemoryAccessRange{OffsetKnown: len(regions) != 0, Size: ref.Size, SizeKnown: len(regions) != 0 && ref.Size >= 0}
		}
	}

	ref.Regions = uniqueMemoryRegions(regions)
	ref.Unknown = len(ref.Regions) == 0
	ref.PointerClass = pointerClassForRegions(ref.Regions, value.Type)
	ref.Alignment = resolver.referenceAlignment(ref)
	ref.Lifetime = lifetimeForRegions(function, ref.Regions)
	ref.Mutable = memoryRegionsMutable(ref.Regions)
	ref.Nullable = valueMayBeNilIR(value)
	if instruction != nil && instruction.Operation == IROpCall && len(ref.Regions) == 1 &&
		ref.Regions[0].Kind == RegionKernel && ref.Regions[0].OwnerID == value.ID {
		ref.Range = MemoryAccessRange{}
		ref.Nullable = false
	}
	return ref
}

func populateIRMemoryRefs(module *ModuleIR, function *FunctionIR) {
	sizes := types.Sizes(nil)
	if function.Source != nil {
		sizes = function.Source.TypesSizes
	}
	resolver := memoryRegionResolver{module: module, sizes: sizes}
	for _, block := range function.Blocks {
		for _, instruction := range block.Instructions {
			instruction.Reads = nil
			instruction.Writes = nil
			reads, writes := instructionMemoryOperandsIR(instruction)
			for _, value := range reads {
				ref := resolver.referenceIR(function, value)
				instruction.Reads = append(instruction.Reads, ref)
				appendMemoryRefProofs(module, function, instruction, ref, MemoryRead)
			}
			for _, value := range writes {
				ref := resolver.referenceIR(function, value)
				instruction.Writes = append(instruction.Writes, ref)
				appendMemoryRefProofs(module, function, instruction, ref, MemoryWrite)
			}
		}
	}
}

func instructionMemoryOperandsIR(instruction *InstructionIR) (reads, writes []ValueID) {
	if instruction == nil {
		return nil, nil
	}
	switch instruction.Operation {
	case IROpStore:
		if len(instruction.Args) > 0 {
			writes = append(writes, instruction.Args[0])
		}
	case IROpUnOp:
		if len(instruction.Args) > 0 {
			switch instruction.Token {
			case token.MUL:
				reads = append(reads, instruction.Args[0])
			case token.ARROW:
				writes = append(writes, instruction.Args[0])
			}
		}
	case IROpField, IROpIndex, IROpLookup:
		if len(instruction.Args) > 0 {
			reads = append(reads, instruction.Args[0])
		}
	case IROpMapUpdate:
		if len(instruction.Args) > 0 {
			writes = append(writes, instruction.Args[0])
		}
	case IROpSend:
		if len(instruction.Args) > 0 {
			reads = append(reads, instruction.Args[0])
			writes = append(writes, instruction.Args[0])
		}
	case IROpSelect:
		if instruction.Select != nil {
			for _, state := range instruction.Select.States {
				reads = append(reads, state.Chan)
				writes = append(writes, state.Chan)
			}
		}
	}
	return reads, writes
}

func irMemoryRegion(function *FunctionIR, value *ValueIR, kind RegionKind) MemoryRegion {
	if function == nil || value == nil {
		return MemoryRegion{Kind: kind}
	}
	return MemoryRegion{
		Kind: kind, Owner: irMemoryOwner{function: function, id: value.ID}, OwnerID: value.ID,
		Function: function, FunctionIR: function,
	}
}

func firstIRArg(instruction *InstructionIR) ValueID {
	if instruction == nil || len(instruction.Args) == 0 {
		return NoValue
	}
	return instruction.Args[0]
}

func (resolver memoryRegionResolver) callResultRegionsIR(function *FunctionIR, instruction *InstructionIR, seen map[ValueID]bool) []MemoryRegion {
	call := instruction.Call
	if call == nil {
		return nil
	}
	callee := externalFunctionForIR(call)
	if isPacketBytesExternal(callee, resolver.module.SourcePackagePath) && len(call.Args) != 0 {
		argument := function.Value(call.Args[0])
		if argument != nil {
			region := irMemoryRegion(function, function.Value(instruction.ID), packetRegion(argument.Type, resolver.module.SourcePackagePath))
			return []MemoryRegion{region}
		}
	}
	if call.Builtin != "" {
		switch call.Builtin {
		case "SliceData":
			if len(call.Args) == 1 {
				return resolver.referenceIRSeen(function, call.Args[0], seen).Regions
			}
		case "Add":
			if len(call.Args) == 2 {
				return resolver.referenceIRSeen(function, call.Args[0], seen).Regions
			}
		case "Slice":
			if len(call.Args) == 2 {
				return resolver.referenceIRSeen(function, call.Args[0], seen).Regions
			}
		case "append":
			if len(call.Args) != 0 {
				return resolver.referenceIRSeen(function, call.Args[0], seen).Regions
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
	if operation, ok := kernelOperationForExternal(callee, resolver.module.SourcePackagePath); ok {
		region := regionForCall(RegionKernel)
		region.kernel, region.trusted = operation.result, operation.trusted
		return []MemoryRegion{region}
	}
	if taskOwnershipKfuncIR(objectCalleeForCall(resolver.module, function, instruction), resolver.module.SourcePackagePath) == taskAcquireKfunc {
		region := regionForCall(RegionOwnedObject)
		region.kernel, region.trusted = &taskProjection, true
		return []MemoryRegion{region}
	}
	if isUnsafeSliceDataCallIR(call) && len(call.Args) == 1 {
		return resolver.referenceIRSeen(function, call.Args[0], seen).Regions
	}
	if isUnsafeSliceCallIR(call) && len(call.Args) == 2 {
		return resolver.referenceIRSeen(function, call.Args[0], seen).Regions
	}
	if isObjectFunctionIntrinsic(objectCalleeForCall(resolver.module, function, instruction), resolver.module.SourcePackagePath, "NewObject") {
		return []MemoryRegion{regionForCall(RegionOwnedObject)}
	}
	if isArenaResourceMethod(call, resolver.module.SourcePackagePath) &&
		(objectCallTargetName(objectCalleeForCall(resolver.module, function, instruction)) == "AllocPages" || objectCallTargetName(objectCalleeForCall(resolver.module, function, instruction)) == "Alloc") {
		return []MemoryRegion{regionForCall(RegionArena)}
	}
	if operation, ok := resolveMapOperationIR(callee, resolver.module.SourcePackagePath); ok &&
		(operation.op == mapOpLookup || operation.op == mapOpTaskStorageLookup || operation.op == mapOpTaskStorageLoadOrStore) && len(call.Args) != 0 {
		global := globalIRFromValue(function, call.Args[0], make(map[ValueID]bool))
		if global != nil {
			return []MemoryRegion{{
				Kind: RegionMapValue, Owner: irMemoryOwner{function: function, id: call.Args[0]}, Global: global, GlobalIR: global,
				Function: function, FunctionIR: function,
			}}
		}
	}
	return nil
}

func externalFunctionForIR(call *CallCommonIR) *ExternalFunc {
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
	return packetRegion(function.Signature.Recv().Type(), packagePath) != RegionUnknown
}

func globalIRFromValue(function *FunctionIR, id ValueID, seen map[ValueID]bool) *GlobalIR {
	if function == nil || id == NoValue || seen[id] {
		return nil
	}
	seen[id] = true
	defer delete(seen, id)
	value := function.Value(id)
	if value == nil {
		return nil
	}
	if value.Kind == ValGlobal {
		return value.Global
	}
	if value.Kind != ValInstr || value.Def == nil {
		return nil
	}
	instruction := value.Def
	switch instruction.Operation {
	case IROpChangeType, IROpConvert, IROpMultiConvert:
		return globalIRFromValue(function, firstIRArg(instruction), seen)
	case IROpUnOp:
		if instruction.Token == token.MUL {
			return globalIRFromValue(function, firstIRArg(instruction), seen)
		}
	}
	return nil
}

func isUnsafeBuiltinCallIR(call *CallCommonIR, name string) bool {
	return call != nil && call.Builtin == name
}

func isUnsafeSliceDataCallIR(call *CallCommonIR) bool {
	if call == nil {
		return false
	}
	if isUnsafeBuiltinCallIR(call, "SliceData") {
		return true
	}
	return isUnsafeExternalCall(call.StaticExt, "SliceData") || isUnsafeExternalCall(externalFunctionForIR(call), "SliceData")
}

func isUnsafeSliceCallIR(call *CallCommonIR) bool {
	if call == nil {
		return false
	}
	if isUnsafeBuiltinCallIR(call, "Slice") {
		return true
	}
	return isUnsafeExternalCall(call.StaticExt, "Slice") || isUnsafeExternalCall(externalFunctionForIR(call), "Slice")
}

func isUnsafeExternalCall(function *ExternalFunc, name string) bool {
	return function != nil && function.PkgPath == "unsafe" && function.Name == name
}

func isUnsafePointerConversionIR(source, destination types.Type) bool {
	sourceUnsafe, targetUnsafe := isUnsafePointerType(source), isUnsafePointerType(destination)
	if sourceUnsafe == targetUnsafe {
		return false
	}
	other := source
	if targetUnsafe {
		other = destination
	}
	_, isPointer := types.Unalias(other).Underlying().(*types.Pointer)
	return isPointer
}

func appendMemoryRefProofs(module *ModuleIR, function *FunctionIR, instruction *InstructionIR, ref MemoryRef, mode MemoryAccessMode) {
	functionName := qualifiedFunctionIR(function)
	modeName := "read"
	if mode == MemoryWrite {
		modeName = "write"
	}
	originValue := memoryRefOriginValue(ref)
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
				Reason:          fmt.Sprintf("%s resolves to stable SSA region owned by %s; pointerClass=%d, lifetime=%d, alignment=%d, mutable=%t, nullable=%t", origin, memoryRegionOwnerName(region), ref.PointerClass, ref.Lifetime.Kind, ref.Alignment, ref.Mutable, ref.Nullable),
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
				Reason:          memoryRangeWitnessReason(ref.Range),
				Origin:          originValue,
				AccessMode:      mode,
				MemoryAccess:    access,
				HasMemoryAccess: true,
				Target:          "BPF verifier memory model",
			},
		)
		if ref.PointerClass != VerifierScalar && ref.PointerClass != VerifierUnknownPointer {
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

func memoryRefOriginValue(ref MemoryRef) *ValueIR {
	if value, ok := ref.Origin.(*ValueIR); ok && value != nil {
		return value
	}
	if ref.FunctionIR != nil && ref.OriginID != NoValue {
		return ref.FunctionIR.Value(ref.OriginID)
	}
	return nil
}

func memoryRegionOwnerValue(region MemoryRegion) *ValueIR {
	function := region.FunctionIR
	if function == nil {
		function = region.Function
	}
	ownerID := region.OwnerID
	if owner, ok := region.Owner.(irMemoryOwner); ok {
		if function == nil {
			function = owner.function
		}
		if ownerID == NoValue {
			ownerID = owner.id
		}
	}
	if function == nil || ownerID == NoValue {
		return nil
	}
	return function.Value(ownerID)
}

func memoryRegionOwnerName(region MemoryRegion) string {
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

func memoryRangeWitnessReason(access MemoryAccessRange) string {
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

func appendUniqueMemoryProof(module *ModuleIR, candidate ProofWitness) {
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

func (resolver memoryRegionResolver) referenceAlignment(ref MemoryRef) int64 {
	if resolver.sizes == nil || ref.Type == nil {
		return 0
	}
	alignment := resolver.sizes.Alignof(ref.Type)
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

func lifetimeForRegions(function *FunctionIR, regions []MemoryRegion) MemoryLifetime {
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

func lifetimeForRegion(function *FunctionIR, region MemoryRegion) MemoryLifetime {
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
	case RegionPacket, regionPacketRO, regionPacketRW, RegionContext:
		lifetime.Kind = LifetimeInstruction
	default:
		lifetime.Kind = LifetimeUnknown
	}
	return lifetime
}

func memoryRegionsMutable(regions []MemoryRegion) bool {
	if len(regions) == 0 {
		return false
	}
	for _, region := range regions {
		if region.kernel != nil {
			return false
		}
		switch region.Kind {
		case RegionStack, RegionBorrowed, RegionCaptured, RegionGlobal, RegionGlobalData,
			RegionGlobalBSS, RegionMapValue, RegionScratchpad, RegionLocalMap, RegionChannel,
			RegionSliceBacking, RegionOwnedObject, RegionArena, regionPacketRW:
		default:
			return false
		}
	}
	return true
}

func valueMayBeNilIR(value *ValueIR) bool {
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
		case IROpAlloc, IROpMakeSlice, IROpMakeMap, IROpMakeChan:
			return false
		}
	}
	return true
}

func constantInt64IR(function *FunctionIR, id ValueID) (int64, bool) {
	value := function.Value(id)
	if value == nil || !value.IsConst() || value.Const == nil || value.Const.Kind() != constant.Int {
		return 0, false
	}
	return constant.Int64Val(value.Const)
}

func (resolver memoryRegionResolver) fieldRange(function *FunctionIR, field *InstructionIR, base MemoryAccessRange) MemoryAccessRange {
	if resolver.sizes == nil || !base.OffsetKnown || field == nil || len(field.Args) == 0 {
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
	offsets := resolver.sizes.Offsetsof(structFields(structure))
	if field.FieldIdx >= len(offsets) {
		return MemoryAccessRange{}
	}
	base.Offset += offsets[field.FieldIdx]
	base.Size = resolver.sizes.Sizeof(structure.Field(field.FieldIdx).Type())
	base.SizeKnown = base.Size >= 0
	base.ToEnd = false
	return base
}

func (resolver memoryRegionResolver) indexRange(function *FunctionIR, index *InstructionIR, base MemoryAccessRange) MemoryAccessRange {
	if resolver.sizes == nil || index == nil || !base.OffsetKnown || len(index.Args) < 2 {
		return MemoryAccessRange{}
	}
	indexValue, known := constantInt64IR(function, index.Args[1])
	if !known || indexValue < 0 {
		return MemoryAccessRange{}
	}
	baseValue := function.Value(index.Args[0])
	if baseValue == nil {
		return MemoryAccessRange{}
	}
	element, ok := indexAddressElementType(baseValue.Type)
	if !ok {
		return MemoryAccessRange{}
	}
	stride := resolver.sizes.Sizeof(element)
	if stride < 0 || indexValue > (int64(^uint64(0)>>1)-base.Offset)/max(int64(1), stride) {
		return MemoryAccessRange{}
	}
	base.Offset += indexValue * stride
	base.Size = stride
	base.SizeKnown = true
	base.ToEnd = false
	return base
}

func (resolver memoryRegionResolver) sliceRange(function *FunctionIR, slice *InstructionIR, base MemoryAccessRange) MemoryAccessRange {
	if resolver.sizes == nil || slice == nil || !base.OffsetKnown || len(slice.Args) < 3 {
		return MemoryAccessRange{}
	}
	sliceType, ok := types.Unalias(slice.Type).Underlying().(*types.Slice)
	if !ok {
		return MemoryAccessRange{}
	}
	stride := resolver.sizes.Sizeof(sliceType.Elem())
	if stride < 0 {
		return MemoryAccessRange{}
	}
	low := int64(0)
	if slice.Args[1] != NoValue {
		var known bool
		low, known = constantInt64IR(function, slice.Args[1])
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
		high, known := constantInt64IR(function, slice.Args[2])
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

func indexAddressElementType(typ types.Type) (types.Type, bool) {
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

func packetRegion(typ types.Type, path string) RegionKind {
	switch {
	case isContextType(typ, path, "roPacket"):
		return regionPacketRO
	case isContextType(typ, path, "tcPacket"), isContextType(typ, path, "xdpPacket"):
		return regionPacketRW
	}
	return RegionUnknown
}

func memoryElementType(typ types.Type) types.Type {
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

func preservesMemoryRepresentation(source, destination types.Type) bool {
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

func uniqueMemoryRegions(regions []MemoryRegion) []MemoryRegion {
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

func pointerClassForRegions(regions []MemoryRegion, typ types.Type) VerifierPointerClass {
	switch types.Unalias(typ).Underlying().(type) {
	case *types.Pointer, *types.Slice:
	default:
		basic, ok := types.Unalias(typ).Underlying().(*types.Basic)
		if !ok || basic.Kind() != types.String {
			return VerifierScalar
		}
	}
	if len(regions) == 0 {
		return VerifierUnknownPointer
	}
	class := regionPointerClass(regions[0].Kind)
	for _, region := range regions[1:] {
		if regionPointerClass(region.Kind) != class {
			return VerifierUnknownPointer
		}
	}
	return class
}

func regionPointerClass(kind RegionKind) VerifierPointerClass {
	switch kind {
	case RegionStack, RegionSliceBacking:
		return VerifierStackPointer
	case RegionScratchpad, RegionMapValue:
		return VerifierMapValuePointer
	case RegionContext:
		return VerifierContextPointer
	case RegionPacket, regionPacketRO, regionPacketRW:
		return VerifierPacketPointer
	case RegionOwnedObject, RegionKernel:
		return VerifierBTFPointer
	case RegionArena:
		return VerifierArenaPointer
	case RegionGlobal, RegionGlobalData, RegionGlobalBSS, RegionRodata:
		return VerifierMapValuePointer
	default:
		return VerifierUnknownPointer
	}
}

func memoryRegionsMayAlias(left, right MemoryRegion) bool {
	if left.kernel != nil && right.kernel != nil {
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

func memoryRefsMayAlias(left, right MemoryRef) bool {
	if left.Unknown || right.Unknown || len(left.Regions) == 0 || len(right.Regions) == 0 {
		return true
	}
	for _, leftRegion := range left.Regions {
		for _, rightRegion := range right.Regions {
			if memoryRegionsMayAlias(leftRegion, rightRegion) {
				return true
			}
		}
	}
	return false
}

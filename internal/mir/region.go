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
package mir

import (
	"fmt"
	"go/constant"
	"go/token"
	"go/types"
	"reflect"
	"strings"

	"ruraq.dev/internal/isa"
	"ruraq.dev/internal/obj"
)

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
	return resolver.referenceSeen(function, value, make(map[ValueID]bool))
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

func (resolver RegionResolver) referenceSeen(function *Func, id ValueID, seen map[ValueID]bool) MemoryRef {
	if function == nil || id == NoValue || seen[id] {
		return MemoryRef{Unknown: true, PointerClass: isa.VerifierUnknownPointer}
	}
	value := function.Value(id)
	if value == nil {
		return MemoryRef{OriginID: id, FunctionIR: function, Unknown: true, PointerClass: isa.VerifierUnknownPointer}
	}

	seen[id] = true
	defer delete(seen, id)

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
			if global := GlobalFromValue(function, instruction.Args[0], make(map[ValueID]bool)); IsMapPointerValueGlobal(global) {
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
			edgeRef := resolver.referenceSeen(function, edge.Value, seen)
			regions = append(regions, edgeRef.Regions...)
			if firstRange {
				ref.Range = edgeRef.Range
				firstRange = false
			} else if edgeRef.Range != ref.Range {
				ref.Range = MemoryAccessRange{}
			}
		}
	case instruction != nil && instruction.Operation == OpFieldAddr:
		base := resolver.referenceSeen(function, firstArg(instruction), seen)
		regions = base.Regions
		if len(regions) == 0 || regions[0].Kernel == nil {
			ref.Range = resolver.fieldRange(function, instruction, base.Range)
		}
	case instruction != nil && instruction.Operation == OpIndexAddr:
		base := resolver.referenceSeen(function, firstArg(instruction), seen)
		regions = base.Regions
		ref.Range = resolver.indexRange(function, instruction, base.Range)
	case instruction != nil && instruction.Operation == OpSlice:
		base := resolver.referenceSeen(function, firstArg(instruction), seen)
		regions = base.Regions
		ref.Range = resolver.sliceRange(function, instruction, base.Range)
	case instruction != nil && instruction.Operation == OpChangeType:
		if source := function.Value(firstArg(instruction)); source != nil && PreservesMemoryRepresentation(source.Type, value.Type) {
			base := resolver.referenceSeen(function, source.ID, seen)
			regions, ref.Range = base.Regions, base.Range
		}
	case instruction != nil && (instruction.Operation == OpConvert || instruction.Operation == OpMultiConvert):
		if source := function.Value(firstArg(instruction)); source != nil &&
			(PreservesMemoryRepresentation(source.Type, value.Type) || IsUnsafePointerConversion(source.Type, value.Type)) {
			base := resolver.referenceSeen(function, source.ID, seen)
			regions, ref.Range = base.Regions, base.Range
		}
	case instruction != nil && instruction.Operation == OpCall:
		regions = resolver.callResultRegions(function, instruction, seen)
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

func (resolver RegionResolver) callResultRegions(function *Func, instruction *Inst, seen map[ValueID]bool) []MemoryRegion {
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
				return resolver.referenceSeen(function, call.Args[0], seen).Regions
			}
		case "Add":
			if len(call.Args) == 2 {
				return resolver.referenceSeen(function, call.Args[0], seen).Regions
			}
		case "Slice":
			if len(call.Args) == 2 {
				return resolver.referenceSeen(function, call.Args[0], seen).Regions
			}
		case "append":
			if len(call.Args) != 0 {
				return resolver.referenceSeen(function, call.Args[0], seen).Regions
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
		return resolver.referenceSeen(function, call.Args[0], seen).Regions
	}
	if IsUnsafeSliceCall(call) && len(call.Args) == 2 {
		return resolver.referenceSeen(function, call.Args[0], seen).Regions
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
	case function.Name == "CurrentTask" && receiver == nil && obj.TaskProjection.Identifies(result, packagePath):
		return &obj.TaskProjection, true, true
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
	if name != "Alloc" && name != "AllocPages" {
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
	case OpChangeType, OpConvert, OpMultiConvert:
		return GlobalFromValue(function, firstArg(instruction), seen)
	case OpUnOp:
		if instruction.Token == token.MUL {
			return GlobalFromValue(function, firstArg(instruction), seen)
		}
	}
	return nil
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

// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package mir

import (
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"strings"

	"ruraq.dev/internal/obj"
)

// HasHostLayout reports whether st directly declares a structs.HostLayout
// marker field (including type aliases and defined wrapper structs whose
// underlying struct has a single unexported blank structs.hostLayout field).
func HasHostLayout(st *types.Struct) bool { return obj.HasHostLayout(st) }

// IsHostLayoutMarkerType reports whether typ is structs.HostLayout or a
// defined/aliased wrapper struct containing a single unexported blank
// structs.hostLayout field.
func IsHostLayoutMarkerType(typ types.Type) bool { return obj.IsHostLayoutMarkerType(typ) }

// IsZeroSizedMarkerField reports whether a struct field is a zero-sized marker
// such as structs.HostLayout, [0]func(), [0]T, or struct{} that should be
// omitted from BTF_KIND_STRUCT member tables while preserving member offsets.
func IsZeroSizedMarkerField(typ types.Type, sizes types.Sizes) bool {
	return obj.IsZeroSizedMarkerField(typ, sizes)
}

// TypeSizeof returns the byte size of typ, applying C-ABI zero-tail sizing
// when typ is a struct with a direct structs.HostLayout marker (zero-sized
// trailing fields contribute alignment without adding a synthetic 1-byte tail).
func TypeSizeof(typ types.Type, sizes types.Sizes) int64 { return obj.TypeSizeof(typ, sizes) }

// StructOffsets computes field byte offsets for st, matching TypeSizeof for
// structs.HostLayout types and delegating to sizes.Offsetsof otherwise.
func StructOffsets(st *types.Struct, sizes types.Sizes) []int64 {
	return obj.StructOffsets(st, sizes)
}

// ValidateHostLayoutBoundary recursively rejects any Go runtime descriptor
// (*T, unsafe.Pointer, string, []T, map, func, interface, chan) inside a
// structs.HostLayout struct crossing a kernel boundary (BPF map key/value,
// ringbuf event, or zero-copy packet cast).
func ValidateHostLayoutBoundary(typ types.Type) error {
	return obj.ValidateHostLayoutBoundary(typ)
}

// StructFields returns the ordered field slice of structure.
func StructFields(structure *types.Struct) []*types.Var {
	fields := make([]*types.Var, structure.NumFields())
	for index := range fields {
		fields[index] = structure.Field(index)
	}
	return fields
}

// SameHydratedPkg reports whether two type packages represent the same Go package path.
func SameHydratedPkg(a, b *types.Package) bool {
	if a == b {
		return true
	}
	if a == nil || b == nil {
		return false
	}
	return a.Path() == b.Path()
}

// SameHydratedType reports whether a and b are structurally identical Go types,
// accounting for hydrated stdlib types from separate type-checker instances.
func SameHydratedType(a, b types.Type, seen map[[2]types.Type]bool) bool {
	if a == b {
		return true
	}
	if a == nil || b == nil {
		return false
	}
	a, b = types.Unalias(a), types.Unalias(b)
	if types.Identical(a, b) {
		return true
	}
	key := [2]types.Type{a, b}
	if seen[key] {
		return true
	}
	seen[key] = true
	switch ta := a.(type) {
	case *types.Named:
		tb, ok := b.(*types.Named)
		if !ok || ta.Obj() == nil || tb.Obj() == nil {
			return false
		}
		if ta.Obj().Name() != tb.Obj().Name() || !SameHydratedPkg(ta.Obj().Pkg(), tb.Obj().Pkg()) {
			return false
		}
		argsA, argsB := ta.TypeArgs(), tb.TypeArgs()
		if argsA.Len() != argsB.Len() {
			return false
		}
		for i := range argsA.Len() {
			if !SameHydratedType(argsA.At(i), argsB.At(i), seen) {
				return false
			}
		}
		return SameHydratedType(ta.Underlying(), tb.Underlying(), seen)
	case *types.Pointer:
		tb, ok := b.(*types.Pointer)
		return ok && SameHydratedType(ta.Elem(), tb.Elem(), seen)
	case *types.Slice:
		tb, ok := b.(*types.Slice)
		return ok && SameHydratedType(ta.Elem(), tb.Elem(), seen)
	case *types.Array:
		tb, ok := b.(*types.Array)
		return ok && ta.Len() == tb.Len() && SameHydratedType(ta.Elem(), tb.Elem(), seen)
	case *types.Map:
		tb, ok := b.(*types.Map)
		return ok && SameHydratedType(ta.Key(), tb.Key(), seen) && SameHydratedType(ta.Elem(), tb.Elem(), seen)
	case *types.Chan:
		tb, ok := b.(*types.Chan)
		return ok && ta.Dir() == tb.Dir() && SameHydratedType(ta.Elem(), tb.Elem(), seen)
	case *types.Tuple:
		tb, ok := b.(*types.Tuple)
		if !ok || ta.Len() != tb.Len() {
			return false
		}
		for i := range ta.Len() {
			if !SameHydratedType(ta.At(i).Type(), tb.At(i).Type(), seen) {
				return false
			}
		}
		return true
	case *types.Signature:
		tb, ok := b.(*types.Signature)
		if !ok || ta.Variadic() != tb.Variadic() {
			return false
		}
		if (ta.Recv() == nil) != (tb.Recv() == nil) {
			return false
		}
		if ta.Recv() != nil && !SameHydratedType(ta.Recv().Type(), tb.Recv().Type(), seen) {
			return false
		}
		return SameHydratedType(ta.Params(), tb.Params(), seen) && SameHydratedType(ta.Results(), tb.Results(), seen)
	case *types.Struct:
		tb, ok := b.(*types.Struct)
		if !ok || ta.NumFields() != tb.NumFields() {
			return false
		}
		for i := range ta.NumFields() {
			fa, fb := ta.Field(i), tb.Field(i)
			if fa.Name() != fb.Name() || fa.Embedded() != fb.Embedded() || ta.Tag(i) != tb.Tag(i) {
				return false
			}
			if !SameHydratedType(fa.Type(), fb.Type(), seen) {
				return false
			}
		}
		return true
	case *types.Interface:
		tb, ok := b.(*types.Interface)
		if !ok || ta.NumMethods() != tb.NumMethods() {
			return false
		}
		for i := range ta.NumMethods() {
			ma, mb := ta.Method(i), tb.Method(i)
			if ma.Name() != mb.Name() || !SameHydratedType(ma.Type(), mb.Type(), seen) {
				return false
			}
		}
		return true
	case *types.TypeParam:
		tb, ok := b.(*types.TypeParam)
		return ok && ta.Index() == tb.Index()
	}
	return false
}

// SameType reports whether left and right denote the same Go type.
func SameType(left, right types.Type) bool {
	if left == nil || right == nil {
		return left == nil && right == nil
	}
	return types.Identical(left, right) || SameHydratedType(left, right, make(map[[2]types.Type]bool))
}

// TypeContainsTypeParam reports whether typ references any uninstantiated type parameter.
func TypeContainsTypeParam(typ types.Type, seen map[types.Type]bool) bool {
	if typ == nil || seen[typ] {
		return false
	}
	seen[typ] = true
	switch typ := types.Unalias(typ).(type) {
	case *types.TypeParam:
		return true
	case *types.Named:
		for index := range typ.TypeArgs().Len() {
			if TypeContainsTypeParam(typ.TypeArgs().At(index), seen) {
				return true
			}
		}
		return TypeContainsTypeParam(typ.Underlying(), seen)
	case *types.Pointer:
		return TypeContainsTypeParam(typ.Elem(), seen)
	case *types.Array:
		return TypeContainsTypeParam(typ.Elem(), seen)
	case *types.Slice:
		return TypeContainsTypeParam(typ.Elem(), seen)
	case *types.Map:
		return TypeContainsTypeParam(typ.Key(), seen) || TypeContainsTypeParam(typ.Elem(), seen)
	case *types.Chan:
		return TypeContainsTypeParam(typ.Elem(), seen)
	case *types.Struct:
		for index := range typ.NumFields() {
			if TypeContainsTypeParam(typ.Field(index).Type(), seen) {
				return true
			}
		}
	case *types.Tuple:
		for index := range typ.Len() {
			if TypeContainsTypeParam(typ.At(index).Type(), seen) {
				return true
			}
		}
	case *types.Signature:
		return typ.Recv() != nil && TypeContainsTypeParam(typ.Recv().Type(), seen) ||
			TypeContainsTypeParam(typ.Params(), seen) || TypeContainsTypeParam(typ.Results(), seen)
	case *types.Interface:
		for index := range typ.NumMethods() {
			if TypeContainsTypeParam(typ.Method(index).Type(), seen) {
				return true
			}
		}
		for index := range typ.NumEmbeddeds() {
			if TypeContainsTypeParam(typ.EmbeddedType(index), seen) {
				return true
			}
		}
	}
	return false
}

// IsBool reports whether typ has a boolean underlying type.
func IsBool(typ types.Type) bool {
	if typ == nil {
		return false
	}
	basic, ok := types.Unalias(typ).Underlying().(*types.Basic)
	return ok && basic.Info()&types.IsBoolean != 0
}

// IsInteger reports whether typ has an integer underlying type (excluding unsafe.Pointer).
func IsInteger(typ types.Type) bool {
	if typ == nil {
		return false
	}
	basic, ok := types.Unalias(typ).Underlying().(*types.Basic)
	return ok && basic.Info()&types.IsInteger != 0
}

// IsFloat reports whether typ has a floating-point underlying type.
func IsFloat(typ types.Type) bool {
	if typ == nil {
		return false
	}
	basic, ok := types.Unalias(typ).Underlying().(*types.Basic)
	return ok && basic.Info()&types.IsFloat != 0
}

// IsComplex reports whether typ has a complex underlying type.
func IsComplex(typ types.Type) bool {
	if typ == nil {
		return false
	}
	basic, ok := types.Unalias(typ).Underlying().(*types.Basic)
	return ok && basic.Info()&types.IsComplex != 0
}

// IsScalar reports whether typ is a boolean, integer, or floating-point type.
func IsScalar(typ types.Type) bool {
	return IsBool(typ) || IsInteger(typ) || IsFloat(typ)
}

// IsStringType reports whether typ is a string type.
func IsStringType(typ types.Type) bool {
	if typ == nil {
		return false
	}
	basic, ok := types.Unalias(typ).Underlying().(*types.Basic)
	return ok && (basic.Kind() == types.String || basic.Kind() == types.UntypedString)
}

// IsErrorType reports whether typ is the predeclared Go error interface.
func IsErrorType(typ types.Type) bool {
	if typ == nil {
		return false
	}
	errObj := types.Universe.Lookup("error")
	if errObj == nil {
		return false
	}
	return types.Identical(types.Unalias(typ), errObj.Type())
}

// IsInterfaceType reports whether typ has an interface underlying type.
func IsInterfaceType(typ types.Type) bool {
	if typ == nil {
		return false
	}
	_, ok := types.Unalias(typ).Underlying().(*types.Interface)
	return ok
}

// IsSliceType reports whether typ has a slice underlying type.
func IsSliceType(typ types.Type) bool {
	if typ == nil {
		return false
	}
	_, ok := types.Unalias(typ).Underlying().(*types.Slice)
	return ok
}

// IsPointerType reports whether typ has a pointer underlying type.
func IsPointerType(typ types.Type) bool {
	if typ == nil {
		return false
	}
	_, ok := types.Unalias(typ).Underlying().(*types.Pointer)
	return ok
}

// IsUnsafePointerType reports whether typ is unsafe.Pointer.
func IsUnsafePointerType(typ types.Type) bool {
	if typ == nil {
		return false
	}
	basic, ok := types.Unalias(typ).Underlying().(*types.Basic)
	return ok && basic.Kind() == types.UnsafePointer
}

// IsChannelType reports whether typ has a channel underlying type.
func IsChannelType(typ types.Type) bool {
	if typ == nil {
		return false
	}
	_, ok := types.Unalias(typ).Underlying().(*types.Chan)
	return ok
}

// IsMapParameterType reports whether typ has a map underlying type.
func IsMapParameterType(typ types.Type) bool {
	if typ == nil {
		return false
	}
	_, ok := types.Unalias(typ).Underlying().(*types.Map)
	return ok
}

// IsNetipType reports whether typ is net/netip.Addr, AddrPort, or Prefix.
func IsNetipType(typ types.Type) bool {
	if typ == nil {
		return false
	}
	named, ok := types.Unalias(typ).(*types.Named)
	if !ok || named.Obj() == nil || named.Obj().Pkg() == nil || named.Obj().Pkg().Path() != "net/netip" {
		return false
	}
	switch named.Obj().Name() {
	case "Addr", "AddrPort", "Prefix":
		return true
	default:
		return false
	}
}

// IsMemoryType reports whether typ is a fixed-size value type that can be stored
// directly in BPF memory (scalars, complex, error, netip, and arrays/structs thereof).
func IsMemoryType(typ types.Type) bool {
	if IsScalar(typ) || IsComplex(typ) || IsErrorType(typ) || IsNetipType(typ) {
		return true
	}
	if typ == nil {
		return false
	}
	switch typ := types.Unalias(typ).Underlying().(type) {
	case *types.Array:
		if typ.Len() == 0 {
			return true
		}
		return IsMemoryType(typ.Elem())
	case *types.Struct:
		for index := range typ.NumFields() {
			if !IsMemoryType(typ.Field(index).Type()) {
				return false
			}
		}
		return true
	default:
		return false
	}
}

// IsAggregateType reports whether typ is a fixed aggregate (array, struct, complex, or netip).
func IsAggregateType(typ types.Type) bool {
	if IsNetipType(typ) {
		return true
	}
	if typ == nil {
		return false
	}
	switch underlying := types.Unalias(typ).Underlying().(type) {
	case *types.Array, *types.Struct:
		return IsMemoryType(typ)
	case *types.Basic:
		return underlying.Info()&types.IsComplex != 0
	default:
		return false
	}
}

// IsLocalAllocStructType reports whether typ is a supported local allocation type.
func IsLocalAllocStructType(typ types.Type) bool {
	return isLocalAllocStructTypeSeen(typ, make(map[types.Type]bool))
}

func isLocalAllocStructTypeSeen(typ types.Type, seen map[types.Type]bool) bool {
	if typ == nil {
		return false
	}
	typ = types.Unalias(typ)
	if seen[typ] {
		return true
	}
	seen[typ] = true
	defer delete(seen, typ)
	if IsMemoryType(typ) || IsStringType(typ) || IsErrorType(typ) {
		return true
	}
	switch u := typ.Underlying().(type) {
	case *types.Slice:
		return isLocalAllocStructTypeSeen(u.Elem(), seen)
	case *types.Pointer:
		return isLocalAllocStructTypeSeen(u.Elem(), seen)
	case *types.Array:
		if u.Len() == 0 {
			return true
		}
		return isLocalAllocStructTypeSeen(u.Elem(), seen)
	case *types.Interface:
		return u.NumMethods() == 0
	case *types.Struct:
		for i := range u.NumFields() {
			if !isLocalAllocStructTypeSeen(u.Field(i).Type(), seen) {
				return false
			}
		}
		return true
	default:
		return false
	}
}

// IsContextType reports whether typ is *<packagePath>.<name>.
func IsContextType(typ types.Type, packagePath, name string) bool {
	if typ == nil {
		return false
	}
	pointer, ok := types.Unalias(typ).Underlying().(*types.Pointer)
	if !ok {
		return false
	}
	marker, ok := types.Unalias(pointer.Elem()).(*types.Named)
	return ok && marker.Obj().Name() == name && marker.Obj().Pkg() != nil && marker.Obj().Pkg().Path() == packagePath
}

// IsNamedPointerType reports whether typ is *<packagePath>.<name>.
func IsNamedPointerType(typ types.Type, packagePath, name string) bool {
	if typ == nil {
		return false
	}
	ptr, ok := types.Unalias(typ).Underlying().(*types.Pointer)
	if !ok {
		return false
	}
	named, ok := types.Unalias(ptr.Elem()).(*types.Named)
	return ok && named.Obj() != nil && named.Obj().Pkg() != nil &&
		named.Obj().Pkg().Path() == packagePath && named.Obj().Name() == name
}

// IsKernelSocketPointerType reports whether typ is a supported kernel socket
// pointer (*net.UDPConn, *net.conn, or *<packagePath>.kernelSocket).
func IsKernelSocketPointerType(typ types.Type, packagePath string) bool {
	if typ == nil {
		return false
	}
	if packagePath != "" && IsNamedPointerType(typ, packagePath, "kernelSocket") {
		return true
	}
	ptr, ok := types.Unalias(typ).Underlying().(*types.Pointer)
	if !ok {
		return false
	}
	named, ok := types.Unalias(ptr.Elem()).(*types.Named)
	return ok && named.Obj() != nil && named.Obj().Pkg() != nil &&
		named.Obj().Pkg().Path() == "net" && (named.Obj().Name() == "UDPConn" || named.Obj().Name() == "conn")
}

// IsIOReaderAtType reports whether typ is the standard io.ReaderAt interface.
func IsIOReaderAtType(typ types.Type) bool {
	if typ == nil {
		return false
	}
	named, ok := types.Unalias(typ).(*types.Named)
	return ok && named.Obj() != nil && named.Obj().Pkg() != nil &&
		named.Obj().Pkg().Path() == "io" && named.Obj().Name() == "ReaderAt"
}

// IsSpecializableIOInterfaceType reports whether typ is a single-method
// interface structurally matching io.ReaderAt (ReadAt([]byte, int64) (int, error))
// or io.Writer (Write([]byte) (int, error)), regardless of package origin.
func IsSpecializableIOInterfaceType(typ types.Type) bool {
	if typ == nil {
		return false
	}
	iface, ok := types.Unalias(typ).Underlying().(*types.Interface)
	if !ok || iface.NumMethods() != 1 {
		return false
	}
	m := iface.Method(0)
	sig, ok := m.Type().(*types.Signature)
	if !ok || sig.Variadic() || sig.Results().Len() != 2 {
		return false
	}
	if !types.Identical(types.Unalias(sig.Results().At(0).Type()), types.Typ[types.Int]) ||
		!IsErrorType(sig.Results().At(1).Type()) {
		return false
	}
	switch m.Name() {
	case "Write":
		if sig.Params().Len() != 1 {
			return false
		}
		sl, ok := types.Unalias(sig.Params().At(0).Type()).Underlying().(*types.Slice)
		return ok && types.Identical(types.Unalias(sl.Elem()), types.Typ[types.Byte])
	case "ReadAt":
		if sig.Params().Len() != 2 {
			return false
		}
		sl, ok := types.Unalias(sig.Params().At(0).Type()).Underlying().(*types.Slice)
		return ok && types.Identical(types.Unalias(sl.Elem()), types.Typ[types.Byte]) &&
			types.Identical(types.Unalias(sig.Params().At(1).Type()), types.Typ[types.Int64])
	default:
		return false
	}
}

// SupportedInterfaceConcreteValue reports whether typ can be held as a concrete
// value in a statically specialized interface.
func SupportedInterfaceConcreteValue(typ types.Type) bool {
	if IsScalar(typ) {
		return true
	}
	pointer, ok := types.Unalias(typ).Underlying().(*types.Pointer)
	return ok && (IsMemoryType(pointer.Elem()) || IsKernelSocketPointerType(typ, ""))
}

// IdenticalMethodSignature reports whether actual has the same parameter and
// result types (and variadic flag) as interfaceMethod.
func IdenticalMethodSignature(actual, interfaceMethod *types.Signature) bool {
	if actual == nil || interfaceMethod == nil || actual.Variadic() != interfaceMethod.Variadic() ||
		actual.Params().Len() != interfaceMethod.Params().Len() || actual.Results().Len() != interfaceMethod.Results().Len() {
		return false
	}
	for index := range actual.Params().Len() {
		if !types.Identical(types.Unalias(actual.Params().At(index).Type()), types.Unalias(interfaceMethod.Params().At(index).Type())) {
			return false
		}
	}
	for index := range actual.Results().Len() {
		if !types.Identical(types.Unalias(actual.Results().At(index).Type()), types.Unalias(interfaceMethod.Results().At(index).Type())) {
			return false
		}
	}
	return true
}

// ContainsIdenticalType reports whether typesSeen contains a type identical to typ.
func ContainsIdenticalType(typesSeen []types.Type, typ types.Type) bool {
	for _, seen := range typesSeen {
		if types.Identical(types.Unalias(seen), types.Unalias(typ)) {
			return true
		}
	}
	return false
}

// IdenticalFunctionTypes reports whether left and right have identical
// underlying function signatures.
func IdenticalFunctionTypes(left, right types.Type) bool {
	if left == nil || right == nil {
		return false
	}
	leftSignature, leftOK := types.Unalias(left).Underlying().(*types.Signature)
	rightSignature, rightOK := types.Unalias(right).Underlying().(*types.Signature)
	return leftOK && rightOK && types.Identical(leftSignature, rightSignature)
}

// EmbedEntry describes one file or synthesized directory matched by //go:embed.
type EmbedEntry struct {
	Name string   // forward-slash path relative to package directory; trailing "/" for synthesized dirs
	Data []byte   // nil for synthesized directories
	Hash [16]byte // truncated sha256.Sum256(data); zero for directories
}

// MaxRodataBlobBytes is the maximum byte size of a single frozen .rodata table.
const MaxRodataBlobBytes = 256 * 1024

// Tagged BPF sentinel error encodings shared between static global freezing
// and backend error lowering.
const (
	BPFErrorTagSentinel       uint64 = 2 << 32
	BPFSentinelErrEmpty       uint64 = BPFErrorTagSentinel | 1
	BPFSentinelErrUnavailable uint64 = BPFErrorTagSentinel | 2
	BPFSentinelErrShortWrite  uint64 = BPFErrorTagSentinel | 3
	BPFSentinelErrEOF         uint64 = BPFErrorTagSentinel | 4
)

// RodataKey deduplicates identical byte blobs placed in .rodata at a given alignment.
type RodataKey struct {
	Data  string
	Align int
}

// GlobalAddress records the ELF data section and byte layout of one global variable.
type GlobalAddress struct {
	Section   string
	Offset    int64
	Size      int64
	Alignment int
}

// RodataSliceInfo describes an immutable or writable package-level slice
// materialized into .rodata or .data.
type RodataSliceInfo struct {
	ElemType types.Type
	Length   int64
	Stride   int64
	Align    int
	Offset   int64
	Raw      []byte
}

// RodataStructPtrInfo describes an immutable package-level *Struct global
// frozen into .rodata.
type RodataStructPtrInfo struct {
	StructType   *types.Struct
	ScalarFields map[int]constant.Value
	SliceFields  map[int]RodataSliceInfo
}

// RodataStructPtrSliceInfo describes an immutable package-level []*Struct slice.
type RodataStructPtrSliceInfo struct {
	ElemType types.Type
	Elems    []RodataStructPtrInfo
}

// RodataStringEntry describes one immutable string frozen into .rodata.
type RodataStringEntry struct {
	Value  string
	Offset int64
	Length int64
}

// RodataStringSliceInfo describes an immutable package-level []string slice.
type RodataStringSliceInfo struct {
	ElemType types.Type
	Elems    []RodataStringEntry
}

// RodataStructPtrFieldInfo describes a pointer field inside an immutable
// .rodata struct value.
type RodataStructPtrFieldInfo struct {
	ElemType  types.Type
	IsNil     bool
	Offset    int64
	Size      int64
	StructPtr *RodataStructPtrInfo
}

// RodataMemFieldInfo describes a memory-typed field or pointer frozen into .rodata.
type RodataMemFieldInfo struct {
	Type   types.Type
	Offset int64
	Size   int64
	Raw    []byte
}

// RodataStructValInfo describes an immutable package-level struct value global
// frozen into .rodata.
type RodataStructValInfo struct {
	StructType   *types.Struct
	ScalarFields map[int]constant.Value
	StringFields map[int]RodataStringEntry
	PtrFields    map[int]RodataStructPtrFieldInfo
	NestedFields map[int]RodataStructValInfo
	MemFields    map[int]RodataMemFieldInfo
}

// RodataUniqueHandleInfo describes a canonical immutable unique.Handle[T] global.
type RodataUniqueHandleInfo struct {
	ElemType     types.Type
	IsNil        bool
	Offset       int64
	Size         int64
	CanonicalKey string
	StructVal    *RodataStructValInfo
}

// RodataStringMapEntry describes one constant entry in an immutable map[string]V.
type RodataStringMapEntry struct {
	Key       string
	Value     uint64
	StrValue  string
	StrOffset int64
}

// RodataStringMapInfo describes an immutable package-level map[string]V table.
type RodataStringMapInfo struct {
	ValType types.Type
	Entries []RodataStringMapEntry
}

// RodataEmbedFSInfo describes a materialized //go:embed embed.FS in .rodata.
type RodataEmbedFSInfo struct {
	FilesSliceOffset int64
	FilesArrayOffset int64
	Count            int64
	MaxFileLen       int64
	Entries          []EmbedEntry
}

// RodataErrorSentinelInfo describes a canonical errors.New("...") global in .rodata.
type RodataErrorSentinelInfo struct {
	Message   string
	StrOffset int64
	StrLen    int64
	ObjOffset int64
}

// FoldedOnceValueKind classifies one frozen return slot of a package-level
// sync.OnceValue[T] or sync.OnceValues[T1, T2] global.
type FoldedOnceValueKind int

const (
	FoldedOnceValueNil FoldedOnceValueKind = iota
	FoldedOnceValueScalar
	FoldedOnceValueString
	FoldedOnceValueMem
	FoldedOnceValuePtr
	FoldedOnceValueSlice
	FoldedOnceValueStringSlice
	FoldedOnceValueStringMap
)

// FoldedOnceValueResult describes one compile-time frozen return value of a
// folded sync.OnceValue or sync.OnceValues package global.
type FoldedOnceValueResult struct {
	Kind        FoldedOnceValueKind
	Type        types.Type
	IsNil       bool
	Scalar      constant.Value
	ScalarBits  uint64
	String      RodataStringEntry
	Mem         RodataMemFieldInfo
	Align       int
	Slice       RodataSliceInfo
	StringSlice RodataStringSliceInfo
	StringMap   RodataStringMapInfo
}

// FoldedOnceValueInfo describes the frozen return values of a compile-time
// evaluated sync.OnceValue (1 result) or sync.OnceValues (2 results) global.
type FoldedOnceValueInfo struct {
	Results []FoldedOnceValueResult
}

// GlobalLayout holds the static global variable layout and frozen .rodata
// metadata produced by the loader and consumed by analysis and lowering.
type GlobalLayout struct {
	Module *Module

	NetipValuesIR           map[*Global]any
	RodataSlicesIR          map[*Global]RodataSliceInfo
	DataSlicesIR            map[*Global]RodataSliceInfo
	RodataStringsIR         map[*Global]RodataStringEntry
	RodataEmbedFSIR         map[*Global]RodataEmbedFSInfo
	RodataErrorSentinelsIR  map[*Global]RodataErrorSentinelInfo
	RodataMemPtrsIR         map[*Global]RodataMemFieldInfo
	HydratedFuncGlobalsIR   map[*Global]ast.Expr
	RodataStructPtrsIR      map[*Global]RodataStructPtrInfo
	RodataStructPtrSlicesIR map[*Global]RodataStructPtrSliceInfo
	RodataStringSlicesIR    map[*Global]RodataStringSliceInfo
	RodataStructValsIR      map[*Global]RodataStructValInfo
	RodataUniqueHandlesIR   map[*Global]RodataUniqueHandleInfo
	RodataStringMapsIR      map[*Global]RodataStringMapInfo
	FoldedSyncOnceIR        map[*Global]bool
	FoldedOnceFuncsIR       map[*Global]bool
	FoldedOnceValuesIR      map[*Global]FoldedOnceValueInfo
	Locations               map[*Global]GlobalAddress
	UsedIR                  map[*Global]bool

	GlobalByObject map[*types.Var]*Global

	Sections []obj.DataSection
}

// NewGlobalLayout allocates an empty GlobalLayout.
func NewGlobalLayout() *GlobalLayout {
	return &GlobalLayout{
		NetipValuesIR:           make(map[*Global]any),
		RodataSlicesIR:          make(map[*Global]RodataSliceInfo),
		DataSlicesIR:            make(map[*Global]RodataSliceInfo),
		RodataStringsIR:         make(map[*Global]RodataStringEntry),
		RodataEmbedFSIR:         make(map[*Global]RodataEmbedFSInfo),
		RodataErrorSentinelsIR:  make(map[*Global]RodataErrorSentinelInfo),
		RodataMemPtrsIR:         make(map[*Global]RodataMemFieldInfo),
		HydratedFuncGlobalsIR:   make(map[*Global]ast.Expr),
		RodataStructPtrsIR:      make(map[*Global]RodataStructPtrInfo),
		RodataStructPtrSlicesIR: make(map[*Global]RodataStructPtrSliceInfo),
		RodataStringSlicesIR:    make(map[*Global]RodataStringSliceInfo),
		RodataStructValsIR:      make(map[*Global]RodataStructValInfo),
		RodataUniqueHandlesIR:   make(map[*Global]RodataUniqueHandleInfo),
		RodataStringMapsIR:      make(map[*Global]RodataStringMapInfo),
		FoldedSyncOnceIR:        make(map[*Global]bool),
		FoldedOnceFuncsIR:       make(map[*Global]bool),
		FoldedOnceValuesIR:      make(map[*Global]FoldedOnceValueInfo),
		Locations:               make(map[*Global]GlobalAddress),
		UsedIR:                  make(map[*Global]bool),
		GlobalByObject:          make(map[*types.Var]*Global),
	}
}

// BindModuleGlobals interns every *Global in module against layout.
func (layout *GlobalLayout) BindModuleGlobals(module *Module) {
	if layout == nil {
		return
	}
	layout.Module = module
	if module != nil {
		for index, global := range module.Globals {
			module.Globals[index] = layout.InternGlobal(global)
		}
		for _, function := range module.Functions {
			for _, value := range function.Values {
				if value != nil && value.Kind == ValGlobal {
					value.Global = layout.InternGlobal(value.Global)
				}
			}
		}
	}
}

// InternGlobal deduplicates global by its *types.Var identity.
func (layout *GlobalLayout) InternGlobal(global *Global) *Global {
	if layout == nil || global == nil {
		return nil
	}
	if global.Object != nil {
		if current := layout.GlobalByObject[global.Object]; current != nil {
			return current
		}
		layout.GlobalByObject[global.Object] = global
	}
	return global
}

// GlobalForObject returns the interned *Global for object, creating one if needed.
func (layout *GlobalLayout) GlobalForObject(object *types.Var) *Global {
	if layout == nil || object == nil {
		return nil
	}
	if global := layout.GlobalByObject[object]; global != nil {
		return global
	}
	pkgPath := ""
	if object.Pkg() != nil {
		pkgPath = object.Pkg().Path()
	}
	global := &Global{Name: object.Name(), PkgPath: pkgPath, Type: object.Type(), Object: object, Pos: object.Pos()}
	layout.GlobalByObject[object] = global
	return global
}

// MarkUsed marks global as referenced by the compiled module.
func (layout *GlobalLayout) MarkUsed(global *Global) {
	if layout == nil || global == nil {
		return
	}
	layout.UsedIR[global] = true
}

// SetAddress records the ELF data section placement for global.
func (layout *GlobalLayout) SetAddress(global *Global, address GlobalAddress) {
	if layout == nil || global == nil {
		return
	}
	layout.Locations[global] = address
}

// IsUsed reports whether global is referenced by the compiled module.
func (layout *GlobalLayout) IsUsed(global *Global) bool {
	return layout != nil && global != nil && layout.UsedIR[global]
}

// SectionsForUsedGlobals returns the data sections referenced by used globals.
func (layout *GlobalLayout) SectionsForUsedGlobals() []obj.DataSection {
	if layout == nil || len(layout.UsedIR) == 0 {
		return nil
	}
	usedSections := make(map[string]bool)
	for global := range layout.UsedIR {
		if location, ok := layout.Locations[global]; ok {
			usedSections[location.Section] = true
		}
	}
	var sections []obj.DataSection
	for _, section := range layout.Sections {
		if usedSections[section.Name] {
			sections = append(sections, section)
		}
	}
	return sections
}

// HasUsedGlobals reports whether any used global has a concrete section placement.
func (layout *GlobalLayout) HasUsedGlobals() bool {
	if layout == nil {
		return false
	}
	for global := range layout.UsedIR {
		if location, ok := layout.Locations[global]; ok && location.Section != "" {
			return true
		}
	}
	return false
}

// Address returns the ELF data section placement for global.
func (layout *GlobalLayout) Address(global *Global) (GlobalAddress, bool) {
	if layout == nil || global == nil {
		return GlobalAddress{}, false
	}
	address, ok := layout.Locations[global]
	return address, ok
}

// IsGlobalDataSection reports whether name is a compiler-managed global data section.
func IsGlobalDataSection(name string) bool {
	return name == ".data" || name == ".bss" || strings.HasPrefix(name, ".rodata") || strings.HasPrefix(name, ".bss.")
}

// ConstantInt64Value extracts an exact signed 64-bit integer from val.
func ConstantInt64Value(val *Value) (int64, bool) {
	if val == nil || !val.IsConst() || val.Const == nil || val.Const.Kind() != constant.Int {
		return 0, false
	}
	return constant.Int64Val(val.Const)
}

// RodataStructPtrGlobalForValue returns the global and metadata when val is a
// load (*global) of an immutable package-level struct pointer stored in .rodata,
// or a constant-indexed element of an immutable []*Struct .rodata slice.
func RodataStructPtrGlobalForValue(fn *Func, val *Value, globals *GlobalLayout) (*Global, RodataStructPtrInfo, bool) {
	if fn == nil || val == nil || globals == nil || (len(globals.RodataStructPtrsIR) == 0 && len(globals.RodataStructPtrSlicesIR) == 0) {
		return nil, RodataStructPtrInfo{}, false
	}
	if val.Def == nil || val.Def.Operation != OpUnOp || val.Def.Token != token.MUL || len(val.Def.Args) != 1 {
		return nil, RodataStructPtrInfo{}, false
	}
	op := fn.Value(val.Def.Args[0])
	if op == nil {
		return nil, RodataStructPtrInfo{}, false
	}
	if op.Kind == ValGlobal && op.Global != nil {
		info, ok := globals.RodataStructPtrsIR[op.Global]
		if !ok {
			return nil, RodataStructPtrInfo{}, false
		}
		return op.Global, info, true
	}
	if op.Def != nil && op.Def.Operation == OpIndexAddr && len(op.Def.Args) == 2 {
		g, sliceInfo, ok := RodataStructPtrSliceGlobalForValue(fn, fn.Value(op.Def.Args[0]), globals)
		if !ok {
			return nil, RodataStructPtrInfo{}, false
		}
		idx, ok := RodataConstantInt64(fn, fn.Value(op.Def.Args[1]), globals)
		if !ok || idx < 0 || int(idx) >= len(sliceInfo.Elems) {
			return nil, RodataStructPtrInfo{}, false
		}
		return g, sliceInfo.Elems[idx], true
	}
	return nil, RodataStructPtrInfo{}, false
}

// RodataStructPtrSliceGlobalForValue returns the global and metadata when val
// is a load (*global) of an immutable package-level []*Struct slice stored in
// .rodata, or a constant subslice thereof.
func RodataStructPtrSliceGlobalForValue(fn *Func, val *Value, globals *GlobalLayout) (*Global, RodataStructPtrSliceInfo, bool) {
	if fn == nil || val == nil || globals == nil || len(globals.RodataStructPtrSlicesIR) == 0 || val.Def == nil {
		return nil, RodataStructPtrSliceInfo{}, false
	}
	if val.Def.Operation == OpSlice && len(val.Def.Args) >= 1 {
		g, baseInfo, ok := RodataStructPtrSliceGlobalForValue(fn, fn.Value(val.Def.Args[0]), globals)
		if !ok {
			return nil, RodataStructPtrSliceInfo{}, false
		}
		lo := int64(0)
		if len(val.Def.Args) >= 2 && val.Def.Args[1] != NoValue {
			v, ok := RodataConstantInt64(fn, fn.Value(val.Def.Args[1]), globals)
			if !ok || v < 0 || v > int64(len(baseInfo.Elems)) {
				return nil, RodataStructPtrSliceInfo{}, false
			}
			lo = v
		}
		hi := int64(len(baseInfo.Elems))
		if len(val.Def.Args) >= 3 && val.Def.Args[2] != NoValue {
			v, ok := RodataConstantInt64(fn, fn.Value(val.Def.Args[2]), globals)
			if !ok || v < lo || v > int64(len(baseInfo.Elems)) {
				return nil, RodataStructPtrSliceInfo{}, false
			}
			hi = v
		}
		return g, RodataStructPtrSliceInfo{
			ElemType: baseInfo.ElemType,
			Elems:    baseInfo.Elems[lo:hi],
		}, true
	}
	if val.Def.Operation != OpUnOp || val.Def.Token != token.MUL || len(val.Def.Args) != 1 {
		return nil, RodataStructPtrSliceInfo{}, false
	}
	op := fn.Value(val.Def.Args[0])
	if op == nil || op.Kind != ValGlobal || op.Global == nil {
		return nil, RodataStructPtrSliceInfo{}, false
	}
	info, ok := globals.RodataStructPtrSlicesIR[op.Global]
	if !ok {
		return nil, RodataStructPtrSliceInfo{}, false
	}
	return op.Global, info, true
}

// RodataStringSliceGlobalForValue returns the global and metadata when val is
// a load (*global) of an immutable package-level []string slice stored in
// .rodata, a folded sync.OnceValue []string result, or a constant subslice thereof.
func RodataStringSliceGlobalForValue(fn *Func, val *Value, globals *GlobalLayout) (*Global, RodataStringSliceInfo, bool) {
	if fn == nil || val == nil || globals == nil || (len(globals.RodataStringSlicesIR) == 0 && len(globals.FoldedOnceValuesIR) == 0) || val.Def == nil {
		return nil, RodataStringSliceInfo{}, false
	}
	if g, res, ok := FoldedOnceValueResultForValue(fn, val, globals); ok && res.Kind == FoldedOnceValueStringSlice {
		return g, res.StringSlice, true
	}
	if val.Def.Operation == OpSlice && len(val.Def.Args) >= 1 {
		g, baseInfo, ok := RodataStringSliceGlobalForValue(fn, fn.Value(val.Def.Args[0]), globals)
		if !ok {
			return nil, RodataStringSliceInfo{}, false
		}
		lo := int64(0)
		if len(val.Def.Args) >= 2 && val.Def.Args[1] != NoValue {
			v, ok := RodataConstantInt64(fn, fn.Value(val.Def.Args[1]), globals)
			if !ok || v < 0 || v > int64(len(baseInfo.Elems)) {
				return nil, RodataStringSliceInfo{}, false
			}
			lo = v
		}
		hi := int64(len(baseInfo.Elems))
		if len(val.Def.Args) >= 3 && val.Def.Args[2] != NoValue {
			v, ok := RodataConstantInt64(fn, fn.Value(val.Def.Args[2]), globals)
			if !ok || v < lo || v > int64(len(baseInfo.Elems)) {
				return nil, RodataStringSliceInfo{}, false
			}
			hi = v
		}
		return g, RodataStringSliceInfo{
			ElemType: baseInfo.ElemType,
			Elems:    baseInfo.Elems[lo:hi],
		}, true
	}
	if val.Def.Operation != OpUnOp || val.Def.Token != token.MUL || len(val.Def.Args) != 1 {
		return nil, RodataStringSliceInfo{}, false
	}
	op := fn.Value(val.Def.Args[0])
	if op == nil || op.Kind != ValGlobal || op.Global == nil {
		return nil, RodataStringSliceInfo{}, false
	}
	info, ok := globals.RodataStringSlicesIR[op.Global]
	if !ok {
		return nil, RodataStringSliceInfo{}, false
	}
	return op.Global, info, true
}

// RodataStructValGlobalForValue returns the global and metadata when val is
// an immutable package-level struct value (or its address) stored in .rodata.
func RodataStructValGlobalForValue(fn *Func, val *Value, globals *GlobalLayout) (*Global, RodataStructValInfo, bool) {
	if fn == nil || val == nil || globals == nil || len(globals.RodataStructValsIR) == 0 {
		return nil, RodataStructValInfo{}, false
	}
	if val.Kind == ValGlobal && val.Global != nil {
		info, ok := globals.RodataStructValsIR[val.Global]
		if ok {
			return val.Global, info, true
		}
	}
	if val.Def != nil && val.Def.Operation == OpUnOp && val.Def.Token == token.MUL && len(val.Def.Args) == 1 {
		op := fn.Value(val.Def.Args[0])
		if op != nil && op.Kind == ValGlobal && op.Global != nil {
			info, ok := globals.RodataStructValsIR[op.Global]
			if ok {
				return op.Global, info, true
			}
		}
	}
	return nil, RodataStructValInfo{}, false
}

// RodataStructValFieldPtrForValue returns the canonical .rodata pointer field
// metadata when val loads a *T pointer field from an immutable .rodata struct
// value global.
func RodataStructValFieldPtrForValue(fn *Func, val *Value, globals *GlobalLayout) (RodataStructPtrFieldInfo, bool) {
	if fn == nil || val == nil || val.Def == nil || globals == nil || len(globals.RodataStructValsIR) == 0 {
		return RodataStructPtrFieldInfo{}, false
	}
	if val.Def.Operation == OpUnOp && val.Def.Token == token.MUL && len(val.Def.Args) == 1 {
		fa := fn.Value(val.Def.Args[0])
		if fa != nil && fa.Def != nil && fa.Def.Operation == OpFieldAddr && len(fa.Def.Args) == 1 {
			if _, info, ok := RodataStructValGlobalForValue(fn, fn.Value(fa.Def.Args[0]), globals); ok {
				pf, ok := info.PtrFields[fa.Def.FieldIdx]
				return pf, ok
			}
		}
	}
	if val.Def.Operation == OpField && len(val.Def.Args) == 1 {
		if _, info, ok := RodataStructValGlobalForValue(fn, fn.Value(val.Def.Args[0]), globals); ok {
			pf, ok := info.PtrFields[val.Def.FieldIdx]
			return pf, ok
		}
	}
	return RodataStructPtrFieldInfo{}, false
}

// RodataUniqueHandleGlobalForValue returns the global and canonical .rodata
// handle metadata when val is a load (*global) of an immutable unique.Handle[T].
func RodataUniqueHandleGlobalForValue(fn *Func, val *Value, globals *GlobalLayout) (*Global, RodataUniqueHandleInfo, bool) {
	if fn == nil || val == nil || globals == nil || len(globals.RodataUniqueHandlesIR) == 0 {
		return nil, RodataUniqueHandleInfo{}, false
	}
	if val.Kind == ValGlobal && val.Global != nil {
		info, ok := globals.RodataUniqueHandlesIR[val.Global]
		if ok {
			return val.Global, info, true
		}
	}
	if val.Def != nil && val.Def.Operation == OpUnOp && val.Def.Token == token.MUL && len(val.Def.Args) == 1 {
		op := fn.Value(val.Def.Args[0])
		if op != nil && op.Kind == ValGlobal && op.Global != nil {
			info, ok := globals.RodataUniqueHandlesIR[op.Global]
			if ok {
				return op.Global, info, true
			}
		}
	}
	return nil, RodataUniqueHandleInfo{}, false
}

// RodataStructPtrScalarFieldForValue returns the compile-time constant value
// when val loads a scalar field of an immutable .rodata struct pointer global.
func RodataStructPtrScalarFieldForValue(fn *Func, val *Value, globals *GlobalLayout) (constant.Value, bool) {
	if fn == nil || val == nil || globals == nil || (len(globals.RodataStructPtrsIR) == 0 && len(globals.RodataStructPtrSlicesIR) == 0) {
		return nil, false
	}
	if val.Def == nil || val.Def.Operation != OpUnOp || val.Def.Token != token.MUL || len(val.Def.Args) != 1 {
		return nil, false
	}
	fa := fn.Value(val.Def.Args[0])
	if fa == nil || fa.Def == nil || fa.Def.Operation != OpFieldAddr || len(fa.Def.Args) != 1 {
		return nil, false
	}
	_, spInfo, ok := RodataStructPtrGlobalForValue(fn, fn.Value(fa.Def.Args[0]), globals)
	if !ok {
		return nil, false
	}
	cv, ok := spInfo.ScalarFields[fa.Def.FieldIdx]
	return cv, ok
}

// RodataConstantInt64 returns an exact int64 constant from val, including
// scalar fields of immutable .rodata struct pointer globals and folded
// sync.OnceValue integer results.
func RodataConstantInt64(fn *Func, val *Value, globals *GlobalLayout) (int64, bool) {
	if v, ok := ConstantInt64Value(val); ok {
		return v, true
	}
	if cv, ok := RodataStructPtrScalarFieldForValue(fn, val, globals); ok && cv != nil && cv.Kind() == constant.Int {
		if v, ok := constant.Int64Val(cv); ok {
			return v, true
		}
	}
	if _, res, ok := FoldedOnceValueResultForValue(fn, val, globals); ok &&
		res.Kind == FoldedOnceValueScalar && res.Scalar != nil && res.Scalar.Kind() == constant.Int {
		if v, ok := constant.Int64Val(res.Scalar); ok {
			return v, true
		}
	}
	return 0, false
}

// RodataSliceGlobalForValue returns the global and metadata when val is a
// load (*global) of an immutable package-level slice stored in .rodata, a slice
// field loaded from an immutable .rodata struct pointer, a folded
// sync.OnceValue slice result, or a constant subslice of any of them.
func RodataSliceGlobalForValue(fn *Func, val *Value, globals *GlobalLayout) (*Global, RodataSliceInfo, bool) {
	if fn == nil || val == nil || globals == nil ||
		(len(globals.RodataSlicesIR) == 0 && len(globals.RodataStructPtrsIR) == 0 &&
			len(globals.RodataStructPtrSlicesIR) == 0 && len(globals.FoldedOnceValuesIR) == 0) {
		return nil, RodataSliceInfo{}, false
	}
	if val.Def == nil {
		return nil, RodataSliceInfo{}, false
	}
	if g, res, ok := FoldedOnceValueResultForValue(fn, val, globals); ok && res.Kind == FoldedOnceValueSlice {
		return g, res.Slice, true
	}
	if val.Def.Operation == OpSlice && len(val.Def.Args) >= 1 {
		g, baseInfo, ok := RodataSliceGlobalForValue(fn, fn.Value(val.Def.Args[0]), globals)
		if !ok {
			return nil, RodataSliceInfo{}, false
		}
		lo := int64(0)
		if len(val.Def.Args) >= 2 && val.Def.Args[1] != NoValue {
			v, ok := RodataConstantInt64(fn, fn.Value(val.Def.Args[1]), globals)
			if !ok || v < 0 || v > baseInfo.Length {
				return nil, RodataSliceInfo{}, false
			}
			lo = v
		}
		hi := baseInfo.Length
		if len(val.Def.Args) >= 3 && val.Def.Args[2] != NoValue {
			v, ok := RodataConstantInt64(fn, fn.Value(val.Def.Args[2]), globals)
			if !ok || v < lo || v > baseInfo.Length {
				return nil, RodataSliceInfo{}, false
			}
			hi = v
		}
		var subRaw []byte
		if len(baseInfo.Raw) >= int(hi*baseInfo.Stride) && lo >= 0 && hi >= lo {
			subRaw = baseInfo.Raw[int(lo*baseInfo.Stride):int(hi*baseInfo.Stride)]
		}
		return g, RodataSliceInfo{
			ElemType: baseInfo.ElemType,
			Length:   hi - lo,
			Stride:   baseInfo.Stride,
			Align:    baseInfo.Align,
			Offset:   baseInfo.Offset + lo*baseInfo.Stride,
			Raw:      subRaw,
		}, true
	}
	if val.Def.Operation != OpUnOp || val.Def.Token != token.MUL || len(val.Def.Args) != 1 {
		return nil, RodataSliceInfo{}, false
	}
	op := fn.Value(val.Def.Args[0])
	if op == nil {
		return nil, RodataSliceInfo{}, false
	}
	if op.Kind == ValGlobal && op.Global != nil {
		info, ok := globals.RodataSlicesIR[op.Global]
		if !ok {
			return nil, RodataSliceInfo{}, false
		}
		return op.Global, info, true
	}
	if op.Def != nil && op.Def.Operation == OpFieldAddr && len(op.Def.Args) == 1 {
		g, spInfo, ok := RodataStructPtrGlobalForValue(fn, fn.Value(op.Def.Args[0]), globals)
		if !ok {
			return nil, RodataSliceInfo{}, false
		}
		sliceInfo, ok := spInfo.SliceFields[op.Def.FieldIdx]
		if !ok {
			return nil, RodataSliceInfo{}, false
		}
		return g, sliceInfo, true
	}
	return nil, RodataSliceInfo{}, false
}

// RodataStringMapForLookup returns the global and entries when lookup queries
// an immutable package-level map[string]V constant table or a folded
// sync.OnceValue map[string]V result.
func RodataStringMapForLookup(fn *Func, lookup *Inst, globals *GlobalLayout) (*Global, RodataStringMapInfo, bool) {
	if fn == nil || lookup == nil || lookup.Operation != OpLookup || len(lookup.Args) != 2 ||
		globals == nil || (len(globals.RodataStringMapsIR) == 0 && len(globals.FoldedOnceValuesIR) == 0) {
		return nil, RodataStringMapInfo{}, false
	}
	mapVal := fn.Value(lookup.Args[0])
	if mapVal == nil || mapVal.Def == nil {
		return nil, RodataStringMapInfo{}, false
	}
	if g, res, ok := FoldedOnceValueResultForValue(fn, mapVal, globals); ok && res.Kind == FoldedOnceValueStringMap {
		return g, res.StringMap, true
	}
	if mapVal.Def.Operation != OpUnOp || mapVal.Def.Token != token.MUL || len(mapVal.Def.Args) != 1 {
		return nil, RodataStringMapInfo{}, false
	}
	op := fn.Value(mapVal.Def.Args[0])
	if op == nil || op.Kind != ValGlobal || op.Global == nil {
		return nil, RodataStringMapInfo{}, false
	}
	info, ok := globals.RodataStringMapsIR[op.Global]
	if !ok {
		return nil, RodataStringMapInfo{}, false
	}
	return op.Global, info, true
}

// RodataSliceFieldAllNonZero reports whether every element of an immutable
// .rodata struct slice has a non-zero scalar value at fieldIdx.
func RodataSliceFieldAllNonZero(info RodataSliceInfo, fieldIdx int, sizes types.Sizes) bool {
	if sizes == nil || info.Length <= 0 || info.Stride <= 0 || len(info.Raw) < int(info.Length*info.Stride) {
		return false
	}
	st, ok := types.Unalias(info.ElemType).Underlying().(*types.Struct)
	if !ok || fieldIdx < 0 || fieldIdx >= st.NumFields() {
		return false
	}
	ft := st.Field(fieldIdx).Type()
	fSize := sizes.Sizeof(ft)
	if fSize <= 0 || fSize > 8 {
		return false
	}
	offsets := sizes.Offsetsof(StructFields(st))
	fOff := offsets[fieldIdx]
	if fOff < 0 || fOff+fSize > info.Stride {
		return false
	}
	for i := int64(0); i < info.Length; i++ {
		base := int(i*info.Stride + fOff)
		allZeroField := true
		for b := int64(0); b < fSize; b++ {
			if info.Raw[base+int(b)] != 0 {
				allZeroField = false
				break
			}
		}
		if allZeroField {
			return false
		}
	}
	return true
}

// RodataSliceElementFieldNonZero reports whether val loads a scalar field of
// an immutable .rodata struct slice element whose field is non-zero in every
// element of the slice.
func RodataSliceElementFieldNonZero(fn *Func, val *Value, globals *GlobalLayout, sizes types.Sizes) bool {
	if fn == nil || val == nil || val.Def == nil || globals == nil || sizes == nil {
		return false
	}
	resolveRodataIndexAddr := func(v *Value) (RodataSliceInfo, bool) {
		if v == nil || v.Def == nil {
			return RodataSliceInfo{}, false
		}
		if v.Def.Operation == OpIndexAddr && len(v.Def.Args) == 2 {
			_, info, ok := RodataSliceGlobalForValue(fn, fn.Value(v.Def.Args[0]), globals)
			return info, ok
		}
		// Local stack copy of a .rodata slice element (e.g. `range_ := ranges[m]`).
		if v.Def.Operation == OpAlloc {
			var stored *Value
			for _, u := range v.Users {
				if u != nil && u.Operation == OpStore && len(u.Args) == 2 && u.Args[0] == v.ID {
					if stored != nil {
						return RodataSliceInfo{}, false
					}
					stored = fn.Value(u.Args[1])
				}
			}
			if stored != nil && stored.Def != nil {
				if stored.Def.Operation == OpUnOp && stored.Def.Token == token.MUL && len(stored.Def.Args) == 1 {
					ia := fn.Value(stored.Def.Args[0])
					if ia != nil && ia.Def != nil && ia.Def.Operation == OpIndexAddr && len(ia.Def.Args) == 2 {
						_, info, ok := RodataSliceGlobalForValue(fn, fn.Value(ia.Def.Args[0]), globals)
						return info, ok
					}
				}
				if stored.Def.Operation == OpIndex && len(stored.Def.Args) == 2 {
					_, info, ok := RodataSliceGlobalForValue(fn, fn.Value(stored.Def.Args[0]), globals)
					return info, ok
				}
			}
		}
		return RodataSliceInfo{}, false
	}
	inst := val.Def
	switch inst.Operation {
	case OpUnOp:
		if inst.Token != token.MUL || len(inst.Args) != 1 {
			return false
		}
		fa := fn.Value(inst.Args[0])
		if fa == nil || fa.Def == nil || fa.Def.Operation != OpFieldAddr || len(fa.Def.Args) != 1 {
			return false
		}
		info, ok := resolveRodataIndexAddr(fn.Value(fa.Def.Args[0]))
		return ok && RodataSliceFieldAllNonZero(info, fa.Def.FieldIdx, sizes)
	case OpField:
		if len(inst.Args) != 1 {
			return false
		}
		load := fn.Value(inst.Args[0])
		if load == nil || load.Def == nil {
			return false
		}
		if load.Def.Operation == OpUnOp && load.Def.Token == token.MUL && len(load.Def.Args) == 1 {
			info, ok := resolveRodataIndexAddr(fn.Value(load.Def.Args[0]))
			return ok && RodataSliceFieldAllNonZero(info, inst.FieldIdx, sizes)
		}
		if load.Def.Operation == OpIndex && len(load.Def.Args) == 2 {
			_, info, ok := RodataSliceGlobalForValue(fn, fn.Value(load.Def.Args[0]), globals)
			return ok && RodataSliceFieldAllNonZero(info, inst.FieldIdx, sizes)
		}
	}
	return false
}

// RodataStringGlobalForValue returns the global and .rodata string entry when
// val loads an immutable package-level embedded string global or a folded
// sync.OnceValue string result.
func RodataStringGlobalForValue(fn *Func, val *Value, globals *GlobalLayout) (*Global, RodataStringEntry, bool) {
	if fn == nil || val == nil || globals == nil || (len(globals.RodataStringsIR) == 0 && len(globals.FoldedOnceValuesIR) == 0) {
		return nil, RodataStringEntry{}, false
	}
	if g, res, ok := FoldedOnceValueResultForValue(fn, val, globals); ok && res.Kind == FoldedOnceValueString {
		return g, res.String, true
	}
	if val.Kind == ValGlobal && val.Global != nil {
		if info, ok := globals.RodataStringsIR[val.Global]; ok {
			return val.Global, info, true
		}
	}
	if val.Def != nil && val.Def.Operation == OpUnOp && val.Def.Token == token.MUL && len(val.Def.Args) == 1 {
		op := fn.Value(val.Def.Args[0])
		if op != nil && op.Kind == ValGlobal && op.Global != nil {
			if info, ok := globals.RodataStringsIR[op.Global]; ok {
				return op.Global, info, true
			}
		}
	}
	return nil, RodataStringEntry{}, false
}

// RodataEmbedFSGlobalForValue returns the global and materialized embed.FS
// metadata when val references an embedded embed.FS package global.
func RodataEmbedFSGlobalForValue(fn *Func, val *Value, globals *GlobalLayout) (*Global, RodataEmbedFSInfo, bool) {
	if fn == nil || val == nil || globals == nil || len(globals.RodataEmbedFSIR) == 0 {
		return nil, RodataEmbedFSInfo{}, false
	}
	if val.Kind == ValGlobal && val.Global != nil {
		if info, ok := globals.RodataEmbedFSIR[val.Global]; ok {
			return val.Global, info, true
		}
	}
	if val.Def != nil && val.Def.Operation == OpUnOp && val.Def.Token == token.MUL && len(val.Def.Args) == 1 {
		op := fn.Value(val.Def.Args[0])
		if op != nil && op.Kind == ValGlobal && op.Global != nil {
			if info, ok := globals.RodataEmbedFSIR[op.Global]; ok {
				return op.Global, info, true
			}
		}
	}
	return nil, RodataEmbedFSInfo{}, false
}

// DataSliceGlobalForValue returns the global and writable .data slice
// metadata when val loads a mutated //go:embed []byte global.
func DataSliceGlobalForValue(fn *Func, val *Value, globals *GlobalLayout) (*Global, RodataSliceInfo, bool) {
	if fn == nil || val == nil || globals == nil || len(globals.DataSlicesIR) == 0 {
		return nil, RodataSliceInfo{}, false
	}
	if val.Def != nil && val.Def.Operation == OpUnOp && val.Def.Token == token.MUL && len(val.Def.Args) == 1 {
		op := fn.Value(val.Def.Args[0])
		if op != nil && op.Kind == ValGlobal && op.Global != nil {
			if info, ok := globals.DataSlicesIR[op.Global]; ok {
				return op.Global, info, true
			}
		}
	}
	return nil, RodataSliceInfo{}, false
}

// RodataErrorSentinelForValue returns the global and canonical .rodata
// errorString metadata when val loads a package-global errors.New("...") sentinel.
func RodataErrorSentinelForValue(fn *Func, val *Value, globals *GlobalLayout) (*Global, RodataErrorSentinelInfo, bool) {
	if fn == nil || val == nil || globals == nil || len(globals.RodataErrorSentinelsIR) == 0 {
		return nil, RodataErrorSentinelInfo{}, false
	}
	if val.Kind == ValGlobal && val.Global != nil {
		if info, ok := globals.RodataErrorSentinelsIR[val.Global]; ok {
			return val.Global, info, true
		}
	}
	if val.Def != nil && val.Def.Operation == OpUnOp && val.Def.Token == token.MUL && len(val.Def.Args) == 1 {
		op := fn.Value(val.Def.Args[0])
		if op != nil && op.Kind == ValGlobal && op.Global != nil {
			if info, ok := globals.RodataErrorSentinelsIR[op.Global]; ok {
				return op.Global, info, true
			}
		}
	}
	return nil, RodataErrorSentinelInfo{}, false
}

// RodataMemPtrForValue returns the global and .rodata backing metadata when
// val loads a folded package-global *T pointer or a non-nil folded
// sync.OnceValue pointer result.
func RodataMemPtrForValue(fn *Func, val *Value, globals *GlobalLayout) (*Global, RodataMemFieldInfo, bool) {
	if fn == nil || val == nil || globals == nil || (len(globals.RodataMemPtrsIR) == 0 && len(globals.FoldedOnceValuesIR) == 0) {
		return nil, RodataMemFieldInfo{}, false
	}
	if g, res, ok := FoldedOnceValueResultForValue(fn, val, globals); ok && res.Kind == FoldedOnceValuePtr && !res.IsNil {
		return g, res.Mem, true
	}
	if val.Kind == ValGlobal && val.Global != nil {
		if info, ok := globals.RodataMemPtrsIR[val.Global]; ok {
			return val.Global, info, true
		}
	}
	if val.Def != nil && val.Def.Operation == OpUnOp && val.Def.Token == token.MUL && len(val.Def.Args) == 1 {
		op := fn.Value(val.Def.Args[0])
		if op != nil && op.Kind == ValGlobal && op.Global != nil {
			if info, ok := globals.RodataMemPtrsIR[op.Global]; ok {
				return op.Global, info, true
			}
		}
	}
	return nil, RodataMemFieldInfo{}, false
}

// FoldedOnceValueCallForInst returns the global and frozen return metadata
// when inst is a zero-argument call to a folded sync.OnceValue or
// sync.OnceValues package global.
func FoldedOnceValueCallForInst(fn *Func, inst *Inst, globals *GlobalLayout) (*Global, FoldedOnceValueInfo, bool) {
	if fn == nil || inst == nil || inst.Operation != OpCall || inst.Call == nil ||
		globals == nil || len(globals.FoldedOnceValuesIR) == 0 {
		return nil, FoldedOnceValueInfo{}, false
	}
	call := inst.Call
	if call.IsInvoke || call.Builtin != "" || call.StaticCallee != nil || call.StaticExt != nil || len(call.Args) != 0 {
		return nil, FoldedOnceValueInfo{}, false
	}
	callee := fn.Value(call.Value)
	if callee == nil || callee.Def == nil || callee.Def.Operation != OpUnOp ||
		callee.Def.Token != token.MUL || len(callee.Def.Args) != 1 {
		return nil, FoldedOnceValueInfo{}, false
	}
	op := fn.Value(callee.Def.Args[0])
	if op == nil || op.Kind != ValGlobal || op.Global == nil {
		return nil, FoldedOnceValueInfo{}, false
	}
	info, ok := globals.FoldedOnceValuesIR[op.Global]
	if !ok || len(info.Results) == 0 {
		return nil, FoldedOnceValueInfo{}, false
	}
	return op.Global, info, true
}

// FoldedOnceValueResultForValue returns the global and single frozen result
// metadata when val is a 1-result call to a folded sync.OnceValue global or an
// OpExtract (#0 or #1) from a 2-result call to a folded sync.OnceValues global.
func FoldedOnceValueResultForValue(fn *Func, val *Value, globals *GlobalLayout) (*Global, FoldedOnceValueResult, bool) {
	if fn == nil || val == nil || val.Def == nil || globals == nil || len(globals.FoldedOnceValuesIR) == 0 {
		return nil, FoldedOnceValueResult{}, false
	}
	switch val.Def.Operation {
	case OpCall:
		g, info, ok := FoldedOnceValueCallForInst(fn, val.Def, globals)
		if !ok || len(info.Results) != 1 {
			return nil, FoldedOnceValueResult{}, false
		}
		return g, info.Results[0], true
	case OpExtract:
		if len(val.Def.Args) != 1 || val.Def.FieldIdx < 0 {
			return nil, FoldedOnceValueResult{}, false
		}
		tuple := fn.Value(val.Def.Args[0])
		if tuple == nil || tuple.Def == nil {
			return nil, FoldedOnceValueResult{}, false
		}
		g, info, ok := FoldedOnceValueCallForInst(fn, tuple.Def, globals)
		if !ok || val.Def.FieldIdx >= len(info.Results) {
			return nil, FoldedOnceValueResult{}, false
		}
		return g, info.Results[val.Def.FieldIdx], true
	}
	return nil, FoldedOnceValueResult{}, false
}

// FoldedOnceValuePtrAddressForValue reports whether addr is a non-nil pointer
// returned by a folded sync.OnceValue / sync.OnceValues global or a chain of
// field/index/type projections derived from one.
func FoldedOnceValuePtrAddressForValue(fn *Func, addr *Value, globals *GlobalLayout) (*Global, RodataMemFieldInfo, bool) {
	if fn == nil || addr == nil || globals == nil || len(globals.FoldedOnceValuesIR) == 0 {
		return nil, RodataMemFieldInfo{}, false
	}
	cur := addr
	for range 16 {
		if cur == nil || cur.Def == nil {
			return nil, RodataMemFieldInfo{}, false
		}
		if g, res, ok := FoldedOnceValueResultForValue(fn, cur, globals); ok {
			if res.Kind == FoldedOnceValuePtr && !res.IsNil {
				return g, res.Mem, true
			}
			return nil, RodataMemFieldInfo{}, false
		}
		switch cur.Def.Operation {
		case OpFieldAddr:
			if len(cur.Def.Args) != 1 {
				return nil, RodataMemFieldInfo{}, false
			}
			cur = fn.Value(cur.Def.Args[0])
		case OpIndexAddr:
			if len(cur.Def.Args) != 2 {
				return nil, RodataMemFieldInfo{}, false
			}
			cur = fn.Value(cur.Def.Args[0])
		case OpConvert, OpChangeType:
			if len(cur.Def.Args) != 1 {
				return nil, RodataMemFieldInfo{}, false
			}
			src := fn.Value(cur.Def.Args[0])
			if src == nil || (!PreservesMemoryRepresentation(src.Type, cur.Type) && !IsUnsafePointerConversion(src.Type, cur.Type)) {
				return nil, RodataMemFieldInfo{}, false
			}
			cur = src
		default:
			return nil, RodataMemFieldInfo{}, false
		}
	}
	return nil, RodataMemFieldInfo{}, false
}

// HydratedFuncGlobalForValue returns the AST function expression bound to a
// package-global func variable populated by a folded sync.OnceFunc.
func HydratedFuncGlobalForValue(fn *Func, val *Value, globals *GlobalLayout) (*Global, ast.Expr, bool) {
	if fn == nil || val == nil || globals == nil || len(globals.HydratedFuncGlobalsIR) == 0 {
		return nil, nil, false
	}
	if val.Kind == ValGlobal && val.Global != nil {
		if expr, ok := globals.HydratedFuncGlobalsIR[val.Global]; ok {
			return val.Global, expr, true
		}
	}
	if val.Def != nil && val.Def.Operation == OpUnOp && val.Def.Token == token.MUL && len(val.Def.Args) == 1 {
		op := fn.Value(val.Def.Args[0])
		if op != nil && op.Kind == ValGlobal && op.Global != nil {
			if expr, ok := globals.HydratedFuncGlobalsIR[op.Global]; ok {
				return op.Global, expr, true
			}
		}
	}
	return nil, nil, false
}

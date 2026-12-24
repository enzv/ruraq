// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package mir

import (
	"go/types"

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

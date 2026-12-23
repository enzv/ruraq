// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package mir

import (
	"go/types"

	"ruraq.dev/internal/diag"
)

// HasHostLayout reports whether st directly declares a structs.HostLayout
// marker field (including type aliases and defined wrapper structs whose
// underlying struct has a single unexported blank structs.hostLayout field).
func HasHostLayout(st *types.Struct) bool {
	if st == nil {
		return false
	}
	for i := range st.NumFields() {
		if IsHostLayoutMarkerType(st.Field(i).Type()) {
			return true
		}
	}
	return false
}

// IsHostLayoutMarkerType reports whether typ is structs.HostLayout or a
// defined/aliased wrapper struct containing a single unexported blank
// structs.hostLayout field.
func IsHostLayoutMarkerType(typ types.Type) bool {
	if typ == nil {
		return false
	}
	u, ok := types.Unalias(typ).Underlying().(*types.Struct)
	if !ok || u.NumFields() != 1 {
		return false
	}
	f := u.Field(0)
	if f.Exported() || f.Name() != "_" {
		return false
	}
	named, ok := types.Unalias(f.Type()).(*types.Named)
	if !ok || named.Obj() == nil {
		return false
	}
	pkg := named.Obj().Pkg()
	return pkg != nil && pkg.Path() == "structs" && named.Obj().Name() == "hostLayout"
}

// IsZeroSizedMarkerField reports whether a struct field is a zero-sized marker
// such as structs.HostLayout, [0]func(), [0]T, or struct{} that should be
// omitted from BTF_KIND_STRUCT member tables while preserving member offsets.
func IsZeroSizedMarkerField(typ types.Type, sizes types.Sizes) bool {
	if typ == nil {
		return false
	}
	if IsHostLayoutMarkerType(typ) {
		return true
	}
	switch u := types.Unalias(typ).Underlying().(type) {
	case *types.Array:
		return u.Len() == 0
	case *types.Struct:
		if u.NumFields() == 0 {
			return true
		}
		if sizes != nil && sizes.Sizeof(u) == 0 {
			return true
		}
	}
	return false
}

// TypeSizeof returns the byte size of typ, applying C-ABI zero-tail sizing
// when typ is a struct with a direct structs.HostLayout marker (zero-sized
// trailing fields contribute alignment without adding a synthetic 1-byte tail).
func TypeSizeof(typ types.Type, sizes types.Sizes) int64 {
	if typ == nil || sizes == nil {
		return 0
	}
	st, ok := types.Unalias(typ).Underlying().(*types.Struct)
	if !ok || !HasHostLayout(st) {
		return sizes.Sizeof(typ)
	}
	var offset int64
	maxAlign := int64(1)
	for i := range st.NumFields() {
		ft := st.Field(i).Type()
		align := sizes.Alignof(ft)
		if align <= 0 {
			align = 1
		}
		if align > maxAlign {
			maxAlign = align
		}
		offset = (offset + align - 1) &^ (align - 1)
		offset += TypeSizeof(ft, sizes)
	}
	if offset == 0 {
		return 0
	}
	return (offset + maxAlign - 1) &^ (maxAlign - 1)
}

// StructOffsets computes field byte offsets for st, matching TypeSizeof for
// structs.HostLayout types and delegating to sizes.Offsetsof otherwise.
func StructOffsets(st *types.Struct, sizes types.Sizes) []int64 {
	if st == nil || sizes == nil {
		return nil
	}
	n := st.NumFields()
	if n == 0 {
		return nil
	}
	if !HasHostLayout(st) {
		return sizes.Offsetsof(structFields(st))
	}
	offsets := make([]int64, n)
	var offset int64
	for i := range n {
		ft := st.Field(i).Type()
		align := sizes.Alignof(ft)
		if align <= 0 {
			align = 1
		}
		offset = (offset + align - 1) &^ (align - 1)
		offsets[i] = offset
		offset += TypeSizeof(ft, sizes)
	}
	return offsets
}

// ValidateHostLayoutBoundary recursively rejects any Go runtime descriptor
// (*T, unsafe.Pointer, string, []T, map, func, interface, chan) inside a
// structs.HostLayout struct crossing a kernel boundary (BPF map key/value,
// ringbuf event, or zero-copy packet cast).
func ValidateHostLayoutBoundary(typ types.Type) error {
	if typ == nil {
		return nil
	}
	if ptr, ok := types.Unalias(typ).Underlying().(*types.Pointer); ok {
		typ = ptr.Elem()
	}
	st, ok := types.Unalias(typ).Underlying().(*types.Struct)
	if !ok || !HasHostLayout(st) {
		return nil
	}
	return validateHostLayoutFields(st, "")
}

func validateHostLayoutFields(st *types.Struct, prefix string) error {
	for i := range st.NumFields() {
		f := st.Field(i)
		ft := f.Type()
		if IsZeroSizedMarkerField(ft, nil) {
			continue
		}
		path := f.Name()
		if prefix != "" {
			path = prefix + "." + path
		}
		if err := validateHostLayoutFieldType(ft, path); err != nil {
			return err
		}
	}
	return nil
}

func validateHostLayoutFieldType(typ types.Type, path string) error {
	u := types.Unalias(typ).Underlying()
	switch t := u.(type) {
	case *types.Basic:
		if t.Kind() == types.UnsafePointer || t.Kind() == types.String || t.Kind() == types.UntypedString {
			return diag.Errorf("structs.HostLayout field %q has disallowed Go runtime descriptor type %s", path, typ)
		}
		return nil
	case *types.Pointer, *types.Slice, *types.Map, *types.Signature, *types.Interface, *types.Chan:
		return diag.Errorf("structs.HostLayout field %q has disallowed Go runtime descriptor type %s", path, typ)
	case *types.Array:
		if t.Len() == 0 {
			return nil
		}
		return validateHostLayoutFieldType(t.Elem(), path+"[]")
	case *types.Struct:
		return validateHostLayoutFields(t, path)
	default:
		return diag.Errorf("structs.HostLayout field %q has unsupported type %s", path, typ)
	}
}

func structFields(st *types.Struct) []*types.Var {
	fields := make([]*types.Var, st.NumFields())
	for i := range fields {
		fields[i] = st.Field(i)
	}
	return fields
}

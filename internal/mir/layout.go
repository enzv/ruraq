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

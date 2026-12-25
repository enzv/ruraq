// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package obj

import (
	"bytes"
	"cmp"
	"crypto/sha256"
	"encoding/binary"
	"encoding/hex"
	"fmt"
	"go/token"
	"go/types"
	"math"
	"os"
	"path"
	"path/filepath"
	"reflect"
	"slices"
	"sort"
	"strconv"
	"strings"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/asm"
	"github.com/cilium/ebpf/btf"

	"ruraq.dev/internal/diag"
)

const (
	COREFieldByteOffset uint32 = iota
	COREFieldByteSize
	COREFieldExists
	COREFieldSigned
	COREFieldLShiftU64
	COREFieldRShiftU64
	CORETypeIDLocal
	CORETypeIDTarget
	CORETypeExists
	CORETypeSize
	COREEnumValueExists
	COREEnumValueValue
	CORETypeMatches
)

const (
	BPFFlagLink uint32 = 0x2000

	BTFHeaderLen    = 24
	BTFExtHeaderLen = 32
	BTFMagic        = 0xeb9f
	BTFCoreReloSize = 16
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

// UAPIContextLayouts are compact descriptions of stable fields in Linux's
// BPF program context structs. The verifier converts these accesses using the
// UAPI context ABI, so these layouts don't emit CO-RE relocations.
var UAPIContextLayouts = map[string]*btf.Struct{
	"bpf_sock": UAPIContextStruct("bpf_sock", 16,
		UAPIContextMember("family", 4, 4, btf.Unsigned),
		UAPIContextMember("type", 8, 4, btf.Unsigned),
		UAPIContextMember("protocol", 12, 4, btf.Unsigned)),
	"bpf_sock_addr": UAPIContextStruct("bpf_sock_addr", 40,
		UAPIContextMember("family", 28, 4, btf.Unsigned),
		UAPIContextMember("type", 32, 4, btf.Unsigned),
		UAPIContextMember("protocol", 36, 4, btf.Unsigned)),
	"bpf_sockopt": UAPIContextStruct("bpf_sockopt", 40,
		UAPIContextMember("level", 24, 4, btf.Signed),
		UAPIContextMember("optname", 28, 4, btf.Signed),
		UAPIContextMember("optlen", 32, 4, btf.Signed),
		UAPIContextMember("retval", 36, 4, btf.Signed)),
	"bpf_sock_ops": UAPIContextStruct("bpf_sock_ops", 72,
		UAPIContextMember("op", 0, 4, btf.Unsigned),
		UAPIContextMember("local_port", 68, 4, btf.Unsigned)),
	"bpf_cgroup_dev_ctx": UAPIContextStruct("bpf_cgroup_dev_ctx", 12,
		UAPIContextMember("minor", 8, 4, btf.Unsigned)),
	"bpf_sysctl": UAPIContextStruct("bpf_sysctl", 8,
		UAPIContextMember("file_pos", 4, 4, btf.Unsigned)),
	"bpf_sk_lookup": UAPIContextStruct("bpf_sk_lookup", 64,
		UAPIContextMember("local_port", 60, 4, btf.Unsigned)),
}

// UAPIContextMember constructs one BTF member for a UAPI context struct layout.
func UAPIContextMember(name string, offset, size uint32, encoding btf.IntEncoding) btf.Member {
	return btf.Member{
		Name:   name,
		Type:   &btf.Int{Name: "uapi_scalar", Size: size, Encoding: encoding},
		Offset: btf.Bits(offset * 8),
	}
}

// UAPIContextStruct constructs a BTF struct describing a UAPI context layout.
func UAPIContextStruct(name string, size uint32, members ...btf.Member) *btf.Struct {
	return &btf.Struct{Name: name, Size: size, Members: members}
}

// UAPIContextFieldLayout looks up a stable UAPI context field path ("struct.field")
// and returns its member name, byte offset, and byte size.
func UAPIContextFieldLayout(fieldPath string) (member string, offset int16, size int, ok bool) {
	root, fieldName, found := strings.Cut(fieldPath, ".")
	if !found {
		return "", 0, 0, false
	}
	structure := UAPIContextLayouts[root]
	if structure == nil {
		return "", 0, 0, false
	}
	for _, m := range structure.Members {
		if m.Name != fieldName {
			continue
		}
		integer, isInt := btf.UnderlyingType(m.Type).(*btf.Int)
		if !isInt || m.Offset%8 != 0 || m.Offset.Bytes() > math.MaxInt16 {
			return "", 0, 0, false
		}
		return fieldName, int16(m.Offset.Bytes()), int(integer.Size), true
	}
	return "", 0, 0, false
}

// CORERelocation describes one BPF CO-RE relocation record bound to a labeled
// instruction symbol.
type CORERelocation struct {
	Symbol         string
	Accessor       string
	Kind           uint32
	TargetType     btf.Type // Local BTF root for this relocation.
	ValidateTarget bool
}

// SourceLocation describes one BTF.ext line-info entry for a compiled function.
type SourceLocation struct {
	FileName string
	Line     string
	LineCol  uint32
}

// SourceLocationForPos computes a BTF SourceLocation from a Go source position.
func SourceLocationForPos(pos token.Pos, pkgPath string, fileSet *token.FileSet) (SourceLocation, error) {
	if fileSet == nil || !pos.IsValid() {
		return SourceLocation{}, diag.Errorf("function has no source position for BTF line info")
	}
	position := fileSet.Position(pos)
	if !position.IsValid() || position.Line < 1 || position.Line >= 1<<22 {
		return SourceLocation{}, diag.Errorf("function has an invalid source position for BTF line info")
	}
	source, err := os.ReadFile(position.Filename)
	if err != nil {
		return SourceLocation{}, diag.Wrap("read source for BTF line info", err)
	}
	lines := strings.Split(string(source), "\n")
	if position.Line > len(lines) {
		return SourceLocation{}, diag.Errorf("function source line %d is outside %q", position.Line, position.Filename)
	}
	line := strings.TrimSuffix(lines[position.Line-1], "\r")
	column := position.Column - 1
	if column < 0 || column >= 1<<10 {
		column = 0
	}
	fileName := filepath.Base(position.Filename)
	if pkgPath != "" {
		fileName = path.Join(pkgPath, fileName)
	}
	return SourceLocation{
		FileName: fileName,
		Line:     line,
		LineCol:  uint32(position.Line)<<10 | uint32(column),
	}, nil
}

// KernelProjection relates a Go view to the local BTF used for relocation.
// Its layout has no dependency on the build host's kernel.
type KernelProjection struct {
	GoName        string
	GoObject      *types.TypeName
	Tagged        bool
	Root          *btf.Struct
	ReferenceRoot btf.Type
	Fields        map[string]string
	FieldTypes    map[string]btf.Type
}

// ValidKernelBTFPath reports whether value is a valid dot-separated BTF field
// path (or single identifier when root is true).
func ValidKernelBTFPath(value string, root bool) bool {
	if value == "" || strings.TrimSpace(value) != value {
		return false
	}
	parts := strings.Split(value, ".")
	if root && len(parts) != 1 {
		return false
	}
	for _, part := range parts {
		if part == "" || !token.IsIdentifier(part) || part == "_" {
			return false
		}
	}
	return true
}

// KernelTypeRootName returns the BTF root struct name declared on typ via an
// embedded `_ ruraq.KernelType` field with a `btf:"..."` tag.
func KernelTypeRootName(typ types.Type, packagePath string) (string, bool) {
	if pointer, ok := types.Unalias(typ).Underlying().(*types.Pointer); ok {
		typ = pointer.Elem()
	}
	named, ok := types.Unalias(typ).(*types.Named)
	if !ok || named.Obj() == nil || named.Obj().Pkg() == nil {
		return "", false
	}
	structure, ok := named.Underlying().(*types.Struct)
	if !ok {
		return "", false
	}
	markerCount := 0
	root := ""
	for index := 0; index < structure.NumFields(); index++ {
		field := structure.Field(index)
		if !IsKernelTypeMarker(field.Type(), packagePath) {
			continue
		}
		markerCount++
		tag, ok := reflect.StructTag(structure.Tag(index)).Lookup("btf")
		if field.Name() == "_" && ok {
			root = tag
		}
	}
	return root, markerCount == 1 && root != ""
}

// IsKernelTypeMarker reports whether typ is packagePath.KernelType.
func IsKernelTypeMarker(typ types.Type, packagePath string) bool {
	named, ok := types.Unalias(typ).(*types.Named)
	return ok && named.Obj() != nil && named.Obj().Pkg() != nil &&
		named.Obj().Pkg().Path() == packagePath && named.Obj().Name() == "KernelType"
}

// KernelProjectionFromGoType derives a local CO-RE KernelProjection from a
// named Go struct carrying a `_ ruraq.KernelType` marker field.
func KernelProjectionFromGoType(typ types.Type, packagePath string, sizes types.Sizes) (*KernelProjection, error) {
	if pointer, ok := types.Unalias(typ).Underlying().(*types.Pointer); ok {
		typ = pointer.Elem()
	}
	named, ok := types.Unalias(typ).(*types.Named)
	if !ok || named.Obj() == nil {
		return nil, diag.Errorf("kernel projection requires a named Go struct")
	}
	structure, ok := named.Underlying().(*types.Struct)
	if !ok {
		return nil, diag.Errorf("kernel projection %s must have a struct underlying type", named.Obj().Name())
	}
	rootName, ok := KernelTypeRootName(typ, packagePath)
	if !ok {
		return nil, diag.Errorf("kernel projection %s must embed exactly one _ ruraq.KernelType field", named.Obj().Name())
	}
	if sizes == nil {
		return nil, diag.Errorf("Go type sizes are unavailable for kernel projection %s", named.Obj().Name())
	}
	projection := &KernelProjection{
		GoName: named.Obj().Name(), GoObject: named.Obj(), Tagged: true,
		Fields: make(map[string]string), FieldTypes: make(map[string]btf.Type),
	}
	goFields := make([]*types.Var, structure.NumFields())
	for index := range structure.NumFields() {
		goFields[index] = structure.Field(index)
	}
	goOffsets := sizes.Offsetsof(goFields)
	var members []btf.Member
	offset, maxAlign := int64(0), int64(1)
	for index := 0; index < structure.NumFields(); index++ {
		field := structure.Field(index)
		if IsKernelTypeMarker(field.Type(), packagePath) {
			continue
		}
		fieldTag, exists := reflect.StructTag(structure.Tag(index)).Lookup("btf")
		if !exists {
			return nil, diag.Errorf("kernel projection %s.%s is missing its btf tag", named.Obj().Name(), field.Name())
		}
		fieldBTF, err := BTFTypeForGo(field.Type(), packagePath, sizes)
		if err != nil {
			return nil, diag.Wrap("kernel projection field "+field.Name(), err)
		}
		fieldSize := sizes.Sizeof(field.Type())
		fieldAlign := sizes.Alignof(field.Type())
		if fieldSize <= 0 || fieldSize > math.MaxUint32 || fieldAlign <= 0 {
			return nil, diag.Errorf("kernel projection field %s.%s has an unsupported size or alignment", named.Obj().Name(), field.Name())
		}
		offset = (offset + fieldAlign - 1) &^ (fieldAlign - 1)
		if offset > math.MaxUint32-fieldSize {
			return nil, diag.Errorf("kernel projection %s exceeds the BTF size limit", named.Obj().Name())
		}
		if !strings.Contains(fieldTag, ".") {
			members = append(members, btf.Member{Name: fieldTag, Type: fieldBTF, Offset: btf.Bits(uint32(offset * 8))})
		}
		projection.Fields[field.Name()] = fieldTag
		projection.FieldTypes[field.Name()] = fieldBTF
		offset += fieldSize
		if fieldAlign > maxAlign {
			maxAlign = fieldAlign
		}
	}
	rootSize := (offset + maxAlign - 1) &^ (maxAlign - 1)
	projection.Root = &btf.Struct{Name: rootName, Size: uint32(rootSize), Members: members}
	for index := range structure.NumFields() {
		field := structure.Field(index)
		if IsKernelTypeMarker(field.Type(), packagePath) {
			continue
		}
		fieldTag, _ := reflect.StructTag(structure.Tag(index)).Lookup("btf")
		if !strings.Contains(fieldTag, ".") {
			continue
		}
		fieldBTF, err := BTFTypeForGo(field.Type(), packagePath, sizes)
		if err != nil {
			return nil, err
		}
		fieldOffset := goOffsets[index]
		if fieldOffset < 0 || uint64(fieldOffset) > math.MaxUint32/8 {
			return nil, diag.Errorf("kernel projection field %s.%s has an invalid local offset", named.Obj().Name(), field.Name())
		}
		if err := InsertKernelBTFPath(projection.Root, fieldTag, fieldBTF, uint32(fieldOffset)); err != nil {
			return nil, err
		}
	}
	return projection, nil
}

// ResolveKernelProjectionFromReference rebuilds projection's local BTF struct
// layout from a reference kernel BTF pointer type.
func ResolveKernelProjectionFromReference(projection *KernelProjection, reference btf.Type) error {
	if projection == nil || projection.Root == nil || reference == nil {
		return diag.Errorf("kernel projection requires a local root and reference BTF type")
	}
	pointer, ok := btf.UnderlyingType(reference).(*btf.Pointer)
	if !ok {
		return diag.Errorf("kernel projection %s reference is not a BTF pointer", projection.GoName)
	}
	root, ok := btf.UnderlyingType(pointer.Target).(*btf.Struct)
	if !ok || root.Name != projection.Root.Name {
		return diag.Errorf("kernel projection %s does not match its reference BTF root", projection.GoName)
	}
	projection.Root.Size = root.Size
	projection.Root.Members = nil
	projection.ReferenceRoot = root
	composites := map[btf.Type]btf.Type{root: projection.Root}
	fieldNames := make([]string, 0, len(projection.Fields))
	for name := range projection.Fields {
		fieldNames = append(fieldNames, name)
	}
	sort.Strings(fieldNames)
	for _, name := range fieldNames {
		fieldPath := projection.Fields[name]
		parts := strings.Split(fieldPath, ".")
		if err := insertKernelProjectionPath(projection.Root, root, parts, projection.FieldTypes[name], composites); err != nil {
			return diag.Wrap("kernel projection field "+projection.GoName+"."+name, err)
		}
	}
	return nil
}

func insertKernelProjectionPath(localRoot *btf.Struct, targetRoot btf.Type, parts []string, leaf btf.Type, composites map[btf.Type]btf.Type) error {
	if localRoot == nil || len(parts) == 0 || leaf == nil {
		return diag.Errorf("invalid kernel projection field path")
	}
	local, target := btf.Type(localRoot), targetRoot
	for partIndex, part := range parts {
		route, err := findKernelBTFMemberRoute(target, part)
		if err != nil {
			return err
		}
		for routeIndex, targetMember := range route {
			lastRouteMember := routeIndex == len(route)-1
			lastPathMember := partIndex == len(parts)-1 && lastRouteMember
			localMemberType := btf.Type(nil)
			if lastPathMember {
				localMemberType = leaf
			} else {
				localMemberType, err = localKernelProjectionType(targetMember.Type, composites)
				if err != nil {
					return err
				}
			}
			localMember := btf.Member{
				Name: targetMember.Name, Type: localMemberType,
				Offset: targetMember.Offset, BitfieldSize: targetMember.BitfieldSize,
			}
			if err := addKernelProjectionMember(local, localMember); err != nil {
				return err
			}
			if !lastRouteMember {
				local, err = kernelProjectionComposite(localMemberType)
				if err != nil {
					return err
				}
				target, err = kernelProjectionCompositeTarget(targetMember.Type)
				if err != nil {
					return err
				}
				continue
			}
			if partIndex != len(parts)-1 {
				local, err = kernelProjectionComposite(localMemberType)
				if err != nil {
					return err
				}
				target, err = kernelProjectionCompositeTarget(targetMember.Type)
				if err != nil {
					return err
				}
			}
		}
	}
	return nil
}

func findKernelBTFMemberRoute(typ btf.Type, name string) ([]btf.Member, error) {
	for {
		pointer, ok := btf.UnderlyingType(typ).(*btf.Pointer)
		if !ok {
			break
		}
		typ = pointer.Target
	}
	var members []btf.Member
	switch composite := btf.UnderlyingType(typ).(type) {
	case *btf.Struct:
		members = composite.Members
	case *btf.Union:
		members = composite.Members
	default:
		return nil, diag.Errorf("field path %q traverses non-composite BTF type %T", name, typ)
	}
	for _, member := range members {
		if member.Name == name {
			return []btf.Member{member}, nil
		}
	}
	for _, member := range members {
		if member.Name != "" {
			continue
		}
		if _, err := kernelProjectionCompositeTarget(member.Type); err != nil {
			continue
		}
		nested, err := findKernelBTFMemberRoute(member.Type, name)
		if err == nil {
			return append([]btf.Member{member}, nested...), nil
		}
	}
	return nil, diag.Errorf("reference BTF has no field %q", name)
}

func localKernelProjectionType(target btf.Type, composites map[btf.Type]btf.Type) (btf.Type, error) {
	if pointer, ok := btf.UnderlyingType(target).(*btf.Pointer); ok {
		pointee, err := localKernelProjectionComposite(pointer.Target, composites)
		if err != nil {
			return nil, err
		}
		return &btf.Pointer{Target: pointee}, nil
	}
	if _, ok := btf.UnderlyingType(target).(*btf.Struct); ok {
		return localKernelProjectionComposite(target, composites)
	}
	if _, ok := btf.UnderlyingType(target).(*btf.Union); ok {
		return localKernelProjectionComposite(target, composites)
	}
	return nil, diag.Errorf("intermediate kernel projection field is not a pointer, struct, or union")
}

func localKernelProjectionComposite(target btf.Type, composites map[btf.Type]btf.Type) (btf.Type, error) {
	target = btf.UnderlyingType(target)
	if local, ok := composites[target]; ok {
		return local, nil
	}
	switch composite := target.(type) {
	case *btf.Struct:
		local := &btf.Struct{Name: composite.Name, Size: composite.Size}
		composites[target] = local
		return local, nil
	case *btf.Union:
		local := &btf.Union{Name: composite.Name, Size: composite.Size}
		composites[target] = local
		return local, nil
	default:
		return nil, diag.Errorf("kernel projection path traverses non-composite BTF type %T", target)
	}
}

func kernelProjectionComposite(typ btf.Type) (btf.Type, error) {
	for {
		pointer, ok := btf.UnderlyingType(typ).(*btf.Pointer)
		if !ok {
			break
		}
		typ = pointer.Target
	}
	switch btf.UnderlyingType(typ).(type) {
	case *btf.Struct, *btf.Union:
		return btf.UnderlyingType(typ), nil
	default:
		return nil, diag.Errorf("kernel projection path traverses non-composite BTF type %T", typ)
	}
}

func kernelProjectionCompositeTarget(typ btf.Type) (btf.Type, error) {
	return kernelProjectionComposite(typ)
}

func addKernelProjectionMember(composite btf.Type, member btf.Member) error {
	switch local := btf.UnderlyingType(composite).(type) {
	case *btf.Struct:
		for _, existing := range local.Members {
			if projectionMembersMatch(existing, member) {
				if !btfEquivalentShape(existing.Type, member.Type) && btfTypeName(existing.Type) != btfTypeName(member.Type) {
					return diag.Errorf("conflicting local BTF members named %q", member.Name)
				}
				return nil
			}
		}
		local.Members = append(local.Members, member)
		return nil
	case *btf.Union:
		for _, existing := range local.Members {
			if projectionMembersMatch(existing, member) {
				if !btfEquivalentShape(existing.Type, member.Type) && btfTypeName(existing.Type) != btfTypeName(member.Type) {
					return diag.Errorf("conflicting local BTF union members named %q", member.Name)
				}
				return nil
			}
		}
		local.Members = append(local.Members, member)
		return nil
	default:
		return diag.Errorf("kernel projection member parent is not a struct or union")
	}
}

func projectionMembersMatch(left, right btf.Member) bool {
	if left.Name != right.Name {
		return false
	}
	if left.Name != "" {
		return true
	}
	return btfTypeName(left.Type) == btfTypeName(right.Type)
}

func btfTypeName(typ btf.Type) string {
	if typ == nil {
		return ""
	}
	return btf.UnderlyingType(typ).TypeName()
}

// InsertKernelBTFPath inserts a dot-separated nested field path into root's
// local BTF struct definition.
func InsertKernelBTFPath(root *btf.Struct, fieldPath string, leaf btf.Type, rootOffset uint32) error {
	parts := strings.Split(fieldPath, ".")
	if root == nil || len(parts) < 2 || !ValidKernelBTFPath(fieldPath, false) {
		return diag.Errorf("invalid nested kernel field path %q", fieldPath)
	}
	current := root
	for index, part := range parts {
		memberIndex := -1
		for i, member := range current.Members {
			if member.Name == part {
				memberIndex = i
				break
			}
		}
		if index == len(parts)-1 {
			if memberIndex >= 0 {
				member := current.Members[memberIndex]
				if !btfEquivalentShape(member.Type, leaf) {
					return diag.Errorf("conflicting local BTF projections for field path %q", fieldPath)
				}
				break
			}
			size, err := btf.Sizeof(leaf)
			if err != nil || size < 0 || uint64(size) > math.MaxUint32 {
				return diag.Errorf("nested kernel field %q has an unsized local type", fieldPath)
			}
			offset := rootOffset
			if current != root {
				offset = alignKernelBTFOffset(current.Size, uint32(size))
			}
			current.Members = append(current.Members, btf.Member{Name: part, Type: leaf, Offset: btf.Bits(offset * 8)})
			current.Size = max(current.Size, offset+uint32(size))
			break
		}
		if memberIndex < 0 {
			child := &btf.Struct{}
			offset := rootOffset
			if current != root {
				offset = alignKernelBTFOffset(current.Size, 8)
			}
			current.Members = append(current.Members, btf.Member{
				Name: part, Type: &btf.Pointer{Target: child}, Offset: btf.Bits(offset * 8),
			})
			current.Size = max(current.Size, offset+8)
			memberIndex = len(current.Members) - 1
		} else {
			member := current.Members[memberIndex]
			pointer, ok := btf.UnderlyingType(member.Type).(*btf.Pointer)
			if !ok {
				return diag.Errorf("field path %q conflicts with a non-pointer intermediate field %q", fieldPath, part)
			}
			_, ok = btf.UnderlyingType(pointer.Target).(*btf.Struct)
			if !ok {
				return diag.Errorf("field path %q has a non-struct intermediate field %q", fieldPath, part)
			}
		}
		member := current.Members[memberIndex]
		pointer, ok := btf.UnderlyingType(member.Type).(*btf.Pointer)
		if !ok {
			return diag.Errorf("field path %q has a non-pointer intermediate field %q", fieldPath, part)
		}
		nextStruct, ok := btf.UnderlyingType(pointer.Target).(*btf.Struct)
		if !ok {
			return diag.Errorf("field path %q has a non-struct intermediate field %q", fieldPath, part)
		}
		current = nextStruct
	}
	return nil
}

func alignKernelBTFOffset(offset, size uint32) uint32 {
	align := size
	if align > 8 {
		align = 8
	}
	if align == 0 || align&(align-1) != 0 {
		align = 1
	}
	return (offset + align - 1) &^ (align - 1)
}

func btfEquivalentShape(left, right btf.Type) bool {
	leftInt, leftIsInt := btf.UnderlyingType(left).(*btf.Int)
	rightInt, rightIsInt := btf.UnderlyingType(right).(*btf.Int)
	return leftIsInt && rightIsInt && leftInt.Size == rightInt.Size && leftInt.Encoding == rightInt.Encoding
}

// KernelProjectionFieldAccessor computes the CO-RE colon-separated member index
// accessor string (e.g. "0:1:0") for fieldPath within projection.
func KernelProjectionFieldAccessor(projection *KernelProjection, fieldPath string) (string, error) {
	if projection == nil || projection.Root == nil || !ValidKernelBTFPath(fieldPath, false) {
		return "", diag.Errorf("invalid kernel field path %q", fieldPath)
	}
	parts := strings.Split(fieldPath, ".")
	current := projection.Root
	indices := make([]string, 0, len(parts)+1)
	indices = append(indices, "0")
	for index, part := range parts {
		memberIndex := -1
		for i, member := range current.Members {
			if member.Name == part {
				memberIndex = i
				break
			}
		}
		if memberIndex < 0 {
			return "", diag.Errorf("local BTF projection %s has no field path %q", projection.Root.Name, fieldPath)
		}
		indices = append(indices, strconv.Itoa(memberIndex))
		if index == len(parts)-1 {
			break
		}
		memberType := btf.UnderlyingType(current.Members[memberIndex].Type)
		if pointer, ok := memberType.(*btf.Pointer); ok {
			memberType = btf.UnderlyingType(pointer.Target)
		}
		child, ok := memberType.(*btf.Struct)
		if !ok {
			return "", diag.Errorf("local BTF field path %q does not traverse a struct", fieldPath)
		}
		current = child
	}
	return strings.Join(indices, ":"), nil
}

var (
	TaskProjection = KernelProjection{
		GoName: "Task",
		Root: &btf.Struct{
			Name: "task_struct",
			Size: 16,
			Members: []btf.Member{
				{Name: "comm", Type: &btf.Array{
					Index:  &btf.Int{Name: "__ARRAY_SIZE_TYPE__", Size: 4},
					Type:   &btf.Int{Name: "char", Size: 1, Encoding: btf.Signed},
					Nelems: 16,
				}},
			},
		},
	}
	RegistersProjection = KernelProjection{
		GoName: "PtraceRegs",
		Root: &btf.Struct{
			Name: "pt_regs",
			Size: 88,
			Members: []btf.Member{
				{Name: "ip", Type: &btf.Int{Name: "unsigned long", Size: 8, Encoding: btf.Unsigned}},
				{Name: "ax", Type: &btf.Int{Name: "unsigned long", Size: 8, Encoding: btf.Unsigned}, Offset: 64},
				{Name: "orig_ax", Type: &btf.Int{Name: "unsigned long", Size: 8, Encoding: btf.Unsigned}, Offset: 128},
				{Name: "di", Type: &btf.Int{Name: "unsigned long", Size: 8, Encoding: btf.Unsigned}, Offset: 192},
				{Name: "si", Type: &btf.Int{Name: "unsigned long", Size: 8, Encoding: btf.Unsigned}, Offset: 256},
				{Name: "dx", Type: &btf.Int{Name: "unsigned long", Size: 8, Encoding: btf.Unsigned}, Offset: 320},
				{Name: "cx", Type: &btf.Int{Name: "unsigned long", Size: 8, Encoding: btf.Unsigned}, Offset: 384},
				{Name: "r8", Type: &btf.Int{Name: "unsigned long", Size: 8, Encoding: btf.Unsigned}, Offset: 448},
				{Name: "r9", Type: &btf.Int{Name: "unsigned long", Size: 8, Encoding: btf.Unsigned}, Offset: 512},
				{Name: "sp", Type: &btf.Int{Name: "unsigned long", Size: 8, Encoding: btf.Unsigned}, Offset: 576},
				{Name: "bp", Type: &btf.Int{Name: "unsigned long", Size: 8, Encoding: btf.Unsigned}, Offset: 640},
			},
		},
		Fields: map[string]string{
			"Rip": "ip", "Pc": "ip",
			"Rax": "ax", "Orig_rax": "orig_ax",
			"Rdi": "di", "Rsi": "si", "Rdx": "dx", "Rcx": "cx",
			"R8": "r8", "R9": "r9", "Rsp": "sp", "Rbp": "bp",
		},
	}
	NetfilterPacketProjection = KernelProjection{
		GoName: "Netfilter",
		Root: &btf.Struct{
			Name: "sk_buff",
			Size: 16,
			Members: []btf.Member{
				{Name: "len", Type: &btf.Int{Name: "unsigned int", Size: 4}},
				{Name: "data_len", Offset: 32, Type: &btf.Int{Name: "unsigned int", Size: 4}},
				{Name: "data", Offset: 64, Type: &btf.Pointer{Target: &btf.Int{Name: "unsigned char", Size: 1}}},
			},
		},
	}
	NetfilterContextBTF = &btf.Struct{
		Name: "bpf_nf_ctx",
		Size: 8,
		Members: []btf.Member{
			{Name: "skb", Type: &btf.Pointer{Target: NetfilterPacketProjection.Root}},
		},
	}
	KernelInodeProjection = KernelProjection{
		GoName: "kernelInode",
		Root: &btf.Struct{
			Name: "inode",
			Size: 16,
			Members: []btf.Member{
				{Name: "i_mode", Type: &btf.Int{Name: "unsigned short", Size: 2, Encoding: btf.Unsigned}},
				{Name: "i_size", Type: &btf.Int{Name: "long long", Size: 8, Encoding: btf.Signed}, Offset: 64},
			},
		},
	}
	KernelFileProjection = KernelProjection{
		GoName: "kernelFile",
		Root: &btf.Struct{
			Name: "file",
			Size: 16,
			Members: []btf.Member{
				{Name: "f_mode", Type: &btf.Int{Name: "unsigned int", Size: 4, Encoding: btf.Unsigned}},
				{Name: "f_inode", Type: &btf.Pointer{Target: KernelInodeProjection.Root}, Offset: 64},
			},
		},
	}
	BinaryParametersProjection = KernelProjection{
		GoName: "BinaryParameters",
		Root: &btf.Struct{
			Name: "linux_binprm",
			Size: 8,
			Members: []btf.Member{
				{Name: "file", Type: &btf.Pointer{Target: KernelFileProjection.Root}},
			},
		},
	}
)

func isUnixPtraceRegsType(typ types.Type) bool {
	if typ == nil {
		return false
	}
	t := types.Unalias(typ)
	if ptr, ok := t.(*types.Pointer); ok {
		t = types.Unalias(ptr.Elem())
	}
	named, ok := t.(*types.Named)
	return ok && named.Obj() != nil && named.Obj().Pkg() != nil &&
		named.Obj().Pkg().Path() == "golang.org/x/sys/unix" && named.Obj().Name() == "PtraceRegs"
}

// Identifies reports whether pointerType refers to projection's Go struct type.
func (projection *KernelProjection) Identifies(pointerType types.Type, packagePath string) bool {
	if projection.GoName == "PtraceRegs" {
		return isUnixPtraceRegsType(pointerType)
	}
	pointer, ok := types.Unalias(pointerType).(*types.Pointer)
	if !ok {
		return false
	}
	named, ok := types.Unalias(pointer.Elem()).(*types.Named)
	if !ok {
		return false
	}
	object := named.Obj()
	if projection.GoObject != nil {
		return object == projection.GoObject
	}
	return object.Pkg() != nil && object.Pkg().Path() == packagePath &&
		object.Pkg().Scope().Lookup(projection.GoName) == object
}

// ValidateKernelProjectionTypes also checks width and signedness for the
// reference BTF supplied by the caller. An offset relocation alone cannot
// establish those properties of a remote target.
func ValidateKernelProjectionTypes(relocations []CORERelocation, reference *btf.Spec) error {
	if reference == nil {
		return nil
	}
	for _, relocation := range relocations {
		if relocation.Kind != COREFieldByteOffset {
			continue
		}
		if !relocation.ValidateTarget {
			switch relocation.TargetType {
			case TaskProjection.Root, RegistersProjection.Root, NetfilterPacketProjection.Root, NetfilterContextBTF,
				BinaryParametersProjection.Root, KernelFileProjection.Root, KernelInodeProjection.Root:
			default:
				continue
			}
		}
		local, ok := relocation.TargetType.(*btf.Struct)
		if !ok {
			continue
		}
		var target *btf.Struct
		if err := reference.TypeByName(local.Name, &target); err != nil {
			return diag.Wrap("resolve "+local.Name+" in reference kernel BTF", err)
		}
		fieldNames, err := kernelProjectionAccessorNames(local, relocation.Accessor)
		if err != nil {
			return diag.Wrap("read local kernel projection path", err)
		}
		localField, targetField, err := resolveKernelBTFFieldPath(local, target, fieldNames)
		if err != nil {
			return diag.Wrap("resolve reference kernel BTF field path", err)
		}
		if !matchesKernelProjectionMember(localField.Type, targetField.Type) || targetField.BitfieldSize != 0 || targetField.Offset%8 != 0 {
			return diag.Errorf("reference kernel BTF field path %s.%s has incompatible width, signedness or encoding", local.Name, strings.Join(fieldNames, "."))
		}
	}
	return nil
}

func kernelProjectionAccessorNames(root *btf.Struct, accessor string) ([]string, error) {
	components := strings.Split(accessor, ":")
	if len(components) < 2 || components[0] != "0" {
		return nil, diag.Errorf("invalid kernel projection accessor %q", accessor)
	}
	current := btf.Type(root)
	var names []string
	for _, component := range components[1:] {
		index, err := strconv.Atoi(component)
		if err != nil || index < 0 {
			return nil, diag.Errorf("invalid kernel projection accessor %q", accessor)
		}
		for {
			pointer, ok := btf.UnderlyingType(current).(*btf.Pointer)
			if !ok {
				break
			}
			current = pointer.Target
		}
		switch composite := btf.UnderlyingType(current).(type) {
		case *btf.Struct:
			if index >= len(composite.Members) {
				return nil, diag.Errorf("kernel projection accessor %q is out of bounds", accessor)
			}
			member := composite.Members[index]
			if member.Name != "" {
				names = append(names, member.Name)
			}
			current = member.Type
		case *btf.Union:
			if index >= len(composite.Members) {
				return nil, diag.Errorf("kernel projection accessor %q is out of bounds", accessor)
			}
			member := composite.Members[index]
			if member.Name != "" {
				names = append(names, member.Name)
			}
			current = member.Type
		default:
			return nil, diag.Errorf("kernel projection accessor %q descends into %T", accessor, current)
		}
	}
	if len(names) == 0 {
		return nil, diag.Errorf("kernel projection accessor %q has no named field", accessor)
	}
	return names, nil
}

func resolveKernelBTFFieldPath(local, target btf.Type, names []string) (btf.Member, btf.Member, error) {
	var localField, targetField btf.Member
	for _, name := range names {
		var ok bool
		localField, ok = findKernelBTFMember(local, name)
		if !ok {
			return btf.Member{}, btf.Member{}, diag.Errorf("local BTF has no field %q", name)
		}
		targetField, ok = findKernelBTFMember(target, name)
		if !ok {
			return btf.Member{}, btf.Member{}, diag.Errorf("reference BTF has no field %q", name)
		}
		local, target = localField.Type, targetField.Type
	}
	return localField, targetField, nil
}

func findKernelBTFMember(typ btf.Type, name string) (btf.Member, bool) {
	for {
		pointer, ok := btf.UnderlyingType(typ).(*btf.Pointer)
		if !ok {
			break
		}
		typ = pointer.Target
	}
	var members []btf.Member
	switch composite := btf.UnderlyingType(typ).(type) {
	case *btf.Struct:
		members = composite.Members
	case *btf.Union:
		members = composite.Members
	default:
		return btf.Member{}, false
	}
	for _, member := range members {
		if member.Name == name {
			return member, true
		}
	}
	for _, member := range members {
		if member.Name != "" {
			continue
		}
		if candidate, ok := findKernelBTFMember(member.Type, name); ok {
			return candidate, true
		}
	}
	return btf.Member{}, false
}

func matchesKernelProjectionMember(local, target btf.Type) bool {
	switch want := local.(type) {
	case *btf.Int:
		got, ok := btf.As[*btf.Int](target)
		if !ok || got.Size != want.Size {
			return false
		}
		if got.Encoding == want.Encoding {
			return true
		}
		if want.Size == 1 && (want.Name == "char" || got.Name == "char") {
			return true
		}
		return false
	case *btf.Array:
		got, ok := btf.As[*btf.Array](target)
		return ok && got.Nelems == want.Nelems && matchesKernelProjectionMember(want.Type, got.Type)
	case *btf.Pointer:
		got, ok := btf.As[*btf.Pointer](target)
		if !ok {
			return false
		}
		wantStruct, wantOK := btf.As[*btf.Struct](want.Target)
		gotStruct, gotOK := btf.As[*btf.Struct](got.Target)
		return wantOK && gotOK && gotStruct.Name == wantStruct.Name
	case *btf.Struct:
		got, ok := btf.As[*btf.Struct](target)
		return ok && (want.Name == "" || got.Name == want.Name)
	case *btf.Union:
		got, ok := btf.As[*btf.Union](target)
		return ok && (want.Name == "" || got.Name == want.Name)
	default:
		return false
	}
}

// FuncParam describes one parameter of a BPF function for BTF prototype synthesis.
type FuncParam struct {
	Name string
	Type types.Type
}

// FuncSignature describes a BPF function's lowered ABI signature for BTF generation.
type FuncSignature struct {
	Name            string
	FrameABI        bool
	ArgsFrameType   types.Type
	HasResultFrame  bool
	ResultFrameType types.Type
	IndirectResult  types.Type
	Params          []FuncParam
	Result          types.Type
}

// FunctionBTFMetadata builds a *btf.Func prototype for sig.
func FunctionBTFMetadata(sig FuncSignature, sourcePackagePath string, sizes types.Sizes) (*btf.Func, error) {
	if sig.Name == "" {
		return nil, diag.Errorf("cannot describe an unnamed or untyped BPF function in BTF")
	}
	if sig.FrameABI {
		argumentType, err := BTFTypeForGo(types.NewPointer(sig.ArgsFrameType), sourcePackagePath, sizes)
		if err != nil {
			return nil, diag.Wrap("BTF argument frame", err)
		}
		proto := &btf.FuncProto{
			Return: &btf.Void{},
			Params: []btf.FuncParam{{Name: "args", Type: argumentType}},
		}
		if sig.HasResultFrame {
			resultType, err := BTFTypeForGo(types.NewPointer(sig.ResultFrameType), sourcePackagePath, sizes)
			if err != nil {
				return nil, diag.Wrap("BTF result frame", err)
			}
			proto.Params = append(proto.Params, btf.FuncParam{Name: "results", Type: resultType})
		}
		return &btf.Func{Name: sig.Name, Type: proto, Linkage: btf.GlobalFunc}, nil
	}
	proto := &btf.FuncProto{Return: &btf.Void{}}
	if sig.IndirectResult != nil {
		typ, err := BTFTypeForABISlot(types.NewPointer(sig.IndirectResult), sourcePackagePath, sizes)
		if err != nil {
			return nil, diag.Wrap("BTF indirect result", err)
		}
		appendBTFParameter(proto, "result", typ)
	}
	for _, parameter := range sig.Params {
		typ, err := BTFTypeForABISlot(parameter.Type, sourcePackagePath, sizes)
		if err != nil {
			return nil, diag.Wrap(fmt.Sprintf("BTF parameter %s", parameter.Name), err)
		}
		appendBTFParameter(proto, parameter.Name, typ)
	}
	if sig.IndirectResult == nil && sig.Result != nil {
		result, err := BTFTypeForABISlot(sig.Result, sourcePackagePath, sizes)
		if err != nil {
			return nil, diag.Wrap("BTF result", err)
		}
		proto.Return = result
	}
	return &btf.Func{
		Name:    sig.Name,
		Type:    proto,
		Linkage: btf.GlobalFunc,
	}, nil
}

// appendBTFParameter preserves source parameter names and synthesizes a valid
// identifier only when the source name cannot be represented in BTF.
func appendBTFParameter(proto *btf.FuncProto, name string, typ btf.Type) {
	if !token.IsIdentifier(name) || name == "_" || btfParameterNameExists(proto, name) {
		base := fmt.Sprintf("arg%d", len(proto.Params))
		name = base
		for suffix := 1; btfParameterNameExists(proto, name); suffix++ {
			name = fmt.Sprintf("%s_%d", base, suffix)
		}
	}
	proto.Params = append(proto.Params, btf.FuncParam{
		Name: name,
		Type: typ,
	})
}

func btfParameterNameExists(proto *btf.FuncProto, name string) bool {
	for _, parameter := range proto.Params {
		if parameter.Name == name {
			return true
		}
	}
	return false
}

// BTFTypeForABISlot describes values after the compiler's private subprogram
// ABI lowering. Buffered channels have no Go runtime pointer in BPF: channel
// analysis resolves them to a static identity carried as a uint64 scalar.
func BTFTypeForABISlot(typ types.Type, sourcePackagePath string, sizes types.Sizes) (btf.Type, error) {
	if isChannelType(typ) {
		return &btf.Int{Name: "uint64", Size: 8, Encoding: btf.Unsigned}, nil
	}
	if _, ok := types.Unalias(typ).Underlying().(*types.Interface); ok {
		return &btf.Int{Name: "uint64", Size: 8, Encoding: btf.Unsigned}, nil
	}
	return BTFTypeForGo(typ, sourcePackagePath, sizes)
}

func isChannelType(typ types.Type) bool {
	if typ == nil {
		return false
	}
	_, ok := types.Unalias(typ).Underlying().(*types.Chan)
	return ok
}

func isErrorType(typ types.Type) bool {
	if typ == nil {
		return false
	}
	errObj := types.Universe.Lookup("error")
	if errObj == nil {
		return false
	}
	return types.Identical(types.Unalias(typ), errObj.Type())
}

func isNetipType(typ types.Type) bool {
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

func isSyncMutexType(typ types.Type) bool {
	if typ == nil {
		return false
	}
	named, ok := types.Unalias(typ).(*types.Named)
	return ok && named.Obj() != nil && named.Obj().Pkg() != nil &&
		named.Obj().Pkg().Path() == "sync" && named.Obj().Name() == "Mutex"
}

func kptrElementType(typ types.Type) (types.Type, bool) {
	named, ok := types.Unalias(typ).(*types.Named)
	if !ok || named.Obj() == nil || named.Obj().Pkg() == nil || named.Obj().Pkg().Path() != "sync/atomic" ||
		named.Obj().Name() != "Pointer" || named.TypeArgs().Len() != 1 {
		return nil, false
	}
	return named.TypeArgs().At(0), true
}

func kernelKptrStructName(typ types.Type, packagePath string) (string, bool) {
	if typ == nil {
		return "", false
	}
	unaliased := types.Unalias(typ)
	if ptr, ok := unaliased.Underlying().(*types.Pointer); ok {
		unaliased = types.Unalias(ptr.Elem())
	}
	named, ok := unaliased.(*types.Named)
	if !ok || named.Obj() == nil || named.Obj().Pkg() == nil {
		return "", false
	}
	pkgPath := named.Obj().Pkg().Path()
	name := named.Obj().Name()
	if pkgPath == "net" && (name == "UDPConn" || name == "conn") {
		return "bpf_ksock", true
	}
	if pkgPath == packagePath && (name == "KernelSocket" || name == "kernelSocket") {
		return "bpf_ksock", true
	}
	if pkgPath == packagePath && name == "Task" {
		return "task_struct", true
	}
	return "", false
}

func typeContainsTypeParam(typ types.Type, seen map[types.Type]bool) bool {
	if typ == nil || seen[typ] {
		return false
	}
	seen[typ] = true
	switch typ := types.Unalias(typ).(type) {
	case *types.TypeParam:
		return true
	case *types.Named:
		for index := range typ.TypeArgs().Len() {
			if typeContainsTypeParam(typ.TypeArgs().At(index), seen) {
				return true
			}
		}
		return typeContainsTypeParam(typ.Underlying(), seen)
	case *types.Pointer:
		return typeContainsTypeParam(typ.Elem(), seen)
	case *types.Array:
		return typeContainsTypeParam(typ.Elem(), seen)
	case *types.Slice:
		return typeContainsTypeParam(typ.Elem(), seen)
	case *types.Map:
		return typeContainsTypeParam(typ.Key(), seen) || typeContainsTypeParam(typ.Elem(), seen)
	case *types.Chan:
		return typeContainsTypeParam(typ.Elem(), seen)
	case *types.Struct:
		for index := range typ.NumFields() {
			if typeContainsTypeParam(typ.Field(index).Type(), seen) {
				return true
			}
		}
	case *types.Tuple:
		for index := range typ.Len() {
			if typeContainsTypeParam(typ.At(index).Type(), seen) {
				return true
			}
		}
	case *types.Signature:
		return typ.Recv() != nil && typeContainsTypeParam(typ.Recv().Type(), seen) ||
			typeContainsTypeParam(typ.Params(), seen) || typeContainsTypeParam(typ.Results(), seen)
	case *types.Interface:
		for index := range typ.NumMethods() {
			if typeContainsTypeParam(typ.Method(index).Type(), seen) {
				return true
			}
		}
	case *types.Union:
		for index := range typ.Len() {
			if typeContainsTypeParam(typ.Term(index).Type(), seen) {
				return true
			}
		}
	}
	return false
}

func dynamicObjectType(typ types.Type) (types.Type, error) {
	if typ == nil {
		return nil, diag.Errorf("dynamic object type is unavailable")
	}
	pointer, ok := types.Unalias(typ).Underlying().(*types.Pointer)
	if !ok {
		return nil, diag.Errorf("dynamic object operation requires a pointer to a concrete struct type")
	}
	objectType := types.Unalias(pointer.Elem())
	named, ok := objectType.(*types.Named)
	if !ok {
		return nil, diag.Errorf("dynamic object type must be a named struct type")
	}
	if typeContainsTypeParam(objectType, make(map[types.Type]bool)) {
		return nil, diag.Errorf("dynamic object type must be fully instantiated")
	}
	if _, ok := named.Underlying().(*types.Struct); !ok {
		return nil, diag.Errorf("dynamic object type %s must have struct underlying type", objectType)
	}
	return objectType, nil
}

func isScalarBasic(typ types.Type) bool {
	basic, ok := types.Unalias(typ).Underlying().(*types.Basic)
	if !ok {
		return false
	}
	switch basic.Kind() {
	case types.Bool, types.Int, types.Int8, types.Int16, types.Int32, types.Int64,
		types.Uint, types.Uint8, types.Uint16, types.Uint32, types.Uint64, types.Uintptr,
		types.Float32, types.Float64:
		return true
	default:
		return false
	}
}

func dynamicObjectFieldsSupported(typ types.Type, seen map[types.Type]bool) bool {
	typ = types.Unalias(typ)
	if seen[typ] {
		return false
	}
	seen[typ] = true
	defer delete(seen, typ)
	switch underlying := typ.Underlying().(type) {
	case *types.Basic:
		return isScalarBasic(typ)
	case *types.Array:
		return dynamicObjectFieldsSupported(underlying.Elem(), seen)
	case *types.Struct:
		for index := range underlying.NumFields() {
			if !dynamicObjectFieldsSupported(underlying.Field(index).Type(), seen) {
				return false
			}
		}
		return true
	default:
		return false
	}
}

// BTFDynamicObjectType converts a named Go struct type into a uniquely named
// *btf.Struct suitable for bpf_obj_new / kptr BTF descriptors.
func BTFDynamicObjectType(typ types.Type, packagePath string, sizes types.Sizes) (btf.Type, error) {
	named, ok := types.Unalias(typ).(*types.Named)
	if !ok || sizes == nil {
		return nil, diag.Errorf("dynamic object requires a named struct and target type sizes")
	}
	if !dynamicObjectFieldsSupported(named.Underlying(), make(map[types.Type]bool)) {
		return nil, diag.Errorf("dynamic object %s may contain only fixed scalar, array, and struct fields; pointer-bearing or runtime-sized fields are unsupported", typ)
	}
	converted, err := BTFTypeForGo(named.Underlying(), packagePath, sizes)
	if err != nil {
		return nil, diag.Wrap(fmt.Sprintf("dynamic object %s BTF layout", typ), err)
	}
	structure, ok := converted.(*btf.Struct)
	if !ok {
		return nil, diag.Errorf("dynamic object %s did not produce a BTF struct", typ)
	}
	copied := *structure
	if copied.Size == 0 {
		return nil, diag.Errorf("dynamic object %s must have non-zero size", typ)
	}
	identity := types.TypeString(named, func(pkg *types.Package) string {
		if pkg == nil {
			return ""
		}
		return pkg.Path()
	})
	digest := sha256.Sum256([]byte(identity))
	copied.Name = "ruraq_obj_" + hex.EncodeToString(digest[:8])
	return &copied, nil
}

func isValidBTFCIdentifier(name string) bool {
	if len(name) == 0 {
		return false
	}
	for i := 0; i < len(name); i++ {
		c := name[i]
		isAlpha := (c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z') || c == '_'
		isDigit := c >= '0' && c <= '9'
		if i == 0 {
			if !isAlpha {
				return false
			}
		} else if !isAlpha && !isDigit {
			return false
		}
	}
	return true
}

func sameBTFGoType(a, b types.Type) bool {
	if a == b {
		return true
	}
	if a == nil || b == nil {
		return false
	}
	return types.Identical(a, b)
}

func sanitizeBTFIdentifier(name string, seen map[string]types.Type, t types.Type) string {
	base := name
	if !isValidBTFCIdentifier(base) {
		var b strings.Builder
		b.Grow(len(name) + 1)
		prevUnderscore := false
		for i := 0; i < len(name); i++ {
			c := name[i]
			isIdentChar := (c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z') || (c >= '0' && c <= '9') || c == '_'
			if !isIdentChar {
				c = '_'
			}
			if c == '_' {
				if prevUnderscore {
					continue
				}
				prevUnderscore = true
			} else {
				prevUnderscore = false
			}
			b.WriteByte(c)
		}
		base = strings.TrimRight(b.String(), "_")
		if base == "" {
			base = "_"
		} else if base[0] >= '0' && base[0] <= '9' {
			base = "_" + base
		}
	}
	if seen == nil {
		return base
	}
	if existing, exists := seen[base]; !exists || sameBTFGoType(existing, t) {
		seen[base] = t
		return base
	}
	for suffix := 2; ; suffix++ {
		candidate := fmt.Sprintf("%s_%d", base, suffix)
		if existing, exists := seen[candidate]; !exists || sameBTFGoType(existing, t) {
			seen[candidate] = t
			return candidate
		}
	}
}

// BTFTypeForGo translates a Go type into its BPF BTF representation.
func BTFTypeForGo(typ types.Type, sourcePackagePath string, sizes types.Sizes) (btf.Type, error) {
	return btfTypeForGo(typ, sourcePackagePath, sizes, make(map[string]types.Type))
}

func btfTypeForGo(typ types.Type, sourcePackagePath string, sizes types.Sizes, seen map[string]types.Type) (btf.Type, error) {
	typ = types.Unalias(typ)
	if isErrorType(typ) {
		return &btf.Int{Name: "u64", Size: 8, Encoding: btf.Unsigned}, nil
	}
	if isNetipType(typ) {
		size := sizes.Sizeof(typ)
		return &btf.Array{
			Index:  &btf.Int{Name: "int", Size: 4, Encoding: btf.Signed},
			Type:   &btf.Int{Name: "uint8", Size: 1, Encoding: btf.Unsigned},
			Nelems: uint32(size),
		}, nil
	}
	switch typ := typ.(type) {
	case *types.Named:
		// KernelType's marker is a compile-time declaration aid, not part of
		// the kernel-facing value layout. Describe the tagged projection here
		// so BTF metadata never tries to encode its zero-sized func marker.
		if _, ok := KernelTypeRootName(typ, sourcePackagePath); ok {
			projection, err := KernelProjectionFromGoType(typ, sourcePackagePath, sizes)
			if err != nil {
				return nil, err
			}
			return projection.Root, nil
		}
		if isSyncMutexType(typ) {
			return &btf.Struct{
				Name: "bpf_spin_lock",
				Size: 4,
				Members: []btf.Member{{
					Name: "val",
					Type: &btf.Int{Name: "int32", Size: 4, Encoding: btf.Signed},
				}},
			}, nil
		}
		if element, ok := kptrElementType(typ); ok {
			if btfStructName, isKernel := kernelKptrStructName(element, sourcePackagePath); isKernel {
				return &btf.Pointer{Target: &btf.TypeTag{
					Type:  &btf.Struct{Name: btfStructName},
					Value: "kptr",
				}}, nil
			}
			objectType, err := dynamicObjectType(types.NewPointer(element))
			if err != nil {
				return nil, diag.Wrap("kptr target", err)
			}
			target, err := BTFDynamicObjectType(objectType, sourcePackagePath, sizes)
			if err != nil {
				return nil, diag.Wrap("kptr target BTF", err)
			}
			return &btf.Pointer{Target: &btf.TypeTag{Type: target, Value: "kptr"}}, nil
		}
		if NamedContextPointerTarget(typ, sourcePackagePath) {
			return &btf.Pointer{Target: &btf.Void{}}, nil
		}
		underlying, err := btfTypeForGo(typ.Underlying(), sourcePackagePath, sizes, seen)
		if err != nil {
			return nil, err
		}
		rawName := typ.Obj().Name()
		if typ.TypeArgs().Len() > 0 {
			rawName = types.TypeString(typ, func(pkg *types.Package) string {
				if pkg == nil || pkg == typ.Obj().Pkg() {
					return ""
				}
				return pkg.Name()
			})
		}
		return &btf.Typedef{Name: sanitizeBTFIdentifier(rawName, seen, typ), Type: underlying}, nil
	case *types.Pointer:
		if named, ok := types.Unalias(typ.Elem()).(*types.Named); ok && NamedContextType(named, sourcePackagePath) {
			return &btf.Pointer{Target: &btf.Void{}}, nil
		}
		element, err := btfTypeForGo(typ.Elem(), sourcePackagePath, sizes, seen)
		if err != nil {
			return nil, diag.Wrap(fmt.Sprintf("pointer target %s", typ.Elem()), err)
		}
		return &btf.Pointer{Target: element}, nil
	case *types.Array:
		if typ.Len() < 0 || typ.Len() > math.MaxUint32 {
			return nil, diag.Errorf("array length %d is not represented in the supported BTF profile", typ.Len())
		}
		element, err := btfTypeForGo(typ.Elem(), sourcePackagePath, sizes, seen)
		if err != nil {
			return nil, diag.Wrap(fmt.Sprintf("array element %s", typ.Elem()), err)
		}
		return &btf.Array{
			Index:  &btf.Int{Name: "int", Size: 4, Encoding: btf.Signed},
			Type:   element,
			Nelems: uint32(typ.Len()),
		}, nil
	case *types.Slice:
		fields := []*types.Var{
			types.NewVar(token.NoPos, nil, "array", types.NewPointer(typ.Elem())),
			types.NewVar(token.NoPos, nil, "len", types.Typ[types.Int]),
			types.NewVar(token.NoPos, nil, "cap", types.Typ[types.Int]),
		}
		return btfTypeForGo(types.NewStruct(fields, nil), sourcePackagePath, sizes, seen)
	case *types.Struct:
		if sizes == nil {
			return nil, diag.Errorf("Go type sizes are unavailable for struct %s", typ)
		}
		size := TypeSizeof(typ, sizes)
		if size < 0 || uint64(size) > math.MaxUint32 {
			return nil, diag.Errorf("struct %s size %d is not represented in the supported BTF profile", typ, size)
		}
		fieldCount := typ.NumFields()
		offsets := StructOffsets(typ, sizes)
		members := make([]btf.Member, 0, fieldCount)
		for index := range fieldCount {
			field := typ.Field(index)
			if IsHostLayoutMarkerType(field.Type()) || (field.Name() == "_" && IsZeroSizedMarkerField(field.Type(), sizes)) {
				continue
			}
			offset := offsets[index]
			if offset < 0 || uint64(offset) > math.MaxUint32/8 {
				return nil, diag.Errorf("struct %s field %s offset %d is not represented in the supported BTF profile", typ, field.Name(), offset)
			}
			fieldType, err := btfTypeForGo(field.Type(), sourcePackagePath, sizes, seen)
			if err != nil {
				return nil, diag.Wrap(fmt.Sprintf("struct %s field %s", typ, field.Name()), err)
			}
			members = append(members, btf.Member{
				Name:   field.Name(),
				Type:   fieldType,
				Offset: btf.Bits(uint32(offset * 8)),
			})
		}
		return &btf.Struct{Size: uint32(size), Members: members}, nil
	case *types.Basic:
		return btfBasicType(typ, sizes)
	default:
		return nil, diag.Errorf("Go type %s is not represented in the supported BTF profile", typ)
	}
}

// NamedContextPointerTarget reports whether typ is an opaque BPF program
// context type that lowers to a void pointer in BTF.
func NamedContextPointerTarget(typ *types.Named, sourcePackagePath string) bool {
	return NamedContextType(typ, sourcePackagePath)
}

// NamedContextType reports whether typ is one of Ruraq's opaque BPF entry
// context types in sourcePackagePath.
func NamedContextType(typ *types.Named, sourcePackagePath string) bool {
	if typ.Obj() == nil || typ.Obj().Pkg() == nil {
		return false
	}
	if typ.Obj().Pkg().Path() != sourcePackagePath {
		return false
	}
	switch typ.Obj().Name() {
	case "Tracepoint", "PerfEvent", "Probe", "RetProbe", "RawTracepoint",
		"XDP", "TC", "SocketFilter", "CgroupSKB", "LWT",
		"CgroupDevice", "Sysctl", "Sock", "SockAddr", "SockOpt", "SockOps",
		"SocketLookup", "ReusePort", "SKSKB", "SocketMessage",
		"FlowDissector", "LIRCMode2", "Syscall", "Netfilter", "TaskIter":
		return true
	default:
		return false
	}
}

func btfBasicType(basic *types.Basic, sizes types.Sizes) (btf.Type, error) {
	var size uint32
	encoding := btf.Unsigned
	switch basic.Kind() {
	case types.Bool:
		size, encoding = 1, btf.Bool
	case types.Int8:
		size, encoding = 1, btf.Signed
	case types.Uint8:
		size = 1
	case types.Int16:
		size, encoding = 2, btf.Signed
	case types.Uint16:
		size = 2
	case types.Int32:
		size, encoding = 4, btf.Signed
	case types.Uint32:
		size = 4
	case types.Int64:
		size, encoding = 8, btf.Signed
	case types.Uint64:
		size = 8
	case types.Float32:
		return &btf.Float{Name: basic.Name(), Size: 4}, nil
	case types.Float64:
		return &btf.Float{Name: basic.Name(), Size: 8}, nil
	case types.Int, types.Uint, types.Uintptr:
		if sizes == nil {
			return nil, diag.Errorf("Go type sizes are unavailable for basic type %s", basic)
		}
		width := sizes.Sizeof(basic)
		if width != 4 && width != 8 {
			return nil, diag.Errorf("basic type %s has unsupported BTF width %d", basic, width)
		}
		size = uint32(width)
		if basic.Kind() == types.Int {
			encoding = btf.Signed
		}
	default:
		return nil, diag.Errorf("basic type %s is not represented in the supported BTF profile", basic)
	}
	return &btf.Int{Name: basic.Name(), Size: size, Encoding: encoding}, nil
}

// MapDescriptor describes one BPF map for .maps ELF and BTF emission.
type MapDescriptor struct {
	Name           string
	Kind           ebpf.MapType
	KeyType        types.Type
	ValueType      types.Type
	Sizes          types.Sizes
	KeyBTF         btf.Type
	ValueBTF       btf.Type
	MaxEntries     uint32
	MapFlags       uint32
	MapExtra       uint64
	Pinning        ebpf.PinType
	DataSection    bool
	OmitBTFKey     bool
	OmitBTFValue   bool
	OmitMaxEntries bool
	InnerMap       *MapDescriptor
}

type btfFunctionRecord struct {
	offset uint32
	typeID btf.TypeID
}

type btfLineRecord struct {
	offset      uint32
	fileNameOff uint32
	lineOff     uint32
	lineCol     uint32
	source      SourceLocation
}

type btfCoreRecord struct {
	offset      uint32
	typeID      btf.TypeID
	accessorOff uint32
	kind        uint32
}

// BuildBTFObjectSections encodes .BTF and .BTF.ext section payloads for the
// given functions, CO-RE relocations, extra BTF types, kfuncs, and maps.
func BuildBTFObjectSections(functions []Function, relocations []CORERelocation, btfTypes []btf.Type, kfuncNames []string, maps map[string]MapDescriptor, byteOrder binary.ByteOrder, sourcePackagePath string) ([]byte, []byte, map[string]uint32, error) {
	functionsByName := make(map[string]*btf.Func, len(kfuncNames))
	objectTypes := make([]btf.Type, 0, len(btfTypes))
	for _, typ := range btfTypes {
		if function, ok := typ.(*btf.Func); ok {
			functionsByName[function.Name] = function
			// libbpf resolves and rewrites BTF externs through .ksyms.
			if function.Linkage == btf.ExternFunc && !slices.Contains(kfuncNames, function.Name) {
				continue
			}
		}
		objectTypes = append(objectTypes, typ)
	}
	builder, err := btf.NewBuilder(objectTypes, &btf.BuilderOptions{Deduplicate: true})
	if err != nil {
		return nil, nil, nil, err
	}
	if mapNames := sortedMapDescriptorNames(maps); len(mapNames) != 0 {
		var mapVars []btf.VarSecinfo
		var sectionSize uint32
		seenTypeNames := make(map[string]types.Type)
		for _, name := range mapNames {
			mapType, size, err := btfMapDefinitionWithSeen(name, maps[name], sourcePackagePath, seenTypeNames)
			if err != nil {
				return nil, nil, nil, diag.Wrap(fmt.Sprintf("map %q", name), err)
			}
			variable := &btf.Var{Name: name, Type: mapType, Linkage: btf.GlobalVar}
			if _, err := builder.Add(variable); err != nil {
				return nil, nil, nil, diag.Wrap(fmt.Sprintf("add BTF map %q", name), err)
			}
			mapVars = append(mapVars, btf.VarSecinfo{Type: variable, Offset: sectionSize, Size: size})
			sectionSize += size
		}
		if _, err := builder.Add(&btf.Datasec{Name: ".maps", Size: sectionSize, Vars: mapVars}); err != nil {
			return nil, nil, nil, diag.Wrap("add .maps BTF data section", err)
		}
	}
	var kfuncVars []btf.VarSecinfo
	for _, name := range kfuncNames {
		function := functionsByName[name]
		if function == nil {
			return nil, nil, nil, diag.Errorf("missing BTF declaration for referenced kfunc %q", name)
		}
		if function.Linkage != btf.ExternFunc {
			return nil, nil, nil, diag.Errorf("BTF declaration for referenced kfunc %q must be extern", name)
		}
		if _, err := builder.Add(function); err != nil {
			return nil, nil, nil, diag.Wrap(fmt.Sprintf("add BTF kfunc %q", function.Name), err)
		}
		kfuncVars = append(kfuncVars, btf.VarSecinfo{Type: function})
	}
	if len(kfuncVars) != 0 {
		if _, err := builder.Add(&btf.Datasec{Name: ".ksyms", Vars: kfuncVars}); err != nil {
			return nil, nil, nil, diag.Wrap("add .ksyms BTF data section", err)
		}
	}

	functionRecords := make(map[string][]btfFunctionRecord)
	lineRecords := make(map[string][]btfLineRecord)
	for _, function := range functions {
		if len(function.Instructions) == 0 {
			return nil, nil, nil, diag.Errorf("function %q has no instructions for BTF line info", function.Name)
		}
		metadata := btf.FuncMetadata(&function.Instructions[0])
		offset := function.Value
		section := function.Section
		if section == "" {
			return nil, nil, nil, diag.Errorf("function %q has no ELF section", function.Name)
		}
		if offset > math.MaxUint32 {
			return nil, nil, nil, diag.Errorf("function %q exceeds BTF offset range", function.Name)
		}
		if function.Source.FileName == "" {
			return nil, nil, nil, diag.Errorf("function %q has no BTF source location", function.Name)
		}
		if metadata != nil {
			typeID, err := builder.Add(metadata)
			if err != nil {
				return nil, nil, nil, diag.Wrap(fmt.Sprintf("add BTF function %q", function.Name), err)
			}
			functionRecords[section] = append(functionRecords[section], btfFunctionRecord{uint32(offset), typeID})
		}
		lineRecords[section] = append(lineRecords[section], btfLineRecord{
			offset:  uint32(offset),
			lineCol: function.Source.LineCol,
			source:  function.Source,
		})
	}

	relocationTypeIDs := make([]btf.TypeID, len(relocations))
	localTypeIDs := make(map[string]uint32)
	typeIDKinds := make(map[string]uint32)
	for index, relocation := range relocations {
		if err := relocation.ValidateAccessor(); err != nil {
			return nil, nil, nil, diag.Wrap(fmt.Sprintf("CO-RE relocation %q", relocation.Symbol), err)
		}
		id, err := builder.Add(relocation.TargetType)
		if err != nil {
			return nil, nil, nil, diag.Wrap(fmt.Sprintf("add local CO-RE BTF type for %q", relocation.Symbol), err)
		}
		if id == 0 {
			return nil, nil, nil, diag.Errorf("CO-RE relocation %q refers to BTF type ID zero", relocation.Symbol)
		}
		relocationTypeIDs[index] = id
		if relocation.UsesTypeIDImmediate() {
			if existing, ok := localTypeIDs[relocation.Symbol]; ok &&
				(existing != uint32(id) || typeIDKinds[relocation.Symbol] != relocation.Kind) {
				return nil, nil, nil, diag.Errorf("conflicting local type-ID relocations for %q", relocation.Symbol)
			}
			localTypeIDs[relocation.Symbol] = uint32(id)
			typeIDKinds[relocation.Symbol] = relocation.Kind
		}
	}
	for _, relocation := range relocations {
		if !relocation.UsesTypeIDImmediate() && localTypeIDs[relocation.Symbol] != 0 {
			return nil, nil, nil, diag.Errorf("local type-ID relocation %q conflicts with relocation kind %d", relocation.Symbol, relocation.Kind)
		}
	}

	var requiredStrings []string
	for section := range functionRecords {
		requiredStrings = append(requiredStrings, section)
	}
	for section := range lineRecords {
		if _, exists := functionRecords[section]; !exists {
			requiredStrings = append(requiredStrings, section)
		}
	}
	sort.Strings(requiredStrings)
	if len(maps) != 0 {
		requiredStrings = append(requiredStrings, ".maps")
	}
	if len(kfuncVars) != 0 {
		requiredStrings = append(requiredStrings, ".ksyms")
	}
	if len(functions) > 1 {
		requiredStrings = append(requiredStrings, ".text")
	}
	for _, relocation := range relocations {
		requiredStrings = append(requiredStrings, relocation.Accessor)
	}
	for _, function := range functions {
		requiredStrings = append(requiredStrings, function.Source.FileName)
		if function.Source.Line != "" {
			requiredStrings = append(requiredStrings, function.Source.Line)
		}
	}
	btfData, stringOffsets, err := marshalBTFWithStrings(builder, byteOrder, requiredStrings)
	if err != nil {
		return nil, nil, nil, err
	}
	for section, records := range lineRecords {
		for index := range records {
			records[index].fileNameOff = stringOffsets[records[index].source.FileName]
			records[index].lineOff = stringOffsets[records[index].source.Line]
		}
		lineRecords[section] = records
	}

	funcInfos, err := encodeBTFInfoSection(btf.FuncInfoSize, functionRecords, stringOffsets, byteOrder, func(record btfFunctionRecord) []byte {
		var wire [8]byte
		byteOrder.PutUint32(wire[0:4], record.offset)
		byteOrder.PutUint32(wire[4:8], uint32(record.typeID))
		return wire[:]
	})
	if err != nil {
		return nil, nil, nil, err
	}
	lineInfos, err := encodeBTFInfoSection(btf.LineInfoSize, lineRecords, stringOffsets, byteOrder, func(info btfLineRecord) []byte {
		var record [16]byte
		byteOrder.PutUint32(record[0:4], info.offset)
		byteOrder.PutUint32(record[4:8], info.fileNameOff)
		byteOrder.PutUint32(record[8:12], info.lineOff)
		byteOrder.PutUint32(record[12:16], info.lineCol)
		return record[:]
	})
	if err != nil {
		return nil, nil, nil, err
	}
	coreRecords, err := collectCORERecords(functions, relocations, relocationTypeIDs, stringOffsets)
	if err != nil {
		return nil, nil, nil, err
	}
	coreInfos, err := encodeBTFCoreInfoSection(coreRecords, stringOffsets, byteOrder)
	if err != nil {
		return nil, nil, nil, err
	}
	extData := encodeBTFExt(funcInfos, lineInfos, coreInfos, byteOrder)
	return btfData, extData, localTypeIDs, nil
}

// ValidateAccessor checks that relocation's accessor string and target BTF type
// are well-formed for its relocation kind.
func (relocation CORERelocation) ValidateAccessor() error {
	if relocation.TargetType == nil {
		return diag.Errorf("missing local BTF root type")
	}
	switch relocation.Kind {
	case CORETypeIDLocal, CORETypeIDTarget, CORETypeExists, CORETypeSize, CORETypeMatches:
		if relocation.Accessor != "0" {
			return diag.Errorf("type relocation accessor %q must be 0", relocation.Accessor)
		}
		if relocation.Kind == CORETypeSize {
			_, err := btf.Sizeof(relocation.TargetType)
			return err
		}
		return nil
	case COREEnumValueExists, COREEnumValueValue:
		enum, ok := btf.As[*btf.Enum](relocation.TargetType)
		index, err := strconv.ParseUint(relocation.Accessor, 10, 31)
		if !ok || err != nil || index >= uint64(len(enum.Values)) {
			return diag.Errorf("enum relocation accessor %q must index the local BTF enum", relocation.Accessor)
		}
		return nil
	case COREFieldByteOffset, COREFieldByteSize, COREFieldExists, COREFieldSigned,
		COREFieldLShiftU64, COREFieldRShiftU64:
		return relocation.validateFieldAccessor()
	default:
		return diag.Errorf("unsupported relocation kind %d", relocation.Kind)
	}
}

func (relocation CORERelocation) validateFieldAccessor() error {
	parts := strings.Split(relocation.Accessor, ":")
	// Linux's libbpf limits the raw accessor to BPF_CORE_SPEC_MAX_LEN.
	if len(parts) > 64 {
		return diag.Errorf("field relocation accessor exceeds 64 components")
	}
	field := relocation.TargetType
	if _, err := btf.Sizeof(field); err != nil {
		return diag.Wrap("unsized field relocation root", err)
	}
	var named, bitfield, flexibleArray bool
	for part, component := range parts {
		parsed, err := strconv.ParseUint(component, 10, 31)
		if err != nil {
			return diag.Errorf("invalid field relocation accessor %q", relocation.Accessor)
		}
		if part == 0 {
			// The leading index addresses an element in an array of roots.
			continue
		}
		if bitfield {
			return diag.Errorf("field relocation accessor %q descends into a bitfield", relocation.Accessor)
		}
		index := int(parsed)
		var members []btf.Member
		for {
			pointer, ok := btf.UnderlyingType(field).(*btf.Pointer)
			if !ok {
				break
			}
			field = pointer.Target
		}
		switch typ := btf.UnderlyingType(field).(type) {
		case *btf.Struct:
			members = typ.Members
		case *btf.Union:
			members = typ.Members
		case *btf.Array:
			if (typ.Nelems == 0 && !flexibleArray) || (typ.Nelems != 0 && parsed >= uint64(typ.Nelems)) {
				return diag.Errorf("field relocation accessor %q is out of bounds", relocation.Accessor)
			}
			field, named, flexibleArray = typ.Type, false, false
			continue
		default:
			return diag.Errorf("field relocation accessor %q descends into %T", relocation.Accessor, field)
		}
		if index >= len(members) {
			return diag.Errorf("field relocation accessor %q is out of bounds", relocation.Accessor)
		}
		member := members[index]
		field = member.Type
		named = member.Name != ""
		bitfield = member.BitfieldSize != 0
		flexibleArray = index == len(members)-1 && named
		// Only an anonymous struct or union can be traversed without a
		// name in the relocation path. Its enclosing path identifies it.
		if !named {
			switch btf.UnderlyingType(field).(type) {
			case *btf.Struct, *btf.Union:
			default:
				return diag.Errorf("field relocation accessor %q has an unnamed non-composite member", relocation.Accessor)
			}
		}
	}
	switch relocation.Kind {
	case COREFieldSigned, COREFieldLShiftU64, COREFieldRShiftU64:
		if named {
			switch btf.UnderlyingType(field).(type) {
			case *btf.Int, *btf.Enum:
				return nil
			}
		}
		return diag.Errorf("field relocation accessor %q must identify a named integer or enum member", relocation.Accessor)
	case COREFieldByteOffset, COREFieldByteSize:
		_, err := btf.Sizeof(field)
		return err
	default:
		return nil
	}
}

func collectCORERecords(functions []Function, relocations []CORERelocation, typeIDs []btf.TypeID, stringOffsets map[string]uint32) (map[string][]btfCoreRecord, error) {
	if len(relocations) == 0 {
		return nil, nil
	}
	type site struct {
		section     string
		offset      uint32
		instruction *asm.Instruction
	}
	sites := make(map[string]site, len(relocations))
	for _, relocation := range relocations {
		if relocation.Symbol == "" {
			return nil, diag.Errorf("CO-RE relocation has no instruction symbol")
		}
		sites[relocation.Symbol] = site{}
	}
	for _, function := range functions {
		iterator := function.Instructions.Iterate()
		for iterator.Next() {
			symbol := iterator.Ins.Symbol()
			found, needed := sites[symbol]
			if !needed {
				continue
			}
			if found.instruction != nil {
				return nil, diag.Errorf("CO-RE relocation %q names more than one instruction", symbol)
			}
			localOffset := iterator.Offset.Bytes()
			if function.Section == "" || function.Value%asm.InstructionSize != 0 ||
				function.Value > math.MaxUint32 || localOffset > math.MaxUint32-function.Value {
				return nil, diag.Errorf("CO-RE relocation %q has an invalid section-relative instruction offset", symbol)
			}
			sites[symbol] = site{function.Section, uint32(function.Value + localOffset), iterator.Ins}
		}
	}
	sections := make(map[string][]btfCoreRecord)
	for index, relocation := range relocations {
		found := sites[relocation.Symbol]
		if found.instruction == nil {
			return nil, diag.Errorf("CO-RE relocation instruction %q was not emitted", relocation.Symbol)
		}
		if err := relocation.validateInstruction(found.instruction); err != nil {
			return nil, diag.Wrap(fmt.Sprintf("CO-RE relocation %q", relocation.Symbol), err)
		}
		sections[found.section] = append(sections[found.section], btfCoreRecord{
			offset:      found.offset,
			typeID:      typeIDs[index],
			accessorOff: stringOffsets[relocation.Accessor],
			kind:        relocation.Kind,
		})
	}
	for _, records := range sections {
		slices.SortStableFunc(records, func(a, b btfCoreRecord) int {
			return cmp.Compare(a.offset, b.offset)
		})
	}
	return sections, nil
}

// UsesTypeIDImmediate identifies loads that must start with the ID of the
// type within our emitted BTF. The loader later patches the target ID.
func (relocation CORERelocation) UsesTypeIDImmediate() bool {
	return relocation.Kind == CORETypeIDLocal || relocation.Kind == CORETypeIDTarget
}

func (relocation CORERelocation) validateInstruction(instruction *asm.Instruction) error {
	isImmediateLoad := instruction.IsConstantLoad(asm.DWord) && instruction.Reference() == ""
	if relocation.UsesTypeIDImmediate() {
		if !isImmediateLoad {
			return diag.Errorf("local type-ID fixup requires a 64-bit immediate load")
		}
		return nil
	}
	op := instruction.OpCode
	switch op.Class() {
	case asm.LdClass:
		if isImmediateLoad {
			return nil
		}
	case asm.ALUClass, asm.ALU64Class:
		if op.Source() == asm.ImmSource && op.ALUOp() != asm.Swap && op.ALUOp() != asm.Neg {
			return nil
		}
	case asm.LdXClass, asm.StClass, asm.StXClass:
		if relocation.Kind == COREFieldByteOffset && instruction.Offset >= 0 &&
			(op.Mode() == asm.MemMode || op.Class() == asm.LdXClass && op.Mode() == asm.MemSXMode) {
			return nil
		}
	}
	return diag.Errorf("instruction encoding %v cannot carry relocation kind %d", op, relocation.Kind)
}

// EncodeMapDefinitions allocates zero-initialized .maps storage and symbol
// metadata for all non-data-section map descriptors.
func EncodeMapDefinitions(maps map[string]MapDescriptor, sourcePackagePath string) ([]byte, []MapSymbol, error) {
	names := sortedMapDescriptorNames(maps)
	var data []byte
	symbols := make([]MapSymbol, 0, len(names))
	for _, name := range names {
		_, size, err := btfMapDefinition(name, maps[name], sourcePackagePath)
		if err != nil {
			return nil, nil, err
		}
		offset := uint64(len(data))
		data = append(data, make([]byte, size)...)
		symbols = append(symbols, MapSymbol{Name: name, Offset: offset, Size: uint64(size)})
	}
	return data, symbols, nil
}

func sortedMapDescriptorNames(maps map[string]MapDescriptor) []string {
	names := make([]string, 0, len(maps))
	for name, desc := range maps {
		if !desc.DataSection {
			names = append(names, name)
		}
	}
	sort.Strings(names)
	return names
}

func btfMapDefinition(name string, desc MapDescriptor, sourcePackagePath string) (*btf.Struct, uint32, error) {
	return btfMapDefinitionWithSeen(name, desc, sourcePackagePath, make(map[string]types.Type))
}

func btfMapDefinitionWithSeen(name string, desc MapDescriptor, sourcePackagePath string, seen map[string]types.Type) (*btf.Struct, uint32, error) {
	uint32Type := &btf.Int{Name: "uint32", Size: 4, Encoding: btf.Unsigned}
	indexType := &btf.Int{Name: "int", Size: 4, Encoding: btf.Signed}
	uintMacro := func(value uint32) btf.Type {
		return &btf.Pointer{Target: &btf.Array{Index: indexType, Type: uint32Type, Nelems: value}}
	}
	fields := []btf.Member{{Name: "type", Type: uintMacro(uint32(desc.Kind)), Offset: 0}}
	offset := uint32(64)
	if !desc.OmitBTFKey && desc.Kind != ebpf.RingBuf && desc.Kind != ebpf.Arena {
		if desc.KeyType != nil {
			if err := ValidateHostLayoutBoundary(desc.KeyType); err != nil {
				return nil, 0, diag.Wrap("map key type", err)
			}
		}
		keyType := desc.KeyBTF
		if keyType == nil {
			var err error
			keyType, err = btfTypeForGo(desc.KeyType, sourcePackagePath, desc.Sizes, seen)
			if err != nil {
				return nil, 0, diag.Wrap("map key type", err)
			}
		}
		fields = append(fields, btf.Member{Name: "key", Type: &btf.Pointer{Target: keyType}, Offset: btf.Bits(offset)})
		offset += 64
	}
	if !desc.OmitBTFValue && desc.Kind != ebpf.RingBuf && desc.Kind != ebpf.Arena {
		if desc.ValueType != nil {
			if err := ValidateHostLayoutBoundary(desc.ValueType); err != nil {
				return nil, 0, diag.Wrap("map value type", err)
			}
		}
		valueType := desc.ValueBTF
		if valueType == nil {
			var err error
			valueType, err = btfTypeForGo(desc.ValueType, sourcePackagePath, desc.Sizes, seen)
			if err != nil {
				return nil, 0, diag.Wrap("map value type", err)
			}
		}
		fields = append(fields, btf.Member{Name: "value", Type: &btf.Pointer{Target: valueType}, Offset: btf.Bits(offset)})
		offset += 64
	}
	if desc.MaxEntries != 0 || !desc.OmitMaxEntries {
		fields = append(fields, btf.Member{Name: "max_entries", Type: uintMacro(desc.MaxEntries), Offset: btf.Bits(offset)})
		offset += 64
	}
	if desc.MapFlags != 0 {
		fields = append(fields, btf.Member{Name: "map_flags", Type: uintMacro(desc.MapFlags), Offset: btf.Bits(offset)})
		offset += 64
	}
	if desc.Pinning == ebpf.PinByName {
		fields = append(fields, btf.Member{Name: "pinning", Type: uintMacro(uint32(ebpf.PinByName)), Offset: btf.Bits(offset)})
		offset += 64
	}
	if desc.Kind == ebpf.Arena {
		fields = append(fields, btf.Member{Name: "map_extra", Type: &btf.Enum{
			Name: sanitizeBTFIdentifier("ruraq_map_extra_"+name, nil, nil), Size: 8,
			Values: []btf.EnumValue{{Name: "___map_extra", Value: desc.MapExtra}},
		}, Offset: btf.Bits(offset)})
		offset += 64
	}
	if desc.InnerMap != nil {
		innerStruct, _, err := btfMapDefinitionWithSeen(desc.InnerMap.Name, *desc.InnerMap, sourcePackagePath, seen)
		if err != nil {
			return nil, 0, diag.Wrap("inner map template", err)
		}
		fields = append(fields, btf.Member{
			Name: "values",
			Type: &btf.Array{
				Index:  indexType,
				Type:   &btf.Pointer{Target: innerStruct},
				Nelems: 0,
			},
			Offset: btf.Bits(offset),
		})
	}
	size := offset / 8
	if size == 0 {
		return nil, 0, diag.Errorf("map definition size is invalid")
	}
	return &btf.Struct{Name: sanitizeBTFIdentifier("ruraq_map_"+name, nil, nil), Size: size, Members: fields}, size, nil
}

func marshalBTFWithStrings(builder *btf.Builder, byteOrder binary.ByteOrder, required []string) ([]byte, map[string]uint32, error) {
	data, err := builder.Marshal(nil, &btf.MarshalOptions{Order: byteOrder})
	if err != nil {
		return nil, nil, err
	}
	if len(data) < BTFHeaderLen {
		return nil, nil, diag.Errorf("BTF builder returned a short header")
	}
	hdrLen := byteOrder.Uint32(data[4:8])
	stringOffset := byteOrder.Uint32(data[16:20])
	stringLen := byteOrder.Uint32(data[20:24])
	stringStart := uint64(hdrLen) + uint64(stringOffset)
	stringEnd := stringStart + uint64(stringLen)
	if stringStart < BTFHeaderLen || stringEnd > uint64(len(data)) {
		return nil, nil, diag.Errorf("BTF builder returned invalid string bounds")
	}
	strings := data[stringStart:stringEnd]
	if len(strings) == 0 || strings[0] != 0 {
		return nil, nil, diag.Errorf("BTF string table has no empty string")
	}
	offsets := make(map[string]uint32)
	for offset := 0; offset < len(strings); {
		relativeEnd := bytes.IndexByte(strings[offset:], 0)
		if relativeEnd < 0 {
			return nil, nil, diag.Errorf("BTF string table contains an unterminated string")
		}
		value := string(strings[offset : offset+relativeEnd])
		if _, exists := offsets[value]; !exists {
			offsets[value] = uint32(offset)
		}
		offset += relativeEnd + 1
	}
	var extra []byte
	for _, value := range required {
		if value == "" {
			return nil, nil, diag.Errorf("BTF metadata contains an empty string")
		}
		if _, exists := offsets[value]; exists {
			continue
		}
		newOffset := uint64(len(strings)) + uint64(len(extra))
		if newOffset > math.MaxUint32 || uint64(len(value))+newOffset+1 > math.MaxUint32 {
			return nil, nil, diag.Errorf("BTF string table exceeds uint32 range")
		}
		offsets[value] = uint32(newOffset)
		extra = append(extra, value...)
		extra = append(extra, 0)
	}
	out := append([]byte(nil), data[:stringEnd]...)
	out = append(out, extra...)
	newLen := uint64(stringLen) + uint64(len(extra))
	if newLen > math.MaxUint32 {
		return nil, nil, diag.Errorf("BTF string table exceeds uint32 range")
	}
	byteOrder.PutUint32(out[20:24], uint32(newLen))
	return out, offsets, nil
}

func encodeBTFInfoSection[T any](recordSize uint32, sections map[string][]T, stringOffsets map[string]uint32, byteOrder binary.ByteOrder, encode func(T) []byte) ([]byte, error) {
	var out [4]byte
	byteOrder.PutUint32(out[:], recordSize)
	data := append([]byte(nil), out[:]...)
	names := sortedSectionNames(sections)
	for _, name := range names {
		sectionOffset, ok := stringOffsets[name]
		if !ok {
			return nil, diag.Errorf("BTF section name %q is not in the string table", name)
		}
		records := sections[name]
		if len(records) == 0 {
			continue
		}
		data = appendBTFSectionHeader(data, sectionOffset, uint32(len(records)), byteOrder)
		for _, record := range records {
			if encode == nil {
				return nil, diag.Errorf("missing BTF metadata encoder for %T", record)
			}
			data = append(data, encode(record)...)
		}
	}
	return data, nil
}

func encodeBTFCoreInfoSection(sections map[string][]btfCoreRecord, stringOffsets map[string]uint32, byteOrder binary.ByteOrder) ([]byte, error) {
	if len(sections) == 0 {
		return nil, nil
	}
	var size [4]byte
	byteOrder.PutUint32(size[:], BTFCoreReloSize)
	data := append([]byte(nil), size[:]...)
	for _, name := range sortedSectionNames(sections) {
		records := sections[name]
		if len(records) == 0 {
			continue
		}
		sectionOffset, ok := stringOffsets[name]
		if !ok {
			return nil, diag.Errorf("CO-RE section name %q is not in the string table", name)
		}
		data = appendBTFSectionHeader(data, sectionOffset, uint32(len(records)), byteOrder)
		for _, record := range records {
			var wire [BTFCoreReloSize]byte
			byteOrder.PutUint32(wire[0:4], record.offset)
			byteOrder.PutUint32(wire[4:8], uint32(record.typeID))
			byteOrder.PutUint32(wire[8:12], record.accessorOff)
			byteOrder.PutUint32(wire[12:16], record.kind)
			data = append(data, wire[:]...)
		}
	}
	return data, nil
}

func appendBTFSectionHeader(data []byte, nameOffset, count uint32, byteOrder binary.ByteOrder) []byte {
	var header [8]byte
	byteOrder.PutUint32(header[0:4], nameOffset)
	byteOrder.PutUint32(header[4:8], count)
	return append(data, header[:]...)
}

func encodeBTFExt(funcInfos, lineInfos, coreInfos []byte, byteOrder binary.ByteOrder) []byte {
	data := make([]byte, BTFExtHeaderLen)
	byteOrder.PutUint16(data[0:2], BTFMagic)
	data[2] = 1
	byteOrder.PutUint32(data[4:8], BTFExtHeaderLen)
	byteOrder.PutUint32(data[8:12], 0)
	byteOrder.PutUint32(data[12:16], uint32(len(funcInfos)))
	byteOrder.PutUint32(data[16:20], uint32(len(funcInfos)))
	byteOrder.PutUint32(data[20:24], uint32(len(lineInfos)))
	byteOrder.PutUint32(data[24:28], uint32(len(funcInfos)+len(lineInfos)))
	byteOrder.PutUint32(data[28:32], uint32(len(coreInfos)))
	data = append(data, funcInfos...)
	data = append(data, lineInfos...)
	data = append(data, coreInfos...)
	return data
}

func sortedSectionNames[T any](sections map[string][]T) []string {
	names := make([]string, 0, len(sections))
	for name := range sections {
		names = append(names, name)
	}
	sort.Strings(names)
	return names
}

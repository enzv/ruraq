// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

// # BTF and CO-RE
//
// BTF generation describes Go-derived map layouts and kernel-facing function prototypes.
// CO-RE records identify relocatable field accesses and target types so the loader can
// adapt the object to the running kernel's BTF without embedding a generated copy of the
// kernel's type database.
package internal

import (
	"bytes"
	"cmp"
	"encoding/binary"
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
)

const (
	coreFieldByteOffset uint32 = iota
	coreFieldByteSize
	coreFieldExists
	coreFieldSigned
	coreFieldLShiftU64
	coreFieldRShiftU64
	coreTypeIDLocal
	coreTypeIDTarget
	coreTypeExists
	coreTypeSize
	coreEnumValueExists
	coreEnumValueValue
	coreTypeMatches
)

const (
	bpfFlagSleepable         uint32 = 0x10
	bpfFlagXDPHasFrags       uint32 = 0x20
	bpfFlagLink              uint32 = 0x2000
	bpfMapUpdateAny          int32  = 0
	bpfMapUpdateNoExist      int32  = 1
	bpfLocalStorageGetCreate int32  = 1
)

const (
	linuxAFInet4       = 2
	linuxAFInet6       = 10
	linuxSockDgram     = 2
	linuxIPProtoUDP    = 17
	linuxEtherTypeIP   = 0x0800
	linuxErrnoEIO      = 5
	linuxErrnoEBADF    = 9
	linuxErrnoEFAULT   = 14
	linuxErrnoEEXIST   = 17
	linuxErrnoEINVAL   = 22
	linuxErrnoEMSGSIZE = 90
)

// uapiContextLayouts are compact descriptions of stable fields in Linux's
// BPF program context structs. The verifier converts these accesses using the
// UAPI context ABI, so these layouts don't emit CO-RE relocations.
var uapiContextLayouts = map[string]*btf.Struct{
	"bpf_sock": uapiContextStruct("bpf_sock", 16,
		uapiContextMember("family", 4, 4, btf.Unsigned),
		uapiContextMember("type", 8, 4, btf.Unsigned),
		uapiContextMember("protocol", 12, 4, btf.Unsigned)),
	"bpf_sock_addr": uapiContextStruct("bpf_sock_addr", 40,
		uapiContextMember("family", 28, 4, btf.Unsigned),
		uapiContextMember("type", 32, 4, btf.Unsigned),
		uapiContextMember("protocol", 36, 4, btf.Unsigned)),
	"bpf_sockopt": uapiContextStruct("bpf_sockopt", 40,
		uapiContextMember("level", 24, 4, btf.Signed),
		uapiContextMember("optname", 28, 4, btf.Signed),
		uapiContextMember("optlen", 32, 4, btf.Signed),
		uapiContextMember("retval", 36, 4, btf.Signed)),
	"bpf_sock_ops": uapiContextStruct("bpf_sock_ops", 72,
		uapiContextMember("op", 0, 4, btf.Unsigned),
		uapiContextMember("local_port", 68, 4, btf.Unsigned)),
	"bpf_cgroup_dev_ctx": uapiContextStruct("bpf_cgroup_dev_ctx", 12,
		uapiContextMember("minor", 8, 4, btf.Unsigned)),
	"bpf_sysctl": uapiContextStruct("bpf_sysctl", 8,
		uapiContextMember("file_pos", 4, 4, btf.Unsigned)),
	"bpf_sk_lookup": uapiContextStruct("bpf_sk_lookup", 64,
		uapiContextMember("local_port", 60, 4, btf.Unsigned)),
}

func uapiContextMember(name string, offset, size uint32, encoding btf.IntEncoding) btf.Member {
	return btf.Member{
		Name:   name,
		Type:   &btf.Int{Name: "uapi_scalar", Size: size, Encoding: encoding},
		Offset: btf.Bits(offset * 8),
	}
}

func uapiContextStruct(name string, size uint32, members ...btf.Member) *btf.Struct {
	return &btf.Struct{Name: name, Size: size, Members: members}
}

func uapiContextFieldLayout(path string) (contextFieldRead, bool) {
	root, fieldName, ok := strings.Cut(path, ".")
	if !ok {
		return contextFieldRead{}, false
	}
	structure := uapiContextLayouts[root]
	if structure == nil {
		return contextFieldRead{}, false
	}
	for _, member := range structure.Members {
		if member.Name != fieldName {
			continue
		}
		integer, ok := btf.UnderlyingType(member.Type).(*btf.Int)
		if !ok || member.Offset%8 != 0 || member.Offset.Bytes() > math.MaxInt16 {
			return contextFieldRead{}, false
		}
		return contextFieldRead{
			member: fieldName, offset: int16(member.Offset.Bytes()), size: asmSize(int(integer.Size)), path: path,
		}, true
	}
	return contextFieldRead{}, false
}

type coreRelocation struct {
	symbol         string
	accessor       string
	kind           uint32
	targetType     btf.Type // Local BTF root for this relocation.
	validateTarget bool
}

type btfSourceLocation struct {
	fileName string
	line     string
	lineCol  uint32
}

func sourceLocationForBTF(function *FunctionIR, fileSet *token.FileSet) (btfSourceLocation, error) {
	if function == nil || fileSet == nil || !function.Pos.IsValid() {
		return btfSourceLocation{}, FormatError("function has no source position for BTF line info")
	}
	position := fileSet.Position(function.Pos)
	if !position.IsValid() || position.Line < 1 || position.Line >= 1<<22 {
		return btfSourceLocation{}, FormatError("function has an invalid source position for BTF line info")
	}
	source, err := os.ReadFile(position.Filename)
	if err != nil {
		return btfSourceLocation{}, WrapError("read source for BTF line info", err)
	}
	lines := strings.Split(string(source), "\n")
	if position.Line > len(lines) {
		return btfSourceLocation{}, FormatError("function source line %d is outside %q", position.Line, position.Filename)
	}
	line := strings.TrimSuffix(lines[position.Line-1], "\r")
	column := position.Column - 1
	if column < 0 || column >= 1<<10 {
		column = 0
	}
	packagePath := function.PkgPath
	fileName := filepath.Base(position.Filename)
	if packagePath != "" {
		fileName = path.Join(packagePath, fileName)
	}
	return btfSourceLocation{
		fileName: fileName,
		line:     line,
		lineCol:  uint32(position.Line)<<10 | uint32(column),
	}, nil
}

// kernelProjection relates a Go view to the local BTF used for relocation.
// Its layout has no dependency on the build host's kernel.
type kernelProjection struct {
	goName        string
	goObject      *types.TypeName
	tagged        bool
	root          *btf.Struct
	referenceRoot btf.Type
	fields        map[string]string
	fieldTypes    map[string]btf.Type
}

func kernelTypeRootName(typ types.Type, packagePath string) (string, bool) {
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
		if !isKernelTypeMarker(field.Type(), packagePath) {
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

func isKernelTypeMarker(typ types.Type, packagePath string) bool {
	named, ok := types.Unalias(typ).(*types.Named)
	return ok && named.Obj() != nil && named.Obj().Pkg() != nil &&
		named.Obj().Pkg().Path() == packagePath && named.Obj().Name() == "KernelType"
}

func kernelProjectionFromGoType(typ types.Type, packagePath string, sizes types.Sizes) (*kernelProjection, error) {
	if pointer, ok := types.Unalias(typ).Underlying().(*types.Pointer); ok {
		typ = pointer.Elem()
	}
	named, ok := types.Unalias(typ).(*types.Named)
	if !ok || named.Obj() == nil {
		return nil, FormatError("kernel projection requires a named Go struct")
	}
	structure, ok := named.Underlying().(*types.Struct)
	if !ok {
		return nil, FormatError("kernel projection %s must have a struct underlying type", named.Obj().Name())
	}
	rootName, ok := kernelTypeRootName(typ, packagePath)
	if !ok {
		return nil, FormatError("kernel projection %s must embed exactly one _ ruraq.KernelType field", named.Obj().Name())
	}
	if sizes == nil {
		return nil, FormatError("Go type sizes are unavailable for kernel projection %s", named.Obj().Name())
	}
	projection := &kernelProjection{
		goName: named.Obj().Name(), goObject: named.Obj(), tagged: true,
		fields: make(map[string]string), fieldTypes: make(map[string]btf.Type),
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
		if isKernelTypeMarker(field.Type(), packagePath) {
			continue
		}
		fieldTag, exists := reflect.StructTag(structure.Tag(index)).Lookup("btf")
		if !exists {
			return nil, FormatError("kernel projection %s.%s is missing its btf tag", named.Obj().Name(), field.Name())
		}
		fieldBTF, err := btfTypeForGo(field.Type(), packagePath, sizes)
		if err != nil {
			return nil, WrapError("kernel projection field "+field.Name(), err)
		}
		fieldSize := sizes.Sizeof(field.Type())
		fieldAlign := sizes.Alignof(field.Type())
		if fieldSize <= 0 || fieldSize > math.MaxUint32 || fieldAlign <= 0 {
			return nil, FormatError("kernel projection field %s.%s has an unsupported size or alignment", named.Obj().Name(), field.Name())
		}
		offset = (offset + fieldAlign - 1) &^ (fieldAlign - 1)
		if offset > math.MaxUint32-fieldSize {
			return nil, FormatError("kernel projection %s exceeds the BTF size limit", named.Obj().Name())
		}
		if !strings.Contains(fieldTag, ".") {
			members = append(members, btf.Member{Name: fieldTag, Type: fieldBTF, Offset: btf.Bits(uint32(offset * 8))})
		}
		projection.fields[field.Name()] = fieldTag
		projection.fieldTypes[field.Name()] = fieldBTF
		offset += fieldSize
		if fieldAlign > maxAlign {
			maxAlign = fieldAlign
		}
	}
	rootSize := (offset + maxAlign - 1) &^ (maxAlign - 1)
	projection.root = &btf.Struct{Name: rootName, Size: uint32(rootSize), Members: members}
	for index := range structure.NumFields() {
		field := structure.Field(index)
		if isKernelTypeMarker(field.Type(), packagePath) {
			continue
		}
		fieldTag, _ := reflect.StructTag(structure.Tag(index)).Lookup("btf")
		if !strings.Contains(fieldTag, ".") {
			continue
		}
		fieldBTF, err := btfTypeForGo(field.Type(), packagePath, sizes)
		if err != nil {
			return nil, err
		}
		fieldOffset := goOffsets[index]
		if fieldOffset < 0 || uint64(fieldOffset) > math.MaxUint32/8 {
			return nil, FormatError("kernel projection field %s.%s has an invalid local offset", named.Obj().Name(), field.Name())
		}
		if err := insertKernelBTFPath(projection.root, fieldTag, fieldBTF, uint32(fieldOffset)); err != nil {
			return nil, err
		}
	}
	return projection, nil
}

func resolveKernelProjectionFromReference(projection *kernelProjection, reference btf.Type) error {
	if projection == nil || projection.root == nil || reference == nil {
		return FormatError("kernel projection requires a local root and reference BTF type")
	}
	pointer, ok := btf.UnderlyingType(reference).(*btf.Pointer)
	if !ok {
		return FormatError("kernel projection %s reference is not a BTF pointer", projection.goName)
	}
	root, ok := btf.UnderlyingType(pointer.Target).(*btf.Struct)
	if !ok || root.Name != projection.root.Name {
		return FormatError("kernel projection %s does not match its reference BTF root", projection.goName)
	}
	projection.root.Size = root.Size
	projection.root.Members = nil
	projection.referenceRoot = root
	composites := map[btf.Type]btf.Type{root: projection.root}
	fieldNames := make([]string, 0, len(projection.fields))
	for name := range projection.fields {
		fieldNames = append(fieldNames, name)
	}
	sort.Strings(fieldNames)
	for _, name := range fieldNames {
		path := projection.fields[name]
		parts := strings.Split(path, ".")
		if err := insertKernelProjectionPath(projection.root, root, parts, projection.fieldTypes[name], composites); err != nil {
			return WrapError("kernel projection field "+projection.goName+"."+name, err)
		}
	}
	return nil
}

func insertKernelProjectionPath(localRoot *btf.Struct, targetRoot btf.Type, parts []string, leaf btf.Type, composites map[btf.Type]btf.Type) error {
	if localRoot == nil || len(parts) == 0 || leaf == nil {
		return FormatError("invalid kernel projection field path")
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
		return nil, FormatError("field path %q traverses non-composite BTF type %T", name, typ)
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
	return nil, FormatError("reference BTF has no field %q", name)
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
	return nil, FormatError("intermediate kernel projection field is not a pointer, struct, or union")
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
		return nil, FormatError("kernel projection path traverses non-composite BTF type %T", target)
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
		return nil, FormatError("kernel projection path traverses non-composite BTF type %T", typ)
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
					return FormatError("conflicting local BTF members named %q", member.Name)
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
					return FormatError("conflicting local BTF union members named %q", member.Name)
				}
				return nil
			}
		}
		local.Members = append(local.Members, member)
		return nil
	default:
		return FormatError("kernel projection member parent is not a struct or union")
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

func insertKernelBTFPath(root *btf.Struct, fieldPath string, leaf btf.Type, rootOffset uint32) error {
	parts := strings.Split(fieldPath, ".")
	if root == nil || len(parts) < 2 || !validKernelBTFPath(fieldPath, false) {
		return FormatError("invalid nested kernel field path %q", fieldPath)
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
					return FormatError("conflicting local BTF projections for field path %q", fieldPath)
				}
				break
			}
			size, err := btf.Sizeof(leaf)
			if err != nil || size < 0 || uint64(size) > math.MaxUint32 {
				return FormatError("nested kernel field %q has an unsized local type", fieldPath)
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
				return FormatError("field path %q conflicts with a non-pointer intermediate field %q", fieldPath, part)
			}
			_, ok = btf.UnderlyingType(pointer.Target).(*btf.Struct)
			if !ok {
				return FormatError("field path %q has a non-struct intermediate field %q", fieldPath, part)
			}
		}
		member := current.Members[memberIndex]
		pointer, ok := btf.UnderlyingType(member.Type).(*btf.Pointer)
		if !ok {
			return FormatError("field path %q has a non-pointer intermediate field %q", fieldPath, part)
		}
		nextStruct, ok := btf.UnderlyingType(pointer.Target).(*btf.Struct)
		if !ok {
			return FormatError("field path %q has a non-struct intermediate field %q", fieldPath, part)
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

func kernelProjectionFieldAccessor(projection *kernelProjection, fieldPath string) (string, error) {
	if projection == nil || projection.root == nil || !validKernelBTFPath(fieldPath, false) {
		return "", FormatError("invalid kernel field path %q", fieldPath)
	}
	parts := strings.Split(fieldPath, ".")
	current := projection.root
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
			return "", FormatError("local BTF projection %s has no field path %q", projection.root.Name, fieldPath)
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
			return "", FormatError("local BTF field path %q does not traverse a struct", fieldPath)
		}
		current = child
	}
	return strings.Join(indices, ":"), nil
}

var (
	taskProjection = kernelProjection{
		goName: "Task",
		root: &btf.Struct{
			Name: "task_struct",
			Size: 8,
			Members: []btf.Member{
				{Name: "pid", Type: &btf.Int{Name: "int", Size: 4, Encoding: btf.Signed}},
				{Name: "tgid", Type: &btf.Int{Name: "int", Size: 4, Encoding: btf.Signed}, Offset: 32},
			},
		},
		fields: map[string]string{"PID": "pid", "TGID": "tgid"},
	}
	registersProjection = kernelProjection{
		goName: "PtraceRegs",
		root: &btf.Struct{
			Name: "pt_regs",
			Size: 8,
			Members: []btf.Member{
				{Name: "ip", Type: &btf.Int{Name: "unsigned long", Size: 8, Encoding: btf.Unsigned}},
			},
		},
		fields: map[string]string{"Rip": "ip", "Pc": "ip"},
	}
	netfilterPacketProjection = kernelProjection{
		goName: "netfilterPacket",
		root: &btf.Struct{
			Name: "sk_buff",
			Size: 16,
			Members: []btf.Member{
				{Name: "len", Type: &btf.Int{Name: "unsigned int", Size: 4}},
				{Name: "data_len", Offset: 32, Type: &btf.Int{Name: "unsigned int", Size: 4}},
				{Name: "data", Offset: 64, Type: &btf.Pointer{Target: &btf.Int{Name: "unsigned char", Size: 1}}},
			},
		},
		fields: map[string]string{"Length": "len"},
	}
	netfilterContextBTF = &btf.Struct{
		Name: "bpf_nf_ctx",
		Size: 8,
		Members: []btf.Member{
			{Name: "skb", Type: &btf.Pointer{Target: netfilterPacketProjection.root}},
		},
	}
	kernelInodeProjection = kernelProjection{
		goName: "kernelInode",
		root: &btf.Struct{
			Name: "inode",
			Size: 16,
			Members: []btf.Member{
				{Name: "i_mode", Type: &btf.Int{Name: "unsigned short", Size: 2, Encoding: btf.Unsigned}},
				{Name: "i_size", Type: &btf.Int{Name: "long long", Size: 8, Encoding: btf.Signed}, Offset: 64},
			},
		},
	}
	kernelFileProjection = kernelProjection{
		goName: "kernelFile",
		root: &btf.Struct{
			Name: "file",
			Size: 16,
			Members: []btf.Member{
				{Name: "f_mode", Type: &btf.Int{Name: "unsigned int", Size: 4, Encoding: btf.Unsigned}},
				{Name: "f_inode", Type: &btf.Pointer{Target: kernelInodeProjection.root}, Offset: 64},
			},
		},
	}
	binaryParametersProjection = kernelProjection{
		goName: "BinaryParameters",
		root: &btf.Struct{
			Name: "linux_binprm",
			Size: 8,
			Members: []btf.Member{
				{Name: "file", Type: &btf.Pointer{Target: kernelFileProjection.root}},
			},
		},
	}
)

func (projection *kernelProjection) identifies(pointerType types.Type, packagePath string) bool {
	if projection.goName == "PtraceRegs" {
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
	if projection.goObject != nil {
		return object == projection.goObject
	}
	return object.Pkg() != nil && object.Pkg().Path() == packagePath &&
		object.Pkg().Scope().Lookup(projection.goName) == object
}

// validateKernelProjectionTypes also checks width and signedness for the
// reference BTF supplied by the caller. An offset relocation alone cannot
// establish those properties of a remote target.
func validateKernelProjectionTypes(relocations []coreRelocation, reference *btf.Spec) error {
	if reference == nil {
		return nil
	}
	for _, relocation := range relocations {
		if relocation.kind != coreFieldByteOffset {
			continue
		}
		if !relocation.validateTarget {
			switch relocation.targetType {
			case taskProjection.root, registersProjection.root, netfilterPacketProjection.root, netfilterContextBTF,
				binaryParametersProjection.root, kernelFileProjection.root, kernelInodeProjection.root:
			default:
				continue
			}
		}
		local, ok := relocation.targetType.(*btf.Struct)
		if !ok {
			continue
		}
		var target *btf.Struct
		if err := reference.TypeByName(local.Name, &target); err != nil {
			return WrapError("resolve "+local.Name+" in reference kernel BTF", err)
		}
		fieldNames, err := kernelProjectionAccessorNames(local, relocation.accessor)
		if err != nil {
			return WrapError("read local kernel projection path", err)
		}
		localField, targetField, err := resolveKernelBTFFieldPath(local, target, fieldNames)
		if err != nil {
			return WrapError("resolve reference kernel BTF field path", err)
		}
		if !matchesKernelProjectionMember(localField.Type, targetField.Type) || targetField.BitfieldSize != 0 || targetField.Offset%8 != 0 {
			return FormatError("reference kernel BTF field path %s.%s has incompatible width, signedness or encoding", local.Name, strings.Join(fieldNames, "."))
		}
	}
	return nil
}

func kernelProjectionAccessorNames(root *btf.Struct, accessor string) ([]string, error) {
	components := strings.Split(accessor, ":")
	if len(components) < 2 || components[0] != "0" {
		return nil, FormatError("invalid kernel projection accessor %q", accessor)
	}
	current := btf.Type(root)
	var names []string
	for _, component := range components[1:] {
		index, err := strconv.Atoi(component)
		if err != nil || index < 0 {
			return nil, FormatError("invalid kernel projection accessor %q", accessor)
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
				return nil, FormatError("kernel projection accessor %q is out of bounds", accessor)
			}
			member := composite.Members[index]
			if member.Name != "" {
				names = append(names, member.Name)
			}
			current = member.Type
		case *btf.Union:
			if index >= len(composite.Members) {
				return nil, FormatError("kernel projection accessor %q is out of bounds", accessor)
			}
			member := composite.Members[index]
			if member.Name != "" {
				names = append(names, member.Name)
			}
			current = member.Type
		default:
			return nil, FormatError("kernel projection accessor %q descends into %T", accessor, current)
		}
	}
	if len(names) == 0 {
		return nil, FormatError("kernel projection accessor %q has no named field", accessor)
	}
	return names, nil
}

func resolveKernelBTFFieldPath(local, target btf.Type, names []string) (btf.Member, btf.Member, error) {
	var localField, targetField btf.Member
	for _, name := range names {
		var ok bool
		localField, ok = findKernelBTFMember(local, name)
		if !ok {
			return btf.Member{}, btf.Member{}, FormatError("local BTF has no field %q", name)
		}
		targetField, ok = findKernelBTFMember(target, name)
		if !ok {
			return btf.Member{}, btf.Member{}, FormatError("reference BTF has no field %q", name)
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
		return ok && got.Size == want.Size && got.Encoding == want.Encoding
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

func functionBTFMetadataWithLayout(function *FunctionIR, sourcePackagePath string, sizes types.Sizes, entry bool, plannedLayout *CallLayout) (*btf.Func, error) {
	if function == nil || function.Signature == nil || function.Name == "" {
		return nil, FormatError("cannot describe an unnamed or untyped BPF function in BTF")
	}
	if !entry {
		if plannedLayout == nil {
			return nil, FormatError("BPF function ABI is missing from the pre-codegen resource plan")
		}
		layout := *plannedLayout
		if layout.Kind == FrameABI {
			argumentType, err := btfTypeForGo(types.NewPointer(layout.Arguments.Type), sourcePackagePath, sizes)
			if err != nil {
				return nil, WrapError("BTF argument frame", err)
			}
			proto := &btf.FuncProto{
				Return: &btf.Void{},
				Params: []btf.FuncParam{{Name: "args", Type: argumentType}},
			}
			if layout.HasResults {
				resultType, err := btfTypeForGo(types.NewPointer(layout.Results.Type), sourcePackagePath, sizes)
				if err != nil {
					return nil, WrapError("BTF result frame", err)
				}
				proto.Params = append(proto.Params, btf.FuncParam{Name: "results", Type: resultType})
			}
			return &btf.Func{Name: function.Name, Type: proto, Linkage: btf.GlobalFunc}, nil
		}
	}
	proto := &btf.FuncProto{Return: &btf.Void{}}
	if resultType, indirect := subprogramIndirectResultType(function.Signature); indirect {
		typ, err := btfTypeForABISlot(types.NewPointer(resultType), sourcePackagePath, sizes)
		if err != nil {
			return nil, WrapError("BTF indirect result", err)
		}
		appendBTFParameter(proto, "result", typ)
	}
	if receiver := function.Signature.Recv(); receiver != nil {
		typ, err := btfTypeForABISlot(receiver.Type(), sourcePackagePath, sizes)
		if err != nil {
			return nil, WrapError("BTF receiver", err)
		}
		appendBTFParameter(proto, receiver.Name(), typ)
	}
	for index := range function.Signature.Params().Len() {
		parameter := function.Signature.Params().At(index)
		typ, err := btfTypeForABISlot(parameter.Type(), sourcePackagePath, sizes)
		if err != nil {
			return nil, WrapError(fmt.Sprintf("BTF parameter %s", parameter.Name()), err)
		}
		appendBTFParameter(proto, parameter.Name(), typ)
	}
	if !subprogramUsesIndirectResult(function.Signature) && function.Signature.Results().Len() == 1 {
		result, err := btfTypeForABISlot(function.Signature.Results().At(0).Type(), sourcePackagePath, sizes)
		if err != nil {
			return nil, WrapError("BTF result", err)
		}
		proto.Return = result
	}
	return &btf.Func{
		Name:    function.Name,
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

// btfTypeForABISlot describes values after the compiler's private subprogram
// ABI lowering. Buffered channels have no Go runtime pointer in BPF: channel
// analysis resolves them to a static identity carried as a uint64 scalar.
func btfTypeForABISlot(typ types.Type, sourcePackagePath string, sizes types.Sizes) (btf.Type, error) {
	if isChannelType(typ) {
		return &btf.Int{Name: "uint64", Size: 8, Encoding: btf.Unsigned}, nil
	}
	if _, ok := types.Unalias(typ).Underlying().(*types.Interface); ok {
		return &btf.Int{Name: "uint64", Size: 8, Encoding: btf.Unsigned}, nil
	}
	return btfTypeForGo(typ, sourcePackagePath, sizes)
}

func btfTypeForGo(typ types.Type, sourcePackagePath string, sizes types.Sizes) (btf.Type, error) {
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
		if _, ok := kernelTypeRootName(typ, sourcePackagePath); ok {
			projection, err := kernelProjectionFromGoType(typ, sourcePackagePath, sizes)
			if err != nil {
				return nil, err
			}
			return projection.root, nil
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
		if element, ok := kptrElementType(typ, sourcePackagePath); ok {
			if res, isKernel := resolveKernelResourceType(element, sourcePackagePath); isKernel && res.kptrSupported {
				return &btf.Pointer{Target: &btf.TypeTag{
					Type:  &btf.Struct{Name: res.btfStructName},
					Value: "kptr",
				}}, nil
			}
			objectType, err := dynamicObjectType(types.NewPointer(element))
			if err != nil {
				return nil, WrapError("kptr target", err)
			}
			target, err := btfDynamicObjectType(objectType, sourcePackagePath, sizes)
			if err != nil {
				return nil, WrapError("kptr target BTF", err)
			}
			return &btf.Pointer{Target: &btf.TypeTag{Type: target, Value: "kptr"}}, nil
		}
		if namedContextPointerTarget(typ, sourcePackagePath) {
			return &btf.Pointer{Target: &btf.Void{}}, nil
		}
		underlying, err := btfTypeForGo(typ.Underlying(), sourcePackagePath, sizes)
		if err != nil {
			return nil, err
		}
		return &btf.Typedef{Name: typ.Obj().Name(), Type: underlying}, nil
	case *types.Pointer:
		if named, ok := types.Unalias(typ.Elem()).(*types.Named); ok && namedContextType(named, sourcePackagePath) {
			return &btf.Pointer{Target: &btf.Void{}}, nil
		}
		element, err := btfTypeForGo(typ.Elem(), sourcePackagePath, sizes)
		if err != nil {
			return nil, WrapError(fmt.Sprintf("pointer target %s", typ.Elem()), err)
		}
		return &btf.Pointer{Target: element}, nil
	case *types.Array:
		if typ.Len() < 0 || typ.Len() > math.MaxUint32 {
			return nil, FormatError("array length %d is not represented in the supported BTF profile", typ.Len())
		}
		element, err := btfTypeForGo(typ.Elem(), sourcePackagePath, sizes)
		if err != nil {
			return nil, WrapError(fmt.Sprintf("array element %s", typ.Elem()), err)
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
		return btfTypeForGo(types.NewStruct(fields, nil), sourcePackagePath, sizes)
	case *types.Struct:
		if sizes == nil {
			return nil, FormatError("Go type sizes are unavailable for struct %s", typ)
		}
		size := typeSizeof(typ, sizes)
		if size < 0 || uint64(size) > math.MaxUint32 {
			return nil, FormatError("struct %s size %d is not represented in the supported BTF profile", typ, size)
		}
		fieldCount := typ.NumFields()
		offsets := structOffsets(typ, sizes)
		members := make([]btf.Member, 0, fieldCount)
		for index := range fieldCount {
			field := typ.Field(index)
			if isHostLayoutMarkerType(field.Type()) || (field.Name() == "_" && isZeroSizedMarkerField(field.Type(), sizes)) {
				continue
			}
			offset := offsets[index]
			if offset < 0 || uint64(offset) > math.MaxUint32/8 {
				return nil, FormatError("struct %s field %s offset %d is not represented in the supported BTF profile", typ, field.Name(), offset)
			}
			fieldType, err := btfTypeForGo(field.Type(), sourcePackagePath, sizes)
			if err != nil {
				return nil, WrapError(fmt.Sprintf("struct %s field %s", typ, field.Name()), err)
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
		return nil, FormatError("Go type %s is not represented in the supported BTF profile", typ)
	}
}

func namedContextPointerTarget(typ *types.Named, sourcePackagePath string) bool {
	return namedContextType(typ, sourcePackagePath)
}

func namedContextType(typ *types.Named, sourcePackagePath string) bool {
	if typ.Obj() == nil || typ.Obj().Pkg() == nil {
		return false
	}
	if typ.Obj().Pkg().Path() != sourcePackagePath {
		return false
	}
	for _, contract := range programContracts() {
		if contract.context == typ.Obj().Name() && contract.opaqueContext {
			return true
		}
	}
	return false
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
			return nil, FormatError("Go type sizes are unavailable for basic type %s", basic)
		}
		width := sizes.Sizeof(basic)
		if width != 4 && width != 8 {
			return nil, FormatError("basic type %s has unsupported BTF width %d", basic, width)
		}
		size = uint32(width)
		if basic.Kind() == types.Int {
			encoding = btf.Signed
		}
	default:
		return nil, FormatError("basic type %s is not represented in the supported BTF profile", basic)
	}
	return &btf.Int{Name: basic.Name(), Size: size, Encoding: encoding}, nil
}

const (
	btfHeaderLen    = 24
	btfExtHeaderLen = 32
	btfMagic        = 0xeb9f
	btfCoreReloSize = 16
)

type btfFunctionRecord struct {
	offset uint32
	typeID btf.TypeID
}

type btfLineRecord struct {
	offset      uint32
	fileNameOff uint32
	lineOff     uint32
	lineCol     uint32
	source      btfSourceLocation
}

type btfCoreRecord struct {
	offset      uint32
	typeID      btf.TypeID
	accessorOff uint32
	kind        uint32
}

func buildBTFObjectSections(functions []objectFunction, relocations []coreRelocation, types []btf.Type, kfuncNames []string, maps map[string]mapResource, byteOrder binary.ByteOrder, sourcePackagePath string) ([]byte, []byte, map[string]uint32, error) {
	functionsByName := make(map[string]*btf.Func, len(kfuncNames))
	objectTypes := make([]btf.Type, 0, len(types))
	for _, typ := range types {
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
	if mapNames := sortedMapResourceNames(maps); len(mapNames) != 0 {
		var mapVars []btf.VarSecinfo
		var sectionSize uint32
		for _, name := range mapNames {
			mapType, size, err := btfMapDefinition(name, maps[name], sourcePackagePath)
			if err != nil {
				return nil, nil, nil, WrapError(fmt.Sprintf("map %q", name), err)
			}
			variable := &btf.Var{Name: name, Type: mapType, Linkage: btf.GlobalVar}
			if _, err := builder.Add(variable); err != nil {
				return nil, nil, nil, WrapError(fmt.Sprintf("add BTF map %q", name), err)
			}
			mapVars = append(mapVars, btf.VarSecinfo{Type: variable, Offset: sectionSize, Size: size})
			sectionSize += size
		}
		if _, err := builder.Add(&btf.Datasec{Name: ".maps", Size: sectionSize, Vars: mapVars}); err != nil {
			return nil, nil, nil, WrapError("add .maps BTF data section", err)
		}
	}
	var kfuncVars []btf.VarSecinfo
	for _, name := range kfuncNames {
		function := functionsByName[name]
		if function == nil {
			return nil, nil, nil, FormatError("missing BTF declaration for referenced kfunc %q", name)
		}
		if function.Linkage != btf.ExternFunc {
			return nil, nil, nil, FormatError("BTF declaration for referenced kfunc %q must be extern", name)
		}
		if _, err := builder.Add(function); err != nil {
			return nil, nil, nil, WrapError(fmt.Sprintf("add BTF kfunc %q", function.Name), err)
		}
		kfuncVars = append(kfuncVars, btf.VarSecinfo{Type: function})
	}
	if len(kfuncVars) != 0 {
		if _, err := builder.Add(&btf.Datasec{Name: ".ksyms", Vars: kfuncVars}); err != nil {
			return nil, nil, nil, WrapError("add .ksyms BTF data section", err)
		}
	}

	functionRecords := make(map[string][]btfFunctionRecord)
	lineRecords := make(map[string][]btfLineRecord)
	for _, function := range functions {
		if len(function.instructions) == 0 {
			return nil, nil, nil, FormatError("function %q has no instructions for BTF line info", function.name)
		}
		metadata := btf.FuncMetadata(&function.instructions[0])
		offset := function.value
		section := function.section
		if section == "" {
			return nil, nil, nil, FormatError("function %q has no ELF section", function.name)
		}
		if offset > math.MaxUint32 {
			return nil, nil, nil, FormatError("function %q exceeds BTF offset range", function.name)
		}
		if function.source.fileName == "" {
			return nil, nil, nil, FormatError("function %q has no BTF source location", function.name)
		}
		if metadata != nil {
			typeID, err := builder.Add(metadata)
			if err != nil {
				return nil, nil, nil, WrapError(fmt.Sprintf("add BTF function %q", function.name), err)
			}
			functionRecords[section] = append(functionRecords[section], btfFunctionRecord{uint32(offset), typeID})
		}
		lineRecords[section] = append(lineRecords[section], btfLineRecord{
			offset:  uint32(offset),
			lineCol: function.source.lineCol,
			source:  function.source,
		})
	}

	relocationTypeIDs := make([]btf.TypeID, len(relocations))
	localTypeIDs := make(map[string]uint32)
	typeIDKinds := make(map[string]uint32)
	for index, relocation := range relocations {
		if err := relocation.validateAccessor(); err != nil {
			return nil, nil, nil, WrapError(fmt.Sprintf("CO-RE relocation %q", relocation.symbol), err)
		}
		id, err := builder.Add(relocation.targetType)
		if err != nil {
			return nil, nil, nil, WrapError(fmt.Sprintf("add local CO-RE BTF type for %q", relocation.symbol), err)
		}
		if id == 0 {
			return nil, nil, nil, FormatError("CO-RE relocation %q refers to BTF type ID zero", relocation.symbol)
		}
		relocationTypeIDs[index] = id
		if relocation.usesTypeIDImmediate() {
			if existing, ok := localTypeIDs[relocation.symbol]; ok &&
				(existing != uint32(id) || typeIDKinds[relocation.symbol] != relocation.kind) {
				return nil, nil, nil, FormatError("conflicting local type-ID relocations for %q", relocation.symbol)
			}
			localTypeIDs[relocation.symbol] = uint32(id)
			typeIDKinds[relocation.symbol] = relocation.kind
		}
	}
	for _, relocation := range relocations {
		if !relocation.usesTypeIDImmediate() && localTypeIDs[relocation.symbol] != 0 {
			return nil, nil, nil, FormatError("local type-ID relocation %q conflicts with relocation kind %d", relocation.symbol, relocation.kind)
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
		requiredStrings = append(requiredStrings, relocation.accessor)
	}
	for _, function := range functions {
		requiredStrings = append(requiredStrings, function.source.fileName)
		if function.source.line != "" {
			requiredStrings = append(requiredStrings, function.source.line)
		}
	}
	btfData, stringOffsets, err := marshalBTFWithStrings(builder, byteOrder, requiredStrings)
	if err != nil {
		return nil, nil, nil, err
	}
	for section, records := range lineRecords {
		for index := range records {
			records[index].fileNameOff = stringOffsets[records[index].source.fileName]
			records[index].lineOff = stringOffsets[records[index].source.line]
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

func (relocation coreRelocation) validateAccessor() error {
	if relocation.targetType == nil {
		return FormatError("missing local BTF root type")
	}
	switch relocation.kind {
	case coreTypeIDLocal, coreTypeIDTarget, coreTypeExists, coreTypeSize, coreTypeMatches:
		if relocation.accessor != "0" {
			return FormatError("type relocation accessor %q must be 0", relocation.accessor)
		}
		if relocation.kind == coreTypeSize {
			_, err := btf.Sizeof(relocation.targetType)
			return err
		}
		return nil
	case coreEnumValueExists, coreEnumValueValue:
		enum, ok := btf.As[*btf.Enum](relocation.targetType)
		index, err := strconv.ParseUint(relocation.accessor, 10, 31)
		if !ok || err != nil || index >= uint64(len(enum.Values)) {
			return FormatError("enum relocation accessor %q must index the local BTF enum", relocation.accessor)
		}
		return nil
	case coreFieldByteOffset, coreFieldByteSize, coreFieldExists, coreFieldSigned,
		coreFieldLShiftU64, coreFieldRShiftU64:
		return relocation.validateFieldAccessor()
	default:
		return FormatError("unsupported relocation kind %d", relocation.kind)
	}
}

func (relocation coreRelocation) validateFieldAccessor() error {
	parts := strings.Split(relocation.accessor, ":")
	// Linux's libbpf limits the raw accessor to BPF_CORE_SPEC_MAX_LEN.
	if len(parts) > 64 {
		return FormatError("field relocation accessor exceeds 64 components")
	}
	field := relocation.targetType
	if _, err := btf.Sizeof(field); err != nil {
		return WrapError("unsized field relocation root", err)
	}
	var named, bitfield, flexibleArray bool
	for part, component := range parts {
		parsed, err := strconv.ParseUint(component, 10, 31)
		if err != nil {
			return FormatError("invalid field relocation accessor %q", relocation.accessor)
		}
		if part == 0 {
			// The leading index addresses an element in an array of roots.
			continue
		}
		if bitfield {
			return FormatError("field relocation accessor %q descends into a bitfield", relocation.accessor)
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
				return FormatError("field relocation accessor %q is out of bounds", relocation.accessor)
			}
			field, named, flexibleArray = typ.Type, false, false
			continue
		default:
			return FormatError("field relocation accessor %q descends into %T", relocation.accessor, field)
		}
		if index >= len(members) {
			return FormatError("field relocation accessor %q is out of bounds", relocation.accessor)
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
				return FormatError("field relocation accessor %q has an unnamed non-composite member", relocation.accessor)
			}
		}
	}
	switch relocation.kind {
	case coreFieldSigned, coreFieldLShiftU64, coreFieldRShiftU64:
		if named {
			switch btf.UnderlyingType(field).(type) {
			case *btf.Int, *btf.Enum:
				return nil
			}
		}
		return FormatError("field relocation accessor %q must identify a named integer or enum member", relocation.accessor)
	case coreFieldByteOffset, coreFieldByteSize:
		_, err := btf.Sizeof(field)
		return err
	default:
		return nil
	}
}

func collectCORERecords(functions []objectFunction, relocations []coreRelocation, typeIDs []btf.TypeID, stringOffsets map[string]uint32) (map[string][]btfCoreRecord, error) {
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
		if relocation.symbol == "" {
			return nil, FormatError("CO-RE relocation has no instruction symbol")
		}
		sites[relocation.symbol] = site{}
	}
	for _, function := range functions {
		iterator := function.instructions.Iterate()
		for iterator.Next() {
			symbol := iterator.Ins.Symbol()
			found, needed := sites[symbol]
			if !needed {
				continue
			}
			if found.instruction != nil {
				return nil, FormatError("CO-RE relocation %q names more than one instruction", symbol)
			}
			localOffset := iterator.Offset.Bytes()
			if function.section == "" || function.value%asm.InstructionSize != 0 ||
				function.value > math.MaxUint32 || localOffset > math.MaxUint32-function.value {
				return nil, FormatError("CO-RE relocation %q has an invalid section-relative instruction offset", symbol)
			}
			sites[symbol] = site{function.section, uint32(function.value + localOffset), iterator.Ins}
		}
	}
	sections := make(map[string][]btfCoreRecord)
	for index, relocation := range relocations {
		found := sites[relocation.symbol]
		if found.instruction == nil {
			return nil, FormatError("CO-RE relocation instruction %q was not emitted", relocation.symbol)
		}
		if err := relocation.validateInstruction(found.instruction); err != nil {
			return nil, WrapError(fmt.Sprintf("CO-RE relocation %q", relocation.symbol), err)
		}
		sections[found.section] = append(sections[found.section], btfCoreRecord{
			offset:      found.offset,
			typeID:      typeIDs[index],
			accessorOff: stringOffsets[relocation.accessor],
			kind:        relocation.kind,
		})
	}
	for _, records := range sections {
		slices.SortStableFunc(records, func(a, b btfCoreRecord) int {
			return cmp.Compare(a.offset, b.offset)
		})
	}
	return sections, nil
}

// usesTypeIDImmediate identifies loads that must start with the ID of the
// type within our emitted BTF. The loader later patches the target ID.
func (relocation coreRelocation) usesTypeIDImmediate() bool {
	return relocation.kind == coreTypeIDLocal || relocation.kind == coreTypeIDTarget
}

func (relocation coreRelocation) validateInstruction(instruction *asm.Instruction) error {
	isImmediateLoad := instruction.IsConstantLoad(asm.DWord) && instruction.Reference() == ""
	if relocation.usesTypeIDImmediate() {
		if !isImmediateLoad {
			return FormatError("local type-ID fixup requires a 64-bit immediate load")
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
		if relocation.kind == coreFieldByteOffset && instruction.Offset >= 0 &&
			(op.Mode() == asm.MemMode || op.Class() == asm.LdXClass && op.Mode() == asm.MemSXMode) {
			return nil
		}
	}
	return FormatError("instruction encoding %v cannot carry relocation kind %d", op, relocation.kind)
}

func encodeMapDefinitions(maps map[string]mapResource, sourcePackagePath string) ([]byte, []objectMapSymbol, error) {
	names := sortedMapResourceNames(maps)
	var data []byte
	symbols := make([]objectMapSymbol, 0, len(names))
	for _, name := range names {
		_, size, err := btfMapDefinition(name, maps[name], sourcePackagePath)
		if err != nil {
			return nil, nil, err
		}
		offset := uint64(len(data))
		data = append(data, make([]byte, size)...)
		symbols = append(symbols, objectMapSymbol{name: name, offset: offset, size: uint64(size)})
	}
	return data, symbols, nil
}

func sortedMapResourceNames(maps map[string]mapResource) []string {
	names := make([]string, 0, len(maps))
	for name, resource := range maps {
		if !resource.dataSection {
			names = append(names, name)
		}
	}
	sort.Strings(names)
	return names
}

func btfMapDefinition(name string, resource mapResource, sourcePackagePath string) (*btf.Struct, uint32, error) {
	uint32Type := &btf.Int{Name: "uint32", Size: 4, Encoding: btf.Unsigned}
	indexType := &btf.Int{Name: "int", Size: 4, Encoding: btf.Signed}
	uintMacro := func(value uint32) btf.Type {
		return &btf.Pointer{Target: &btf.Array{Index: indexType, Type: uint32Type, Nelems: value}}
	}
	fields := []btf.Member{{Name: "type", Type: uintMacro(uint32(resource.kind)), Offset: 0}}
	offset := uint32(64)
	if !resource.omitBTFKey && resource.kind != ebpf.RingBuf && resource.kind != ebpf.Arena {
		if resource.keyType != nil {
			if err := validateHostLayoutBoundary(resource.keyType); err != nil {
				return nil, 0, WrapError("map key type", err)
			}
		}
		keyType := resource.keyBTF
		if keyType == nil {
			var err error
			keyType, err = btfTypeForGo(resource.keyType, sourcePackagePath, resource.sizes)
			if err != nil {
				return nil, 0, WrapError("map key type", err)
			}
		}
		fields = append(fields, btf.Member{Name: "key", Type: &btf.Pointer{Target: keyType}, Offset: btf.Bits(offset)})
		offset += 64
	}
	if !resource.omitBTFValue && resource.kind != ebpf.RingBuf && resource.kind != ebpf.Arena {
		if resource.valueType != nil {
			if err := validateHostLayoutBoundary(resource.valueType); err != nil {
				return nil, 0, WrapError("map value type", err)
			}
		}
		valueType := resource.valueBTF
		if valueType == nil {
			var err error
			valueType, err = btfTypeForGo(resource.valueType, sourcePackagePath, resource.sizes)
			if err != nil {
				return nil, 0, WrapError("map value type", err)
			}
		}
		fields = append(fields, btf.Member{Name: "value", Type: &btf.Pointer{Target: valueType}, Offset: btf.Bits(offset)})
		offset += 64
	}
	if resource.maxEntries != 0 || !resource.omitMaxEntries {
		fields = append(fields, btf.Member{Name: "max_entries", Type: uintMacro(resource.maxEntries), Offset: btf.Bits(offset)})
		offset += 64
	}
	if resource.mapFlags != 0 {
		fields = append(fields, btf.Member{Name: "map_flags", Type: uintMacro(resource.mapFlags), Offset: btf.Bits(offset)})
		offset += 64
	}
	if resource.kind == ebpf.Arena {
		fields = append(fields, btf.Member{Name: "map_extra", Type: &btf.Enum{
			Name: "ruraq_map_extra_" + name, Size: 8,
			Values: []btf.EnumValue{{Name: "___map_extra", Value: resource.mapExtra}},
		}, Offset: btf.Bits(offset)})
		offset += 64
	}
	if resource.innerMap != nil {
		innerStruct, _, err := btfMapDefinition(resource.innerMap.name, *resource.innerMap, sourcePackagePath)
		if err != nil {
			return nil, 0, WrapError("inner map template", err)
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
		return nil, 0, FormatError("map definition size is invalid")
	}
	return &btf.Struct{Name: "ruraq_map_" + name, Size: size, Members: fields}, size, nil
}

func marshalBTFWithStrings(builder *btf.Builder, byteOrder binary.ByteOrder, required []string) ([]byte, map[string]uint32, error) {
	data, err := builder.Marshal(nil, &btf.MarshalOptions{Order: byteOrder})
	if err != nil {
		return nil, nil, err
	}
	if len(data) < btfHeaderLen {
		return nil, nil, FormatError("BTF builder returned a short header")
	}
	hdrLen := byteOrder.Uint32(data[4:8])
	stringOffset := byteOrder.Uint32(data[16:20])
	stringLen := byteOrder.Uint32(data[20:24])
	stringStart := uint64(hdrLen) + uint64(stringOffset)
	stringEnd := stringStart + uint64(stringLen)
	if stringStart < btfHeaderLen || stringEnd > uint64(len(data)) {
		return nil, nil, FormatError("BTF builder returned invalid string bounds")
	}
	strings := data[stringStart:stringEnd]
	if len(strings) == 0 || strings[0] != 0 {
		return nil, nil, FormatError("BTF string table has no empty string")
	}
	offsets := make(map[string]uint32)
	for offset := 0; offset < len(strings); {
		relativeEnd := bytes.IndexByte(strings[offset:], 0)
		if relativeEnd < 0 {
			return nil, nil, FormatError("BTF string table contains an unterminated string")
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
			return nil, nil, FormatError("BTF metadata contains an empty string")
		}
		if _, exists := offsets[value]; exists {
			continue
		}
		newOffset := uint64(len(strings)) + uint64(len(extra))
		if newOffset > math.MaxUint32 || uint64(len(value))+newOffset+1 > math.MaxUint32 {
			return nil, nil, FormatError("BTF string table exceeds uint32 range")
		}
		offsets[value] = uint32(newOffset)
		extra = append(extra, value...)
		extra = append(extra, 0)
	}
	out := append([]byte(nil), data[:stringEnd]...)
	out = append(out, extra...)
	newLen := uint64(stringLen) + uint64(len(extra))
	if newLen > math.MaxUint32 {
		return nil, nil, FormatError("BTF string table exceeds uint32 range")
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
			return nil, FormatError("BTF section name %q is not in the string table", name)
		}
		records := sections[name]
		if len(records) == 0 {
			continue
		}
		data = appendBTFSectionHeader(data, sectionOffset, uint32(len(records)), byteOrder)
		for _, record := range records {
			if encode == nil {
				return nil, FormatError("missing BTF metadata encoder for %T", record)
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
	byteOrder.PutUint32(size[:], btfCoreReloSize)
	data := append([]byte(nil), size[:]...)
	for _, name := range sortedSectionNames(sections) {
		records := sections[name]
		if len(records) == 0 {
			continue
		}
		sectionOffset, ok := stringOffsets[name]
		if !ok {
			return nil, FormatError("CO-RE section name %q is not in the string table", name)
		}
		data = appendBTFSectionHeader(data, sectionOffset, uint32(len(records)), byteOrder)
		for _, record := range records {
			var wire [btfCoreReloSize]byte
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
	data := make([]byte, btfExtHeaderLen)
	byteOrder.PutUint16(data[0:2], btfMagic)
	data[2] = 1
	byteOrder.PutUint32(data[4:8], btfExtHeaderLen)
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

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
	"go/constant"
	"go/token"
	"go/types"
	stdmaps "maps"
	"math"
	"os"
	"path"
	"path/filepath"
	"reflect"
	"slices"
	"strconv"
	"strings"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/asm"
	"github.com/cilium/ebpf/btf"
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

const BPFFlagLink uint32 = 0x2000

const (
	BTFHeaderLen    = 24
	BTFExtHeaderLen = 32
	BTFMagic        = 0xeb9f
	BTFCoreReloSize = 16
)

var btfUInt = btfInt("unsigned int", 4, 0)

func btfInt(n string, sz uint32, enc btf.IntEncoding) *btf.Int {
	return &btf.Int{Name: n, Size: sz, Encoding: enc}
}

func btfPtr(t btf.Type) *btf.Pointer { return &btf.Pointer{Target: t} }

func btfArr(elem btf.Type, n uint32) *btf.Array {
	return &btf.Array{Index: btfInt("int", 4, btf.Signed), Type: elem, Nelems: n}
}

func kpS(n string, sz uint32, ms ...btf.Member) *btf.Struct {
	return &btf.Struct{Name: n, Size: sz, Members: ms}
}

func kpM(n string, off uint32, t btf.Type) btf.Member {
	return btf.Member{Name: n, Type: t, Offset: btf.Bits(off)}
}

func kp(goN, btfN string, sz uint32, ms ...btf.Member) KernelProjection {
	return KernelProjection{GoName: goN, Root: kpS(btfN, sz, ms...)}
}

func unBTF(t btf.Type) btf.Type { return btf.UnderlyingType(t) }

func unGo(t types.Type) types.Type { return types.Unalias(t) }

func sortedKeys[V any](m map[string]V) []string { return slices.Sorted(stdmaps.Keys(m)) }

func alignUp(v, a int64) int64 { a = max(1, a); return (v + a - 1) &^ (a - 1) }

func derefGo(t types.Type) types.Type {
	if t != nil {
		if p, ok := unGo(t).Underlying().(*types.Pointer); ok {
			return p.Elem()
		}
	}
	return t
}

func HasHostLayout(st *types.Struct) bool {
	for i := 0; st != nil && i < st.NumFields(); i++ {
		if IsHostLayoutMarkerType(st.Field(i).Type()) {
			return true
		}
	}
	return false
}

func IsHostLayoutMarkerType(typ types.Type) bool {
	if typ != nil {
		if u, ok := unGo(typ).Underlying().(*types.Struct); ok && u.NumFields() == 1 {
			f := u.Field(0)
			pp, nm, ok := namedPkg(f.Type())
			return f.Name() == "_" && ok && pp == "structs" && nm == "hostLayout"
		}
	}
	return false
}

func IsZeroSizedMarkerField(typ types.Type, sizes types.Sizes) bool {
	if typ == nil {
		return false
	}
	if IsHostLayoutMarkerType(typ) {
		return true
	}
	switch u := unGo(typ).Underlying().(type) {
	case *types.Array:
		return u.Len() == 0
	case *types.Struct:
		return u.NumFields() == 0 || (sizes != nil && sizes.Sizeof(u) == 0)
	}
	return false
}

func hostLayout(st *types.Struct, sizes types.Sizes) ([]int64, int64) {
	offs, off, maxA := make([]int64, st.NumFields()), int64(0), int64(1)
	for i := range offs {
		ft := st.Field(i).Type()
		a := max(1, sizes.Alignof(ft))
		maxA, off = max(maxA, a), alignUp(off, a)
		offs[i], off = off, off+TypeSizeof(ft, sizes)
	}
	if off == 0 {
		return offs, 0
	}
	return offs, alignUp(off, maxA)
}

func TypeSizeof(typ types.Type, sizes types.Sizes) int64 {
	if typ == nil || sizes == nil {
		return 0
	}
	if st, ok := unGo(typ).Underlying().(*types.Struct); ok && HasHostLayout(st) {
		_, sz := hostLayout(st, sizes)
		return sz
	}
	return sizes.Sizeof(typ)
}

func StructOffsets(st *types.Struct, sizes types.Sizes) []int64 {
	if st == nil || sizes == nil || st.NumFields() == 0 {
		return nil
	}
	if HasHostLayout(st) {
		offs, _ := hostLayout(st, sizes)
		return offs
	}
	return sizes.Offsetsof(stFields(st))
}

func ValidateHostLayoutBoundary(typ types.Type) error {
	if typ != nil {
		if st, ok := unGo(derefGo(typ)).Underlying().(*types.Struct); ok && HasHostLayout(st) {
			return checkHostLayout(st, "")
		}
	}
	return nil
}

func checkHostLayout(typ types.Type, p string) error {
	switch t := unGo(typ).Underlying().(type) {
	case *types.Basic:
		if k := t.Kind(); k != types.UnsafePointer && k != types.String && k != types.UntypedString {
			return nil
		}
	case *types.Array:
		if t.Len() == 0 {
			return nil
		}
		return checkHostLayout(t.Elem(), p+"[]")
	case *types.Struct:
		for i := range t.NumFields() {
			if f := t.Field(i); !IsZeroSizedMarkerField(f.Type(), nil) {
				fp := f.Name()
				if p != "" {
					fp = p + "." + fp
				}
				if err := checkHostLayout(f.Type(), fp); err != nil {
					return err
				}
			}
		}
		return nil
	}
	return errf("structs.HostLayout %q disallowed %s", p, typ)
}

func stFields(st *types.Struct) []*types.Var {
	fs := make([]*types.Var, st.NumFields())
	for i := range fs {
		fs[i] = st.Field(i)
	}
	return fs
}

var UAPIContextLayouts = func() map[string]*btf.Struct {
	type uapiField struct {
		name   string
		offset uint32
	}
	type uapiLayout struct {
		name     string
		size     uint32
		encoding btf.IntEncoding
		fields   []uapiField
	}
	layouts := []uapiLayout{
		{
			name: "bpf_sock", size: 16, encoding: btf.Unsigned,
			fields: []uapiField{{name: "family", offset: 4}, {name: "type", offset: 8}, {name: "protocol", offset: 12}},
		},
		{
			name: "bpf_sock_addr", size: 40, encoding: btf.Unsigned,
			fields: []uapiField{{name: "family", offset: 28}, {name: "type", offset: 32}, {name: "protocol", offset: 36}},
		},
		{
			name: "bpf_sockopt", size: 40, encoding: btf.Signed,
			fields: []uapiField{{name: "level", offset: 24}, {name: "optname", offset: 28}, {name: "optlen", offset: 32}, {name: "retval", offset: 36}},
		},
		{
			name: "bpf_sock_ops", size: 72, encoding: btf.Unsigned,
			fields: []uapiField{{name: "op", offset: 0}, {name: "local_port", offset: 68}},
		},
		{
			name: "bpf_cgroup_dev_ctx", size: 12, encoding: btf.Unsigned,
			fields: []uapiField{{name: "minor", offset: 8}},
		},
		{
			name: "bpf_sysctl", size: 8, encoding: btf.Unsigned,
			fields: []uapiField{{name: "file_pos", offset: 4}},
		},
		{
			name: "bpf_sk_lookup", size: 64, encoding: btf.Unsigned,
			fields: []uapiField{{name: "local_port", offset: 60}},
		},
	}
	m := make(map[string]*btf.Struct, len(layouts))
	for _, layout := range layouts {
		t := btfInt("uapi_scalar", 4, layout.encoding)
		members := make([]btf.Member, 0, len(layout.fields))
		for _, field := range layout.fields {
			members = append(members, kpM(field.name, field.offset*8, t))
		}
		m[layout.name] = kpS(layout.name, layout.size, members...)
	}
	return m
}()

func UAPIContextFieldLayout(fp string) (string, int16, int, bool) {
	if root, fn, ok := strings.Cut(fp, "."); ok && UAPIContextLayouts[root] != nil {
		for _, m := range UAPIContextLayouts[root].Members {
			if m.Name == fn {
				if iv, ok := unBTF(m.Type).(*btf.Int); ok && m.Offset%8 == 0 && m.Offset.Bytes() <= math.MaxInt16 {
					return fn, int16(m.Offset.Bytes()), int(iv.Size), true
				}
				break
			}
		}
	}
	return "", 0, 0, false
}

type CORERelocation struct {
	Symbol, Accessor string
	Kind             uint32
	TargetType       btf.Type
	ValidateTarget   bool
}

type SourceLocation struct {
	FileName, Line string
	LineCol        uint32
}

func SourceLocationForPos(pos token.Pos, pkgPath string, fset *token.FileSet) (SourceLocation, error) {
	if fset == nil || !pos.IsValid() {
		return SourceLocation{}, errf("missing source pos")
	}
	p := fset.Position(pos)
	if !p.IsValid() || p.Line < 1 || p.Line >= 1<<22 {
		return SourceLocation{}, errf("invalid source pos")
	}
	src, err := os.ReadFile(p.Filename)
	if err != nil {
		return SourceLocation{}, wrap("read source", err)
	}
	lines := strings.Split(string(src), "\n")
	if p.Line > len(lines) {
		return SourceLocation{}, errf("line %d outside %q", p.Line, p.Filename)
	}
	col := p.Column - 1
	if uint(col) >= 1<<10 {
		col = 0
	}
	fn := path.Join(pkgPath, filepath.Base(p.Filename))
	return SourceLocation{fn, strings.TrimSuffix(lines[p.Line-1], "\r"), uint32(p.Line)<<10 | uint32(col)}, nil
}

type KernelProjection struct {
	GoName        string
	GoObject      *types.TypeName
	Tagged        bool
	Root          *btf.Struct
	ReferenceRoot btf.Type
	Fields        map[string]string
	FieldTypes    map[string]btf.Type
}

func validBTFPath(v string) bool {
	if v == "" || strings.TrimSpace(v) != v {
		return false
	}
	for _, p := range strings.Split(v, ".") {
		if p == "" || !token.IsIdentifier(p) || p == "_" {
			return false
		}
	}
	return true
}

func KernelTypeRootName(typ types.Type, pkgPath string) (string, bool) {
	n, ok := unGo(derefGo(typ)).(*types.Named)
	if !ok || n.Obj() == nil || n.Obj().Pkg() == nil {
		return "", false
	}
	st, ok := n.Underlying().(*types.Struct)
	if !ok {
		return "", false
	}
	cnt, root := 0, ""
	for i := range st.NumFields() {
		if f := st.Field(i); IsKernelTypeMarker(f.Type(), pkgPath) {
			cnt++
			if tag, ok := reflect.StructTag(st.Tag(i)).Lookup("btf"); f.Name() == "_" && ok {
				root = tag
			}
		}
	}
	return root, cnt == 1 && root != ""
}

func IsKernelTypeMarker(typ types.Type, pkgPath string) bool {
	pp, nm, ok := namedPkg(typ)
	return ok && pp == pkgPath && nm == "KernelType"
}

func KernelProjectionFromGoType(typ types.Type, pkgPath string, sizes types.Sizes) (*KernelProjection, error) {
	return projFromGo(typ, pkgPath, sizes, map[string]types.Type{})
}

func projFromGo(typ types.Type, pkgPath string, sizes types.Sizes, seen map[string]types.Type) (*KernelProjection, error) {
	n, ok := unGo(derefGo(typ)).(*types.Named)
	if !ok || n.Obj() == nil {
		return nil, errf("projection requires named struct")
	}
	st, ok := n.Underlying().(*types.Struct)
	rootName, okR := KernelTypeRootName(typ, pkgPath)
	if !ok || !okR || sizes == nil {
		return nil, errf("projection %s invalid", n.Obj().Name())
	}
	proj := &KernelProjection{GoName: n.Obj().Name(), GoObject: n.Obj(), Tagged: true, Fields: map[string]string{}, FieldTypes: map[string]btf.Type{}}
	var ms []btf.Member
	var nested []int
	off, maxA := int64(0), int64(1)
	for i := range st.NumFields() {
		f := st.Field(i)
		fn, ft := f.Name(), f.Type()
		if IsKernelTypeMarker(ft, pkgPath) {
			continue
		}
		tag, ok := reflect.StructTag(st.Tag(i)).Lookup("btf")
		if !ok {
			return nil, errf("kernel projection %s.%s is missing its btf tag", proj.GoName, fn)
		}
		fBTF, err := goToBTF(ft, pkgPath, sizes, seen)
		if err != nil {
			return nil, wrap("proj "+fn, err)
		}
		fSz, fAl := sizes.Sizeof(ft), sizes.Alignof(ft)
		if fSz <= 0 || fSz > math.MaxUint32 || fAl <= 0 || alignUp(off, fAl) > math.MaxUint32-fSz {
			return nil, errf("proj %s.%s bad layout", proj.GoName, fn)
		}
		off = alignUp(off, fAl)
		if strings.Contains(tag, ".") {
			nested = append(nested, i)
		} else {
			ms = append(ms, kpM(tag, uint32(off*8), fBTF))
		}
		proj.Fields[fn], proj.FieldTypes[fn], off, maxA = tag, fBTF, off+fSz, max(maxA, fAl)
	}
	proj.Root = kpS(rootName, uint32(alignUp(off, maxA)), ms...)
	if len(nested) != 0 {
		goOffs := sizes.Offsetsof(stFields(st))
		for _, i := range nested {
			fn, fOff := st.Field(i).Name(), goOffs[i]
			if uint64(fOff) > math.MaxUint32/8 {
				return nil, errf("proj %s.%s bad offset", proj.GoName, fn)
			}
			if err := InsertKernelBTFPath(proj.Root, proj.Fields[fn], proj.FieldTypes[fn], uint32(fOff)); err != nil {
				return nil, err
			}
		}
	}
	return proj, nil
}

func derefBTF(t btf.Type) btf.Type {
	for {
		u := unBTF(t)
		p, ok := u.(*btf.Pointer)
		if !ok {
			return u
		}
		t = p.Target
	}
}

func btfMembers(t btf.Type) (*[]btf.Member, bool) {
	switch c := unBTF(t).(type) {
	case *btf.Struct:
		return &c.Members, true
	case *btf.Union:
		return &c.Members, true
	}
	return nil, false
}

func pointerTypeTag(t btf.Type) string {
	for {
		switch u := t.(type) {
		case *btf.Typedef:
			t = u.Type
		case *btf.Const:
			t = u.Type
		case *btf.Volatile:
			t = u.Type
		case *btf.Restrict:
			t = u.Type
		case *btf.TypeTag:
			t = u.Type
		case *btf.Pointer:
			cur := u.Target
			for {
				switch inner := cur.(type) {
				case *btf.TypeTag:
					switch inner.Value {
					case "user", "__user":
						return "user"
					case "percpu", "__percpu":
						return "percpu"
					}
					cur = inner.Type
				case *btf.Const:
					cur = inner.Type
				case *btf.Volatile:
					cur = inner.Type
				case *btf.Restrict:
					cur = inner.Type
				default:
					return ""
				}
			}
		default:
			return ""
		}
	}
}

func checkKernelPointerTypeTag(fieldName, memberName string, refType, leafType btf.Type, last bool) error {
	tag := pointerTypeTag(refType)
	if tag == "" {
		return nil
	}
	// Reading the raw address as uintptr (non-pointer leaf) is safe; direct
	// dereference (traversing through the pointer or projecting as a pointer) is not.
	if last {
		if _, isPtr := unBTF(leafType).(*btf.Pointer); !isPtr {
			return nil
		}
	}
	switch tag {
	case "user":
		return errf("kernel projection field %q cannot directly dereference __user pointer %q; use ruraq.ProbeReadUser or (*ruraq.Task).ReadUser", fieldName, memberName)
	case "percpu":
		return errf("kernel projection field %q cannot directly dereference __percpu pointer %q; use bpf_per_cpu_ptr or bpf_this_cpu_ptr", fieldName, memberName)
	}
	return nil
}

func ResolveKernelProjectionFromReference(proj *KernelProjection, ref btf.Type) error {
	if proj == nil || proj.Root == nil || ref == nil {
		return errf("projection missing root/ref")
	}
	ptr, ok := unBTF(ref).(*btf.Pointer)
	if !ok {
		return errf("projection ref not pointer")
	}
	root, ok := unBTF(ptr.Target).(*btf.Struct)
	if !ok || root.Name != proj.Root.Name {
		return errf("projection root mismatch")
	}
	proj.Root.Size, proj.Root.Members, proj.ReferenceRoot = root.Size, nil, root
	comps := map[btf.Type]btf.Type{root: proj.Root}
	var locOf func(btf.Type) (btf.Type, error)
	locOf = func(t btf.Type) (btf.Type, error) {
		if t = unBTF(t); comps[t] != nil {
			return comps[t], nil
		}
		switch c := t.(type) {
		case *btf.Pointer:
			pt, err := locOf(c.Target)
			if err != nil {
				return nil, err
			}
			return btfPtr(pt), nil
		case *btf.Struct:
			comps[t] = &btf.Struct{Name: c.Name, Size: c.Size}
		case *btf.Union:
			comps[t] = &btf.Union{Name: c.Name, Size: c.Size}
		default:
			return nil, errf("non-composite %T", t)
		}
		return comps[t], nil
	}
	tn := func(t btf.Type) string { return unBTF(t).TypeName() }
	for _, n := range sortedKeys(proj.Fields) {
		parts, leaf := strings.Split(proj.Fields[n], "."), proj.FieldTypes[n]
		if leaf == nil {
			return errf("invalid path")
		}
		loc, tgt := btf.Type(proj.Root), btf.Type(root)
		for pi, part := range parts {
			route, err := btfMemberRoute(tgt, part)
			if err != nil {
				return wrap("proj "+n, err)
			}
			for ri, tm := range route {
				last, mt := pi == len(parts)-1 && ri == len(route)-1, leaf
				if err := checkKernelPointerTypeTag(n, tm.Name, tm.Type, leaf, last); err != nil {
					return err
				}
				if !last {
					if mt, err = locOf(tm.Type); err != nil {
						return wrap("proj "+n, err)
					}
				}
				mp, ok := btfMembers(loc)
				if !ok {
					return errf("parent not composite")
				}
				dup := false
				for _, ex := range *mp {
					if ex.Name == tm.Name && (ex.Name != "" || tn(ex.Type) == tn(mt)) {
						if !sameBTFInt(ex.Type, mt) && tn(ex.Type) != tn(mt) {
							return errf("conflicting member %q", tm.Name)
						}
						dup = true
						break
					}
				}
				if !dup {
					*mp = append(*mp, btf.Member{Name: tm.Name, Type: mt, Offset: tm.Offset, BitfieldSize: tm.BitfieldSize})
				}
				if !last {
					loc, tgt = derefBTF(mt), derefBTF(tm.Type)
				}
			}
		}
	}
	return nil
}

func btfMemberRoute(typ btf.Type, name string) ([]btf.Member, error) {
	u := derefBTF(typ)
	mp, ok := btfMembers(u)
	if !ok {
		return nil, errf("non-composite %T", u)
	}
	for _, m := range *mp {
		if m.Name == name {
			return []btf.Member{m}, nil
		}
	}
	for _, m := range *mp {
		if m.Name == "" {
			if nested, err := btfMemberRoute(m.Type, name); err == nil {
				return append([]btf.Member{m}, nested...), nil
			}
		}
	}
	return nil, errf("reference BTF has no field %q", name)
}

func InsertKernelBTFPath(root *btf.Struct, fp string, leaf btf.Type, rootOff uint32) error {
	parts := strings.Split(fp, ".")
	if root == nil || len(parts) < 2 || !validBTFPath(fp) {
		return errf("invalid path %q", fp)
	}
	cur := root
	nextOff := func(sz uint32) uint32 {
		if cur == root {
			return rootOff
		}
		a := min(sz, 8)
		if a == 0 || a&(a-1) != 0 {
			a = 1
		}
		return (cur.Size + a - 1) &^ (a - 1)
	}
	for idx, part := range parts {
		mi := slices.IndexFunc(cur.Members, func(m btf.Member) bool { return m.Name == part })
		if idx == len(parts)-1 {
			if mi >= 0 {
				if !sameBTFInt(cur.Members[mi].Type, leaf) {
					return errf("conflicting %q", fp)
				}
				break
			}
			sz, err := btf.Sizeof(leaf)
			if err != nil || uint64(sz) > math.MaxUint32 {
				return errf("unsized %q", fp)
			}
			off := nextOff(uint32(sz))
			cur.Members, cur.Size = append(cur.Members, kpM(part, off*8, leaf)), max(cur.Size, off+uint32(sz))
			break
		}
		if mi < 0 {
			child, off := &btf.Struct{}, nextOff(8)
			cur.Members, cur.Size, cur = append(cur.Members, kpM(part, off*8, btfPtr(child))), max(cur.Size, off+8), child
			continue
		}
		if ptr, ok := unBTF(cur.Members[mi].Type).(*btf.Pointer); ok {
			if next, ok := unBTF(ptr.Target).(*btf.Struct); ok {
				cur = next
				continue
			}
		}
		return errf("non-struct pointer %q", part)
	}
	return nil
}

func sameBTFInt(l, r btf.Type) bool {
	li, lok := unBTF(l).(*btf.Int)
	ri, rok := unBTF(r).(*btf.Int)
	return lok && rok && li.Size == ri.Size && li.Encoding == ri.Encoding
}

func KernelProjectionFieldAccessor(proj *KernelProjection, fp string) (string, error) {
	if proj == nil || proj.Root == nil || !validBTFPath(fp) {
		return "", errf("invalid path %q", fp)
	}
	parts, cur, out := strings.Split(fp, "."), proj.Root, []string{"0"}
	for i, part := range parts {
		mi := slices.IndexFunc(cur.Members, func(m btf.Member) bool { return m.Name == part })
		if mi < 0 {
			return "", errf("BTF %s missing %q", proj.Root.Name, fp)
		}
		out = append(out, strconv.Itoa(mi))
		if i == len(parts)-1 {
			break
		}
		child, ok := derefBTF(cur.Members[mi].Type).(*btf.Struct)
		if !ok {
			return "", errf("field %q not struct", fp)
		}
		cur = child
	}
	return strings.Join(out, ":"), nil
}

var (
	TaskProjection = kp("Task", "task_struct", 16, kpM("comm", 0, &btf.Array{
		Index: btfInt("__ARRAY_SIZE_TYPE__", 4, 0), Type: btfInt("char", 1, btf.Signed), Nelems: 16,
	}))
	RegistersProjection = func() KernelProjection {
		p := kp("PtraceRegs", "pt_regs", 88)
		p.Fields = map[string]string{"Pc": "ip"}
		ul := btfInt("unsigned long", 8, 0)
		regFields := []struct {
			goName     string
			kernelName string
		}{
			{"Rip", "ip"},
			{"Rax", "ax"},
			{"Orig_rax", "orig_ax"},
			{"Rdi", "di"},
			{"Rsi", "si"},
			{"Rdx", "dx"},
			{"Rcx", "cx"},
			{"R8", "r8"},
			{"R9", "r9"},
			{"Rsp", "sp"},
			{"Rbp", "bp"},
		}
		for i, f := range regFields {
			p.Root.Members = append(p.Root.Members, kpM(f.kernelName, uint32(i*64), ul))
			p.Fields[f.goName] = f.kernelName
		}
		return p
	}()
	NetfilterPacketProjection = kp("Netfilter", "sk_buff", 16,
		kpM("len", 0, btfUInt), kpM("data_len", 32, btfUInt), kpM("data", 64, btfPtr(btfInt("unsigned char", 1, 0))),
	)
	NetfilterContextBTF   = kpS("bpf_nf_ctx", 8, kpM("skb", 0, btfPtr(NetfilterPacketProjection.Root)))
	KernelInodeProjection = kp("kernelInode", "inode", 16,
		kpM("i_mode", 0, btfInt("unsigned short", 2, 0)), kpM("i_size", 64, btfInt("long long", 8, btf.Signed)),
	)
	KernelFileProjection = kp("kernelFile", "file", 16,
		kpM("f_mode", 0, btfUInt), kpM("f_inode", 64, btfPtr(KernelInodeProjection.Root)),
	)
	BinaryParametersProjection = kp("BinaryParameters", "linux_binprm", 8, kpM("file", 0, btfPtr(KernelFileProjection.Root)))
)

func (p *KernelProjection) Identifies(ptrType types.Type, pkgPath string) bool {
	if p.GoName == "PtraceRegs" {
		pp, nm, ok := namedPkg(derefGo(ptrType))
		return ok && pp == "golang.org/x/sys/unix" && nm == "PtraceRegs"
	}
	if ptr, ok := unGo(ptrType).(*types.Pointer); ok {
		if n, ok := unGo(ptr.Elem()).(*types.Named); ok {
			o := n.Obj()
			if p.GoObject != nil {
				return o == p.GoObject
			}
			return o.Pkg() != nil && o.Pkg().Path() == pkgPath && o.Pkg().Scope().Lookup(p.GoName) == o
		}
	}
	return false
}

// StripFlavorSuffix removes a CO-RE or kfunc BTF flavor suffix ("___<flavor>")
// from name when present, leaving the canonical kernel symbol name.
func StripFlavorSuffix(name string) string {
	if i := strings.Index(name, "___"); i > 0 {
		return name[:i]
	}
	return name
}

// KptrRCUType wraps s in a pointer tagged with the kernel kptr_rcu BTF type tag.
func KptrRCUType(s *btf.Struct) btf.Type {
	return btfPtr(&btf.TypeTag{Type: s, Value: "kptr_rcu"})
}

func ValidateKernelProjectionTypes(relos []CORERelocation, ref *btf.Spec) error {
	if ref == nil {
		return nil
	}
	builtins := []*btf.Struct{
		TaskProjection.Root, RegistersProjection.Root, NetfilterPacketProjection.Root, NetfilterContextBTF,
		BinaryParametersProjection.Root, KernelFileProjection.Root, KernelInodeProjection.Root,
	}
	for _, r := range relos {
		local, ok := r.TargetType.(*btf.Struct)
		if r.Kind != COREFieldByteOffset || !ok || (!r.ValidateTarget && !slices.Contains(builtins, local)) {
			continue
		}
		var target *btf.Struct
		if err := ref.TypeByName(StripFlavorSuffix(local.Name), &target); err != nil {
			return wrap("resolve "+local.Name, err)
		}
		parts := strings.Split(r.Accessor, ":")
		if len(parts) < 2 || parts[0] != "0" {
			return errf("invalid accessor %q", r.Accessor)
		}
		cur := btf.Type(local)
		var names []string
		var lf, tf btf.Member
		for _, c := range parts[1:] {
			idx, err := strconv.Atoi(c)
			mp, ok := btfMembers(derefBTF(cur))
			if err != nil || idx < 0 || !ok || idx >= len(*mp) {
				return errf("invalid accessor %q", r.Accessor)
			}
			if m := (*mp)[idx]; m.Name != "" {
				names, lf = append(names, m.Name), m
			}
			cur = (*mp)[idx].Type
		}
		if len(names) == 0 {
			return errf("accessor %q unnamed", r.Accessor)
		}
		tt := btf.Type(target)
		for _, nm := range names {
			tr, err := btfMemberRoute(tt, nm)
			if err != nil {
				return err
			}
			tf = tr[len(tr)-1]
			tt = tf.Type
		}
		if !matchProjType(lf.Type, tf.Type) || tf.BitfieldSize != 0 || tf.Offset%8 != 0 {
			return errf("reference kernel BTF %s.%s has incompatible width, signedness or encoding", local.Name, strings.Join(names, "."))
		}
	}
	return nil
}

func matchProjType(l, t btf.Type) bool {
	switch w := l.(type) {
	case *btf.Int:
		g, ok := btf.As[*btf.Int](t)
		return ok && g.Size == w.Size && (g.Encoding == w.Encoding || (w.Size == 1 && (w.Name == "char" || g.Name == "char")))
	case *btf.Array:
		g, ok := btf.As[*btf.Array](t)
		return ok && g.Nelems == w.Nelems && matchProjType(w.Type, g.Type)
	case *btf.Pointer:
		g, ok := btf.As[*btf.Pointer](t)
		ws, wok := btf.As[*btf.Struct](w.Target)
		if !ok || !wok {
			return false
		}
		gs, gok := btf.As[*btf.Struct](g.Target)
		return gok && gs.Name == ws.Name
	case *btf.Struct:
		g, ok := btf.As[*btf.Struct](t)
		return ok && (w.Name == "" || g.Name == w.Name)
	case *btf.Union:
		g, ok := btf.As[*btf.Union](t)
		return ok && (w.Name == "" || g.Name == w.Name)
	}
	return false
}

type FuncParam struct {
	Name string
	Type types.Type
}

type FuncSignature struct {
	Name            string
	FrameABI        bool
	HasResultFrame  bool
	ArgsFrameType   types.Type
	ResultFrameType types.Type
	IndirectResult  types.Type
	Result          types.Type
	Params          []FuncParam
	ParamTags       [][]string
	Tags            []string
}

// BuildGlobalSubprogArgTags derives BTF decl_tag("arg:*") hints for a global
// subprogram's parameter list. Scalar parameters never receive arg:nonnull.
func BuildGlobalSubprogArgTags(params []FuncParam, srcPkg string, arenaParams, nullableParams map[int]bool) [][]string {
	var out [][]string
	anyTag := false
	for i, p := range params {
		if p.Type == nil {
			continue
		}
		ptr, isPtr := unGo(p.Type).Underlying().(*types.Pointer)
		if !isPtr {
			continue
		}
		var tags []string
		if named, ok := unGo(ptr.Elem()).(*types.Named); ok && NamedContextType(named, srcPkg) {
			tags = append(tags, "arg:ctx")
		} else if arenaParams[i] {
			tags = append(tags, "arg:arena")
		} else if ep, en, ok := namedPkg(ptr.Elem()); ok && ep == srcPkg && (en == "Task" || en == "Cgroup") {
			tags = append(tags, "arg:trusted")
		}
		if nullableParams[i] {
			tags = append(tags, "arg:nullable")
		} else if len(tags) == 0 {
			tags = append(tags, "arg:nonnull")
		}
		if len(tags) > 0 {
			if out == nil {
				out = make([][]string, len(params))
			}
			out[i] = tags
			anyTag = true
		}
	}
	if !anyTag {
		return nil
	}
	return out
}

// PercpuKptrType wraps s in a pointer tagged with the kernel percpu_kptr BTF type tag.
func PercpuKptrType(s *btf.Struct) btf.Type {
	return btfPtr(&btf.TypeTag{Type: s, Value: "percpu_kptr"})
}

// UptrType wraps s in a pointer tagged with the kernel uptr BTF type tag.
func UptrType(s *btf.Struct) btf.Type {
	return btfPtr(&btf.TypeTag{Type: s, Value: "uptr"})
}

func FunctionBTFMetadata(sig FuncSignature, srcPkg string, sizes types.Sizes) (*btf.Func, error) {
	if sig.Name == "" {
		return nil, errf("unnamed BPF function")
	}
	seen, proto := map[string]types.Type{}, &btf.FuncProto{Return: &btf.Void{}}
	toBTF := func(t types.Type) (btf.Type, error) {
		if !sig.FrameABI && t != nil {
			switch unGo(t).Underlying().(type) {
			case *types.Chan, *types.Interface:
				return btfInt("uint64", 8, 0), nil
			}
		}
		return goToBTF(t, srcPkg, sizes, seen)
	}
	var ps []FuncParam
	if sig.FrameABI {
		ps = append(ps, FuncParam{"args", types.NewPointer(sig.ArgsFrameType)})
		if sig.HasResultFrame {
			ps = append(ps, FuncParam{"results", types.NewPointer(sig.ResultFrameType)})
		}
	} else {
		if sig.IndirectResult != nil {
			ps = append(ps, FuncParam{"result", types.NewPointer(sig.IndirectResult)})
		}
		ps = append(ps, sig.Params...)
	}
	has := func(n string) bool {
		return slices.ContainsFunc(proto.Params, func(x btf.FuncParam) bool { return x.Name == n })
	}
	for _, p := range ps {
		bt, err := toBTF(p.Type)
		if err != nil {
			return nil, wrap("BTF "+p.Name, err)
		}
		name := p.Name
		if !token.IsIdentifier(name) || name == "_" || has(name) {
			base := fmt.Sprintf("arg%d", len(proto.Params))
			name = base
			for s := 1; has(name); s++ {
				name = fmt.Sprintf("%s_%d", base, s)
			}
		}
		proto.Params = append(proto.Params, btf.FuncParam{Name: name, Type: bt})
	}
	if !sig.FrameABI && sig.IndirectResult == nil && sig.Result != nil {
		res, err := toBTF(sig.Result)
		if err != nil {
			return nil, wrap("BTF result", err)
		}
		proto.Return = res
	}
	fn := &btf.Func{Name: sig.Name, Type: proto, Linkage: btf.GlobalFunc, Tags: slices.Clone(sig.Tags)}
	if len(sig.ParamTags) == len(proto.Params) {
		fn.ParamTags = make([][]string, len(sig.ParamTags))
		for i, tags := range sig.ParamTags {
			if len(tags) > 0 {
				fn.ParamTags[i] = slices.Clone(tags)
			}
		}
	}
	return fn, nil
}

func namedPkg(typ types.Type) (string, string, bool) {
	if typ == nil {
		return "", "", false
	}
	if n, ok := unGo(typ).(*types.Named); ok && n.Obj() != nil && n.Obj().Pkg() != nil {
		return n.Obj().Pkg().Path(), n.Obj().Name(), true
	}
	return "", "", false
}

func hasTypeParam(typ types.Type, seen map[types.Type]bool) bool {
	if typ == nil || seen[typ] {
		return false
	}
	seen[typ] = true
	any := func(n int, at func(int) types.Type) bool {
		for i := range n {
			if hasTypeParam(at(i), seen) {
				return true
			}
		}
		return false
	}
	switch t := unGo(typ).(type) {
	case *types.TypeParam:
		return true
	case *types.Named:
		return any(t.TypeArgs().Len(), t.TypeArgs().At) || hasTypeParam(t.Underlying(), seen)
	case *types.Map:
		return hasTypeParam(t.Key(), seen) || hasTypeParam(t.Elem(), seen)
	case interface{ Elem() types.Type }:
		return hasTypeParam(t.Elem(), seen)
	case *types.Struct:
		return any(t.NumFields(), func(i int) types.Type { return t.Field(i).Type() })
	case *types.Tuple:
		return any(t.Len(), func(i int) types.Type { return t.At(i).Type() })
	case *types.Signature:
		return (t.Recv() != nil && hasTypeParam(t.Recv().Type(), seen)) || hasTypeParam(t.Params(), seen) || hasTypeParam(t.Results(), seen)
	case *types.Interface:
		return any(t.NumMethods(), func(i int) types.Type { return t.Method(i).Type() })
	case *types.Union:
		return any(t.Len(), func(i int) types.Type { return t.Term(i).Type() })
	}
	return false
}

func dynObjOK(typ types.Type, seen map[types.Type]bool) bool {
	if typ = unGo(typ); seen[typ] {
		return false
	}
	seen[typ] = true
	defer delete(seen, typ)
	switch u := typ.Underlying().(type) {
	case *types.Basic:
		k := u.Kind()
		return (k >= types.Bool && k <= types.Uintptr) || k == types.Float32 || k == types.Float64
	case *types.Array:
		return dynObjOK(u.Elem(), seen)
	case *types.Struct:
		for i := range u.NumFields() {
			if !dynObjOK(u.Field(i).Type(), seen) {
				return false
			}
		}
		return true
	}
	return false
}

func isCIdent(c byte) bool {
	return (c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z') || (c >= '0' && c <= '9') || c == '_'
}

func sanitizeBTFIdentifier(name string, seen map[string]types.Type, t types.Type) string {
	ok := name != "" && (name[0] < '0' || name[0] > '9')
	for i := 0; ok && i < len(name); i++ {
		ok = isCIdent(name[i])
	}
	base := name
	if !ok {
		var b strings.Builder
		prev := false
		for i := range len(name) {
			c := name[i]
			if !isCIdent(c) {
				c = '_'
			}
			if c == '_' && prev {
				continue
			}
			prev = c == '_'
			b.WriteByte(c)
		}
		if base = strings.TrimRight(b.String(), "_"); base == "" {
			base = "_"
		} else if base[0] >= '0' && base[0] <= '9' {
			base = "_" + base
		}
	}
	if seen == nil {
		return base
	}
	for s, cand := 1, base; ; s, cand = s+1, fmt.Sprintf("%s_%d", base, s+1) {
		if ex, exists := seen[cand]; !exists || ex == t || (ex != nil && t != nil && types.Identical(ex, t)) {
			seen[cand] = t
			return cand
		}
	}
}

// BTFTagPointer wraps ptr.Target in a btf.TypeTag with value tag unless already
// tagged, placing all TypeTag nodes outside Const/Volatile/Restrict modifiers
// (PTR -> TYPE_TAG -> CONST -> T).
func BTFTagPointer(ptr *btf.Pointer, tag string) *btf.Pointer {
	if ptr == nil || tag == "" {
		return ptr
	}
	var tags []string
	var quals []func(btf.Type) btf.Type
	cur := ptr.Target
	for {
		switch t := cur.(type) {
		case *btf.TypeTag:
			tags = append(tags, t.Value)
			cur = t.Type
		case *btf.Const:
			quals = append(quals, func(inner btf.Type) btf.Type { return &btf.Const{Type: inner} })
			cur = t.Type
		case *btf.Volatile:
			quals = append(quals, func(inner btf.Type) btf.Type { return &btf.Volatile{Type: inner} })
			cur = t.Type
		case *btf.Restrict:
			quals = append(quals, func(inner btf.Type) btf.Type { return &btf.Restrict{Type: inner} })
			cur = t.Type
		default:
			goto rebuild
		}
	}
rebuild:
	for i := len(quals) - 1; i >= 0; i-- {
		cur = quals[i](cur)
	}
	if !slices.Contains(tags, tag) {
		tags = append([]string{tag}, tags...)
	}
	for i := len(tags) - 1; i >= 0; i-- {
		cur = &btf.TypeTag{Type: cur, Value: tags[i]}
	}
	return btfPtr(cur)
}

// TagNullableProjectionPointers tags pointer fields of a kernel projection with
// btf.TypeTag{Value: "nullable"} for Arena/BTF type-tag verification.
func TagNullableProjectionPointers(proj *KernelProjection) {
	if proj == nil || proj.Root == nil {
		return
	}
	for i := range proj.Root.Members {
		if ptr, ok := proj.Root.Members[i].Type.(*btf.Pointer); ok {
			proj.Root.Members[i].Type = BTFTagPointer(ptr, "nullable")
		}
	}
	for name, ft := range proj.FieldTypes {
		if ptr, ok := ft.(*btf.Pointer); ok {
			proj.FieldTypes[name] = BTFTagPointer(ptr, "nullable")
		}
	}
}

// BuildArenaTypeBTF converts an Arena-hosted Go type into BTF, breaking
// self-referential struct cycles (such as linked-list or tree *Node fields) and
// tagging internal pointer fields with btf.TypeTag{Value: "arena"}.
func BuildArenaTypeBTF(typ types.Type, srcPkg string, sizes types.Sizes) (btf.Type, error) {
	return goToBTFOpts(typ, srcPkg, sizes, map[string]types.Type{}, map[*types.Named]*btf.Struct{}, true, false)
}

func BTFTypeForGo(typ types.Type, srcPkg string, sizes types.Sizes) (btf.Type, error) {
	return goToBTF(typ, srcPkg, sizes, map[string]types.Type{})
}

// BTFTypeForGoWithEnum64 converts typ to BTF, emitting BTF_KIND_ENUM64 for
// 64-bit named integer types with package const enumerators when allowEnum64 is true.
func BTFTypeForGoWithEnum64(typ types.Type, srcPkg string, sizes types.Sizes, allowEnum64 bool) (btf.Type, error) {
	return goToBTFOpts(typ, srcPkg, sizes, map[string]types.Type{}, nil, false, allowEnum64)
}

func goToBTF(typ types.Type, srcPkg string, sizes types.Sizes, seen map[string]types.Type) (btf.Type, error) {
	return goToBTFOpts(typ, srcPkg, sizes, seen, nil, false, false)
}

func namedGoEnum64(t *types.Named, raw string, seen map[string]types.Type) *btf.Enum {
	if t == nil || t.Obj() == nil || t.Obj().Pkg() == nil {
		return nil
	}
	basic, ok := unGo(t.Underlying()).(*types.Basic)
	if !ok || (basic.Kind() != types.Int64 && basic.Kind() != types.Uint64) {
		return nil
	}
	signed := basic.Kind() == types.Int64
	scope := t.Obj().Pkg().Scope()
	if scope == nil {
		return nil
	}
	var vals []btf.EnumValue
	for _, name := range scope.Names() {
		c, ok := scope.Lookup(name).(*types.Const)
		if !ok || !types.Identical(c.Type(), t) {
			continue
		}
		v := c.Val()
		if v == nil || v.Kind() != constant.Int {
			continue
		}
		var u uint64
		if signed {
			iv, exact := constant.Int64Val(v)
			if !exact {
				continue
			}
			u = uint64(iv)
		} else {
			uv, exact := constant.Uint64Val(v)
			if !exact {
				continue
			}
			u = uv
		}
		vals = append(vals, btf.EnumValue{
			Name:  sanitizeBTFIdentifier(name, nil, nil),
			Value: u,
		})
	}
	if len(vals) == 0 {
		return nil
	}
	slices.SortFunc(vals, func(a, b btf.EnumValue) int {
		if a.Value != b.Value {
			return cmp.Compare(a.Value, b.Value)
		}
		return cmp.Compare(a.Name, b.Name)
	})
	return &btf.Enum{
		Name:   sanitizeBTFIdentifier(raw, seen, t),
		Size:   8,
		Signed: signed,
		Values: vals,
	}
}

func goToBTFOpts(typ types.Type, srcPkg string, sizes types.Sizes, seen map[string]types.Type, visiting map[*types.Named]*btf.Struct, arenaPtrs, allowEnum64 bool) (btf.Type, error) {
	typ = unGo(typ)
	if typ != nil && types.Identical(typ, types.Universe.Lookup("error").Type()) {
		return btfInt("u64", 8, 0), nil
	}
	switch t := typ.(type) {
	case *types.Named:
		if visiting != nil {
			if existing, ok := visiting[t]; ok {
				return existing, nil
			}
		}
		if _, ok := KernelTypeRootName(t, srcPkg); ok {
			proj, err := projFromGo(t, srcPkg, sizes, seen)
			if err != nil {
				return nil, err
			}
			if arenaPtrs {
				TagNullableProjectionPointers(proj)
			}
			return proj.Root, nil
		}
		if pp, nm, ok := namedPkg(t); ok {
			if pp == "net/netip" && (nm == "Addr" || nm == "AddrPort" || nm == "Prefix") {
				return btfArr(btfInt("uint8", 1, 0), uint32(sizes.Sizeof(t))), nil
			}
			if pp == "sync" && nm == "Mutex" {
				return kpS("bpf_spin_lock", 4, kpM("val", 0, btfInt("int32", 4, btf.Signed))), nil
			}
			switch nm {
			case "bpf_rb_root":
				return kpS("bpf_rb_root", 8, kpM("__opaque", 0, btfArr(btfInt("uint64", 8, 0), 1))), nil
			case "bpf_rb_node":
				return kpS("bpf_rb_node", 24, kpM("__opaque", 0, btfArr(btfInt("uint64", 8, 0), 3))), nil
			case "bpf_list_head":
				return kpS("bpf_list_head", 8, kpM("__opaque", 0, btfArr(btfInt("uint64", 8, 0), 1))), nil
			case "bpf_list_node":
				return kpS("bpf_list_node", 16, kpM("__opaque", 0, btfArr(btfInt("uint64", 8, 0), 2))), nil
			case "bpf_refcount":
				return kpS("bpf_refcount", 4, kpM("__opaque", 0, btfInt("uint32", 4, 0))), nil
			}
			if pp == "sync/atomic" && nm == "Pointer" && t.TypeArgs().Len() == 1 {
				kptr := func(s *btf.Struct) btf.Type { return btfPtr(&btf.TypeTag{Type: s, Value: "kptr"}) }
				elem := t.TypeArgs().At(0)
				if ep, en, ok := namedPkg(derefGo(elem)); ok {
					if (ep == "net" && (en == "UDPConn" || en == "conn")) || (ep == srcPkg && (en == "KernelSocket" || en == "kernelSocket")) {
						return kptr(&btf.Struct{Name: "bpf_ksock"}), nil
					}
					if ep == srcPkg && en == "Task" {
						return kptr(&btf.Struct{Name: "task_struct"}), nil
					}
					if ep == srcPkg && en == "Cgroup" {
						return kptr(&btf.Struct{Name: "cgroup"}), nil
					}
					if en == "bpf_cpumask" {
						return kptr(&btf.Struct{Name: "bpf_cpumask"}), nil
					}
				}
				n, isN := unGo(elem).(*types.Named)
				if !isN || hasTypeParam(n, map[types.Type]bool{}) || sizes == nil {
					return nil, errf("kptr must be concrete named struct")
				}
				u := n.Underlying()
				if _, isSt := u.(*types.Struct); !isSt || !dynObjOK(u, map[types.Type]bool{}) {
					return nil, errf("unsupported kptr %s", n)
				}
				conv, err := goToBTF(u, srcPkg, sizes, seen)
				if err != nil {
					return nil, wrap("kptr BTF", err)
				}
				st, ok := conv.(*btf.Struct)
				if !ok || st.Size == 0 {
					return nil, errf("kptr %s empty", n)
				}
				cp := *st
				sum := sha256.Sum256([]byte(types.TypeString(n, func(p *types.Package) string {
					if p == nil {
						return ""
					}
					return p.Path()
				})))
				cp.Name = "ruraq_obj_" + hex.EncodeToString(sum[:8])
				return kptr(&cp), nil
			}
		}
		if NamedContextType(t, srcPkg) {
			return btfPtr(&btf.Void{}), nil
		}
		raw := t.Obj().Name()
		if t.TypeArgs().Len() > 0 {
			raw = types.TypeString(t, func(p *types.Package) string {
				if p == nil || p == t.Obj().Pkg() {
					return ""
				}
				return p.Name()
			})
		}
		if visiting != nil {
			if st, isSt := t.Underlying().(*types.Struct); isSt {
				if sizes == nil {
					return nil, errf("sizes unavailable")
				}
				sz := TypeSizeof(st, sizes)
				if uint64(sz) > math.MaxUint32 {
					return nil, errf("struct size %d", sz)
				}
				placeholder := &btf.Struct{Name: sanitizeBTFIdentifier(raw, seen, t), Size: uint32(sz)}
				visiting[t] = placeholder
				ms, err := goStructMembersToBTF(st, srcPkg, sizes, seen, visiting, arenaPtrs, allowEnum64)
				if err != nil {
					return nil, err
				}
				placeholder.Members = ms
				return placeholder, nil
			}
		}
		if allowEnum64 {
			if enum := namedGoEnum64(t, raw, seen); enum != nil {
				return enum, nil
			}
		}
		u, err := goToBTFOpts(t.Underlying(), srcPkg, sizes, seen, visiting, arenaPtrs, allowEnum64)
		if err != nil {
			return nil, err
		}
		return &btf.Typedef{Name: sanitizeBTFIdentifier(raw, seen, t), Type: u}, nil
	case *types.Pointer:
		if n, ok := unGo(t.Elem()).(*types.Named); ok && NamedContextType(n, srcPkg) {
			return btfPtr(&btf.Void{}), nil
		}
		elem, err := goToBTFOpts(t.Elem(), srcPkg, sizes, seen, visiting, arenaPtrs, allowEnum64)
		if err != nil {
			return nil, wrap("ptr", err)
		}
		ptr := btfPtr(elem)
		if arenaPtrs {
			return BTFTagPointer(ptr, "arena"), nil
		}
		return ptr, nil
	case *types.Array:
		if uint64(t.Len()) > math.MaxUint32 {
			return nil, errf("array len %d", t.Len())
		}
		elem, err := goToBTFOpts(t.Elem(), srcPkg, sizes, seen, visiting, arenaPtrs, allowEnum64)
		if err != nil {
			return nil, wrap("array", err)
		}
		return btfArr(elem, uint32(t.Len())), nil
	case *types.Slice:
		return goToBTFOpts(types.NewStruct([]*types.Var{
			types.NewVar(0, nil, "array", types.NewPointer(t.Elem())),
			types.NewVar(0, nil, "len", types.Typ[types.Int]),
			types.NewVar(0, nil, "cap", types.Typ[types.Int]),
		}, nil), srcPkg, sizes, seen, visiting, arenaPtrs, allowEnum64)
	case *types.Struct:
		if sizes == nil {
			return nil, errf("sizes unavailable")
		}
		sz := TypeSizeof(t, sizes)
		if uint64(sz) > math.MaxUint32 {
			return nil, errf("struct size %d", sz)
		}
		ms, err := goStructMembersToBTF(t, srcPkg, sizes, seen, visiting, arenaPtrs, allowEnum64)
		if err != nil {
			return nil, err
		}
		return &btf.Struct{Size: uint32(sz), Members: ms}, nil
	case *types.Basic:
		if s, ok := btfBasicInts[t.Kind()]; ok {
			return btfInt(t.Name(), s.sz, s.enc), nil
		}
		switch t.Kind() {
		case types.Float32, types.Float64:
			return &btf.Float{Name: t.Name(), Size: map[bool]uint32{false: 4, true: 8}[t.Kind() == types.Float64]}, nil
		case types.Int, types.Uint, types.Uintptr:
			if sizes == nil {
				return nil, errf("sizes unavailable")
			}
			w := sizes.Sizeof(t)
			if w != 4 && w != 8 {
				return nil, errf("width %d", w)
			}
			return btfInt(t.Name(), uint32(w), map[bool]btf.IntEncoding{true: btf.Signed}[t.Kind() == types.Int]), nil
		}
	}
	return nil, errf("unsupported BTF type %s", typ)
}

func goStructMembersToBTF(t *types.Struct, srcPkg string, sizes types.Sizes, seen map[string]types.Type, visiting map[*types.Named]*btf.Struct, arenaPtrs, allowEnum64 bool) ([]btf.Member, error) {
	offs, ms := StructOffsets(t, sizes), make([]btf.Member, 0, t.NumFields())
	for i := range t.NumFields() {
		f := t.Field(i)
		if IsHostLayoutMarkerType(f.Type()) || (f.Name() == "_" && IsZeroSizedMarkerField(f.Type(), sizes)) {
			continue
		}
		if uint64(offs[i]) > math.MaxUint32/8 {
			return nil, errf("field %s offset", f.Name())
		}
		ft, err := goToBTFOpts(f.Type(), srcPkg, sizes, seen, visiting, arenaPtrs, allowEnum64)
		if err != nil {
			return nil, wrap("field "+f.Name(), err)
		}
		ms = append(ms, kpM(f.Name(), uint32(offs[i]*8), ft))
	}
	return ms, nil
}

const namedContextTypeSet = " Tracepoint PerfEvent Probe RetProbe RawTracepoint XDP TC SocketFilter CgroupSKB LWT CgroupDevice Sysctl Sock SockAddr SockOpt SockOps SocketLookup ReusePort SKSKB SocketMessage FlowDissector LIRCMode2 Syscall Netfilter TaskIter "

func NamedContextType(typ *types.Named, srcPkg string) bool {
	return typ.Obj() != nil && typ.Obj().Pkg() != nil && typ.Obj().Pkg().Path() == srcPkg &&
		strings.Contains(namedContextTypeSet, " "+typ.Obj().Name()+" ")
}

var btfBasicInts = map[types.BasicKind]struct {
	sz  uint32
	enc btf.IntEncoding
}{
	types.Bool: {1, btf.Bool}, types.Int8: {1, btf.Signed}, types.Uint8: {sz: 1},
	types.Int16: {2, btf.Signed}, types.Uint16: {sz: 2},
	types.Int32: {4, btf.Signed}, types.Uint32: {sz: 4},
	types.Int64: {8, btf.Signed}, types.Uint64: {sz: 8},
}

type MapDescriptor struct {
	Name                    string
	Kind                    ebpf.MapType
	KeyType, ValueType      types.Type
	Sizes                   types.Sizes
	KeyBTF, ValueBTF        btf.Type
	MaxEntries, MapFlags    uint32
	MapExtra                uint64
	Pinning                 ebpf.PinType
	DataSection, OmitBTFKey bool
	OmitBTFValue            bool
	OmitMaxEntries          bool
	InnerMap                *MapDescriptor
}

// BuildBTFObjectSections encodes .BTF and .BTF.ext with a shared C-ABI name scope.
func BuildBTFObjectSections(fns []Function, relos []CORERelocation, btfTypes []btf.Type, kfuncs []string, maps map[string]MapDescriptor, bo binary.ByteOrder, srcPkg string, extraKsyms ...[]KsymVar) ([]byte, []byte, map[string]uint32, error) {
	seen := map[string]types.Type{}
	kfuncSet := make(map[string]bool, len(kfuncs))
	for _, n := range kfuncs {
		kfuncSet[n] = true
	}

	var mapVars []btf.VarSecinfo
	var mapSecSz uint32
	if mNames := mapDescNames(maps); len(mNames) != 0 {
		for _, n := range mNames {
			mt, sz, err := btfMapDef(n, maps[n], srcPkg, seen)
			if err != nil {
				return nil, nil, nil, wrap("map "+n, err)
			}
			mapVars, mapSecSz = append(mapVars, btf.VarSecinfo{Type: &btf.Var{Name: n, Type: mt, Linkage: btf.GlobalVar}, Offset: mapSecSz, Size: sz}), mapSecSz+sz
		}
	}

	var ksymVars []KsymVar
	for _, batch := range extraKsyms {
		ksymVars = append(ksymVars, batch...)
	}

	objTypes := make([]btf.Type, 0, len(btfTypes))
	var externCandidates []*btf.Func
	for _, t := range btfTypes {
		if fn, ok := t.(*btf.Func); ok && fn.Linkage == btf.ExternFunc {
			if kfuncSet[fn.Name] {
				externCandidates = append(externCandidates, fn)
			}
			continue
		}
		objTypes = append(objTypes, t)
	}

	// Collect named structs/unions with concrete layouts referenced by non-extern
	// roots (CO-RE relocations, maps, ksym vars, function metadata, local types)
	// so kfunc extern pruning never strips a type shared with CO-RE or map layouts.
	preservedStructs := map[string]*btf.Struct{}
	preservedUnions := map[string]*btf.Union{}
	collectVisited := map[btf.Type]bool{}
	for _, t := range objTypes {
		collectPreservedComposites(t, collectVisited, preservedStructs, preservedUnions)
	}
	for _, mv := range mapVars {
		collectPreservedComposites(mv.Type, collectVisited, preservedStructs, preservedUnions)
	}
	for _, kv := range ksymVars {
		collectPreservedComposites(kv.Type, collectVisited, preservedStructs, preservedUnions)
	}
	for _, fn := range fns {
		if len(fn.Instructions) != 0 {
			if meta := btf.FuncMetadata(&fn.Instructions[0]); meta != nil {
				collectPreservedComposites(meta, collectVisited, preservedStructs, preservedUnions)
			}
		}
	}
	for _, r := range relos {
		collectPreservedComposites(r.TargetType, collectVisited, preservedStructs, preservedUnions)
	}

	fnsByName := make(map[string]*btf.Func, len(kfuncs))
	for _, fn := range externCandidates {
		pruned := pruneExternFuncBTF(fn, preservedStructs, preservedUnions)
		fnsByName[fn.Name] = selectPreferredExternFunc(fnsByName[fn.Name], pruned)
	}

	b, err := btf.NewBuilder(objTypes, &btf.BuilderOptions{Deduplicate: true})
	if err != nil {
		return nil, nil, nil, err
	}
	var req []string
	if len(mapVars) != 0 {
		if _, err := b.Add(&btf.Datasec{Name: ".maps", Size: mapSecSz, Vars: mapVars}); err != nil {
			return nil, nil, nil, wrap(".maps", err)
		}
		req = append(req, ".maps")
	}
	if len(kfuncs) != 0 || len(ksymVars) != 0 {
		kVars := make([]btf.VarSecinfo, 0, len(kfuncs)+len(ksymVars))
		for _, n := range kfuncs {
			fn := fnsByName[n]
			if fn == nil || fn.Linkage != btf.ExternFunc {
				return nil, nil, nil, errf("kfunc %q missing extern BTF", n)
			}
			kVars = append(kVars, btf.VarSecinfo{Type: fn})
		}
		for _, kv := range ksymVars {
			if kv.Type == nil {
				return nil, nil, nil, errf("ksym %q missing BTF type", kv.Name)
			}
			kVars = append(kVars, btf.VarSecinfo{
				Type: &btf.Var{Name: kv.Name, Type: kv.Type, Linkage: btf.ExternVar},
			})
		}
		if _, err := b.Add(&btf.Datasec{Name: ".ksyms", Vars: kVars}); err != nil {
			return nil, nil, nil, wrap(".ksyms", err)
		}
		req = append(req, ".ksyms")
	}

	fnRecs, secSet := map[string][][]uint32{}, map[string]bool{}
	for _, fn := range fns {
		if len(fn.Instructions) == 0 || fn.Section == "" || fn.Value > math.MaxUint32 || fn.Source.FileName == "" {
			return nil, nil, nil, errf("func %q incomplete BTF", fn.Name)
		}
		if meta := btf.FuncMetadata(&fn.Instructions[0]); meta != nil {
			id, err := b.Add(meta)
			if err != nil {
				return nil, nil, nil, wrap("func "+fn.Name, err)
			}
			fnRecs[fn.Section] = append(fnRecs[fn.Section], []uint32{uint32(fn.Value), uint32(id)})
		}
		secSet[fn.Section], req = true, append(req, fn.Source.FileName)
		if fn.Source.Line != "" {
			req = append(req, fn.Source.Line)
		}
	}

	reloIDs := make([]btf.TypeID, len(relos))
	localIDs, kindBy, nonID := map[string]uint32{}, map[string]uint32{}, map[string]bool{}
	for i, r := range relos {
		if err := r.ValidateAccessor(); err != nil {
			return nil, nil, nil, wrap("CO-RE "+r.Symbol, err)
		}
		id, err := b.Add(r.TargetType)
		if err != nil || id == 0 {
			return nil, nil, nil, errf("CO-RE %q bad type: %v", r.Symbol, err)
		}
		reloIDs[i], req = id, append(req, r.Accessor)
		if r.UsesTypeIDImmediate() {
			if nonID[r.Symbol] || (localIDs[r.Symbol] != 0 && (localIDs[r.Symbol] != uint32(id) || kindBy[r.Symbol] != r.Kind)) {
				return nil, nil, nil, errf("conflicting local type-ID relocations for %q", r.Symbol)
			}
			localIDs[r.Symbol], kindBy[r.Symbol] = uint32(id), r.Kind
		} else {
			if localIDs[r.Symbol] != 0 {
				return nil, nil, nil, errf("local type-ID %q conflicts with kind %d", r.Symbol, r.Kind)
			}
			nonID[r.Symbol] = true
		}
	}

	req = append(sortedKeys(secSet), req...)
	if len(fns) > 1 {
		req = append(req, ".text")
	}
	btfData, strOff, err := marshalBTFStrs(b, bo, req)
	if err != nil {
		return nil, nil, nil, err
	}
	lnRecs := map[string][][]uint32{}
	for _, fn := range fns {
		lnRecs[fn.Section] = append(lnRecs[fn.Section], []uint32{uint32(fn.Value), strOff[fn.Source.FileName], strOff[fn.Source.Line], fn.Source.LineCol})
	}
	cRecs, err := coreRecords(fns, relos, reloIDs, strOff)
	if err != nil {
		return nil, nil, nil, err
	}
	var ext [3][]byte
	for i, m := range []map[string][][]uint32{fnRecs, lnRecs, cRecs} {
		if i != 2 || len(m) != 0 {
			ext[i] = encBTFInfo([]uint32{btf.FuncInfoSize, btf.LineInfoSize, BTFCoreReloSize}[i], m, strOff, bo)
		}
	}
	l0, l1, l2 := uint32(len(ext[0])), uint32(len(ext[1])), uint32(len(ext[2]))
	hdr := make([]byte, 4)
	bo.PutUint16(hdr, BTFMagic)
	hdr[2] = 1
	hdr = append(hdr, putU32s(bo, BTFExtHeaderLen, 0, l0, l0, l1, l0+l1, l2)...)
	return btfData, append(append(append(hdr, ext[0]...), ext[1]...), ext[2]...), localIDs, nil
}

func (r CORERelocation) ValidateAccessor() error {
	if r.TargetType == nil {
		return errf("missing local BTF root type")
	}
	switch r.Kind {
	case CORETypeIDLocal, CORETypeIDTarget, CORETypeExists, CORETypeSize, CORETypeMatches:
		if r.Accessor != "0" {
			return errf("type accessor %q must be 0", r.Accessor)
		}
		if r.Kind == CORETypeSize {
			_, err := btf.Sizeof(r.TargetType)
			return err
		}
		return nil
	case COREEnumValueExists, COREEnumValueValue:
		enum, ok := btf.As[*btf.Enum](r.TargetType)
		idx, err := strconv.ParseUint(r.Accessor, 10, 31)
		if !ok || err != nil || idx >= uint64(len(enum.Values)) {
			return errf("accessor %q must index local BTF enum", r.Accessor)
		}
		return nil
	case COREFieldByteOffset, COREFieldByteSize, COREFieldExists, COREFieldSigned, COREFieldLShiftU64, COREFieldRShiftU64:
		parts := strings.Split(r.Accessor, ":")
		if len(parts) > 64 {
			return errf("accessor > 64 parts")
		}
		field := r.TargetType
		if _, err := btf.Sizeof(field); err != nil {
			return wrap("unsized root", err)
		}
		var named, bitfield, flex bool
		for part, comp := range parts {
			parsed, err := strconv.ParseUint(comp, 10, 31)
			if err != nil {
				return errf("invalid field relocation accessor %q", r.Accessor)
			}
			if part == 0 {
				continue
			}
			if bitfield {
				return errf("accessor %q descends into a bitfield", r.Accessor)
			}
			u := derefBTF(field)
			if arr, ok := u.(*btf.Array); ok {
				if (arr.Nelems == 0 && !flex) || (arr.Nelems != 0 && parsed >= uint64(arr.Nelems)) {
					return errf("accessor %q is out of bounds", r.Accessor)
				}
				field, named, flex = arr.Type, false, false
				continue
			}
			mp, ok := btfMembers(u)
			if !ok {
				return errf("accessor %q into %T", r.Accessor, u)
			}
			if int(parsed) >= len(*mp) {
				return errf("accessor %q is out of bounds", r.Accessor)
			}
			m := (*mp)[parsed]
			field, named, bitfield, flex = m.Type, m.Name != "", m.BitfieldSize != 0, int(parsed) == len(*mp)-1 && m.Name != ""
			if !named {
				if _, ok := btfMembers(field); !ok {
					return errf("accessor %q unnamed", r.Accessor)
				}
			}
		}
		if r.Kind == COREFieldByteOffset || r.Kind == COREFieldByteSize {
			_, err := btf.Sizeof(field)
			return err
		}
		if r.Kind != COREFieldExists {
			switch unBTF(field).(type) {
			case *btf.Int, *btf.Enum:
				if named {
					return nil
				}
			}
			return errf("accessor %q not int/enum", r.Accessor)
		}
		return nil
	default:
		return errf("unsupported relocation kind %d", r.Kind)
	}
}

func coreRecords(fns []Function, relos []CORERelocation, typeIDs []btf.TypeID, strOff map[string]uint32) (map[string][][]uint32, error) {
	if len(relos) == 0 {
		return nil, nil
	}
	type site struct {
		sec string
		off uint32
		ins *asm.Instruction
	}
	sites := make(map[string]site, len(relos))
	for _, r := range relos {
		if r.Symbol == "" {
			return nil, errf("CO-RE missing symbol")
		}
		sites[r.Symbol] = site{}
	}
	for _, fn := range fns {
		for it := fn.Instructions.Iterate(); it.Next(); {
			sym := it.Ins.Symbol()
			s, ok := sites[sym]
			if !ok {
				continue
			}
			if s.ins != nil {
				return nil, errf("CO-RE %q names more than one instruction", sym)
			}
			lo := it.Offset.Bytes()
			if fn.Section == "" || fn.Value%asm.InstructionSize != 0 || fn.Value > math.MaxUint32 || lo > math.MaxUint32-fn.Value {
				return nil, errf("CO-RE %q invalid section-relative instruction offset", sym)
			}
			sites[sym] = site{fn.Section, uint32(fn.Value + lo), it.Ins}
		}
	}
	secs := map[string][][]uint32{}
	for i, r := range relos {
		s := sites[r.Symbol]
		if s.ins == nil {
			return nil, errf("CO-RE %q was not emitted", r.Symbol)
		}
		imm := s.ins.IsConstantLoad(asm.DWord) && s.ins.Reference() == ""
		if r.UsesTypeIDImmediate() {
			if !imm {
				return nil, errf("CO-RE %q requires a 64-bit immediate load", r.Symbol)
			}
		} else {
			op := s.ins.OpCode
			c, m := op.Class(), op.Mode()
			if !((c == asm.LdClass && imm) ||
				((c == asm.ALUClass || c == asm.ALU64Class) && op.Source() == asm.ImmSource && op.ALUOp() != asm.Swap && op.ALUOp() != asm.Neg) ||
				((c == asm.LdXClass || c == asm.StClass || c == asm.StXClass) && r.Kind == COREFieldByteOffset && s.ins.Offset >= 0 && (m == asm.MemMode || (c == asm.LdXClass && m == asm.MemSXMode)))) {
				return nil, errf("CO-RE %q cannot carry relocation kind %d", r.Symbol, r.Kind)
			}
		}
		secs[s.sec] = append(secs[s.sec], []uint32{s.off, uint32(typeIDs[i]), strOff[r.Accessor], r.Kind})
	}
	for _, recs := range secs {
		slices.SortStableFunc(recs, func(a, b []uint32) int { return cmp.Compare(a[0], b[0]) })
	}
	return secs, nil
}

func (r CORERelocation) UsesTypeIDImmediate() bool {
	return r.Kind == CORETypeIDLocal || r.Kind == CORETypeIDTarget
}

func EncodeMapDefinitions(maps map[string]MapDescriptor, srcPkg string) ([]byte, []MapSymbol, error) {
	names, seen := mapDescNames(maps), map[string]types.Type{}
	var data []byte
	syms := make([]MapSymbol, 0, len(names))
	for _, n := range names {
		_, sz, err := btfMapDef(n, maps[n], srcPkg, seen)
		if err != nil {
			return nil, nil, err
		}
		data, syms = append(data, make([]byte, sz)...), append(syms, MapSymbol{n, uint64(len(data)), uint64(sz)})
	}
	return data, syms, nil
}

func mapDescNames(maps map[string]MapDescriptor) []string {
	ns := make([]string, 0, len(maps))
	for n, d := range maps {
		if !d.DataSection {
			ns = append(ns, n)
		}
	}
	slices.Sort(ns)
	return ns
}

func btfMapDef(name string, d MapDescriptor, srcPkg string, seen map[string]types.Type) (*btf.Struct, uint32, error) {
	u32 := btfInt("uint32", 4, 0)
	uMacro := func(v uint32) btf.Type { return btfPtr(btfArr(u32, v)) }
	var fs []btf.Member
	var off uint32
	add := func(fn string, t btf.Type) { fs, off = append(fs, kpM(fn, off, t)), off+64 }
	addKV := func(n string, omit bool, gt types.Type, bt btf.Type) error {
		if omit {
			return nil
		}
		if err := ValidateHostLayoutBoundary(gt); err != nil {
			return wrap("map "+n, err)
		}
		if bt == nil {
			var err error
			if bt, err = goToBTF(gt, srcPkg, d.Sizes, seen); err != nil {
				return wrap("map "+n, err)
			}
		}
		add(n, btfPtr(bt))
		return nil
	}
	add("type", uMacro(uint32(d.Kind)))
	if d.Kind != ebpf.RingBuf && d.Kind != ebpf.UserRingbuf && d.Kind != ebpf.Arena {
		if err := addKV("key", d.OmitBTFKey, d.KeyType, d.KeyBTF); err != nil {
			return nil, 0, err
		}
		if err := addKV("value", d.OmitBTFValue, d.ValueType, d.ValueBTF); err != nil {
			return nil, 0, err
		}
	}
	if d.MaxEntries != 0 || !d.OmitMaxEntries {
		add("max_entries", uMacro(d.MaxEntries))
	}
	if d.MapFlags != 0 {
		add("map_flags", uMacro(d.MapFlags))
	}
	if d.Pinning == ebpf.PinByName {
		add("pinning", uMacro(uint32(ebpf.PinByName)))
	}
	if d.Kind == ebpf.Arena {
		add("map_extra", &btf.Enum{Name: sanitizeBTFIdentifier("ruraq_map_extra_"+name, nil, nil), Size: 8, Values: []btf.EnumValue{{Name: "___map_extra", Value: d.MapExtra}}})
	}
	if d.InnerMap != nil {
		inner, _, err := btfMapDef(d.InnerMap.Name, *d.InnerMap, srcPkg, seen)
		if err != nil {
			return nil, 0, wrap("inner map", err)
		}
		fs = append(fs, kpM("values", off, btfArr(btfPtr(inner), 0)))
	}
	return kpS(sanitizeBTFIdentifier("ruraq_map_"+name, nil, nil), off/8, fs...), off / 8, nil
}

func marshalBTFStrs(b *btf.Builder, bo binary.ByteOrder, req []string) ([]byte, map[string]uint32, error) {
	d, err := b.Marshal(nil, &btf.MarshalOptions{Order: bo})
	if err != nil {
		return nil, nil, err
	}
	if len(d) < BTFHeaderLen {
		return nil, nil, errf("short BTF header")
	}
	start, sLen := uint64(bo.Uint32(d[4:]))+uint64(bo.Uint32(d[16:])), uint64(bo.Uint32(d[20:]))
	end := start + sLen
	if start < BTFHeaderLen || end > uint64(len(d)) || sLen == 0 || d[start] != 0 {
		return nil, nil, errf("invalid BTF string table")
	}
	offs := map[string]uint32{"": 0}
	for o, strs := 1, d[start:end]; o < len(strs); {
		rel := bytes.IndexByte(strs[o:], 0)
		if rel < 0 {
			return nil, nil, errf("unterminated BTF string")
		}
		if v := string(strs[o : o+rel]); v != "" && offs[v] == 0 {
			offs[v] = uint32(o)
		}
		o += rel + 1
	}
	var extra []byte
	for _, v := range req {
		if v == "" {
			return nil, nil, errf("empty BTF string")
		}
		if _, ok := offs[v]; !ok {
			no := sLen + uint64(len(extra))
			if uint64(len(v))+1 > math.MaxUint32-no {
				return nil, nil, errf("BTF string overflow")
			}
			offs[v], extra = uint32(no), append(append(extra, v...), 0)
		}
	}
	out := append(append([]byte(nil), d[:end]...), extra...)
	bo.PutUint32(out[20:], uint32(sLen+uint64(len(extra))))
	return out, offs, nil
}

func putU32s(bo binary.ByteOrder, vals ...uint32) []byte {
	out := make([]byte, len(vals)*4)
	for i, v := range vals {
		bo.PutUint32(out[i*4:], v)
	}
	return out
}

func encBTFInfo(recSz uint32, secs map[string][][]uint32, strOff map[string]uint32, bo binary.ByteOrder) []byte {
	data := putU32s(bo, recSz)
	for _, n := range sortedKeys(secs) {
		if recs := secs[n]; len(recs) != 0 {
			data = append(data, putU32s(bo, strOff[n], uint32(len(recs)))...)
			for _, rec := range recs {
				data = append(data, putU32s(bo, rec...)...)
			}
		}
	}
	return data
}

// collectPreservedComposites walks t and records every named struct/union with
// concrete layout (members or non-zero size) reachable from non-extern roots.
func collectPreservedComposites(t btf.Type, visited map[btf.Type]bool, structs map[string]*btf.Struct, unions map[string]*btf.Union) {
	if t == nil || visited[t] {
		return
	}
	visited[t] = true
	switch v := t.(type) {
	case *btf.Pointer:
		collectPreservedComposites(v.Target, visited, structs, unions)
	case *btf.Const:
		collectPreservedComposites(v.Type, visited, structs, unions)
	case *btf.Volatile:
		collectPreservedComposites(v.Type, visited, structs, unions)
	case *btf.Restrict:
		collectPreservedComposites(v.Type, visited, structs, unions)
	case *btf.Typedef:
		collectPreservedComposites(v.Type, visited, structs, unions)
	case *btf.TypeTag:
		collectPreservedComposites(v.Type, visited, structs, unions)
	case *btf.Array:
		collectPreservedComposites(v.Index, visited, structs, unions)
		collectPreservedComposites(v.Type, visited, structs, unions)
	case *btf.Struct:
		if v.Name != "" && (len(v.Members) > 0 || v.Size > 0) {
			prev := structs[v.Name]
			if prev == nil || len(v.Members) > len(prev.Members) || (len(v.Members) == len(prev.Members) && v.Size > prev.Size) {
				structs[v.Name] = v
			}
		}
		for _, m := range v.Members {
			collectPreservedComposites(m.Type, visited, structs, unions)
		}
	case *btf.Union:
		if v.Name != "" && (len(v.Members) > 0 || v.Size > 0) {
			prev := unions[v.Name]
			if prev == nil || len(v.Members) > len(prev.Members) || (len(v.Members) == len(prev.Members) && v.Size > prev.Size) {
				unions[v.Name] = v
			}
		}
		for _, m := range v.Members {
			collectPreservedComposites(m.Type, visited, structs, unions)
		}
	case *btf.Func:
		collectPreservedComposites(v.Type, visited, structs, unions)
	case *btf.FuncProto:
		collectPreservedComposites(v.Return, visited, structs, unions)
		for _, p := range v.Params {
			collectPreservedComposites(p.Type, visited, structs, unions)
		}
	case *btf.Var:
		collectPreservedComposites(v.Type, visited, structs, unions)
	case *btf.Datasec:
		for _, vsi := range v.Vars {
			collectPreservedComposites(vsi.Type, visited, structs, unions)
		}
	}
}

// pruneExternFuncBTF returns a CO-RE/kfunc-compatible clone of fn whose
// pointer-referenced named structs/unions are replaced by opaque stubs unless
// preserved by another root (such as CO-RE relocations or map definitions).
// Value-passed structs/unions, arrays, enums, qualifiers, tags, and param names
// are preserved verbatim.
func pruneExternFuncBTF(fn *btf.Func, preservedStructs map[string]*btf.Struct, preservedUnions map[string]*btf.Union) *btf.Func {
	if fn == nil {
		return nil
	}
	type memoKey struct {
		t            btf.Type
		underPointer bool
	}
	memo := make(map[memoKey]btf.Type)
	var prune func(t btf.Type, underPointer bool) btf.Type
	prune = func(t btf.Type, underPointer bool) btf.Type {
		if t == nil {
			return nil
		}
		k := memoKey{t: t, underPointer: underPointer}
		if cached, ok := memo[k]; ok {
			return cached
		}
		switch v := t.(type) {
		case *btf.FuncProto:
			cp := &btf.FuncProto{
				Return: prune(v.Return, false),
				Params: make([]btf.FuncParam, len(v.Params)),
			}
			memo[k] = cp
			for i, p := range v.Params {
				cp.Params[i] = btf.FuncParam{
					Name: p.Name,
					Type: prune(p.Type, false),
				}
			}
			return cp
		case *btf.Pointer:
			cp := &btf.Pointer{}
			memo[k] = cp
			cp.Target = prune(v.Target, true)
			return cp
		case *btf.Const:
			cp := &btf.Const{}
			memo[k] = cp
			cp.Type = prune(v.Type, underPointer)
			return cp
		case *btf.Volatile:
			cp := &btf.Volatile{}
			memo[k] = cp
			cp.Type = prune(v.Type, underPointer)
			return cp
		case *btf.Restrict:
			cp := &btf.Restrict{}
			memo[k] = cp
			cp.Type = prune(v.Type, underPointer)
			return cp
		case *btf.TypeTag:
			cp := &btf.TypeTag{Value: v.Value}
			memo[k] = cp
			cp.Type = prune(v.Type, underPointer)
			return cp
		case *btf.Typedef:
			cp := &btf.Typedef{Name: v.Name, Tags: slices.Clone(v.Tags)}
			memo[k] = cp
			cp.Type = prune(v.Type, underPointer)
			return cp
		case *btf.Struct:
			if underPointer && v.Name != "" {
				if full, ok := preservedStructs[v.Name]; ok {
					memo[k] = full
					return full
				}
				stub := &btf.Struct{Name: v.Name, Tags: slices.Clone(v.Tags)}
				memo[k] = stub
				return stub
			}
			memo[k] = v
			return v
		case *btf.Union:
			if underPointer && v.Name != "" {
				if full, ok := preservedUnions[v.Name]; ok {
					memo[k] = full
					return full
				}
				stub := &btf.Union{Name: v.Name, Tags: slices.Clone(v.Tags)}
				memo[k] = stub
				return stub
			}
			memo[k] = v
			return v
		default:
			memo[k] = t
			return t
		}
	}
	var paramTags [][]string
	if len(fn.ParamTags) > 0 {
		paramTags = make([][]string, len(fn.ParamTags))
		for i, pt := range fn.ParamTags {
			paramTags[i] = slices.Clone(pt)
		}
	}
	return &btf.Func{
		Name:      fn.Name,
		Linkage:   fn.Linkage,
		Type:      prune(fn.Type, false),
		Tags:      slices.Clone(fn.Tags),
		ParamTags: paramTags,
	}
}

// CountBTFReachableTypes counts distinct BTF type nodes reachable from root.
func CountBTFReachableTypes(root btf.Type) int {
	visited := make(map[btf.Type]bool)
	var walk func(t btf.Type)
	walk = func(t btf.Type) {
		if t == nil || visited[t] {
			return
		}
		visited[t] = true
		switch v := t.(type) {
		case *btf.Pointer:
			walk(v.Target)
		case *btf.Const:
			walk(v.Type)
		case *btf.Volatile:
			walk(v.Type)
		case *btf.Restrict:
			walk(v.Type)
		case *btf.Typedef:
			walk(v.Type)
		case *btf.TypeTag:
			walk(v.Type)
		case *btf.Array:
			walk(v.Index)
			walk(v.Type)
		case *btf.Struct:
			for _, m := range v.Members {
				walk(m.Type)
			}
		case *btf.Union:
			for _, m := range v.Members {
				walk(m.Type)
			}
		case *btf.Func:
			walk(v.Type)
		case *btf.FuncProto:
			walk(v.Return)
			for _, p := range v.Params {
				walk(p.Type)
			}
		case *btf.Var:
			walk(v.Type)
		case *btf.Datasec:
			for _, vsi := range v.Vars {
				walk(vsi.Type)
			}
		}
	}
	walk(root)
	return len(visited)
}

func externFuncTagWeight(fn *btf.Func) int {
	w := len(fn.Tags)
	for _, pt := range fn.ParamTags {
		w += len(pt)
	}
	return w
}

func canonicalExternFuncKey(fn *btf.Func) string {
	var b strings.Builder
	b.WriteString(fn.Name)
	b.WriteByte('(')
	if fp, ok := fn.Type.(*btf.FuncProto); ok {
		for i, p := range fp.Params {
			if i > 0 {
				b.WriteByte(',')
			}
			b.WriteString(p.Name)
			b.WriteByte(':')
			if p.Type != nil {
				fmt.Fprintf(&b, "%T:%s", p.Type, p.Type.TypeName())
			}
		}
		b.WriteString(")->")
		if fp.Return != nil {
			fmt.Fprintf(&b, "%T:%s", fp.Return, fp.Return.TypeName())
		}
	}
	return b.String()
}

// selectPreferredExternFunc deterministically chooses between two extern kfunc
// prototypes independent of arrival order.
func selectPreferredExternFunc(a, b *btf.Func) *btf.Func {
	if a == nil {
		return b
	}
	if b == nil {
		return a
	}
	if wa, wb := externFuncTagWeight(a), externFuncTagWeight(b); wa != wb {
		if wa > wb {
			return a
		}
		return b
	}
	if ca, cb := CountBTFReachableTypes(a), CountBTFReachableTypes(b); ca != cb {
		if ca < cb {
			return a
		}
		return b
	}
	if canonicalExternFuncKey(a) <= canonicalExternFuncKey(b) {
		return a
	}
	return b
}

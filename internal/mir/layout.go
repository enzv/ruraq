// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package mir

import (
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"slices"
	"strings"

	"github.com/cilium/ebpf"

	"ruraq.dev/internal/obj"
)

// HasHostLayout reports whether st embeds structs.HostLayout.
func HasHostLayout(st *types.Struct) bool { return obj.HasHostLayout(st) }

func IsHostLayoutMarkerType(t types.Type) bool { return obj.IsHostLayoutMarkerType(t) }

func IsZeroSizedMarkerField(t types.Type, s types.Sizes) bool {
	return obj.IsZeroSizedMarkerField(t, s)
}

// TypeSizeof returns the ABI byte size of t under sizes s.
func TypeSizeof(t types.Type, s types.Sizes) int64 { return obj.TypeSizeof(t, s) }

func StructOffsets(st *types.Struct, s types.Sizes) []int64 { return obj.StructOffsets(st, s) }

// ValidateHostLayoutBoundary validates that t satisfies host-layout boundary rules.
func ValidateHostLayoutBoundary(t types.Type) error { return obj.ValidateHostLayoutBoundary(t) }

func StructFields(st *types.Struct) []*types.Var {
	out := make([]*types.Var, st.NumFields())
	for i := range out {
		out[i] = st.Field(i)
	}
	return out
}

func SameHydratedPkg(a, b *types.Package) bool {
	return a == b || (a != nil && b != nil && a.Path() == b.Path())
}

func sameElem[T interface{ Elem() types.Type }](a T, b types.Type, eq func(types.Type, types.Type) bool) bool {
	tb, ok := b.(T)
	return ok && eq(a.Elem(), tb.Elem())
}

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
	k := [2]types.Type{a, b}
	if seen[k] {
		return true
	}
	seen[k] = true
	eq := func(x, y types.Type) bool { return SameHydratedType(x, y, seen) }
	all := func(n int, f func(int) bool) bool {
		for i := range n {
			if !f(i) {
				return false
			}
		}
		return true
	}
	switch ta := a.(type) {
	case *types.Named:
		tb, ok := b.(*types.Named)
		if !ok || ta.Obj() == nil || tb.Obj() == nil || ta.Obj().Name() != tb.Obj().Name() || !SameHydratedPkg(ta.Obj().Pkg(), tb.Obj().Pkg()) {
			return false
		}
		aa, ab := ta.TypeArgs(), tb.TypeArgs()
		return aa.Len() == ab.Len() && all(aa.Len(), func(i int) bool { return eq(aa.At(i), ab.At(i)) }) && eq(ta.Underlying(), tb.Underlying())
	case *types.Pointer:
		return sameElem(ta, b, eq)
	case *types.Slice:
		return sameElem(ta, b, eq)
	case *types.Array:
		tb, ok := b.(*types.Array)
		return ok && ta.Len() == tb.Len() && eq(ta.Elem(), tb.Elem())
	case *types.Map:
		tb, ok := b.(*types.Map)
		return ok && eq(ta.Key(), tb.Key()) && eq(ta.Elem(), tb.Elem())
	case *types.Chan:
		tb, ok := b.(*types.Chan)
		return ok && ta.Dir() == tb.Dir() && eq(ta.Elem(), tb.Elem())
	case *types.Tuple:
		tb, ok := b.(*types.Tuple)
		return ok && ta.Len() == tb.Len() && all(ta.Len(), func(i int) bool { return eq(ta.At(i).Type(), tb.At(i).Type()) })
	case *types.Signature:
		tb, ok := b.(*types.Signature)
		return ok && ta.Variadic() == tb.Variadic() && (ta.Recv() == nil) == (tb.Recv() == nil) &&
			(ta.Recv() == nil || eq(ta.Recv().Type(), tb.Recv().Type())) && eq(ta.Params(), tb.Params()) && eq(ta.Results(), tb.Results())
	case *types.Struct:
		tb, ok := b.(*types.Struct)
		return ok && ta.NumFields() == tb.NumFields() && all(ta.NumFields(), func(i int) bool {
			fa, fb := ta.Field(i), tb.Field(i)
			return fa.Name() == fb.Name() && fa.Embedded() == fb.Embedded() && ta.Tag(i) == tb.Tag(i) && eq(fa.Type(), fb.Type())
		})
	case *types.Interface:
		tb, ok := b.(*types.Interface)
		return ok && ta.NumMethods() == tb.NumMethods() && all(ta.NumMethods(), func(i int) bool {
			ma, mb := ta.Method(i), tb.Method(i)
			return ma.Name() == mb.Name() && eq(ma.Type(), mb.Type())
		})
	case *types.TypeParam:
		tb, ok := b.(*types.TypeParam)
		return ok && ta.Index() == tb.Index()
	}
	return false
}

func SameType(l, r types.Type) bool {
	if l == nil || r == nil {
		return l == r
	}
	return types.Identical(l, r) || SameHydratedType(l, r, map[[2]types.Type]bool{})
}

func TypeContainsTypeParam(typ types.Type, seen map[types.Type]bool) bool {
	if typ == nil || seen[typ] {
		return false
	}
	seen[typ] = true
	has := func(t types.Type) bool { return TypeContainsTypeParam(t, seen) }
	anyOf := func(n int, f func(int) types.Type) bool {
		for i := range n {
			if has(f(i)) {
				return true
			}
		}
		return false
	}
	switch t := types.Unalias(typ).(type) {
	case *types.TypeParam:
		return true
	case *types.Named:
		return anyOf(t.TypeArgs().Len(), t.TypeArgs().At) || has(t.Underlying())
	case *types.Map:
		return has(t.Key()) || has(t.Elem())
	case interface{ Elem() types.Type }:
		return has(t.Elem())
	case *types.Struct:
		return anyOf(t.NumFields(), func(i int) types.Type { return t.Field(i).Type() })
	case *types.Tuple:
		return anyOf(t.Len(), func(i int) types.Type { return t.At(i).Type() })
	case *types.Signature:
		return t.Recv() != nil && has(t.Recv().Type()) || has(t.Params()) || has(t.Results())
	case *types.Interface:
		return anyOf(t.NumMethods(), func(i int) types.Type { return t.Method(i).Type() }) || anyOf(t.NumEmbeddeds(), t.EmbeddedType)
	}
	return false
}

func basicOf(t types.Type) (*types.Basic, bool) { return underlyingOf[*types.Basic](t) }

func hasBasicInfo(t types.Type, m types.BasicInfo) bool {
	b, ok := basicOf(t)
	return ok && b.Info()&m != 0
}

func underlyingOf[T types.Type](t types.Type) (z T, ok bool) {
	if t != nil {
		z, ok = types.Unalias(t).Underlying().(T)
	}
	return z, ok
}

func namedObj(t types.Type) (*types.TypeName, bool) {
	if t != nil {
		if n, ok := types.Unalias(t).(*types.Named); ok && n.Obj() != nil && n.Obj().Pkg() != nil {
			return n.Obj(), true
		}
	}
	return nil, false
}

// IsBool reports whether t is a boolean basic type.
func IsBool(t types.Type) bool { return hasBasicInfo(t, types.IsBoolean) }

func IsInteger(t types.Type) bool { return hasBasicInfo(t, types.IsInteger) }

// IsFloat reports whether t is a floating-point basic type.
func IsFloat(t types.Type) bool { return hasBasicInfo(t, types.IsFloat) }

func IsComplex(t types.Type) bool { return hasBasicInfo(t, types.IsComplex) }

func IsScalar(t types.Type) bool {
	return hasBasicInfo(t, types.IsBoolean|types.IsInteger|types.IsFloat)
}

func IsStringType(t types.Type) bool {
	b, ok := basicOf(t)
	return ok && (b.Kind() == types.String || b.Kind() == types.UntypedString)
}

func IsErrorType(t types.Type) bool {
	e := types.Universe.Lookup("error")
	return t != nil && e != nil && types.Identical(types.Unalias(t), e.Type())
}

// IsInterfaceType reports whether t has an interface underlying type.
func IsInterfaceType(t types.Type) bool { _, ok := underlyingOf[*types.Interface](t); return ok }

// IsSliceType reports whether t has a slice underlying type.
func IsSliceType(t types.Type) bool { _, ok := underlyingOf[*types.Slice](t); return ok }

// IsPointerType reports whether t has a pointer underlying type.
func IsPointerType(t types.Type) bool { _, ok := underlyingOf[*types.Pointer](t); return ok }

// IsChannelType reports whether t has a channel underlying type.
func IsChannelType(t types.Type) bool { _, ok := underlyingOf[*types.Chan](t); return ok }

func IsMapParameterType(t types.Type) bool { _, ok := underlyingOf[*types.Map](t); return ok }

func IsUnsafePointerType(t types.Type) bool {
	b, ok := basicOf(t)
	return ok && b.Kind() == types.UnsafePointer
}

func IsNetipType(t types.Type) bool {
	o, ok := namedObj(t)
	return ok && o.Pkg().Path() == "net/netip" && (o.Name() == "Addr" || o.Name() == "AddrPort" || o.Name() == "Prefix")
}

func IsMemoryType(t types.Type) bool {
	if IsScalar(t) || IsComplex(t) || IsErrorType(t) || IsNetipType(t) {
		return true
	}
	if t == nil {
		return false
	}
	switch u := types.Unalias(t).Underlying().(type) {
	case *types.Array:
		return u.Len() == 0 || IsMemoryType(u.Elem())
	case *types.Struct:
		for i := range u.NumFields() {
			if !IsMemoryType(u.Field(i).Type()) {
				return false
			}
		}
		return true
	}
	return false
}

func IsAggregateType(t types.Type) bool {
	if IsNetipType(t) || IsComplex(t) {
		return true
	}
	if t == nil {
		return false
	}
	switch types.Unalias(t).Underlying().(type) {
	case *types.Array, *types.Struct:
		return IsMemoryType(t)
	}
	return false
}

func IsLocalAllocStructType(t types.Type) bool {
	return isLocalAllocStructTypeSeen(t, map[types.Type]bool{})
}

func isLocalAllocStructTypeSeen(t types.Type, seen map[types.Type]bool) bool {
	if t == nil {
		return false
	}
	t = types.Unalias(t)
	if seen[t] {
		return true
	}
	seen[t] = true
	defer delete(seen, t)
	if IsMemoryType(t) || IsStringType(t) || IsErrorType(t) {
		return true
	}
	switch u := t.Underlying().(type) {
	case *types.Array:
		return u.Len() == 0 || isLocalAllocStructTypeSeen(u.Elem(), seen)
	case *types.Slice:
		return isLocalAllocStructTypeSeen(u.Elem(), seen)
	case *types.Pointer:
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
	}
	return false
}

func IsContextType(t types.Type, pkg, name string) bool { return IsNamedPointerType(t, pkg, name) }

func IsNamedPointerType(t types.Type, pkg, name string) bool {
	p, ok := underlyingOf[*types.Pointer](t)
	if !ok {
		return false
	}
	o, ok := namedObj(p.Elem())
	return ok && o.Pkg().Path() == pkg && o.Name() == name
}

func IsKernelSocketPointerType(t types.Type, pkg string) bool {
	return (pkg != "" && IsNamedPointerType(t, pkg, "kernelSocket")) ||
		IsNamedPointerType(t, "net", "UDPConn") || IsNamedPointerType(t, "net", "conn")
}

func IsIOReaderAtType(t types.Type) bool {
	o, ok := namedObj(t)
	return ok && o.Pkg().Path() == "io" && o.Name() == "ReaderAt"
}

func IsSpecializableIOInterfaceType(t types.Type) bool {
	iface, ok := underlyingOf[*types.Interface](t)
	if !ok || iface.NumMethods() != 1 {
		return false
	}
	m := iface.Method(0)
	sig, ok := m.Type().(*types.Signature)
	if !ok || sig.Variadic() || sig.Results().Len() != 2 ||
		!types.Identical(types.Unalias(sig.Results().At(0).Type()), types.Typ[types.Int]) ||
		!IsErrorType(sig.Results().At(1).Type()) {
		return false
	}
	p := sig.Params()
	if p.Len() == 0 {
		return false
	}
	sl, ok := underlyingOf[*types.Slice](p.At(0).Type())
	if !ok || !types.Identical(types.Unalias(sl.Elem()), types.Typ[types.Byte]) {
		return false
	}
	return (m.Name() == "Write" && p.Len() == 1) ||
		(m.Name() == "ReadAt" && p.Len() == 2 && types.Identical(types.Unalias(p.At(1).Type()), types.Typ[types.Int64]))
}

func SupportedInterfaceConcreteValue(t types.Type) bool {
	if IsScalar(t) {
		return true
	}
	p, ok := underlyingOf[*types.Pointer](t)
	return ok && (IsMemoryType(p.Elem()) || IsKernelSocketPointerType(t, ""))
}

func IdenticalMethodSignature(a, b *types.Signature) bool {
	if a == nil || b == nil || a.Variadic() != b.Variadic() || a.Params().Len() != b.Params().Len() || a.Results().Len() != b.Results().Len() {
		return false
	}
	eqT := func(x, y *types.Tuple) bool {
		for i := range x.Len() {
			if !types.Identical(types.Unalias(x.At(i).Type()), types.Unalias(y.At(i).Type())) {
				return false
			}
		}
		return true
	}
	return eqT(a.Params(), b.Params()) && eqT(a.Results(), b.Results())
}

func ContainsIdenticalType(seen []types.Type, t types.Type) bool {
	u := types.Unalias(t)
	return slices.ContainsFunc(seen, func(s types.Type) bool { return types.Identical(types.Unalias(s), u) })
}

func IdenticalFunctionTypes(l, r types.Type) bool {
	ls, lok := underlyingOf[*types.Signature](l)
	rs, rok := underlyingOf[*types.Signature](r)
	return lok && rok && types.Identical(ls, rs)
}

type (
	MapSyntaxKind uint8
	MapFlagMask   uint16
	MapTraitMask  uint16
)

// MapSpec declaratively describes one ruraq-supported BPF map type.
type MapSpec struct {
	GoSyntax     MapSyntaxKind
	NamedType    string
	Directive    MapFlagMask
	KernelKind   ebpf.MapType
	DefaultFlags uint32
	Traits       MapTraitMask
}

const (
	GoMap MapSyntaxKind = iota + 1
	GoArray
	GoChan
	GoChanRecvOnly
	GoStackSlice
	NamedRuraq
)

const (
	MapFlagLRU MapFlagMask = 1 << iota
	MapFlagPerCPU
	MapFlagQueue
	MapFlagPerf
	MapFlagBloom
	MapFlagPin
	MapFlagExclusive
	MapFlagOverwrite
	MapFlagRHash
)

const (
	MapTraitKeyless MapTraitMask = 1 << iota
	MapTraitFixedU32Key
	MapTraitOmitBTFKey
	MapTraitOmitBTFVal
	MapTraitOmitMaxEntries
	MapTraitAllowKptr
	MapTraitAllowDelete
	MapTraitNoCap
)

const (
	BPFFlagNoPrealloc  uint32 = 1 << 0
	BPFFlagMMapable    uint32 = 1 << 10
	BPFFlagRBOverwrite uint32 = 1 << 19
)

// MapTypeRHash is the Linux UAPI BPF_MAP_TYPE_RHASH map type identifier (35).
const MapTypeRHash ebpf.MapType = 35

// Has reports whether all flags in f are set in m.
func (m MapFlagMask) Has(f MapFlagMask) bool { return m&f == f }

func (m MapTraitMask) Has(f MapTraitMask) bool { return m&f == f }

var mapSpecs = func() []MapSpec {
	const (
		kl, u32, ok, ov = MapTraitKeyless, MapTraitFixedU32Key, MapTraitOmitBTFKey, MapTraitOmitBTFVal
		om, kp, dl, nc  = MapTraitOmitMaxEntries, MapTraitAllowKptr, MapTraitAllowDelete, MapTraitNoCap
		lru, pc, qu     = MapFlagLRU, MapFlagPerCPU, MapFlagQueue
		pf, bl, rh      = MapFlagPerf, MapFlagBloom, MapFlagRHash
		np, mm          = BPFFlagNoPrealloc, BPFFlagMMapable
	)
	return []MapSpec{
		{GoMap, "", 0, ebpf.Hash, 0, kp | dl},
		{GoMap, "", rh, MapTypeRHash, np, kp | dl},
		{GoMap, "", pc, ebpf.PerCPUHash, 0, kp | dl},
		{GoMap, "", lru, ebpf.LRUHash, 0, dl},
		{GoMap, "", lru | pc, ebpf.LRUCPUHash, 0, kp | dl},
		{GoMap, "", bl, ebpf.BloomFilter, 0, kl | ok},
		{GoMap, "", 0, ebpf.LPMTrie, np, dl},
		{GoMap, "", 0, ebpf.DevMapHash, 0, u32},
		{GoMap, "", 0, ebpf.SockHash, 0, 0},
		{GoMap, "", 0, ebpf.HashOfMaps, 0, ov},
		{GoMap, "", 0, ebpf.TaskStorage, np, om | kp | nc},
		{GoMap, "", 0, ebpf.CgroupStorage, np, om | kp | nc},
		{GoArray, "", 0, ebpf.Array, 0, u32 | kp | nc},
		{GoArray, "", pc, ebpf.PerCPUArray, 0, u32 | nc},
		{GoArray, "", 0, ebpf.DevMap, 0, u32 | nc},
		{GoArray, "", 0, ebpf.SockMap, 0, u32 | nc},
		{GoArray, "", 0, ebpf.ProgramArray, 0, u32 | nc},
		{GoArray, "", 0, ebpf.ArrayOfMaps, 0, u32 | ov | nc},
		{GoChan, "", 0, ebpf.RingBuf, 0, kl | ok | ov},
		{GoChanRecvOnly, "", 0, ebpf.UserRingbuf, 0, kl | ok | ov},
		{GoChan, "", qu, ebpf.Queue, 0, kl | ok},
		{GoChan, "", pf, ebpf.PerfEventArray, 0, u32},
		{GoStackSlice, "", 0, ebpf.Stack, 0, kl | ok},
		{NamedRuraq, "CPUMap", 0, ebpf.CPUMap, 0, u32},
		{NamedRuraq, "XSKMap", 0, ebpf.XSKMap, 0, u32},
		{NamedRuraq, "Arena", 0, ebpf.Arena, mm, ok | ov},
	}
}()

// MapSpecs returns a copy of the declarative table of all supported BPF map types.
func MapSpecs() []MapSpec { return slices.Clone(mapSpecs) }

// LookupMapSpec returns the declarative MapSpec for kernel map kind.
func LookupMapSpec(kind ebpf.MapType) (MapSpec, bool) {
	for _, s := range mapSpecs {
		if s.KernelKind == kind {
			return s, true
		}
	}
	return MapSpec{}, false
}

// ResolveMapSpec resolves a MapSpec from Go syntax kind, named ruraq type, and directive flags.
func ResolveMapSpec(syntax MapSyntaxKind, named string, flags MapFlagMask) (MapSpec, bool) {
	v := flags &^ (MapFlagPin | MapFlagExclusive | MapFlagOverwrite)
	for _, s := range mapSpecs {
		if s.GoSyntax == syntax && s.NamedType == named && s.Directive == v {
			return s, true
		}
	}
	return MapSpec{}, false
}

type FrozenReloc struct {
	AtOffset     int64
	TargetSec    string
	TargetOffset int64
}

type StaticKV struct {
	Key []byte
	Val []byte
}

type FrozenKind uint8

const (
	FrozenMemory FrozenKind = iota
	FrozenSlice
	FrozenDataSlice
	FrozenString
	FrozenEmbedFS
	FrozenErrorSentinel
	FrozenMemPtr
	FrozenStructPtr
	FrozenStructPtrSlice
	FrozenStringSlice
	FrozenStringMap
	FrozenStructVal
	FrozenUniqueHandle
)

type FrozenSym struct {
	Kind         FrozenKind
	Section      string
	Offset       int64
	Size         int64
	Align        int64
	ElemCount    int64
	Stride       int64
	ElemType     types.Type
	Raw          []byte
	Str          string
	LoadTimeVar  bool
	Relocs       []FrozenReloc
	StaticTable  []StaticKV
	Embed        *RodataEmbedFSInfo
	StructPtr    *RodataStructPtrInfo
	StructPtrs   []RodataStructPtrInfo
	Strings      []RodataStringEntry
	StringMap    []RodataStringMapEntry
	StructVal    *RodataStructValInfo
	UniqueHandle *RodataUniqueHandleInfo
}

// Image holds the relocation-aware static .rodata/.data/.bss memory image for a module.
type Image struct {
	Rodata, Data []byte
	BSSSize      int64
	RodataAlign  int
	DataAlign    int
	BSSAlign     int
	Frozen       map[*Global]FrozenSym
	Variables    map[string][]obj.DataVariable
	rodataDedup  map[RodataKey]int64
}

// NewImage allocates an empty static data Image.
func NewImage() *Image {
	return &Image{RodataAlign: 1, DataAlign: 1, BSSAlign: 1, Frozen: map[*Global]FrozenSym{}, Variables: map[string][]obj.DataVariable{}}
}

func alignUp64(v, a int64) int64 {
	if a <= 1 {
		return v
	}
	if r := v % a; r != 0 {
		return v + a - r
	}
	return v
}

func appendAligned(buf *[]byte, cur *int, data []byte, align int) int64 {
	align = max(align, 1)
	*cur = max(*cur, align)
	off := alignUp64(int64(len(*buf)), int64(align))
	if pad := int(off) - len(*buf); pad > 0 {
		*buf = append(*buf, make([]byte, pad)...)
	}
	*buf = append(*buf, data...)
	return off
}

func (img *Image) AllocRodata(data []byte, align int) int64 {
	if img == nil {
		return -1
	}
	return appendAligned(&img.Rodata, &img.RodataAlign, data, align)
}

func (img *Image) InternRodata(data []byte, align int) int64 {
	if img == nil {
		return -1
	}
	align = max(align, 1)
	k := RodataKey{string(data), align}
	if off, ok := img.rodataDedup[k]; ok {
		return off
	}
	off := appendAligned(&img.Rodata, &img.RodataAlign, data, align)
	if img.rodataDedup == nil {
		img.rodataDedup = map[RodataKey]int64{}
	}
	img.rodataDedup[k] = off
	return off
}

func (img *Image) AllocData(data []byte, align int) int64 {
	if img == nil {
		return -1
	}
	return appendAligned(&img.Data, &img.DataAlign, data, align)
}

func (img *Image) AllocBSS(size int64, align int) int64 {
	if img == nil || size < 0 {
		return -1
	}
	align = max(align, 1)
	img.BSSAlign = max(img.BSSAlign, align)
	off := alignUp64(img.BSSSize, int64(align))
	img.BSSSize = off + size
	return off
}

func (img *Image) AddFrozen(g *Global, sym FrozenSym) {
	if img == nil || g == nil {
		return
	}
	if img.Frozen == nil {
		img.Frozen = map[*Global]FrozenSym{}
	}
	img.Frozen[g] = sym
}

func (img *Image) LookupFrozen(g *Global) (s FrozenSym, ok bool) {
	if img != nil && g != nil {
		s, ok = img.Frozen[g]
	}
	return s, ok
}

func (img *Image) HasFrozenKind(kind FrozenKind) bool {
	if img == nil {
		return false
	}
	for _, s := range img.Frozen {
		if s.Kind == kind {
			return true
		}
	}
	return false
}

func (img *Image) AddReloc(g *Global, r FrozenReloc) bool {
	if img == nil || g == nil {
		return false
	}
	s, ok := img.Frozen[g]
	if !ok {
		return false
	}
	s.Relocs = append(s.Relocs, r)
	img.Frozen[g] = s
	return true
}

func (img *Image) AddVariable(sec string, v obj.DataVariable) {
	if img == nil || sec == "" {
		return
	}
	if img.Variables == nil {
		img.Variables = map[string][]obj.DataVariable{}
	}
	img.Variables[sec] = append(img.Variables[sec], v)
}

func (img *Image) ResolveBytes(sec string, off, size int64) ([]byte, bool) {
	end := off + size
	if img == nil || off < 0 || size < 0 || end < off {
		return nil, false
	}
	switch sec {
	case ".rodata":
		if end <= int64(len(img.Rodata)) {
			return img.Rodata[off:end], true
		}
	case ".data":
		if end <= int64(len(img.Data)) {
			return img.Data[off:end], true
		}
	case ".bss":
		if end <= img.BSSSize {
			return make([]byte, size), true
		}
	}
	return nil, false
}

func (img *Image) Sections() (out []obj.DataSection) {
	if img == nil {
		return nil
	}
	for _, s := range [...]obj.DataSection{
		{Name: ".rodata", Data: img.Rodata, Size: uint64(len(img.Rodata)), Align: uint64(max(img.RodataAlign, 1))},
		{Name: ".data", Data: img.Data, Size: uint64(len(img.Data)), Align: uint64(max(img.DataAlign, 1)), Writable: true},
		{Name: ".bss", Size: uint64(img.BSSSize), Align: uint64(max(img.BSSAlign, 1)), Writable: true, NoBits: true},
	} {
		if s.Variables = img.Variables[s.Name]; s.Size > 0 || len(s.Variables) > 0 {
			out = append(out, s)
		}
	}
	return out
}

const (
	MaxRodataBlobBytes               = 256 * 1024
	BPFErrorTagSentinel       uint64 = 2 << 32
	BPFSentinelErrEmpty       uint64 = BPFErrorTagSentinel | 1
	BPFSentinelErrUnavailable uint64 = BPFErrorTagSentinel | 2
	BPFSentinelErrShortWrite  uint64 = BPFErrorTagSentinel | 3
	BPFSentinelErrEOF         uint64 = BPFErrorTagSentinel | 4
)

type EmbedEntry struct {
	Name string
	Data []byte
	Hash [16]byte
}

type RodataKey struct {
	Data  string
	Align int
}

type GlobalAddress struct {
	Section      string
	Offset, Size int64
	Alignment    int
}

type RodataSliceInfo struct {
	ElemType       types.Type
	Length, Stride int64
	Align          int
	Offset         int64
	Raw            []byte
}

type RodataStructPtrInfo struct {
	StructType   *types.Struct
	ScalarFields map[int]constant.Value
	SliceFields  map[int]RodataSliceInfo
}

type RodataStructPtrSliceInfo struct {
	ElemType types.Type
	Elems    []RodataStructPtrInfo
}

type RodataStringEntry struct {
	Value          string
	Offset, Length int64
}

type RodataStringSliceInfo struct {
	ElemType types.Type
	Elems    []RodataStringEntry
}

type RodataStructPtrFieldInfo struct {
	ElemType     types.Type
	IsNil        bool
	Offset, Size int64
	StructPtr    *RodataStructPtrInfo
}

type RodataMemFieldInfo struct {
	Type         types.Type
	Offset, Size int64
	Raw          []byte
}

type RodataStructValInfo struct {
	StructType   *types.Struct
	ScalarFields map[int]constant.Value
	StringFields map[int]RodataStringEntry
	PtrFields    map[int]RodataStructPtrFieldInfo
	NestedFields map[int]RodataStructValInfo
	MemFields    map[int]RodataMemFieldInfo
}

type RodataUniqueHandleInfo struct {
	ElemType     types.Type
	IsNil        bool
	Offset, Size int64
	CanonicalKey string
	StructVal    *RodataStructValInfo
}

type RodataStringMapEntry struct {
	Key       string
	Value     uint64
	StrValue  string
	StrOffset int64
}

type RodataStringMapInfo struct {
	ValType types.Type
	Entries []RodataStringMapEntry
}

type RodataEmbedFSInfo struct {
	FilesSliceOffset int64
	FilesArrayOffset int64
	Count            int64
	MaxFileLen       int64
	Entries          []EmbedEntry
}

type RodataErrorSentinelInfo struct {
	Message           string
	StrOffset, StrLen int64
	ObjOffset         int64
}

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

type FoldedOnceValueInfo struct {
	Results []FoldedOnceValueResult
}

// GlobalLayout holds static global placement and the unified frozen Image.
type GlobalLayout struct {
	Module   *Module
	Image    *Image
	Sections []obj.DataSection

	NetipValuesIR         map[*Global]any
	HydratedFuncGlobalsIR map[*Global]ast.Expr
	FoldedSyncOnceIR      map[*Global]bool
	FoldedOnceFuncsIR     map[*Global]bool
	FoldedOnceValuesIR    map[*Global]FoldedOnceValueInfo

	Locations      map[*Global]GlobalAddress
	UsedIR         map[*Global]bool
	GlobalByObject map[*types.Var]*Global
}

func NewGlobalLayout() *GlobalLayout {
	return &GlobalLayout{
		NetipValuesIR:         map[*Global]any{},
		HydratedFuncGlobalsIR: map[*Global]ast.Expr{},
		FoldedSyncOnceIR:      map[*Global]bool{},
		FoldedOnceFuncsIR:     map[*Global]bool{},
		FoldedOnceValuesIR:    map[*Global]FoldedOnceValueInfo{},

		Locations:      map[*Global]GlobalAddress{},
		UsedIR:         map[*Global]bool{},
		GlobalByObject: map[*types.Var]*Global{},
	}
}

func (l *GlobalLayout) BindModuleGlobals(m *Module) {
	if l == nil {
		return
	}
	l.Module = m
	if m == nil {
		return
	}
	for i, g := range m.Globals {
		m.Globals[i] = l.InternGlobal(g)
	}
	for _, fn := range m.Functions {
		for _, v := range fn.Values {
			if v != nil && v.Kind == ValGlobal {
				v.Global = l.InternGlobal(v.Global)
			}
		}
	}
}

func (l *GlobalLayout) InternGlobal(g *Global) *Global {
	if l == nil || g == nil {
		return nil
	}
	if g.Object != nil {
		if cur := l.GlobalByObject[g.Object]; cur != nil {
			return cur
		}
		l.GlobalByObject[g.Object] = g
	}
	return g
}

func (l *GlobalLayout) GlobalForObject(o *types.Var) *Global {
	if l == nil || o == nil {
		return nil
	}
	if g := l.GlobalByObject[o]; g != nil {
		return g
	}
	pkg := ""
	if o.Pkg() != nil {
		pkg = o.Pkg().Path()
	}
	g := &Global{Name: o.Name(), PkgPath: pkg, Type: o.Type(), Object: o, Pos: o.Pos()}
	l.GlobalByObject[o] = g
	return g
}

func (l *GlobalLayout) MarkUsed(g *Global) {
	if l != nil && g != nil {
		l.UsedIR[g] = true
	}
}

func (l *GlobalLayout) SetAddress(g *Global, a GlobalAddress) {
	if l != nil && g != nil {
		l.Locations[g] = a
	}
}

func (l *GlobalLayout) IsUsed(g *Global) bool { return l != nil && g != nil && l.UsedIR[g] }

func (l *GlobalLayout) SectionsForUsedGlobals() (out []obj.DataSection) {
	if l == nil || len(l.UsedIR) == 0 {
		return nil
	}
	used := map[string]bool{}
	for g := range l.UsedIR {
		if loc, ok := l.Locations[g]; ok {
			used[loc.Section] = true
		}
	}
	for _, s := range l.Sections {
		if used[s.Name] {
			out = append(out, s)
		}
	}
	return out
}

func (l *GlobalLayout) HasUsedGlobals() bool {
	if l == nil {
		return false
	}
	for g := range l.UsedIR {
		if loc, ok := l.Locations[g]; ok && loc.Section != "" {
			return true
		}
	}
	return false
}

func (l *GlobalLayout) Address(g *Global) (a GlobalAddress, ok bool) {
	if l != nil && g != nil {
		a, ok = l.Locations[g]
	}
	return a, ok
}

func IsGlobalDataSection(name string) bool {
	return name == ".data" || name == ".bss" || strings.HasPrefix(name, ".rodata") || strings.HasPrefix(name, ".bss.")
}

func ConstantInt64Value(v *Value) (int64, bool) {
	if v == nil || !v.IsConst() || v.Const == nil || v.Const.Kind() != constant.Int {
		return 0, false
	}
	return constant.Int64Val(v.Const)
}

func derefVal(fn *Func, v *Value) *Value {
	if fn == nil || !isDef(v, OpUnOp, 1) || v.Def.Token != token.MUL {
		return nil
	}
	return fn.Value(v.Def.Args[0])
}

func isDef(v *Value, op Op, n int) bool {
	return v != nil && v.Def != nil && v.Def.Operation == op && len(v.Def.Args) == n
}

func lookupDeref[T any](fn *Func, v *Value, m map[*Global]T) (gl *Global, info T, ok bool) {
	if len(m) == 0 {
		return gl, info, ok
	}
	if op := derefVal(fn, v); op != nil && op.Kind == ValGlobal && op.Global != nil {
		if info, ok = m[op.Global]; ok {
			return op.Global, info, true
		}
	}
	return gl, info, ok
}

func lookupDirectOrDeref[T any](fn *Func, v *Value, m map[*Global]T) (gl *Global, info T, ok bool) {
	if fn == nil || v == nil || len(m) == 0 {
		return gl, info, ok
	}
	if v.Kind == ValGlobal && v.Global != nil {
		if info, ok = m[v.Global]; ok {
			return v.Global, info, true
		}
	}
	return lookupDeref(fn, v, m)
}

func rodataSliceBounds(fn *Func, inst *Inst, n int64, g *GlobalLayout) (lo, hi int64, ok bool) {
	hi = n
	if len(inst.Args) >= 2 && inst.Args[1] != NoValue {
		if lo, ok = RodataConstantInt64(fn, fn.Value(inst.Args[1]), g); !ok || lo < 0 || lo > n {
			return 0, 0, false
		}
	}
	if len(inst.Args) >= 3 && inst.Args[2] != NoValue {
		if hi, ok = RodataConstantInt64(fn, fn.Value(inst.Args[2]), g); !ok || hi < lo || hi > n {
			return 0, 0, false
		}
	}
	return lo, hi, true
}

func lookupFrozen(fn *Func, v *Value, g *GlobalLayout, kind FrozenKind, direct bool) (gl *Global, sym FrozenSym, ok bool) {
	if fn == nil || v == nil || g == nil || g.Image == nil {
		return gl, sym, ok
	}
	if direct && v.Kind == ValGlobal && v.Global != nil {
		if s, sok := g.Image.LookupFrozen(v.Global); sok && s.Kind == kind {
			return v.Global, s, true
		}
	}
	if op := derefVal(fn, v); op != nil && op.Kind == ValGlobal && op.Global != nil {
		if s, sok := g.Image.LookupFrozen(op.Global); sok && s.Kind == kind {
			return op.Global, s, true
		}
	}
	return gl, sym, ok
}

func (s FrozenSym) sliceInfo() RodataSliceInfo {
	return RodataSliceInfo{ElemType: s.ElemType, Length: s.ElemCount, Stride: s.Stride, Align: int(s.Align), Offset: s.Offset, Raw: s.Raw}
}

func RodataStructPtrGlobalForValue(fn *Func, v *Value, g *GlobalLayout) (gl *Global, info RodataStructPtrInfo, ok bool) {
	if g == nil {
		return gl, info, ok
	}
	if rg, sym, sok := lookupFrozen(fn, v, g, FrozenStructPtr, false); sok && sym.StructPtr != nil {
		return rg, *sym.StructPtr, true
	}
	if op := derefVal(fn, v); isDef(op, OpIndexAddr, 2) {
		if rg, si, sok := RodataStructPtrSliceGlobalForValue(fn, fn.Value(op.Def.Args[0]), g); sok {
			if idx, iok := RodataConstantInt64(fn, fn.Value(op.Def.Args[1]), g); iok && idx >= 0 && int(idx) < len(si.Elems) {
				return rg, si.Elems[idx], true
			}
		}
	}
	return gl, info, ok
}

func RodataStructPtrSliceGlobalForValue(fn *Func, v *Value, g *GlobalLayout) (gl *Global, info RodataStructPtrSliceInfo, ok bool) {
	if fn == nil || v == nil || g == nil || v.Def == nil {
		return gl, info, ok
	}
	if v.Def.Operation == OpSlice && len(v.Def.Args) >= 1 {
		if rg, base, bok := RodataStructPtrSliceGlobalForValue(fn, fn.Value(v.Def.Args[0]), g); bok {
			if lo, hi, b2 := rodataSliceBounds(fn, v.Def, int64(len(base.Elems)), g); b2 {
				return rg, RodataStructPtrSliceInfo{base.ElemType, base.Elems[lo:hi]}, true
			}
		}
		return gl, info, ok
	}
	if rg, sym, sok := lookupFrozen(fn, v, g, FrozenStructPtrSlice, false); sok {
		return rg, RodataStructPtrSliceInfo{ElemType: sym.ElemType, Elems: sym.StructPtrs}, true
	}
	return gl, info, ok
}

func RodataStringSliceGlobalForValue(fn *Func, v *Value, g *GlobalLayout) (gl *Global, info RodataStringSliceInfo, ok bool) {
	if fn == nil || v == nil || g == nil || v.Def == nil {
		return gl, info, ok
	}
	if rg, r, fok := FoldedOnceValueResultForValue(fn, v, g); fok && r.Kind == FoldedOnceValueStringSlice {
		return rg, r.StringSlice, true
	}
	if v.Def.Operation == OpSlice && len(v.Def.Args) >= 1 {
		if rg, base, bok := RodataStringSliceGlobalForValue(fn, fn.Value(v.Def.Args[0]), g); bok {
			if lo, hi, b2 := rodataSliceBounds(fn, v.Def, int64(len(base.Elems)), g); b2 {
				return rg, RodataStringSliceInfo{base.ElemType, base.Elems[lo:hi]}, true
			}
		}
		return gl, info, ok
	}
	if rg, sym, sok := lookupFrozen(fn, v, g, FrozenStringSlice, false); sok {
		return rg, RodataStringSliceInfo{ElemType: sym.ElemType, Elems: sym.Strings}, true
	}
	return gl, info, ok
}

func RodataStructValGlobalForValue(fn *Func, v *Value, g *GlobalLayout) (gl *Global, info RodataStructValInfo, ok bool) {
	if rg, sym, sok := lookupFrozen(fn, v, g, FrozenStructVal, true); sok && sym.StructVal != nil {
		return rg, *sym.StructVal, true
	}
	return gl, info, ok
}

func RodataStructValFieldPtrForValue(fn *Func, v *Value, g *GlobalLayout) (pf RodataStructPtrFieldInfo, ok bool) {
	if fn == nil || v == nil || v.Def == nil || g == nil {
		return pf, ok
	}
	var src ValueID
	var idx int
	if fa := derefVal(fn, v); isDef(fa, OpFieldAddr, 1) {
		src, idx = fa.Def.Args[0], fa.Def.FieldIdx
	} else if isDef(v, OpField, 1) {
		src, idx = v.Def.Args[0], v.Def.FieldIdx
	} else {
		return pf, ok
	}
	if _, info, sok := RodataStructValGlobalForValue(fn, fn.Value(src), g); sok {
		pf, ok = info.PtrFields[idx]
	}
	return pf, ok
}

func RodataUniqueHandleGlobalForValue(fn *Func, v *Value, g *GlobalLayout) (gl *Global, info RodataUniqueHandleInfo, ok bool) {
	if rg, sym, sok := lookupFrozen(fn, v, g, FrozenUniqueHandle, true); sok && sym.UniqueHandle != nil {
		return rg, *sym.UniqueHandle, true
	}
	return gl, info, ok
}

func RodataStructPtrScalarFieldForValue(fn *Func, v *Value, g *GlobalLayout) (cv constant.Value, ok bool) {
	fa := derefVal(fn, v)
	if g == nil || !isDef(fa, OpFieldAddr, 1) {
		return cv, ok
	}
	if _, sp, sok := RodataStructPtrGlobalForValue(fn, fn.Value(fa.Def.Args[0]), g); sok {
		cv, ok = sp.ScalarFields[fa.Def.FieldIdx]
	}
	return cv, ok
}

func RodataConstantInt64(fn *Func, v *Value, g *GlobalLayout) (int64, bool) {
	if n, ok := ConstantInt64Value(v); ok {
		return n, true
	}
	if cv, ok := RodataStructPtrScalarFieldForValue(fn, v, g); ok && cv != nil && cv.Kind() == constant.Int {
		if n, ok := constant.Int64Val(cv); ok {
			return n, true
		}
	}
	if _, r, ok := FoldedOnceValueResultForValue(fn, v, g); ok && r.Kind == FoldedOnceValueScalar && r.Scalar != nil && r.Scalar.Kind() == constant.Int {
		return constant.Int64Val(r.Scalar)
	}
	return 0, false
}

func RodataSliceGlobalForValue(fn *Func, v *Value, g *GlobalLayout) (gl *Global, info RodataSliceInfo, ok bool) {
	if fn == nil || v == nil || v.Def == nil || g == nil {
		return gl, info, ok
	}
	if rg, r, fok := FoldedOnceValueResultForValue(fn, v, g); fok && r.Kind == FoldedOnceValueSlice {
		return rg, r.Slice, true
	}
	if v.Def.Operation == OpSlice && len(v.Def.Args) >= 1 {
		if rg, b, bok := RodataSliceGlobalForValue(fn, fn.Value(v.Def.Args[0]), g); bok {
			if lo, hi, b2 := rodataSliceBounds(fn, v.Def, b.Length, g); b2 {
				var raw []byte
				if len(b.Raw) >= int(hi*b.Stride) {
					raw = b.Raw[int(lo*b.Stride):int(hi*b.Stride)]
				}
				return rg, RodataSliceInfo{
					ElemType: b.ElemType,
					Length:   hi - lo,
					Stride:   b.Stride,
					Align:    b.Align,
					Offset:   b.Offset + lo*b.Stride,
					Raw:      raw,
				}, true
			}
		}
		return gl, info, ok
	}
	if rg, sym, sok := lookupFrozen(fn, v, g, FrozenSlice, false); sok {
		return rg, sym.sliceInfo(), true
	}
	if op := derefVal(fn, v); isDef(op, OpFieldAddr, 1) {
		if rg, sp, sok := RodataStructPtrGlobalForValue(fn, fn.Value(op.Def.Args[0]), g); sok {
			if info, ok = sp.SliceFields[op.Def.FieldIdx]; ok {
				return rg, info, true
			}
		}
	}
	return gl, info, ok
}

func RodataStringMapForLookup(fn *Func, inst *Inst, g *GlobalLayout) (gl *Global, info RodataStringMapInfo, ok bool) {
	if fn == nil || inst == nil || inst.Operation != OpLookup || len(inst.Args) != 2 || g == nil {
		return gl, info, ok
	}
	mv := fn.Value(inst.Args[0])
	if mv == nil || mv.Def == nil {
		return gl, info, ok
	}
	if rg, r, fok := FoldedOnceValueResultForValue(fn, mv, g); fok && r.Kind == FoldedOnceValueStringMap {
		return rg, r.StringMap, true
	}
	if rg, sym, sok := lookupFrozen(fn, mv, g, FrozenStringMap, false); sok {
		return rg, RodataStringMapInfo{ValType: sym.ElemType, Entries: sym.StringMap}, true
	}
	return gl, info, ok
}

func RodataSliceFieldAllNonZero(info RodataSliceInfo, fieldIdx int, sizes types.Sizes) bool {
	if sizes == nil || info.Length <= 0 || info.Stride <= 0 || len(info.Raw) < int(info.Length*info.Stride) {
		return false
	}
	st, ok := underlyingOf[*types.Struct](info.ElemType)
	if !ok || fieldIdx < 0 || fieldIdx >= st.NumFields() {
		return false
	}
	fSize := sizes.Sizeof(st.Field(fieldIdx).Type())
	fOff := sizes.Offsetsof(StructFields(st))[fieldIdx]
	if fSize <= 0 || fSize > 8 || fOff < 0 || fOff+fSize > info.Stride {
		return false
	}
	for i := range info.Length {
		b := int(i*info.Stride + fOff)
		if !slices.ContainsFunc(info.Raw[b:b+int(fSize)], func(x byte) bool { return x != 0 }) {
			return false
		}
	}
	return true
}

func RodataSliceElementFieldNonZero(fn *Func, v *Value, g *GlobalLayout, sizes types.Sizes) bool {
	if fn == nil || v == nil || v.Def == nil || g == nil || sizes == nil {
		return false
	}
	idxSlice := func(x *Value, op Op) (RodataSliceInfo, bool) {
		if !isDef(x, op, 2) {
			return RodataSliceInfo{}, false
		}
		_, info, ok := RodataSliceGlobalForValue(fn, fn.Value(x.Def.Args[0]), g)
		return info, ok
	}
	resolveAddr := func(x *Value) (RodataSliceInfo, bool) {
		if info, ok := idxSlice(x, OpIndexAddr); ok {
			return info, true
		}
		if x == nil || x.Def == nil || x.Def.Operation != OpAlloc {
			return RodataSliceInfo{}, false
		}
		var st *Value
		for _, u := range x.Users {
			if u != nil && u.Operation == OpStore && len(u.Args) == 2 && u.Args[0] == x.ID {
				if st != nil {
					return RodataSliceInfo{}, false
				}
				st = fn.Value(u.Args[1])
			}
		}
		if info, ok := idxSlice(derefVal(fn, st), OpIndexAddr); ok {
			return info, true
		}
		return idxSlice(st, OpIndex)
	}
	var info RodataSliceInfo
	var ok bool
	idx := v.Def.FieldIdx
	if fa := derefVal(fn, v); isDef(fa, OpFieldAddr, 1) {
		info, ok = resolveAddr(fn.Value(fa.Def.Args[0]))
		idx = fa.Def.FieldIdx
	} else if isDef(v, OpField, 1) {
		load := fn.Value(v.Def.Args[0])
		if ptr := derefVal(fn, load); ptr != nil {
			info, ok = resolveAddr(ptr)
		} else {
			info, ok = idxSlice(load, OpIndex)
		}
	}
	return ok && RodataSliceFieldAllNonZero(info, idx, sizes)
}

func RodataStringGlobalForValue(fn *Func, v *Value, g *GlobalLayout) (gl *Global, info RodataStringEntry, ok bool) {
	if g == nil {
		return gl, info, ok
	}
	if rg, r, fok := FoldedOnceValueResultForValue(fn, v, g); fok && r.Kind == FoldedOnceValueString {
		return rg, r.String, true
	}
	if rg, sym, sok := lookupFrozen(fn, v, g, FrozenString, true); sok {
		return rg, RodataStringEntry{Value: sym.Str, Offset: sym.Offset, Length: sym.Size}, true
	}
	return gl, info, ok
}

func RodataEmbedFSGlobalForValue(fn *Func, v *Value, g *GlobalLayout) (gl *Global, info RodataEmbedFSInfo, ok bool) {
	if rg, sym, sok := lookupFrozen(fn, v, g, FrozenEmbedFS, true); sok && sym.Embed != nil {
		return rg, *sym.Embed, true
	}
	return gl, info, ok
}

func DataSliceGlobalForValue(fn *Func, v *Value, g *GlobalLayout) (gl *Global, info RodataSliceInfo, ok bool) {
	if rg, sym, sok := lookupFrozen(fn, v, g, FrozenDataSlice, false); sok {
		return rg, sym.sliceInfo(), true
	}
	return gl, info, ok
}

func RodataErrorSentinelForValue(fn *Func, v *Value, g *GlobalLayout) (gl *Global, info RodataErrorSentinelInfo, ok bool) {
	if rg, sym, sok := lookupFrozen(fn, v, g, FrozenErrorSentinel, true); sok {
		var strOff int64
		if len(sym.Relocs) > 0 {
			strOff = sym.Relocs[0].TargetOffset
		}
		return rg, RodataErrorSentinelInfo{Message: sym.Str, StrOffset: strOff, StrLen: int64(len(sym.Str)), ObjOffset: sym.Offset}, true
	}
	return gl, info, ok
}

func RodataMemPtrForValue(fn *Func, v *Value, g *GlobalLayout) (gl *Global, info RodataMemFieldInfo, ok bool) {
	if g == nil {
		return gl, info, ok
	}
	if rg, r, fok := FoldedOnceValueResultForValue(fn, v, g); fok && r.Kind == FoldedOnceValuePtr && !r.IsNil {
		return rg, r.Mem, true
	}
	if rg, sym, sok := lookupFrozen(fn, v, g, FrozenMemPtr, true); sok {
		return rg, RodataMemFieldInfo{Type: sym.ElemType, Offset: sym.Offset, Size: sym.Size, Raw: sym.Raw}, true
	}
	return gl, info, ok
}

func FoldedOnceValueCallForInst(fn *Func, inst *Inst, g *GlobalLayout) (gl *Global, info FoldedOnceValueInfo, ok bool) {
	if fn == nil || inst == nil || inst.Operation != OpCall || inst.Call == nil || g == nil {
		return gl, info, ok
	}
	c := inst.Call
	if c.IsInvoke || c.Builtin != "" || c.StaticCallee != nil || c.StaticExt != nil || len(c.Args) != 0 {
		return gl, info, ok
	}
	if rg, fi, fok := lookupDeref(fn, fn.Value(c.Value), g.FoldedOnceValuesIR); fok && len(fi.Results) > 0 {
		return rg, fi, true
	}
	return gl, info, ok
}

func FoldedOnceValueResultForValue(fn *Func, v *Value, g *GlobalLayout) (gl *Global, res FoldedOnceValueResult, ok bool) {
	if fn == nil || v == nil || v.Def == nil || g == nil {
		return gl, res, ok
	}
	switch v.Def.Operation {
	case OpCall:
		if rg, info, cok := FoldedOnceValueCallForInst(fn, v.Def, g); cok && len(info.Results) == 1 {
			return rg, info.Results[0], true
		}
	case OpExtract:
		if len(v.Def.Args) == 1 && v.Def.FieldIdx >= 0 {
			if tup := fn.Value(v.Def.Args[0]); tup != nil && tup.Def != nil {
				if rg, info, cok := FoldedOnceValueCallForInst(fn, tup.Def, g); cok && v.Def.FieldIdx < len(info.Results) {
					return rg, info.Results[v.Def.FieldIdx], true
				}
			}
		}
	}
	return gl, res, ok
}

func FoldedOnceValuePtrAddressForValue(fn *Func, addr *Value, g *GlobalLayout) (gl *Global, mem RodataMemFieldInfo, ok bool) {
	if fn == nil || addr == nil || g == nil || len(g.FoldedOnceValuesIR) == 0 {
		return gl, mem, ok
	}
	for cur, i := addr, 0; i < 16 && cur != nil && cur.Def != nil; i++ {
		if rg, r, fok := FoldedOnceValueResultForValue(fn, cur, g); fok {
			if r.Kind == FoldedOnceValuePtr && !r.IsNil {
				return rg, r.Mem, true
			}
			return gl, mem, ok
		}
		switch {
		case isDef(cur, OpFieldAddr, 1) || isDef(cur, OpIndexAddr, 2):
			cur = fn.Value(cur.Def.Args[0])
		case isDef(cur, OpConvert, 1) || isDef(cur, OpChangeType, 1):
			src := fn.Value(cur.Def.Args[0])
			if src == nil || (!PreservesMemoryRepresentation(src.Type, cur.Type) && !IsUnsafePointerConversion(src.Type, cur.Type)) {
				return gl, mem, ok
			}
			cur = src
		default:
			return gl, mem, ok
		}
	}
	return gl, mem, ok
}

func HydratedFuncGlobalForValue(fn *Func, v *Value, g *GlobalLayout) (gl *Global, expr ast.Expr, ok bool) {
	if g != nil {
		return lookupDirectOrDeref(fn, v, g.HydratedFuncGlobalsIR)
	}
	return gl, expr, ok
}

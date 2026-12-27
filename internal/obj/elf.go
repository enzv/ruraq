// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package obj

import (
	"bytes"
	"cmp"
	"debug/elf"
	"encoding/binary"
	"go/types"
	"io"
	stdmaps "maps"
	"math"
	"slices"
	"strings"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/asm"
	"github.com/cilium/ebpf/btf"

	"ruraq.dev/internal/diag"
)

func errf(format string, args ...any) error { return diag.Errorf(format, args...) }

func wrap(msg string, err error) error { return diag.Wrap(msg, err) }

const (
	ELFHeaderSize        = 64
	ELFSectionSize       = 64
	ELFSymbolSize        = 24
	ELFRelSize           = 16
	BPFRel64_32          = 10
	BPFRel64_64          = 1
	BPFRel64Abs64        = 2
	StructOpsLinkSection = ".struct_ops.link"
	StructOpsMapName     = "ruraq_ops"
	MaxRodataBlobBytes   = 256 * 1024
)

type DataVariable struct {
	Name, TypeName string
	Offset, Size   uint32
	Type           btf.Type
}

type DataSection struct {
	Name             string
	Data             []byte
	Size, Align      uint64
	Writable, NoBits bool
	Variables        []DataVariable
}

type rodataKey struct {
	align uint8
	bytes string
}

type RodataBuilder struct {
	buf   []byte
	align uint64
	offs  map[rodataKey]uint32
	vars  []DataVariable
}

func NewRodataBuilder(ex *DataSection) *RodataBuilder {
	b := &RodataBuilder{align: 1, offs: map[rodataKey]uint32{}}
	if ex != nil && len(ex.Data) > 0 {
		b.buf, b.align, b.vars = append([]byte(nil), ex.Data...), max(1, ex.Align), append([]DataVariable(nil), ex.Variables...)
	}
	return b
}

func (b *RodataBuilder) Intern(align uint8, raw []byte) (uint32, error) {
	align = max(1, align)
	if len(raw) == 0 {
		raw = []byte{0}
	}
	k := rodataKey{align, string(raw)}
	if o, ok := b.offs[k]; ok {
		return o, nil
	}
	b.buf = AlignBytes(b.buf, uint64(align))
	if uint64(len(b.buf))+uint64(len(raw)) > math.MaxUint32 {
		return 0, errf(".rodata exceeds 32-bit limit")
	}
	o := uint32(len(b.buf))
	b.buf, b.align, b.offs[k] = append(b.buf, raw...), max(b.align, uint64(align)), o
	return o, nil
}

func (b *RodataBuilder) Section() (DataSection, bool) {
	if b == nil || len(b.buf) == 0 {
		return DataSection{}, false
	}
	return DataSection{Name: ".rodata", Data: b.buf, Size: uint64(len(b.buf)), Align: b.align, Variables: b.vars}, true
}

func NormalizeDataSection(s DataSection) DataSection {
	if s.Size == 0 {
		s.Size = uint64(len(s.Data))
	}
	s.Align = max(1, s.Align)
	if strings.HasPrefix(s.Name, ".rodata") {
		s.Writable = false
	} else if strings.HasPrefix(s.Name, ".bss") {
		s.Writable = true
	}
	return s
}

func BuildDataSectionBTF(secs []DataSection) ([]btf.Type, error) {
	var out []btf.Type
	for _, s := range secs {
		if len(s.Variables) == 0 {
			continue
		}
		if SectionSize(s) > math.MaxUint32 {
			return nil, errf("data section %s exceeds BTF limit", s.Name)
		}
		vars := make([]btf.VarSecinfo, len(s.Variables))
		for i, v := range s.Variables {
			if v.Type == nil {
				return nil, errf("data var %q missing BTF type", v.Name)
			}
			vars[i] = btf.VarSecinfo{Type: &btf.Var{Name: v.Name, Type: v.Type, Linkage: btf.GlobalVar}, Offset: v.Offset, Size: v.Size}
		}
		out = append(out, &btf.Datasec{Name: s.Name, Size: uint32(SectionSize(s)), Vars: vars})
	}
	return out, nil
}

func ValidDataSectionName(n string) bool {
	return n == ".data" || n == ".data.rel.ro" || n == ".bss" ||
		n == ".percpu.data" || n == ".percpu.bss" || n == ".arena.data" ||
		strings.HasPrefix(n, ".rodata") || strings.HasPrefix(n, ".bss.")
}

func SectionSize(s DataSection) uint64 {
	if s.Size != 0 {
		return s.Size
	}
	return uint64(len(s.Data))
}

func badDataSec(s DataSection) bool {
	sz := SectionSize(s)
	return sz == 0 || (s.NoBits && len(s.Data) != 0) || (!s.NoBits && uint64(len(s.Data)) != sz)
}

func RodataScalarElementSize(typ types.Type) (uint8, bool) {
	if b, ok := unGo(typ).Underlying().(*types.Basic); ok && b.Kind() != types.Bool {
		if s, ok := btfBasicInts[b.Kind()]; ok {
			return uint8(s.sz), true
		}
	}
	return 0, false
}

func SerializeRodataScalarArray(elemType types.Type, vals []int64, bo binary.ByteOrder) ([]byte, uint8, bool) {
	sz, ok := RodataScalarElementSize(elemType)
	if !ok {
		return nil, 0, false
	}
	if bo == nil {
		bo = binary.LittleEndian
	}
	out := make([]byte, len(vals)*int(sz))
	for i, v := range vals {
		o := i * int(sz)
		switch sz {
		case 1:
			out[o] = byte(v)
		case 2:
			bo.PutUint16(out[o:], uint16(v))
		case 4:
			bo.PutUint32(out[o:], uint32(v))
		case 8:
			bo.PutUint64(out[o:], uint64(v))
		}
	}
	return out, sz, true
}

type Section struct {
	Name              string
	Type              elf.SectionType
	Flags             elf.SectionFlag
	Data              []byte
	Size, Align       uint64
	EntrySize, Offset uint64
	Link, Info        uint32
}

type Function struct {
	Name, Symbol string
	Section      string
	Value        uint64
	Code         []byte
	Instructions asm.Instructions
	Source       SourceLocation
	Global       bool
}

type KsymVar struct {
	Name string
	Type btf.Type
	Weak bool
}

type Program struct {
	Program         *ebpf.ProgramSpec
	HasContract     bool
	StructOpsTable  string
	FunctionSymbols []string
	DataSections    []DataSection
	IncludeBTF      bool
	CORERelocations []CORERelocation
	BTFTypes        []btf.Type
	BTFSources      map[string]SourceLocation
	StructOps       *btf.Struct
	SlogSites       []SlogSite
	KsymVars        []KsymVar
}

type Relocation struct {
	Offset              uint64
	SymbolIndex, TypeID uint32
}

type MapSymbol struct {
	Name         string
	Offset, Size uint64
}

type opsTable struct {
	name      string
	st        *btf.Struct
	off       uint32
	callbacks []string
}

func GPLCompatibleLicense(lic string) bool {
	switch lic {
	case "GPL", "GPL v2", "GPL and additional rights", "Dual BSD/GPL", "Dual MIT/GPL", "Dual MPL/GPL":
		return true
	}
	return false
}

func validateLicense(p *ebpf.ProgramSpec, relos []CORERelocation) error {
	if GPLCompatibleLicense(p.License) {
		return nil
	}
	if p.Type == ebpf.LSM {
		return diag.WrapCode(diag.CodeCapability, errf("ruraq: LSM programs require a GPL-compatible BPF object license"))
	}
	if p.Type == ebpf.StructOps {
		return diag.WrapCode(diag.CodeCapability, errf("ruraq: struct_ops requires a GPL-compatible BPF object license"))
	}
	for _, r := range relos {
		if r.TargetType == NetfilterPacketProjection.Root {
			return diag.WrapCode(diag.CodeCapability, errf("Netfilter kernel packet reads require a GPL-compatible BPF object license"))
		}
	}
	for _, ins := range p.Instructions {
		if ins.IsKfuncCall() {
			return diag.WrapCode(diag.CodeCapability, errf("%s requires a GPL-compatible BPF object license", ins.Reference()))
		}
		if ins.IsBuiltinCall() {
			switch h := asm.BuiltinFunc(ins.Constant); h {
			case asm.FnGetCurrentTaskBtf, asm.FnTaskPtRegs, asm.FnTracePrintk, asm.FnTimerInit,
				asm.FnTimerSetCallback, asm.FnTimerStart, asm.FnProbeReadKernel, asm.FnProbeReadUser,
				asm.FnTaskStorageGet, asm.FnTaskStorageDelete:
				return errf("%s requires a GPL-compatible BPF object license", h)
			}
		}
	}
	return nil
}

func collectSlogSites(progs []Program) ([]SlogSite, error) {
	byID := map[uint16]SlogSite{}
	var sites []SlogSite
	for _, p := range progs {
		for _, s := range p.SlogSites {
			if !p.HasContract || p.Program == nil {
				break
			}
			if prev, ok := byID[s.ID]; ok {
				if !EqualSlogSite(prev, s) {
					return nil, errf("duplicate slog ID %d", s.ID)
				}
				continue
			}
			byID[s.ID], sites = s, append(sites, s)
		}
	}
	slices.SortFunc(sites, func(a, b SlogSite) int { return cmp.Compare(a.ID, b.ID) })
	return sites, nil
}

func buildOpsTables(progs []Program, objMaps map[string]*ebpf.MapSpec) ([]opsTable, *btf.Datasec, error) {
	blds := map[string]*opsTable{}
	for _, p := range progs {
		if p.Program == nil || p.Program.Type != ebpf.StructOps {
			continue
		}
		if p.StructOps == nil || len(p.StructOps.Members) != 1 {
			return nil, nil, errf("struct_ops requires callback")
		}
		tbl := p.StructOpsTable
		if tbl == "" {
			tbl = StructOpsMapName
		}
		b := blds[tbl]
		if b == nil {
			if _, dup := objMaps[tbl]; dup {
				return nil, nil, errf("map %q reserved by struct_ops", tbl)
			}
			b = &opsTable{name: tbl, st: kpS(p.StructOps.Name, 0)}
			blds[tbl] = b
		}
		if b.st.Name != p.StructOps.Name {
			return nil, nil, errf("struct_ops %q conflicting types", tbl)
		}
		m := p.StructOps.Members[0]
		m.Offset = btf.Bits(len(b.st.Members) * 64)
		b.st.Members, b.callbacks = append(b.st.Members, m), append(b.callbacks, p.Program.Name)
	}
	if len(blds) == 0 {
		return nil, nil, nil
	}
	var tables []opsTable
	var vars []btf.VarSecinfo
	var off uint32
	for _, n := range sortedKeys(blds) {
		b := blds[n]
		sz := uint32(len(b.st.Members) * 8)
		b.st.Size, b.off = sz, off
		tables = append(tables, *b)
		vars = append(vars, btf.VarSecinfo{Type: &btf.Var{Name: b.name, Type: b.st, Linkage: btf.GlobalVar}, Offset: off, Size: sz})
		off += sz
	}
	return tables, &btf.Datasec{Name: StructOpsLinkSection, Size: off, Vars: vars}, nil
}

func mergeDataSecs(progs []Program) ([]DataSection, error) {
	merged := map[string]DataSection{}
	for _, p := range progs {
		for _, s := range p.DataSections {
			s = NormalizeDataSection(s)
			if !ValidDataSectionName(s.Name) || badDataSec(s) {
				return nil, errf("invalid data section %q", s.Name)
			}
			if prev, ok := merged[s.Name]; ok {
				if SectionSize(prev) != SectionSize(s) || prev.Writable != s.Writable || prev.NoBits != s.NoBits || prev.Align != s.Align || !bytes.Equal(prev.Data, s.Data) ||
					!slices.EqualFunc(prev.Variables, s.Variables, func(a, b DataVariable) bool {
						return a.Name == b.Name && a.Offset == b.Offset && a.Size == b.Size && a.TypeName == b.TypeName
					}) {
					return nil, errf("conflicting data section %q", s.Name)
				}
				continue
			}
			s.Data = append([]byte(nil), s.Data...)
			merged[s.Name] = s
		}
	}
	out := make([]DataSection, 0, len(merged))
	for _, n := range sortedKeys(merged) {
		out = append(out, merged[n])
	}
	return out, nil
}

func normDataMaps(maps map[string]*ebpf.MapSpec, descs map[string]MapDescriptor, secs []DataSection) (map[string]*ebpf.MapSpec, map[string]MapDescriptor, error) {
	rm, rd := make(map[string]*ebpf.MapSpec, len(maps)), stdmaps.Clone(descs)
	for k, v := range maps {
		rm[k] = v.Copy()
	}
	if len(rm) != len(rd) {
		return nil, nil, errf("map specs/metadata mismatch")
	}
	for _, s := range secs {
		sp, d := rm[s.Name], rd[s.Name]
		if badDataSec(s) || sp == nil || !d.DataSection || SectionSize(s) > math.MaxUint32 {
			return nil, nil, errf("invalid map metadata %s", s.Name)
		}
		sp.ValueSize, sp.MaxEntries, sp.Contents = uint32(SectionSize(s)), 1, nil
		if !s.NoBits {
			sp.Contents = []ebpf.MapKV{{Key: uint32(0), Value: s.Data}}
		}
		if strings.HasPrefix(s.Name, ".rodata") {
			sp.Flags |= 1 << 7
		} else {
			sp.Flags &^= 1 << 7
		}
		if len(s.Variables) > 0 {
			sp.Flags |= 1 << 10
		} else {
			sp.Flags &^= 1 << 10
		}
		d.MaxEntries = 1
		rd[s.Name] = d
	}
	return rm, rd, nil
}

// WriteELFObject delegates single-program ELF emission to WriteELFPrograms.
func WriteELFObject(p *ebpf.ProgramSpec, hc bool, opsTbl string, fnSyms []string, maps map[string]*ebpf.MapSpec, descs map[string]MapDescriptor, ds []DataSection, bo binary.ByteOrder, btfOn bool, relos []CORERelocation, btfTypes []btf.Type, srcs map[string]SourceLocation, srcPkg string, ops *btf.Struct, slogs ...[]SlogSite) ([]byte, error) {
	var ss []SlogSite
	if len(slogs) != 0 {
		ss = slogs[0]
	}
	return WriteELFPrograms([]Program{{p, hc, opsTbl, fnSyms, ds, btfOn, relos, btfTypes, srcs, ops, ss, nil}}, maps, descs, bo, btfOn, srcPkg)
}

// WriteELFPrograms writes a Cilium- and libbpf-compatible ELF64 BPF object.
func WriteELFPrograms(progs []Program, maps map[string]*ebpf.MapSpec, mapDescs map[string]MapDescriptor, bo binary.ByteOrder, includeBTF bool, srcPkg string) ([]byte, error) {
	if len(progs) == 0 || progs[0].Program == nil || len(maps) != len(mapDescs) {
		return nil, errf("ruraq: empty program or map metadata mismatch")
	}
	lic := progs[0].Program.License
	if strings.ContainsRune(lic, '\x00') {
		return nil, errf("ruraq: license contains NUL")
	}
	dataSecs, err := mergeDataSecs(progs)
	if err != nil {
		return nil, err
	}
	objMaps, objDescs, err := normDataMaps(maps, mapDescs, dataSecs)
	if err != nil {
		return nil, err
	}
	opsTables, opsDS, err := buildOpsTables(progs, objMaps)
	if err != nil {
		return nil, err
	}
	var allBTF []btf.Type
	if opsDS != nil {
		allBTF, includeBTF = append(allBTF, opsDS), true
	}
	if dataBTF, err := BuildDataSectionBTF(dataSecs); err != nil {
		return nil, err
	} else if len(dataBTF) != 0 {
		allBTF, includeBTF = append(allBTF, dataBTF...), true
	}

	var fns []Function
	var progSecs []string
	var allRelos []CORERelocation
	progNames, kfSet := map[string]bool{}, map[string]bool{}
	for _, it := range progs {
		p := it.Program
		if p == nil || len(p.Instructions) == 0 || p.License != lic {
			return nil, errf("ruraq: empty program or mismatched license")
		}
		if err := validateLicense(p, it.CORERelocations); err != nil {
			return nil, err
		}
		isLib := p.SectionName == ".text" && !it.HasContract
		if p.SectionName == "" || (p.SectionName == ".text" && it.HasContract) || len(it.FunctionSymbols) == 0 {
			return nil, errf("ruraq: invalid section or entry symbol")
		}
		entry := p.Name
		if isLib && entry == "" {
			entry = it.FunctionSymbols[0]
		}
		if entry == "" || strings.ContainsRune(entry, '\x00') || progNames[entry] {
			return nil, errf("ruraq: invalid or duplicate program %q", entry)
		}
		progNames[entry] = true
		if !isLib && !slices.Contains(progSecs, p.SectionName) {
			progSecs = append(progSecs, p.SectionName)
		}
		part, err := splitFuncs(p.Instructions, it.FunctionSymbols, entry, it.BTFSources)
		if err != nil {
			return nil, err
		}
		for i := range part {
			part[i].Section = ".text"
			if i == 0 {
				part[i].Section, part[i].Global = p.SectionName, !isLib
			}
		}
		for _, n := range ReferencedKfuncNames(p.Instructions) {
			kfSet[n] = true
		}
		fns, allRelos, allBTF, includeBTF = append(fns, part...), append(allRelos, it.CORERelocations...), append(allBTF, it.BTFTypes...), includeBTF || it.IncludeBTF
	}

	btfFns := map[string]*btf.Func{}
	for _, t := range allBTF {
		if fn, ok := t.(*btf.Func); ok && fn.Name != "" {
			btfFns[fn.Name] = fn
		}
	}
	secOff, seenSyms := map[string]uint64{}, map[string]bool{}
	for i := range fns {
		fn := &fns[i]
		if seenSyms[fn.Symbol] {
			return nil, errf("duplicate symbol %q", fn.Symbol)
		}
		if !fn.Global {
			for _, f := range [3]*btf.Func{btf.FuncMetadata(&fn.Instructions[0]), btfFns[fn.Name], btfFns[fn.Symbol]} {
				if f != nil && f.Linkage != btf.ExternFunc {
					fn.Global = f.Linkage == btf.GlobalFunc
					break
				}
			}
		}
		seenSyms[fn.Symbol], fn.Value = true, secOff[fn.Section]
		secOff[fn.Section] += fn.Instructions.Size()
	}

	mapData, mapSyms, err := EncodeMapDefinitions(objDescs, srcPkg)
	if err != nil {
		return nil, wrap("encode maps", err)
	}
	kfuncs := sortedKeys(kfSet)

	// Plan .symtab: STB_LOCAL (< shInfo) then STB_GLOBAL (>= shInfo).
	type symEnt struct {
		name, dup, sec string
		info           byte
		val, sz        uint64
	}
	syms, shInfo := []symEnt{{}}, uint32(0)
	addSym := func(name, dup, sec string, typ elf.SymType, val, sz uint64) uint32 {
		bind := elf.STB_LOCAL
		if shInfo != 0 {
			bind = elf.STB_GLOBAL
		}
		syms = append(syms, symEnt{name, dup, sec, elf.ST_INFO(bind, typ), val, sz})
		return uint32(len(syms) - 1)
	}
	dSyms, cSyms, fnByName, mSyms, kSyms := map[string]uint32{}, map[string]uint32{}, map[string]uint32{}, map[string]uint32{}, map[string]uint32{}
	fnSymIdx, targets := make([]uint32, len(fns)), make(map[string]fnTarget, len(fns))
	for _, s := range dataSecs {
		dSyms[s.Name] = addSym("", "", s.Name, elf.STT_SECTION, 0, 0)
	}
	for _, fn := range fns {
		if !fn.Global && cSyms[fn.Section] == 0 {
			cSyms[fn.Section] = addSym("", "", fn.Section, elf.STT_SECTION, 0, 0)
		}
	}
	for i, fn := range fns {
		if !fn.Global {
			idx := addSym(fn.Name, "object", fn.Section, elf.STT_FUNC, fn.Value, fn.Instructions.Size())
			fnSymIdx[i], fnByName[fn.Name], targets[fn.Symbol] = idx, idx, fnTarget{cSyms[fn.Section], fn.Value, true}
		}
	}
	shInfo = uint32(len(syms))
	for _, s := range dataSecs {
		for _, v := range s.Variables {
			addSym(v.Name, "data variable", s.Name, elf.STT_OBJECT, uint64(v.Offset), uint64(v.Size))
		}
	}
	for i, fn := range fns {
		if fn.Global {
			idx := addSym(fn.Name, "object", fn.Section, elf.STT_FUNC, fn.Value, fn.Instructions.Size())
			fnSymIdx[i], fnByName[fn.Name], targets[fn.Symbol] = idx, idx, fnTarget{idx, fn.Value, false}
		}
	}
	for _, ms := range mapSyms {
		mSyms[ms.Name] = addSym(ms.Name, "object", ".maps", elf.STT_OBJECT, ms.Offset, ms.Size)
	}
	for _, n := range kfuncs {
		kSyms[n] = addSym(n, "", "", elf.STT_NOTYPE, 0, 0)
	}
	var ksymVars []KsymVar
	ksymVarSeen := map[string]bool{}
	ksymVarSyms := map[string]uint32{}
	for _, pr := range progs {
		for _, kv := range pr.KsymVars {
			if ksymVarSeen[kv.Name] {
				continue
			}
			ksymVarSeen[kv.Name] = true
			ksymVars = append(ksymVars, kv)
			bind := elf.STB_GLOBAL
			if kv.Weak {
				bind = elf.STB_WEAK
			}
			syms = append(syms, symEnt{kv.Name, "", "", elf.ST_INFO(bind, elf.STT_NOTYPE), 0, 0})
			ksymVarSyms[kv.Name] = uint32(len(syms) - 1)
		}
	}
	for _, tbl := range opsTables {
		addSym(tbl.name, "struct_ops", StructOpsLinkSection, elf.STT_OBJECT, uint64(tbl.off), uint64(tbl.st.Size))
	}

	if len(allRelos) != 0 && !includeBTF {
		return nil, errf("CO-RE relocations require BTF")
	}
	var btfData, extData []byte
	localIDs := map[string]uint32{}
	if includeBTF {
		if btfData, extData, localIDs, err = BuildBTFObjectSections(fns, allRelos, allBTF, kfuncs, objDescs, bo, srcPkg, ksymVars); err != nil {
			return nil, wrap("generate BTF", err)
		}
	}
	if err := patchLocalTypeIDs(fns, allRelos, localIDs); err != nil {
		return nil, err
	}

	entrySym := ""
	if fns[0].Section != ".text" {
		entrySym = fns[0].Symbol
	}
	secCode, secRels := map[string][]byte{}, map[string][]Relocation{}
	for i := range fns {
		fn := &fns[i]
		var rels []Relocation
		if fn.Code, rels, err = marshalFunc(*fn, targets, mSyms, dSyms, kSyms, ksymVarSyms, entrySym, fn.Value, bo); err != nil {
			return nil, wrap("encode "+fn.Name, err)
		}
		syms[fnSymIdx[i]].sz = uint64(len(fn.Code))
		secCode[fn.Section], secRels[fn.Section] = append(secCode[fn.Section], fn.Code...), append(secRels[fn.Section], rels...)
	}

	secs, secIdx := []Section{{}}, map[string]uint16{}
	addSec := func(s Section) uint16 {
		idx := uint16(len(secs))
		secs = append(secs, s)
		secIdx[s.Name] = idx
		return idx
	}
	addS := func(n string, t elf.SectionType, f elf.SectionFlag, d []byte, al uint64) uint16 {
		return addSec(Section{Name: n, Type: t, Flags: f, Data: d, Align: al})
	}
	addS("license", elf.SHT_PROGBITS, elf.SHF_ALLOC, append([]byte(lic), 0), 1)
	for _, n := range progSecs {
		addS(n, elf.SHT_PROGBITS, elf.SHF_ALLOC|elf.SHF_EXECINSTR, secCode[n], 8)
	}
	if tc := secCode[".text"]; len(tc) != 0 {
		addS(".text", elf.SHT_PROGBITS, elf.SHF_ALLOC|elf.SHF_EXECINSTR, tc, 8)
	}
	for _, ds := range dataSecs {
		typ, fl := elf.SHT_PROGBITS, elf.SHF_ALLOC
		if ds.Writable {
			fl |= elf.SHF_WRITE
		}
		if ds.NoBits {
			typ = elf.SHT_NOBITS
		}
		addSec(Section{Name: ds.Name, Type: typ, Flags: fl, Data: ds.Data, Size: SectionSize(ds), Align: max(1, ds.Align)})
	}
	if len(mapSyms) != 0 {
		addS(".maps", elf.SHT_PROGBITS, elf.SHF_ALLOC|elf.SHF_WRITE, mapData, 8)
	}
	relocSecs := append(append([]string(nil), progSecs...), ".text")
	if len(opsTables) != 0 {
		var totalSz uint32
		var tblRels []Relocation
		for _, tbl := range opsTables {
			totalSz = max(totalSz, tbl.off+tbl.st.Size)
			for i, cb := range tbl.callbacks {
				idx, ok := fnByName[cb]
				if !ok {
					return nil, errf("struct_ops callback %q missing", cb)
				}
				tblRels = append(tblRels, Relocation{uint64(tbl.off) + uint64(i*8), idx, BPFRel64Abs64})
			}
		}
		addS(StructOpsLinkSection, elf.SHT_PROGBITS, elf.SHF_ALLOC|elf.SHF_WRITE, make([]byte, totalSz), 8)
		secRels[StructOpsLinkSection], relocSecs = tblRels, append(relocSecs, StructOpsLinkSection)
	}
	relSecIdx := map[string]uint32{}
	for _, n := range relocSecs {
		if len(secRels[n]) != 0 {
			relSecIdx[n] = uint32(addSec(Section{Name: ".rel" + n, Type: elf.SHT_REL, Data: EncodeRelocations(secRels[n], bo), Align: 8, EntrySize: ELFRelSize}))
		}
	}
	if includeBTF {
		addS(".BTF", elf.SHT_PROGBITS, 0, btfData, 4)
		addS(".BTF.ext", elf.SHT_PROGBITS, 0, extData, 4)
	}

	strTab, strOff, symTab := []byte{0}, map[string]uint32{}, make([]byte, len(syms)*ELFSymbolSize)
	for i, e := range syms[1:] {
		var off uint32
		if e.name != "" {
			if prev, ok := strOff[e.name]; ok {
				if e.dup != "" {
					return nil, errf("duplicate %s symbol %q", e.dup, e.name)
				}
				off = prev
			} else {
				off = uint32(len(strTab))
				strOff[e.name], strTab = off, append(append(strTab, e.name...), 0)
			}
		}
		var shndx uint16
		if e.sec != "" {
			if shndx = secIdx[e.sec]; shndx == 0 {
				return nil, errf("symbol %q missing section %q", e.name, e.sec)
			}
		}
		s := symTab[(i+1)*ELFSymbolSize:]
		bo.PutUint32(s[0:], off)
		s[4] = e.info
		bo.PutUint16(s[6:], shndx)
		bo.PutUint64(s[8:], e.val)
		bo.PutUint64(s[16:], e.sz)
	}
	strtabIdx := uint32(addS(".strtab", elf.SHT_STRTAB, 0, strTab, 1))
	symtabIdx := uint32(addSec(Section{Name: ".symtab", Type: elf.SHT_SYMTAB, Data: symTab, Align: 8, Link: strtabIdx, Info: shInfo, EntrySize: ELFSymbolSize}))
	for n, rIdx := range relSecIdx {
		secs[rIdx].Link, secs[rIdx].Info = symtabIdx, uint32(secIdx[n])
	}
	if sites, err := collectSlogSites(progs); err != nil {
		return nil, err
	} else if len(sites) > 0 {
		note, err := EncodeSlogNote(sites, bo)
		if err != nil {
			return nil, err
		}
		addS(SlogNoteSection, elf.SHT_NOTE, 0, note, 4)
	}

	shstrIdx := addS(".shstrtab", elf.SHT_STRTAB, 0, nil, 1)
	shstr, shNameOff, file := []byte{0}, make([]uint32, len(secs)), make([]byte, ELFHeaderSize)
	for i := 1; i < len(secs); i++ {
		shNameOff[i], shstr = uint32(len(shstr)), append(append(shstr, secs[i].Name...), 0)
		if i == int(shstrIdx) {
			secs[i].Data = shstr
		}
		file = AlignBytes(file, secs[i].Align)
		secs[i].Offset = uint64(len(file))
		if secs[i].Type != elf.SHT_NOBITS {
			file = append(file, secs[i].Data...)
		}
	}
	file = AlignBytes(file, 8)
	shoff := uint64(len(file))
	for i := range secs {
		file = AppendSectionHeader(file, secs[i], shNameOff[i], bo)
	}
	WriteELFHeader(file[:ELFHeaderSize], shoff, uint16(len(secs)), shstrIdx, bo)
	if err := ValidateELFReader(bytes.NewReader(file)); err != nil {
		return nil, err
	}

	wantProgs, wantMaps, refd := map[string]*ebpf.ProgramSpec{}, map[string]*ebpf.MapSpec{}, map[uint32]bool{}
	for _, it := range progs {
		if it.Program.SectionName != ".text" {
			wantProgs[it.Program.Name] = it.Program
		}
	}
	for _, list := range secRels {
		for _, r := range list {
			refd[r.SymbolIndex] = true
		}
	}
	for n, sp := range objMaps {
		if !objDescs[n].DataSection {
			wantMaps[n] = sp
		}
	}
	for _, s := range dataSecs {
		if len(s.Variables) != 0 || refd[dSyms[s.Name]] {
			wantMaps[s.Name] = objMaps[s.Name]
		}
	}
	for _, tbl := range opsTables {
		wantMaps[tbl.name] = &ebpf.MapSpec{Type: ebpf.StructOpsMap, KeySize: 4, ValueSize: tbl.st.Size, MaxEntries: 1, Flags: BPFFlagLink}
	}
	if err := validateCilium(file, wantProgs, wantMaps); err != nil {
		return nil, err
	}
	return file, nil
}

func patchLocalTypeIDs(fns []Function, relos []CORERelocation, localIDs map[string]uint32) error {
	for _, r := range relos {
		if !r.UsesTypeIDImmediate() {
			continue
		}
		id := localIDs[r.Symbol]
		if id == 0 {
			return errf("local type-ID %q missing BTF ID", r.Symbol)
		}
		n := 0
		for i := range fns {
			for j := range fns[i].Instructions {
				if ins := &fns[i].Instructions[j]; ins.Symbol() == r.Symbol {
					if !ins.OpCode.IsDWordLoad() {
						return errf("local type-ID %q not 64-bit load", r.Symbol)
					}
					ins.Constant, n = int64(id), n+1
				}
			}
		}
		if n != 1 {
			return errf("local type-ID %q matched %d insns", r.Symbol, n)
		}
	}
	return nil
}

func ReferencedKfuncNames(insns asm.Instructions) []string {
	set := map[string]bool{}
	for _, ins := range insns {
		if ins.IsKfuncCall() && ins.Reference() != "" {
			set[ins.Reference()] = true
		}
	}
	return sortedKeys(set)
}

func splitFuncs(insns asm.Instructions, syms []string, entryName string, srcs map[string]SourceLocation) ([]Function, error) {
	known, startBy, endBy := map[string]bool{}, map[string]int{}, map[string]int{}
	for _, s := range syms {
		if s == "" || known[s] {
			return nil, errf("invalid/duplicate symbol %q", s)
		}
		known[s] = true
	}
	prev := ""
	for i, ins := range insns {
		if n := ins.Symbol(); known[n] {
			if _, dup := startBy[n]; dup {
				return nil, errf("duplicate symbol %q", n)
			}
			if prev != "" {
				endBy[prev] = i
			}
			startBy[n], prev = i, n
		}
	}
	if len(startBy) != len(syms) || startBy[syms[0]] != 0 {
		return nil, errf("invalid function symbol layout")
	}
	endBy[prev] = len(insns)
	fns := make([]Function, len(syms))
	for i, n := range syms {
		fns[i] = Function{Name: n, Symbol: n, Instructions: insns[startBy[n]:endBy[n]], Source: srcs[n]}
	}
	fns[0].Name = entryName
	return fns, nil
}

type fnTarget struct {
	sym   uint32
	val   uint64
	local bool
}

func MarshalObjectFunction(fn Function, fnIdx map[string]uint32, fnVal map[string]uint64, mapSyms, dataSyms, kfuncSyms map[string]uint32, entrySym string, secOff uint64, bo binary.ByteOrder) ([]byte, []Relocation, error) {
	ts := make(map[string]fnTarget, len(fnIdx))
	for s, idx := range fnIdx {
		ts[s] = fnTarget{idx, fnVal[s], false}
	}
	return marshalFunc(fn, ts, mapSyms, dataSyms, kfuncSyms, nil, entrySym, secOff, bo)
}

func marshalFunc(fn Function, targets map[string]fnTarget, mapSyms, dataSyms, kfuncSyms, ksymVarSyms map[string]uint32, entrySym string, secOff uint64, bo binary.ByteOrder) ([]byte, []Relocation, error) {
	code := append(asm.Instructions(nil), fn.Instructions...)
	var rels []Relocation
	it := code.Iterate()
	for it.Next() {
		ins := *it.Ins
		if a := ins.OpCode.AtomicOp(); a != asm.InvalidAtomic && ins.Constant != 0x100 && ins.Constant != 0x110 {
			ins.Constant = int64(a >> 8)
			code[it.Index] = ins
		}
		if ins.Symbol() == fn.Symbol && fn.Name != fn.Symbol {
			ins = ins.WithSymbol(fn.Name)
			code[it.Index] = ins
		}
		ref := ins.Reference()
		if ref == "" {
			continue
		}
		var symIdx, typID uint32
		switch {
		case ins.IsKfuncCall():
			idx, ok := kfuncSyms[ref]
			if !ok {
				return nil, nil, errf("unknown kfunc %q", ref)
			}
			symIdx, typID = idx, BPFRel64_32
		case ins.IsFunctionReference() && ins.Src == asm.PseudoFunc:
			t, ok := targets[ref]
			if !ok {
				return nil, nil, errf("unknown callback %q", ref)
			}
			ins.Constant = 0
			if t.local {
				if t.val > math.MaxInt64 {
					return nil, nil, errf("callback %q overflow", ref)
				}
				ins.Constant = int64(t.val)
			}
			symIdx, typID = t.sym, BPFRel64_64
		case ins.OpCode.JumpOp() == asm.Call:
			t, ok := targets[ref]
			if !ok || (entrySym != "" && ref == entrySym) {
				return nil, nil, errf("invalid call %q", ref)
			}
			if t.local {
				if t.val%asm.InstructionSize != 0 || t.val/asm.InstructionSize > math.MaxInt32 {
					return nil, nil, errf("call %q overflow", ref)
				}
				ins.Constant = int64(t.val/asm.InstructionSize) - 1
			}
			symIdx, typID = t.sym, BPFRel64_32
		case ins.IsLoadFromMap():
			idx, ok := dataSyms[ref]
			if !ok {
				idx, ok = mapSyms[ref]
			}
			if !ok {
				return nil, nil, errf("unknown map %q", ref)
			}
			symIdx, typID = idx, BPFRel64_64
		case ins.OpCode.Class() == asm.LdClass && ins.OpCode.Mode() == asm.ImmMode:
			if idx, ok := ksymVarSyms[ref]; ok {
				symIdx, typID = idx, BPFRel64_64
			} else {
				continue
			}
		default:
			if ref == fn.Symbol && fn.Name != fn.Symbol {
				code[it.Index] = ins.WithReference(fn.Name)
			}
			continue
		}
		rels, code[it.Index] = append(rels, Relocation{secOff + it.Offset.Bytes(), symIdx, typID}), ins.WithReference("")
	}
	var buf bytes.Buffer
	if err := code.Marshal(&buf, bo); err != nil {
		return nil, nil, err
	}
	if buf.Len() == 0 || buf.Len()%8 != 0 {
		return nil, nil, errf("bad code size %d", buf.Len())
	}
	out := buf.Bytes()
	if err := RestoreArenaAddressSpaceCasts(code, out, bo); err != nil {
		return nil, nil, err
	}
	return out, rels, nil
}

func RestoreArenaAddressSpaceCasts(code asm.Instructions, enc []byte, bo binary.ByteOrder) error {
	it := code.Iterate()
	for it.Next() {
		ins := *it.Ins
		o := it.Offset.Bytes()
		if ins.OpCode.Class() == asm.StXClass && ins.OpCode.Mode() == asm.AtomicMode && (ins.Constant == 0x100 || ins.Constant == 0x110) {
			if o+asm.InstructionSize > uint64(len(enc)) {
				return errf("atomic acq/rel at %d exceeds stream", it.Index)
			}
			bo.PutUint32(enc[o+4:o+8], uint32(ins.Constant))
			continue
		}
		if ins.OpCode != asm.Mov.Reg(ins.Dst, ins.Dst).OpCode || ins.Dst != ins.Src || ins.Offset != 1 || ins.Constant != 1 {
			continue
		}
		if o+asm.InstructionSize > uint64(len(enc)) {
			return errf("arena cast at %d exceeds stream", it.Index)
		}
		bo.PutUint16(enc[o+2:], uint16(ins.Offset))
		bo.PutUint32(enc[o+4:], uint32(ins.Constant))
	}
	return nil
}

func EncodeRelocations(rels []Relocation, bo binary.ByteOrder) []byte {
	d := make([]byte, len(rels)*ELFRelSize)
	for i, r := range rels {
		o := i * ELFRelSize
		bo.PutUint64(d[o:], r.Offset)
		bo.PutUint64(d[o+8:], uint64(r.SymbolIndex)<<32|uint64(r.TypeID))
	}
	return d
}

func AlignBytes(d []byte, a uint64) []byte {
	if a <= 1 {
		return d
	}
	return append(d, make([]byte, (int(a)-len(d)%int(a))%int(a))...)
}

func AppendSectionHeader(d []byte, s Section, nameOff uint32, bo binary.ByteOrder) []byte {
	var h [ELFSectionSize]byte
	sz := s.Size
	if sz == 0 {
		sz = uint64(len(s.Data))
	}
	bo.PutUint32(h[0:], nameOff)
	bo.PutUint32(h[4:], uint32(s.Type))
	bo.PutUint64(h[8:], uint64(s.Flags))
	bo.PutUint64(h[24:], s.Offset)
	bo.PutUint64(h[32:], sz)
	bo.PutUint32(h[40:], s.Link)
	bo.PutUint32(h[44:], s.Info)
	bo.PutUint64(h[48:], s.Align)
	bo.PutUint64(h[56:], s.EntrySize)
	return append(d, h[:]...)
}

func WriteELFHeader(h []byte, shoff uint64, shnum, shstrndx uint16, bo binary.ByteOrder) {
	copy(h[:8], []byte{0x7f, 'E', 'L', 'F', byte(elf.ELFCLASS64), byte(elf.ELFDATA2LSB), byte(elf.EV_CURRENT), byte(elf.ELFOSABI_NONE)})
	bo.PutUint16(h[16:], uint16(elf.ET_REL))
	bo.PutUint16(h[18:], uint16(elf.EM_BPF))
	bo.PutUint32(h[20:], uint32(elf.EV_CURRENT))
	bo.PutUint64(h[40:], shoff)
	bo.PutUint16(h[52:], ELFHeaderSize)
	bo.PutUint16(h[58:], ELFSectionSize)
	bo.PutUint16(h[60:], shnum)
	bo.PutUint16(h[62:], shstrndx)
}

func ValidateELFReader(r io.ReaderAt) error {
	if _, err := elf.NewFile(r); err != nil {
		return wrap("invalid ELF", err)
	}
	return nil
}

func validateCilium(obj []byte, want map[string]*ebpf.ProgramSpec, wantMaps map[string]*ebpf.MapSpec) error {
	col, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(obj))
	if err != nil {
		return wrap("ELF unreadable by Cilium", err)
	}
	if len(col.Programs) != len(want) || len(col.Maps) != len(wantMaps) {
		return errf("ELF progs/maps count mismatch")
	}
	for n, e := range wantMaps {
		g := col.Maps[n]
		if g == nil || g.Type != e.Type || g.KeySize != e.KeySize || (g.ValueSize != e.ValueSize && (e.Type != ebpf.PerfEventArray || g.ValueSize != 0)) || g.MaxEntries != e.MaxEntries || (e.Type == ebpf.StructOpsMap && g.Flags != e.Flags) {
			return errf("ELF map %q mismatch", n)
		}
	}
	for n, e := range want {
		p := col.Programs[n]
		if p == nil || p.SectionName != e.SectionName || p.License != e.License {
			return errf("ELF program %q mismatch", n)
		}
		if p.Type != ebpf.UnspecifiedProgram && !isExtendedSectionName(e.SectionName) && (p.Type != e.Type || p.AttachTo != e.AttachTo || p.AttachType != e.AttachType || p.Flags != e.Flags) {
			return errf("ELF program %q mismatch", n)
		}
		syms, err := p.Instructions.SymbolOffsets()
		if err != nil {
			return wrap("duplicate symbols in "+n, err)
		}
		for _, ref := range p.Instructions.FunctionReferences() {
			if _, ok := syms[ref]; !ok {
				return errf("program %q unresolved %q", n, ref)
			}
		}
	}
	return nil
}

func isExtendedSectionName(section string) bool {
	for _, prefix := range []string{
		"uprobe.session/",
		"fentry.multi/",
		"fexit.multi/",
		"fsession.multi/",
		"tracepoint.s/",
	} {
		if strings.HasPrefix(section, prefix) {
			return true
		}
	}
	return false
}

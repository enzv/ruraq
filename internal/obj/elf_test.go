// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package obj

import (
	"bytes"
	"debug/elf"
	"encoding/binary"
	"go/types"
	"testing"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/asm"
	"github.com/cilium/ebpf/btf"
)

func TestRodataBuilderDeduplicationAndBudget(t *testing.T) {
	if MaxRodataBlobBytes != 256*1024 {
		t.Fatalf("MaxRodataBlobBytes = %d, want %d", MaxRodataBlobBytes, 256*1024)
	}

	b := NewRodataBuilder(nil)
	if _, ok := b.Section(); ok {
		t.Fatal("empty RodataBuilder returned a section")
	}

	off1, err := b.Intern(1, []byte("hello"))
	if err != nil {
		t.Fatalf("Intern(hello): %v", err)
	}
	if off1 != 0 {
		t.Fatalf("first offset = %d, want 0", off1)
	}

	// Duplicate with same alignment deduplicates to the original offset.
	offDup, err := b.Intern(1, []byte("hello"))
	if err != nil {
		t.Fatalf("Intern(hello dup): %v", err)
	}
	if offDup != off1 {
		t.Fatalf("duplicate offset = %d, want %d", offDup, off1)
	}

	// Aligned payload pads to 4-byte boundary.
	offAligned, err := b.Intern(4, []byte{1, 2, 3, 4})
	if err != nil {
		t.Fatalf("Intern(aligned): %v", err)
	}
	if offAligned != 8 {
		t.Fatalf("aligned offset = %d, want 8", offAligned)
	}

	// Same bytes with a different alignment are keyed separately.
	offDiffAlign, err := b.Intern(8, []byte{1, 2, 3, 4})
	if err != nil {
		t.Fatalf("Intern(diff align): %v", err)
	}
	if offDiffAlign != 16 {
		t.Fatalf("8-byte aligned offset = %d, want 16", offDiffAlign)
	}

	// Interning a blob of exactly MaxRodataBlobBytes succeeds and deduplicates.
	blob := bytes.Repeat([]byte{0xab}, MaxRodataBlobBytes)
	offBlob, err := b.Intern(8, blob)
	if err != nil {
		t.Fatalf("Intern(MaxRodataBlobBytes): %v", err)
	}
	offBlobDup, err := b.Intern(8, blob)
	if err != nil {
		t.Fatalf("Intern(MaxRodataBlobBytes dup): %v", err)
	}
	if offBlobDup != offBlob {
		t.Fatalf("duplicate max-budget blob offset = %d, want %d", offBlobDup, offBlob)
	}

	sec, ok := b.Section()
	if !ok {
		t.Fatal("non-empty RodataBuilder returned no section")
	}
	if sec.Name != ".rodata" || sec.Align != 8 || sec.Size != uint64(len(sec.Data)) {
		t.Fatalf("unexpected section metadata: %+v", sec)
	}
	if !bytes.Equal(sec.Data[offBlob:offBlob+uint32(MaxRodataBlobBytes)], blob) {
		t.Fatal("interned max-budget blob bytes do not match")
	}
}

func TestRodataScalarSerialization(t *testing.T) {
	raw, align, ok := SerializeRodataScalarArray(types.Typ[types.Uint32], []int64{1, 0x01020304}, binary.LittleEndian)
	if !ok {
		t.Fatal("SerializeRodataScalarArray(uint32) returned ok=false")
	}
	if align != 4 {
		t.Fatalf("align = %d, want 4", align)
	}
	want := []byte{1, 0, 0, 0, 4, 3, 2, 1}
	if !bytes.Equal(raw, want) {
		t.Fatalf("raw = %x, want %x", raw, want)
	}
	if _, _, ok := SerializeRodataScalarArray(types.Typ[types.String], nil, binary.LittleEndian); ok {
		t.Fatal("SerializeRodataScalarArray(string) unexpectedly succeeded")
	}
}

func TestEncodeAndParseSlogSitesRoundTrip(t *testing.T) {
	want := []SlogSite{
		{
			ID:         1,
			Level:      0,
			Message:    "packet received",
			File:       "filter.go",
			Line:       42,
			RecordSize: 16,
			Fields: []SlogField{
				{Key: "len", GroupPath: []string{"pkt"}, Kind: "uint32", Offset: 8, Size: 4},
			},
		},
		{
			ID:         2,
			Level:      4,
			Message:    "dropped",
			File:       "filter.go",
			Line:       55,
			RecordSize: 8,
		},
	}

	noteData, err := EncodeSlogNote(want, binary.LittleEndian)
	if err != nil {
		t.Fatalf("EncodeSlogNote: %v", err)
	}

	// Wrap the note in a minimal valid 64-bit little-endian BPF ELF.
	shstrtab := []byte("\x00" + SlogNoteSection + "\x00.shstrtab\x00")
	sections := []Section{
		{},
		{Name: SlogNoteSection, Type: elf.SHT_NOTE, Data: noteData, Align: 4},
		{Name: ".shstrtab", Type: elf.SHT_STRTAB, Data: shstrtab, Align: 1},
	}
	nameOffsets := []uint32{0, 1, uint32(1 + len(SlogNoteSection) + 1)}

	buf := make([]byte, ELFHeaderSize)
	for i := 1; i < len(sections); i++ {
		buf = AlignBytes(buf, sections[i].Align)
		sections[i].Offset = uint64(len(buf))
		buf = append(buf, sections[i].Data...)
	}
	buf = AlignBytes(buf, 8)
	shoff := uint64(len(buf))
	for i := range sections {
		buf = AppendSectionHeader(buf, sections[i], nameOffsets[i], binary.LittleEndian)
	}
	WriteELFHeader(buf[:ELFHeaderSize], shoff, uint16(len(sections)), 2, binary.LittleEndian)

	if err := ValidateELFReader(bytes.NewReader(buf)); err != nil {
		t.Fatalf("ValidateELFReader: %v", err)
	}

	got, err := ParseSlogSites(buf)
	if err != nil {
		t.Fatalf("ParseSlogSites: %v", err)
	}
	if len(got) != len(want) {
		t.Fatalf("ParseSlogSites returned %d sites, want %d", len(got), len(want))
	}
	for i := range want {
		if !EqualSlogSite(got[i], want[i]) {
			t.Fatalf("site[%d] mismatch:\n got: %+v\nwant: %+v", i, got[i], want[i])
		}
	}
}

func TestAlignBytes(t *testing.T) {
	if got := AlignBytes([]byte{1, 2, 3}, 1); len(got) != 3 {
		t.Fatalf("align 1 len = %d, want 3", len(got))
	}
	if got := AlignBytes([]byte{1, 2, 3}, 4); len(got) != 4 || got[3] != 0 {
		t.Fatalf("align 4 = %v, want [1 2 3 0]", got)
	}
	if got := AlignBytes([]byte{1, 2, 3, 4}, 4); len(got) != 4 {
		t.Fatalf("already aligned len = %d, want 4", len(got))
	}
	if got := AlignBytes([]byte{1}, 8); len(got) != 8 {
		t.Fatalf("align 8 len = %d, want 8", len(got))
	}
}

func TestEncodeRelocations(t *testing.T) {
	rels := []Relocation{
		{Offset: 0x10, SymbolIndex: 2, TypeID: BPFRel64_64},
		{Offset: 0x28, SymbolIndex: 5, TypeID: BPFRel64_32},
	}
	encoded := EncodeRelocations(rels, binary.LittleEndian)
	if len(encoded) != len(rels)*ELFRelSize {
		t.Fatalf("len(encoded) = %d, want %d", len(encoded), len(rels)*ELFRelSize)
	}
	for i, want := range rels {
		entry := encoded[i*ELFRelSize : (i+1)*ELFRelSize]
		gotOffset := binary.LittleEndian.Uint64(entry[0:8])
		gotInfo := binary.LittleEndian.Uint64(entry[8:16])
		gotSym := uint32(gotInfo >> 32)
		gotType := uint32(gotInfo & 0xffffffff)
		if gotOffset != want.Offset || gotSym != want.SymbolIndex || gotType != want.TypeID {
			t.Fatalf("rel[%d] = (off=%#x sym=%d type=%d), want (off=%#x sym=%d type=%d)",
				i, gotOffset, gotSym, gotType, want.Offset, want.SymbolIndex, want.TypeID)
		}
	}
}

func TestNormalizeDataSectionAndBuildDataSectionBTF(t *testing.T) {
	ro := NormalizeDataSection(DataSection{
		Name:     ".rodata",
		Data:     []byte{1, 2, 3, 4},
		Writable: true,
	})
	if ro.Writable || ro.Size != 4 || ro.Align != 1 {
		t.Fatalf("NormalizeDataSection(.rodata) = %+v", ro)
	}

	bss := NormalizeDataSection(DataSection{
		Name:   ".bss",
		Size:   8,
		NoBits: true,
	})
	if !bss.Writable || bss.Size != 8 || bss.Align != 1 {
		t.Fatalf("NormalizeDataSection(.bss) = %+v", bss)
	}

	u32 := &btf.Int{Name: "u32", Size: 4, Encoding: btf.Unsigned}
	sections := []DataSection{
		{
			Name: ".data",
			Data: []byte{1, 0, 0, 0},
			Variables: []DataVariable{
				{Name: "counter", Offset: 0, Size: 4, TypeName: "uint32", Type: u32},
			},
		},
		{
			Name: ".rodata",
			Data: []byte{0, 0, 0, 0},
		},
	}

	typesOut, err := BuildDataSectionBTF(sections)
	if err != nil {
		t.Fatalf("BuildDataSectionBTF: %v", err)
	}
	if len(typesOut) != 1 {
		t.Fatalf("len(BuildDataSectionBTF) = %d, want 1", len(typesOut))
	}
	ds, ok := typesOut[0].(*btf.Datasec)
	if !ok {
		t.Fatalf("expected *btf.Datasec, got %T", typesOut[0])
	}
	if ds.Name != ".data" || ds.Size != 4 || len(ds.Vars) != 1 {
		t.Fatalf("unexpected Datasec: %+v", ds)
	}
	v, ok := ds.Vars[0].Type.(*btf.Var)
	if !ok || v.Name != "counter" || ds.Vars[0].Offset != 0 || ds.Vars[0].Size != 4 {
		t.Fatalf("unexpected VarSecinfo: %+v", ds.Vars[0])
	}

	// Missing BTF type on a variable should fail.
	if _, err := BuildDataSectionBTF([]DataSection{{
		Name:      ".data",
		Data:      []byte{0, 0, 0, 0},
		Variables: []DataVariable{{Name: "broken", Size: 4}},
	}}); err == nil {
		t.Fatal("BuildDataSectionBTF with nil variable Type unexpectedly succeeded")
	}
}

func assertSymtabPartition(t *testing.T, object []byte) (*elf.File, uint32, map[string]struct {
	index uint32
	sym   elf.Symbol
},
) {
	t.Helper()
	file, err := elf.NewFile(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("elf.NewFile: %v", err)
	}
	t.Cleanup(func() { _ = file.Close() })

	symtab := file.Section(".symtab")
	if symtab == nil {
		t.Fatal("missing .symtab section")
	}
	shInfo := symtab.Info
	syms, err := file.Symbols()
	if err != nil {
		t.Fatalf("file.Symbols: %v", err)
	}
	if uint32(len(syms)+1) < shInfo {
		t.Fatalf(".symtab sh_info = %d exceeds symbol count %d", shInfo, len(syms)+1)
	}

	byName := make(map[string]struct {
		index uint32
		sym   elf.Symbol
	}, len(syms))
	for i, sym := range syms {
		elfIndex := uint32(i + 1) // file.Symbols omits slot 0 (STN_UNDEF).
		bind := elf.ST_BIND(sym.Info)
		if bind == elf.STB_LOCAL {
			if elfIndex >= shInfo {
				t.Errorf("local symbol %q (type=%v) at ELF index %d >= sh_info %d", sym.Name, elf.ST_TYPE(sym.Info), elfIndex, shInfo)
			}
		} else {
			if elfIndex < shInfo {
				t.Errorf("non-local symbol %q (bind=%v) at ELF index %d < sh_info %d", sym.Name, bind, elfIndex, shInfo)
			}
			if bind != elf.STB_GLOBAL {
				t.Errorf("symbol %q has bind %v, want STB_GLOBAL", sym.Name, bind)
			}
		}
		if sym.Name != "" {
			byName[sym.Name] = struct {
				index uint32
				sym   elf.Symbol
			}{index: elfIndex, sym: sym}
		}
	}
	return file, shInfo, byName
}

func TestSymtabLocalGlobalPartitionAndSizes(t *testing.T) {
	u32 := &btf.Int{Name: "uint32", Size: 4, Encoding: btf.Unsigned}
	i32 := &btf.Int{Name: "int32", Size: 4, Encoding: btf.Signed}
	voidPtr := &btf.Pointer{Target: &btf.Void{}}

	entryBTF := &btf.Func{
		Name:    "ingress",
		Linkage: btf.GlobalFunc,
		Type:    &btf.FuncProto{Return: i32, Params: []btf.FuncParam{{Name: "ctx", Type: voidPtr}}},
	}
	helperBTF := &btf.Func{
		Name:    "private_helper",
		Linkage: btf.StaticFunc,
		Type:    &btf.FuncProto{Return: i32},
	}
	exportBTF := &btf.Func{
		Name:    "exported_fn",
		Linkage: btf.GlobalFunc,
		Type:    &btf.FuncProto{Return: i32},
	}
	callbackBTF := &btf.Func{
		Name:    "private_cb",
		Linkage: btf.StaticFunc,
		Type:    &btf.FuncProto{Return: i32},
	}
	kfuncBTF := &btf.Func{
		Name:    "bpf_test_kfunc",
		Linkage: btf.ExternFunc,
		Type:    &btf.FuncProto{Return: &btf.Void{}},
	}

	kfuncCall := asm.Instruction{
		OpCode: asm.OpCode(asm.JumpClass).SetJumpOp(asm.Call),
		Src:    asm.PseudoKfuncCall,
	}.WithReference("bpf_test_kfunc")
	cbLoad := asm.Instruction{
		OpCode: asm.LoadImmOp(asm.DWord),
		Dst:    asm.R1,
		Src:    asm.PseudoFunc,
	}.WithReference("private_cb")

	entryInsns := asm.Instructions{
		btf.WithFuncMetadata(asm.LoadMapPtr(asm.R1, 0).WithReference(".data").WithSymbol("ingress"), entryBTF),
		asm.LoadMapPtr(asm.R2, 0).WithReference("counters"),
		asm.Call.Label("private_helper"),
		asm.Call.Label("exported_fn"),
		cbLoad,
		kfuncCall,
		asm.Mov.Imm(asm.R0, 2),
		asm.Return(),
	}
	helperInsns := asm.Instructions{
		btf.WithFuncMetadata(asm.Mov.Imm(asm.R0, 1).WithSymbol("private_helper"), helperBTF),
		asm.Return(),
	}
	exportInsns := asm.Instructions{
		btf.WithFuncMetadata(asm.Mov.Imm(asm.R0, 3).WithSymbol("exported_fn"), exportBTF),
		asm.Add.Imm(asm.R0, 1),
		asm.Return(),
	}
	callbackInsns := asm.Instructions{
		btf.WithFuncMetadata(asm.Mov.Imm(asm.R0, 0).WithSymbol("private_cb"), callbackBTF),
		asm.Return(),
	}

	allInsns := append(asm.Instructions(nil), entryInsns...)
	allInsns = append(allInsns, helperInsns...)
	allInsns = append(allInsns, exportInsns...)
	allInsns = append(allInsns, callbackInsns...)

	prog := &ebpf.ProgramSpec{
		Name:         "ingress",
		Type:         ebpf.XDP,
		AttachType:   ebpf.AttachXDP,
		SectionName:  "xdp",
		License:      "GPL",
		Instructions: allInsns,
	}
	dataSec := DataSection{
		Name:     ".data",
		Data:     []byte{1, 0, 0, 0},
		Writable: true,
		Align:    4,
		Variables: []DataVariable{
			{Name: "counter", Offset: 0, Size: 4, TypeName: "uint32", Type: u32},
		},
	}
	maps := map[string]*ebpf.MapSpec{
		"counters": {Name: "counters", Type: ebpf.Array, KeySize: 4, ValueSize: 4, MaxEntries: 1},
		".data":    {Name: ".data", Type: ebpf.Array, KeySize: 4, ValueSize: 4, MaxEntries: 1},
	}
	descs := map[string]MapDescriptor{
		"counters": {Name: "counters", Kind: ebpf.Array, KeyBTF: u32, ValueBTF: u32, MaxEntries: 1},
		".data":    {Name: ".data", Kind: ebpf.Array, DataSection: true, MaxEntries: 1},
	}
	src := SourceLocation{FileName: "elf_test.go", Line: "func test()", LineCol: 1 << 10}
	sources := map[string]SourceLocation{
		"ingress":        src,
		"private_helper": src,
		"exported_fn":    src,
		"private_cb":     src,
	}

	object, err := WriteELFPrograms([]Program{{
		Program:         prog,
		HasContract:     true,
		FunctionSymbols: []string{"ingress", "private_helper", "exported_fn", "private_cb"},
		DataSections:    []DataSection{dataSec},
		IncludeBTF:      true,
		BTFTypes:        []btf.Type{kfuncBTF},
		BTFSources:      sources,
	}}, maps, descs, binary.LittleEndian, true, "")
	if err != nil {
		t.Fatalf("WriteELFPrograms: %v", err)
	}

	_, shInfo, byName := assertSymtabPartition(t, object)

	wantFuncs := []struct {
		name  string
		bind  elf.SymBind
		size  uint64
		value uint64
	}{
		{"ingress", elf.STB_GLOBAL, entryInsns.Size(), 0},
		{"private_helper", elf.STB_LOCAL, helperInsns.Size(), 0},
		{"exported_fn", elf.STB_GLOBAL, exportInsns.Size(), helperInsns.Size()},
		{"private_cb", elf.STB_LOCAL, callbackInsns.Size(), helperInsns.Size() + exportInsns.Size()},
	}
	for _, want := range wantFuncs {
		entry, ok := byName[want.name]
		if !ok {
			t.Fatalf("missing function symbol %q in .symtab", want.name)
		}
		if gotBind := elf.ST_BIND(entry.sym.Info); gotBind != want.bind {
			t.Errorf("function %q bind = %v, want %v", want.name, gotBind, want.bind)
		}
		if gotType := elf.ST_TYPE(entry.sym.Info); gotType != elf.STT_FUNC {
			t.Errorf("function %q type = %v, want STT_FUNC", want.name, gotType)
		}
		if entry.sym.Size == 0 || entry.sym.Size != want.size {
			t.Errorf("function %q st_size = %d, want %d", want.name, entry.sym.Size, want.size)
		}
		if entry.sym.Value != want.value {
			t.Errorf("function %q st_value = %d, want %d", want.name, entry.sym.Value, want.value)
		}
	}

	for _, globalObj := range []string{"counter", "counters"} {
		entry, ok := byName[globalObj]
		if !ok {
			t.Fatalf("missing global object symbol %q", globalObj)
		}
		if entry.index < shInfo || elf.ST_BIND(entry.sym.Info) != elf.STB_GLOBAL || elf.ST_TYPE(entry.sym.Info) != elf.STT_OBJECT {
			t.Errorf("symbol %q = (idx=%d, info=%v), want global STT_OBJECT >= sh_info (%d)", globalObj, entry.index, entry.sym.Info, shInfo)
		}
	}
	kfuncEntry, ok := byName["bpf_test_kfunc"]
	if !ok {
		t.Fatal("missing kfunc extern symbol bpf_test_kfunc")
	}
	if kfuncEntry.index < shInfo || elf.ST_BIND(kfuncEntry.sym.Info) != elf.STB_GLOBAL || elf.ST_TYPE(kfuncEntry.sym.Info) != elf.STT_NOTYPE || kfuncEntry.sym.Section != elf.SHN_UNDEF {
		t.Errorf("kfunc symbol = %+v (idx=%d), want global STT_NOTYPE SHN_UNDEF >= sh_info (%d)", kfuncEntry.sym, kfuncEntry.index, shInfo)
	}

	// Verify BTF linkage aligns with ELF symbol bindings.
	btfSpec, err := btf.LoadSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("btf.LoadSpecFromReader: %v", err)
	}
	for name, wantLinkage := range map[string]btf.FuncLinkage{
		"ingress":        btf.GlobalFunc,
		"exported_fn":    btf.GlobalFunc,
		"private_helper": btf.StaticFunc,
		"private_cb":     btf.StaticFunc,
	} {
		var fn *btf.Func
		if err := btfSpec.TypeByName(name, &fn); err != nil {
			t.Fatalf("BTF missing func %q: %v", name, err)
		}
		if fn.Linkage != wantLinkage {
			t.Errorf("BTF func %q linkage = %v, want %v", name, fn.Linkage, wantLinkage)
		}
	}
}

func TestSymtabStructOpsRelocationPostPartition(t *testing.T) {
	i32 := &btf.Int{Name: "int32", Size: 4, Encoding: btf.Signed}
	cbBTF := &btf.Func{
		Name:    "ops_cb",
		Linkage: btf.GlobalFunc,
		Type:    &btf.FuncProto{Return: i32},
	}
	helperBTF := &btf.Func{
		Name:    "ops_helper",
		Linkage: btf.StaticFunc,
		Type:    &btf.FuncProto{Return: i32},
	}
	opsStruct := &btf.Struct{
		Name: "test_ops",
		Size: 8,
		Members: []btf.Member{
			{Name: "select", Type: &btf.Pointer{Target: cbBTF.Type}},
		},
	}
	insns := asm.Instructions{
		btf.WithFuncMetadata(asm.Call.Label("ops_helper").WithSymbol("ops_cb"), cbBTF),
		asm.Return(),
		btf.WithFuncMetadata(asm.Mov.Imm(asm.R0, 0).WithSymbol("ops_helper"), helperBTF),
		asm.Return(),
	}
	prog := &ebpf.ProgramSpec{
		Name:         "ops_cb",
		Type:         ebpf.StructOps,
		SectionName:  "struct_ops/select",
		AttachTo:     "test_ops:select",
		License:      "GPL",
		Instructions: insns,
	}
	src := SourceLocation{FileName: "ops.go", Line: "func ops_cb()", LineCol: 1 << 10}
	object, err := WriteELFPrograms([]Program{{
		Program:         prog,
		HasContract:     true,
		StructOpsTable:  "my_ops",
		FunctionSymbols: []string{"ops_cb", "ops_helper"},
		IncludeBTF:      true,
		BTFSources:      map[string]SourceLocation{"ops_cb": src, "ops_helper": src},
		StructOps:       opsStruct,
	}}, nil, nil, binary.LittleEndian, true, "")
	if err != nil {
		t.Fatalf("WriteELFPrograms(struct_ops): %v", err)
	}

	file, shInfo, byName := assertSymtabPartition(t, object)
	if elf.ST_BIND(byName["ops_helper"].sym.Info) != elf.STB_LOCAL {
		t.Fatalf("ops_helper bind = %v, want STB_LOCAL", elf.ST_BIND(byName["ops_helper"].sym.Info))
	}
	cbEntry := byName["ops_cb"]
	if cbEntry.index < shInfo || elf.ST_BIND(cbEntry.sym.Info) != elf.STB_GLOBAL {
		t.Fatalf("ops_cb = (idx=%d, bind=%v), want STB_GLOBAL >= sh_info (%d)", cbEntry.index, elf.ST_BIND(cbEntry.sym.Info), shInfo)
	}
	opsEntry := byName["my_ops"]
	if opsEntry.index < shInfo || elf.ST_BIND(opsEntry.sym.Info) != elf.STB_GLOBAL || elf.ST_TYPE(opsEntry.sym.Info) != elf.STT_OBJECT {
		t.Fatalf("my_ops = (idx=%d, info=%v), want global STT_OBJECT >= sh_info (%d)", opsEntry.index, opsEntry.sym.Info, shInfo)
	}
	relSec := file.Section(".rel" + StructOpsLinkSection)
	if relSec == nil {
		t.Fatalf("missing .rel%s section", StructOpsLinkSection)
	}
	relData, err := relSec.Data()
	if err != nil {
		t.Fatalf("read .rel%s: %v", StructOpsLinkSection, err)
	}
	if len(relData) != ELFRelSize {
		t.Fatalf("len(.rel%s) = %d, want %d", StructOpsLinkSection, len(relData), ELFRelSize)
	}
	gotInfo := binary.LittleEndian.Uint64(relData[8:16])
	gotSym := uint32(gotInfo >> 32)
	gotType := uint32(gotInfo & 0xffffffff)
	if gotSym != cbEntry.index || gotType != BPFRel64Abs64 {
		t.Fatalf("struct_ops relocation = (sym=%d, type=%d), want (sym=%d, type=%d)", gotSym, gotType, cbEntry.index, BPFRel64Abs64)
	}
}

func TestWriteELFProgramsTextOnlyLibraryObject(t *testing.T) {
	u32 := &btf.Int{Name: "uint32", Size: 4, Encoding: btf.Unsigned}
	i32 := &btf.Int{Name: "int32", Size: 4, Encoding: btf.Signed}

	exportBTF := &btf.Func{
		Name:    "packet_verdict",
		Linkage: btf.GlobalFunc,
		Type:    &btf.FuncProto{Return: i32, Params: []btf.FuncParam{{Name: "mode", Type: i32}}},
	}
	helperBTF := &btf.Func{
		Name:    "score_packet",
		Linkage: btf.StaticFunc,
		Type:    &btf.FuncProto{Return: i32},
	}

	exportInsns := asm.Instructions{
		btf.WithFuncMetadata(asm.LoadMapPtr(asm.R1, 0).WithReference(".rodata").WithSymbol("packet_verdict"), exportBTF),
		asm.LoadMapPtr(asm.R2, 0).WithReference("shared_cfg"),
		asm.Call.Label("score_packet"),
		asm.Return(),
	}
	helperInsns := asm.Instructions{
		btf.WithFuncMetadata(asm.Mov.Imm(asm.R0, 2).WithSymbol("score_packet"), helperBTF),
		asm.Return(),
	}
	insns := append(asm.Instructions(nil), exportInsns...)
	insns = append(insns, helperInsns...)

	prog := &ebpf.ProgramSpec{
		Name:         "packet_verdict",
		SectionName:  ".text",
		License:      "GPL",
		Instructions: insns,
	}
	rodata := DataSection{
		Name:  ".rodata",
		Data:  []byte{42, 0, 0, 0},
		Align: 4,
	}
	maps := map[string]*ebpf.MapSpec{
		"shared_cfg": {Name: "shared_cfg", Type: ebpf.Array, KeySize: 4, ValueSize: 4, MaxEntries: 1},
		".rodata":    {Name: ".rodata", Type: ebpf.Array, KeySize: 4, ValueSize: 4, MaxEntries: 1},
	}
	descs := map[string]MapDescriptor{
		"shared_cfg": {Name: "shared_cfg", Kind: ebpf.Array, KeyBTF: u32, ValueBTF: u32, MaxEntries: 1},
		".rodata":    {Name: ".rodata", Kind: ebpf.Array, DataSection: true, MaxEntries: 1},
	}
	src := SourceLocation{FileName: "lib.go", Line: "func packet_verdict()", LineCol: 1 << 10}
	sources := map[string]SourceLocation{
		"packet_verdict": src,
		"score_packet":   src,
	}

	// Contract-bearing program in .text must still be rejected.
	if _, err := WriteELFPrograms([]Program{{
		Program:         prog,
		HasContract:     true,
		FunctionSymbols: []string{"packet_verdict", "score_packet"},
		IncludeBTF:      true,
		BTFSources:      sources,
	}}, maps, descs, binary.LittleEndian, true, ""); err == nil {
		t.Fatal("WriteELFPrograms with HasContract=true and SectionName=.text unexpectedly succeeded")
	}

	object, err := WriteELFPrograms([]Program{{
		Program:         prog,
		HasContract:     false,
		FunctionSymbols: []string{"packet_verdict", "score_packet"},
		DataSections:    []DataSection{rodata},
		IncludeBTF:      true,
		BTFSources:      sources,
	}}, maps, descs, binary.LittleEndian, true, "")
	if err != nil {
		t.Fatalf("WriteELFPrograms(.text-only): %v", err)
	}

	file, shInfo, byName := assertSymtabPartition(t, object)
	for _, wantSec := range []string{".text", ".maps", ".rodata", ".BTF", ".BTF.ext", ".symtab", ".strtab", "license"} {
		if file.Section(wantSec) == nil {
			t.Errorf("missing expected section %q in .text-only ELF", wantSec)
		}
	}

	expEntry := byName["packet_verdict"]
	if expEntry.index < shInfo || elf.ST_BIND(expEntry.sym.Info) != elf.STB_GLOBAL || elf.ST_TYPE(expEntry.sym.Info) != elf.STT_FUNC || expEntry.sym.Size != exportInsns.Size() {
		t.Errorf("packet_verdict = (idx=%d, sym=%+v), want STB_GLOBAL STT_FUNC size=%d >= sh_info (%d)", expEntry.index, expEntry.sym, exportInsns.Size(), shInfo)
	}
	helperEntry := byName["score_packet"]
	if helperEntry.index >= shInfo || elf.ST_BIND(helperEntry.sym.Info) != elf.STB_LOCAL || elf.ST_TYPE(helperEntry.sym.Info) != elf.STT_FUNC || helperEntry.sym.Size != helperInsns.Size() {
		t.Errorf("score_packet = (idx=%d, sym=%+v), want STB_LOCAL STT_FUNC size=%d < sh_info (%d)", helperEntry.index, helperEntry.sym, helperInsns.Size(), shInfo)
	}

	btfSpec, err := btf.LoadSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("btf.LoadSpecFromReader(.text-only): %v", err)
	}
	var btfExport, btfHelper *btf.Func
	if err := btfSpec.TypeByName("packet_verdict", &btfExport); err != nil || btfExport.Linkage != btf.GlobalFunc {
		t.Fatalf("BTF packet_verdict = (%+v, %v), want GlobalFunc", btfExport, err)
	}
	if err := btfSpec.TypeByName("score_packet", &btfHelper); err != nil || btfHelper.Linkage != btf.StaticFunc {
		t.Fatalf("BTF score_packet = (%+v, %v), want StaticFunc", btfHelper, err)
	}

	coll, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("ebpf.LoadCollectionSpecFromReader(.text-only): %v", err)
	}
	if len(coll.Programs) != 0 {
		t.Errorf("expected 0 hook programs in .text-only collection, got %d", len(coll.Programs))
	}
	if coll.Maps["shared_cfg"] == nil || coll.Maps[".rodata"] == nil {
		t.Errorf("expected shared_cfg and .rodata maps in .text-only collection, got %v", sortedKeys(coll.Maps))
	}
}

func TestPseudoFuncAddendLocalVsGlobal(t *testing.T) {
	i32 := &btf.Int{Name: "int", Size: 4, Encoding: btf.Signed}
	entryBTF := &btf.Func{Name: "ingress", Linkage: btf.GlobalFunc, Type: &btf.FuncProto{Return: i32}}
	localCB := &btf.Func{Name: "local_cb", Linkage: btf.StaticFunc, Type: &btf.FuncProto{Return: i32}}
	globalCB := &btf.Func{Name: "global_cb", Linkage: btf.GlobalFunc, Type: &btf.FuncProto{Return: i32}}

	entryInsns := asm.Instructions{
		btf.WithFuncMetadata(asm.Instruction{
			OpCode: asm.LoadImmOp(asm.DWord),
			Dst:    asm.R1,
			Src:    asm.PseudoFunc,
		}.WithReference("local_cb").WithSymbol("ingress"), entryBTF),
		asm.Instruction{
			OpCode: asm.LoadImmOp(asm.DWord),
			Dst:    asm.R2,
			Src:    asm.PseudoFunc,
		}.WithReference("global_cb"),
		asm.Mov.Imm(asm.R0, 2),
		asm.Return(),
	}
	localInsns := asm.Instructions{
		btf.WithFuncMetadata(asm.Mov.Imm(asm.R0, 1).WithSymbol("local_cb"), localCB),
		asm.Return(),
	}
	globalInsns := asm.Instructions{
		btf.WithFuncMetadata(asm.Mov.Imm(asm.R0, 3).WithSymbol("global_cb"), globalCB),
		asm.Return(),
	}

	allInsns := append(asm.Instructions(nil), entryInsns...)
	allInsns = append(allInsns, localInsns...)
	allInsns = append(allInsns, globalInsns...)

	prog := &ebpf.ProgramSpec{
		Name:         "ingress",
		Type:         ebpf.XDP,
		AttachType:   ebpf.AttachXDP,
		SectionName:  "xdp",
		License:      "GPL",
		Instructions: allInsns,
	}
	object, err := WriteELFPrograms([]Program{{
		Program:         prog,
		HasContract:     true,
		FunctionSymbols: []string{"ingress", "local_cb", "global_cb"},
		IncludeBTF:      true,
		BTFTypes:        []btf.Type{entryBTF, localCB, globalCB},
		BTFSources: map[string]SourceLocation{
			"ingress":   {FileName: "cb.go", Line: "func ingress()", LineCol: 1 << 10},
			"local_cb":  {FileName: "cb.go", Line: "func local_cb()", LineCol: 2 << 10},
			"global_cb": {FileName: "cb.go", Line: "func global_cb()", LineCol: 3 << 10},
		},
	}}, nil, nil, binary.LittleEndian, false, "ruraq.dev")
	if err != nil {
		t.Fatalf("WriteELFPrograms: %v", err)
	}

	ef, shInfo, symByName := assertSymtabPartition(t, object)
	localSym := symByName["local_cb"]
	globalSym := symByName["global_cb"]
	if localSym.index >= shInfo || elf.ST_BIND(localSym.sym.Info) != elf.STB_LOCAL {
		t.Fatalf("local_cb = (idx=%d, bind=%v), want STB_LOCAL < sh_info (%d)", localSym.index, elf.ST_BIND(localSym.sym.Info), shInfo)
	}
	if globalSym.index < shInfo || elf.ST_BIND(globalSym.sym.Info) != elf.STB_GLOBAL || globalSym.sym.Value == 0 {
		t.Fatalf("global_cb = (idx=%d, bind=%v, val=%d), want STB_GLOBAL with non-zero st_value >= sh_info (%d)",
			globalSym.index, elf.ST_BIND(globalSym.sym.Info), globalSym.sym.Value, shInfo)
	}

	xdpData, err := ef.Section("xdp").Data()
	if err != nil {
		t.Fatalf("read xdp section: %v", err)
	}
	// First ld_imm64 at byte 0 references local_cb against STT_SECTION (.text):
	// imm32 (bytes 4..8) must encode local_cb's section offset.
	localImm := int32(binary.LittleEndian.Uint32(xdpData[4:8]))
	if uint64(localImm) != localSym.sym.Value {
		t.Errorf("local PseudoFunc ld_imm64 imm = %d, want local_cb section offset %d", localImm, localSym.sym.Value)
	}
	// Second ld_imm64 at byte 16 references global_cb against STB_GLOBAL STT_FUNC:
	// imm32 (bytes 20..24) must be 0 so libbpf does not double-add st_value.
	globalImm := int32(binary.LittleEndian.Uint32(xdpData[20:24]))
	if globalImm != 0 {
		t.Errorf("global PseudoFunc ld_imm64 imm = %d, want 0 (st_value=%d already holds offset)", globalImm, globalSym.sym.Value)
	}

	relData, err := ef.Section(".relxdp").Data()
	if err != nil {
		t.Fatalf("read .relxdp: %v", err)
	}
	if len(relData) != 2*ELFRelSize {
		t.Fatalf(".relxdp len = %d, want %d", len(relData), 2*ELFRelSize)
	}
	rel0Info := binary.LittleEndian.Uint64(relData[8:16])
	rel1Info := binary.LittleEndian.Uint64(relData[24:32])
	if uint32(rel0Info) != BPFRel64_64 || uint32(rel1Info) != BPFRel64_64 {
		t.Errorf("reloc types = (%d, %d), want (%d, %d)", uint32(rel0Info), uint32(rel1Info), BPFRel64_64, BPFRel64_64)
	}
	if uint32(rel1Info>>32) != globalSym.index {
		t.Errorf("global PseudoFunc reloc sym = %d, want global_cb sym index %d", uint32(rel1Info>>32), globalSym.index)
	}
}

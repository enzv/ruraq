// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package obj

import (
	"bytes"
	"debug/elf"
	"encoding/binary"
	"go/types"
	"testing"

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

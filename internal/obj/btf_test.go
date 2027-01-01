// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package obj

import (
	"bytes"
	"debug/elf"
	"encoding/binary"
	"fmt"
	"go/ast"
	"go/constant"
	"go/importer"
	"go/parser"
	"go/token"
	"go/types"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
	"testing"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/asm"
	"github.com/cilium/ebpf/btf"
	"golang.org/x/sys/unix"
	"golang.org/x/tools/txtar"
)

func TestCOREObjectRelocationKinds(t *testing.T) {
	integer := &btf.Int{Name: "int", Size: 4, Encoding: btf.Signed}
	samples := &btf.Struct{Size: 12, Members: []btf.Member{
		{Name: "samples", Type: &btf.Array{Index: integer, Type: integer, Nelems: 3}},
	}}
	local := &btf.Struct{Name: "core_fixture", Size: 20, Members: []btf.Member{
		{Name: "count", Type: integer, Offset: 0},
		{Type: samples, Offset: 32},
		{Name: "flags", Type: integer, Offset: 131, BitfieldSize: 5},
	}}
	target := &btf.Struct{Name: local.Name, Size: 32, Members: []btf.Member{
		{Name: "flags", Type: integer, Offset: 71, BitfieldSize: 7},
		{Name: "count", Type: integer, Offset: 128},
		{Type: samples, Offset: 160},
	}}
	localEnum := &btf.Enum{Name: "core_fixture_mode", Size: 8, Values: []btf.EnumValue{
		{Name: "IDLE", Value: 1}, {Name: "ACTIVE", Value: 1<<36 + 7},
	}}
	targetEnum := &btf.Enum{Name: localEnum.Name, Size: 8, Values: []btf.EnumValue{
		{Name: "ACTIVE", Value: 1<<40 + 11}, {Name: "IDLE", Value: 3},
	}}
	cases := []struct {
		name        string
		kind        uint32
		root        btf.Type
		accessor    string
		instruction asm.Instruction
		want        int64
	}{
		{"nested array offset", unix.BPF_CORE_FIELD_BYTE_OFFSET, local, "0:1:0:2", asm.LoadMem(asm.R0, asm.R6, 12, asm.Word), 28},
		{"field size", unix.BPF_CORE_FIELD_BYTE_SIZE, local, "0:0", asm.Mov.Imm(asm.R0, 4), 4},
		{"field exists", unix.BPF_CORE_FIELD_EXISTS, local, "0:0", asm.Mov.Imm(asm.R0, 1), 1},
		{"bitfield byte offset", unix.BPF_CORE_FIELD_BYTE_OFFSET, local, "0:2", asm.LoadMem(asm.R0, asm.R6, 16, asm.Word), 8},
		{"bitfield signedness", unix.BPF_CORE_FIELD_SIGNED, local, "0:2", asm.Mov.Imm(asm.R0, 1), 1},
		{"bitfield left shift", unix.BPF_CORE_FIELD_LSHIFT_U64, local, "0:2", asm.LSh.Imm(asm.R0, 56), 50},
		{"bitfield right shift", unix.BPF_CORE_FIELD_RSHIFT_U64, local, "0:2", asm.ArSh.Imm(asm.R0, 59), 57},
		{"local type ID", unix.BPF_CORE_TYPE_ID_LOCAL, local, "0", asm.LoadImm(asm.R0, 0, asm.DWord), 0},
		{"target type ID", unix.BPF_CORE_TYPE_ID_TARGET, localEnum, "0", asm.LoadImm(asm.R0, 0, asm.DWord), 0},
		{"type exists", unix.BPF_CORE_TYPE_EXISTS, local, "0", asm.Mov.Imm(asm.R0, 1), 1},
		{"type size", unix.BPF_CORE_TYPE_SIZE, local, "0", asm.Mov.Imm(asm.R0, 20), 32},
		{"enum value exists", unix.BPF_CORE_ENUMVAL_EXISTS, localEnum, "1", asm.Mov.Imm(asm.R0, 1), 1},
		{"enum64 value", unix.BPF_CORE_ENUMVAL_VALUE, localEnum, "1", asm.LoadImm(asm.R0, 1<<36+7, asm.DWord), 1<<40 + 11},
		{"type matches", unix.BPF_CORE_TYPE_MATCHES, localEnum, "0", asm.Mov.Imm(asm.R0, 1), 1},
	}
	instructions := asm.Instructions{asm.Mov.Reg(asm.R6, asm.R1).WithSymbol("fixture")}
	var relocations []CORERelocation
	for i, test := range cases {
		symbol := fmt.Sprintf("fixture_relocation_%d", i)
		instructions = append(instructions, test.instruction.WithSymbol(symbol))
		relocations = append(relocations, CORERelocation{
			Symbol: symbol, Accessor: test.accessor, Kind: test.kind, TargetType: test.root,
		})
	}
	instructions = append(instructions, asm.Return())
	program := &ebpf.ProgramSpec{
		Name: "COREFixture", Type: ebpf.XDP, AttachType: ebpf.AttachXDP, SectionName: "xdp", License: "GPL", Instructions: instructions,
	}
	source := map[string]SourceLocation{"fixture": {FileName: "btf_test.go", Line: "COREFixture", LineCol: 1 << 10}}
	object, err := WriteELFObject(program, false, "", []string{"fixture"}, nil, nil, nil, binary.LittleEndian, true, relocations, nil, source, "", nil)
	if err != nil {
		t.Fatal(err)
	}
	again, err := WriteELFObject(program, false, "", []string{"fixture"}, nil, nil, nil, binary.LittleEndian, true, relocations, nil, source, "", nil)
	if err != nil {
		t.Fatal(err)
	}
	if !bytes.Equal(object, again) {
		t.Fatal("CO-RE emission changed across two builds")
	}
	localTypes, ext, err := btf.LoadSpecAndExtInfosFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatal(err)
	}
	loaded, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatal(err)
	}
	_, _, emitted := ext.Section("xdp")
	if len(emitted) != len(cases) {
		t.Fatalf("CO-RE records = %d, want %d", len(emitted), len(cases))
	}
	targetBuilder, err := btf.NewBuilder([]btf.Type{targetEnum, target}, nil)
	if err != nil {
		t.Fatal(err)
	}
	targetTypes, err := targetBuilder.Spec()
	if err != nil {
		t.Fatal(err)
	}
	loaders := make([]*btf.CORERelocation, len(emitted))
	for i, record := range emitted {
		loaders[i] = record.Relo
	}
	fixups, err := btf.CORERelocate(loaders, []*btf.Spec{targetTypes}, binary.LittleEndian, localTypes.TypeID)
	if err != nil {
		t.Fatal(err)
	}
	parsed := loaded.Programs[program.Name].Instructions
	iterator := parsed.Iterate()
	iterator.Next() // The entry label precedes all relocatable instructions.
	for i, test := range cases {
		t.Run(test.name, func(t *testing.T) {
			if !iterator.Next() || emitted[i].Offset != iterator.Offset || btf.CORERelocationMetadata(iterator.Ins) == nil {
				t.Fatalf("CO-RE record has offset %v, want relocation at instruction offset %v", emitted[i].Offset, iterator.Offset)
			}
			instruction := *iterator.Ins
			if err := fixups[i].Apply(&instruction); err != nil {
				t.Fatal(err)
			}
			got := instruction.Constant
			want := test.want
			switch test.kind {
			case unix.BPF_CORE_FIELD_BYTE_OFFSET:
				got = int64(instruction.Offset)
			case unix.BPF_CORE_TYPE_ID_LOCAL:
				typ, err := localTypes.AnyTypeByName(local.Name)
				if err != nil {
					t.Fatal(err)
				}
				id, err := localTypes.TypeID(typ)
				if err != nil {
					t.Fatal(err)
				}
				want = int64(id)
			case unix.BPF_CORE_TYPE_ID_TARGET:
				typ, err := targetTypes.AnyTypeByName(targetEnum.Name)
				if err != nil {
					t.Fatal(err)
				}
				id, err := targetTypes.TypeID(typ)
				if err != nil {
					t.Fatal(err)
				}
				want = int64(id)
			}
			if got != want || instruction.OpCode != test.instruction.OpCode {
				t.Errorf("relocated instruction = %v with value %d, want %v with value %d", instruction, got, test.instruction.OpCode, want)
			}
		})
	}
	for _, test := range []struct {
		name    string
		members []btf.Member
	}{
		{"missing target field", []btf.Member{{Name: "count", Type: integer}}},
		{"incompatible array field", []btf.Member{{Name: "samples", Type: &btf.Pointer{Target: integer}}}},
	} {
		t.Run(test.name, func(t *testing.T) {
			target := &btf.Struct{Name: local.Name, Size: 8, Members: test.members}
			builder, err := btf.NewBuilder([]btf.Type{target}, nil)
			if err != nil {
				t.Fatal(err)
			}
			targetSpec, err := builder.Spec()
			if err != nil {
				t.Fatal(err)
			}
			fixups, err := btf.CORERelocate([]*btf.CORERelocation{emitted[0].Relo}, []*btf.Spec{targetSpec}, binary.LittleEndian, localTypes.TypeID)
			if err != nil {
				t.Fatal(err)
			}
			// A field offset that cannot relocate poisons the access rather
			// than loading bytes from the fallback offset in the local object.
			instruction := cases[0].instruction
			if err := fixups[0].Apply(&instruction); err != nil {
				t.Fatal(err)
			}
			if instruction.OpCode.JumpOp() != asm.Call || instruction.Constant != btf.COREBadRelocationSentinel {
				t.Errorf("incompatible field yielded %v, want a poisoned instruction", instruction)
			}
		})
	}
}

func TestCOREObjectPreservesRecordsAtSameOffset(t *testing.T) {
	order := binary.BigEndian
	integer := &btf.Int{Name: "int", Size: 4, Encoding: btf.Signed}
	small := &btf.Struct{Name: "core_small", Size: 4, Members: []btf.Member{{Name: "field", Type: integer}}}
	large := &btf.Struct{Name: "core_large", Size: 16, Members: []btf.Member{{Name: "field", Type: integer}}}
	function := Function{
		Name: "fixture", Section: ".text", Value: 32,
		Instructions: asm.Instructions{
			asm.LoadImm(asm.R0, 1<<32, asm.DWord),
			asm.Mov.Imm(asm.R0, 1).WithSymbol("shared"),
			asm.Return(),
		},
		Source: SourceLocation{FileName: "btf_test.go"},
	}
	relocations := []CORERelocation{
		{Symbol: "shared", Accessor: "0", Kind: unix.BPF_CORE_TYPE_EXISTS, TargetType: small},
		{Symbol: "shared", Accessor: "0:0", Kind: unix.BPF_CORE_FIELD_EXISTS, TargetType: large},
	}
	data, extension, _, err := BuildBTFObjectSections([]Function{function}, relocations, nil, nil, nil, order, "")
	if err != nil {
		t.Fatal(err)
	}
	types, err := btf.LoadSpecFromReader(bytes.NewReader(data))
	if err != nil {
		t.Fatal(err)
	}
	start := BTFExtHeaderLen + int(order.Uint32(extension[24:28]))
	section := extension[start:]
	// One record-size word, one section header, and two relocation records.
	if len(section) != 4+8+2*BTFCoreReloSize || order.Uint32(section[:4]) != BTFCoreReloSize || order.Uint32(section[8:12]) != 2 {
		t.Fatalf("unexpected CO-RE section encoding: %x", section)
	}
	for i, relocation := range relocations {
		record := section[12+i*BTFCoreReloSize:]
		if got := order.Uint32(record[:4]); got != 48 {
			t.Errorf("record %d offset = %d, want function offset 32 plus two instruction slots", i, got)
		}
		typ, err := types.TypeByID(btf.TypeID(order.Uint32(record[4:8])))
		if err != nil {
			t.Fatal(err)
		}
		if typ.TypeName() != relocation.TargetType.TypeName() || order.Uint32(record[12:16]) != relocation.Kind {
			t.Errorf("record %d root %v kind %d, want %s kind %d", i, typ, order.Uint32(record[12:16]), relocation.TargetType.TypeName(), relocation.Kind)
		}
	}
}

func TestCOREObjectRejectsInvalidRelocation(t *testing.T) {
	root := &btf.Struct{Name: "core_fixture", Size: 4, Members: []btf.Member{
		{Name: "bits", Type: &btf.Int{Name: "int", Encoding: btf.Signed, Size: 4}, BitfieldSize: 5},
	}}
	secondRoot := &btf.Struct{Name: "other_fixture", Size: 4}
	instruction := asm.LoadImm(asm.R0, 0, asm.DWord).WithSymbol("fixup")
	for _, test := range []struct {
		name string
		root btf.Type
		kind uint32
		path string
		code asm.Instructions
		base uint64
		want string
	}{
		{name: "missing local type", kind: COREFieldByteOffset, path: "0:0", want: "missing local BTF root type"},
		{name: "undefined kind", root: root, kind: 13, path: "0", want: "unsupported relocation kind"},
		{name: "type path", root: root, kind: CORETypeIDLocal, path: "0:0", want: "must be 0"},
		{name: "enum root", root: root, kind: unix.BPF_CORE_ENUMVAL_EXISTS, path: "0", want: "local BTF enum"},
		{name: "field path", root: root, kind: COREFieldByteOffset, path: "0:-1", want: "invalid field relocation accessor"},
		{name: "field bounds", root: root, kind: COREFieldByteOffset, path: "0:1", want: "out of bounds"},
		{name: "bitfield boundary", root: root, kind: COREFieldByteOffset, path: "0:0:0", want: "descends into a bitfield"},
		{name: "no instruction", root: root, kind: CORETypeIDLocal, path: "0", code: asm.Instructions{asm.Return()}, want: "was not emitted"},
		{name: "duplicate instruction symbol", root: root, kind: CORETypeIDLocal, path: "0", code: asm.Instructions{instruction, instruction}, want: "more than one instruction"},
		{name: "unaligned offset", root: root, kind: CORETypeIDLocal, path: "0", base: 4, want: "invalid section-relative instruction offset"},
		{name: "offset overflow", root: root, kind: CORETypeIDLocal, path: "0", base: 1<<32 - 8, code: asm.Instructions{asm.LoadImm(asm.R0, 0, asm.DWord), instruction}, want: "invalid section-relative instruction offset"},
		{name: "wrong immediate width", root: root, kind: CORETypeIDLocal, path: "0", code: asm.Instructions{asm.Mov.Imm(asm.R0, 0).WithSymbol("fixup")}, want: "requires a 64-bit immediate"},
		{name: "wrong opcode", root: root, kind: COREFieldByteOffset, path: "0:0", code: asm.Instructions{asm.Mov.Reg(asm.R0, asm.R6).WithSymbol("fixup")}, want: "cannot carry relocation"},
	} {
		t.Run(test.name, func(t *testing.T) {
			code := test.code
			if code == nil {
				code = asm.Instructions{instruction}
			}
			functions := []Function{{
				Name: "fixture", Section: "xdp", Value: test.base,
				Instructions: code, Source: SourceLocation{FileName: "btf_test.go"},
			}}
			relocations := []CORERelocation{{Symbol: "fixup", Accessor: test.path, Kind: test.kind, TargetType: test.root}}
			_, _, _, err := BuildBTFObjectSections(functions, relocations, nil, nil, nil, binary.LittleEndian, "")
			if err == nil || !strings.Contains(err.Error(), test.want) {
				t.Fatalf("BuildBTFObjectSections() error = %v, want %q", err, test.want)
			}
		})
	}
	functions := []Function{{
		Name: "fixture", Section: "xdp", Instructions: asm.Instructions{instruction}, Source: SourceLocation{FileName: "btf_test.go"},
	}}
	_, _, _, err := BuildBTFObjectSections(functions, []CORERelocation{
		{Symbol: "fixup", Accessor: "0", Kind: CORETypeIDLocal, TargetType: root},
		{Symbol: "fixup", Accessor: "0", Kind: CORETypeIDLocal, TargetType: secondRoot},
	}, nil, nil, nil, binary.LittleEndian, "")
	if err == nil || !strings.Contains(err.Error(), "conflicting local type-ID") {
		t.Errorf("BuildBTFObjectSections() error = %v, want conflicting local type-ID", err)
	}
}

func TestBTFMapPinningRoundTrip(t *testing.T) {
	u32 := &btf.Int{Name: "uint32", Size: 4, Encoding: btf.Unsigned}
	u64 := &btf.Int{Name: "uint64", Size: 8, Encoding: btf.Unsigned}
	entryBTF := &btf.Func{
		Name:    "pin_entry",
		Linkage: btf.GlobalFunc,
		Type:    &btf.FuncProto{Return: &btf.Int{Name: "int", Size: 4, Encoding: btf.Signed}},
	}
	insns := asm.Instructions{
		btf.WithFuncMetadata(asm.LoadMapPtr(asm.R1, 0).WithReference("pinned_map").WithSymbol("pin_entry"), entryBTF),
		asm.LoadMapPtr(asm.R2, 0).WithReference("unpinned_map"),
		asm.Mov.Imm(asm.R0, 2),
		asm.Return(),
	}
	prog := &ebpf.ProgramSpec{
		Name:         "pin_entry",
		Type:         ebpf.XDP,
		AttachType:   ebpf.AttachXDP,
		SectionName:  "xdp",
		License:      "GPL",
		Instructions: insns,
	}
	maps := map[string]*ebpf.MapSpec{
		"pinned_map": {
			Name:       "pinned_map",
			Type:       ebpf.Hash,
			KeySize:    4,
			ValueSize:  8,
			MaxEntries: 64,
			Pinning:    ebpf.PinByName,
		},
		"unpinned_map": {
			Name:       "unpinned_map",
			Type:       ebpf.Hash,
			KeySize:    4,
			ValueSize:  8,
			MaxEntries: 64,
		},
	}
	descs := map[string]MapDescriptor{
		"pinned_map": {
			Name:       "pinned_map",
			Kind:       ebpf.Hash,
			KeyBTF:     u32,
			ValueBTF:   u64,
			MaxEntries: 64,
			Pinning:    ebpf.PinByName,
		},
		"unpinned_map": {
			Name:       "unpinned_map",
			Kind:       ebpf.Hash,
			KeyBTF:     u32,
			ValueBTF:   u64,
			MaxEntries: 64,
			Pinning:    ebpf.PinNone,
		},
	}
	sources := map[string]SourceLocation{
		"pin_entry": {FileName: "btf_test.go", Line: "func pin_entry()", LineCol: 1 << 10},
	}

	object, err := WriteELFObject(prog, true, "", []string{"pin_entry"}, maps, descs, nil, binary.LittleEndian, true, nil, nil, sources, "", nil)
	if err != nil {
		t.Fatalf("WriteELFObject: %v", err)
	}

	coll, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("ebpf.LoadCollectionSpecFromReader: %v", err)
	}
	if got := coll.Maps["pinned_map"].Pinning; got != ebpf.PinByName {
		t.Fatalf("pinned_map.Pinning = %v, want %v", got, ebpf.PinByName)
	}
	if got := coll.Maps["unpinned_map"].Pinning; got != ebpf.PinNone {
		t.Fatalf("unpinned_map.Pinning = %v, want %v", got, ebpf.PinNone)
	}

	spec, err := btf.LoadSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("btf.LoadSpecFromReader: %v", err)
	}
	var mapsSec *btf.Datasec
	if err := spec.TypeByName(".maps", &mapsSec); err != nil {
		t.Fatalf("missing .maps Datasec: %v", err)
	}
	var pinnedSize, unpinnedSize uint32
	for _, v := range mapsSec.Vars {
		bv, ok := v.Type.(*btf.Var)
		if !ok {
			t.Fatalf("unexpected .maps entry %T", v.Type)
		}
		st, ok := bv.Type.(*btf.Struct)
		if !ok {
			t.Fatalf("map %q BTF type = %T, want *btf.Struct", bv.Name, bv.Type)
		}
		hasPinning := false
		for _, m := range st.Members {
			if m.Name == "pinning" {
				hasPinning = true
				ptr, ok := m.Type.(*btf.Pointer)
				if !ok {
					t.Fatalf("pinning member type = %T, want *btf.Pointer", m.Type)
				}
				arr, ok := ptr.Target.(*btf.Array)
				if !ok || arr.Nelems != uint32(ebpf.PinByName) {
					t.Fatalf("pinning target = %#v, want array nelems=%d", ptr.Target, ebpf.PinByName)
				}
			}
		}
		switch bv.Name {
		case "pinned_map":
			pinnedSize = v.Size
			if !hasPinning {
				t.Error("pinned_map BTF struct missing pinning member")
			}
		case "unpinned_map":
			unpinnedSize = v.Size
			if hasPinning {
				t.Error("unpinned_map BTF struct unexpectedly contains pinning member")
			}
		}
	}
	if pinnedSize != unpinnedSize+8 {
		t.Errorf("pinned_map BTF size = %d, unpinned_map size = %d; want difference of 8 bytes", pinnedSize, unpinnedSize)
	}
}

func TestSanitizeBTFIdentifier(t *testing.T) {
	validIdent := regexp.MustCompile(`^[A-Za-z_][A-Za-z0-9_]*$`)

	t1 := types.Typ[types.Uint32]
	t2 := types.Typ[types.Uint64]
	t3 := types.Typ[types.Int32]

	seen := make(map[string]types.Type)
	cases := []struct {
		raw  string
		typ  types.Type
		want string
	}{
		{"FlowKey", t1, "FlowKey"},
		{"AuditAlert", t2, "AuditAlert"},
		{"FlowKey", t1, "FlowKey"},   // identical type keeps original name
		{"FlowKey", t2, "FlowKey_2"}, // distinct type disambiguated
		{"FlowKey", t3, "FlowKey_3"}, // third distinct type
		{"FlowKey", t2, "FlowKey_2"}, // deterministic on repeat
		{"pkg/sub.Box[uint32]", t1, "pkg_sub_Box_uint32"},
		{"pkg/sub.Pair[uint32, uint64]", t2, "pkg_sub_Pair_uint32_uint64"},
		{"123foo[bar]", t1, "_123foo_bar"},
		{"", t1, "_"},
		{"///...", t2, "__2"},
	}
	for _, tc := range cases {
		got := sanitizeBTFIdentifier(tc.raw, seen, tc.typ)
		if got != tc.want {
			t.Errorf("sanitizeBTFIdentifier(%q, %v) = %q, want %q", tc.raw, tc.typ, got, tc.want)
		}
		if !validIdent.MatchString(got) {
			t.Errorf("sanitizeBTFIdentifier(%q) = %q does not match C identifier syntax", tc.raw, got)
		}
	}

	// Verify BTFTypeForGo preserves plain struct names, sanitizes generic
	// instantiations, disambiguates colliding types from distinct packages,
	// and preserves KernelType / UAPIContextStruct / Datasec names untouched.
	fset := token.NewFileSet()
	parsePkg := func(pkgPath, src string) *types.Package {
		t.Helper()
		file, err := parser.ParseFile(fset, pkgPath+".go", src, 0)
		if err != nil {
			t.Fatalf("parse %s: %v", pkgPath, err)
		}
		cfg := types.Config{Importer: importer.Default()}
		pkg, err := cfg.Check(pkgPath, fset, []*ast.File{file}, nil)
		if err != nil {
			t.Fatalf("typecheck %s: %v", pkgPath, err)
		}
		return pkg
	}

	ar, err := txtar.ParseFile(filepath.Join("testdata", "btf_sanitize.txtar"))
	if err != nil {
		t.Fatalf("parse testdata/btf_sanitize.txtar: %v", err)
	}
	fixtureFiles := make(map[string]string, len(ar.Files))
	for _, f := range ar.Files {
		fixtureFiles[f.Name] = string(f.Data)
	}
	pkgA := parsePkg("example.com/a", fixtureFiles["a.go"])
	pkgB := parsePkg("example.com/b", fixtureFiles["b.go"])
	sizes := types.SizesFor("gc", "amd64")

	holderType := pkgA.Scope().Lookup("Holder").Type()
	holderBTF, err := BTFTypeForGo(holderType, "ruraq.dev", sizes)
	if err != nil {
		t.Fatalf("BTFTypeForGo(Holder): %v", err)
	}
	holderTD, ok := holderBTF.(*btf.Typedef)
	if !ok || holderTD.Name != "Holder" {
		t.Fatalf("Holder BTF = %#v, want typedef Holder", holderBTF)
	}
	holderStruct := holderTD.Type.(*btf.Struct)
	wantMemberTypes := map[string]string{
		"Plain": "FlowKey",
		"B32":   "Box_uint32",
		"B64":   "Box_uint64",
	}
	for _, m := range holderStruct.Members {
		td, ok := m.Type.(*btf.Typedef)
		if !ok {
			t.Fatalf("member %q type = %T, want *btf.Typedef", m.Name, m.Type)
		}
		if td.Name != wantMemberTypes[m.Name] {
			t.Errorf("member %q BTF name = %q, want %q", m.Name, td.Name, wantMemberTypes[m.Name])
		}
		if !validIdent.MatchString(td.Name) {
			t.Errorf("member %q BTF name %q is not a valid C identifier", m.Name, td.Name)
		}
	}

	// Colliding FlowKey across two maps in one object gets FlowKey and FlowKey_2,
	// while .maps, .rodata Datasecs and kernel projections remain untouched.
	keyA := pkgA.Scope().Lookup("FlowKey").Type()
	keyB := pkgB.Scope().Lookup("FlowKey").Type()
	u32 := &btf.Int{Name: "uint32", Size: 4, Encoding: btf.Unsigned}
	rodataDS := &btf.Datasec{
		Name: ".rodata",
		Size: 4,
		Vars: []btf.VarSecinfo{{
			Type:   &btf.Var{Name: "cfg", Type: u32, Linkage: btf.GlobalVar},
			Offset: 0,
			Size:   4,
		}},
	}
	fn := Function{
		Name:         "entry",
		Section:      "xdp",
		Instructions: asm.Instructions{asm.Return()},
		Source:       SourceLocation{FileName: "btf_test.go", Line: "func entry()", LineCol: 1 << 10},
	}
	btfData, _, _, err := BuildBTFObjectSections(
		[]Function{fn},
		nil,
		[]btf.Type{rodataDS, TaskProjection.Root, UAPIContextLayouts["bpf_sock"]},
		nil,
		map[string]MapDescriptor{
			"map_a": {Name: "map_a", Kind: ebpf.Hash, KeyType: keyA, ValueBTF: u32, Sizes: sizes, MaxEntries: 8},
			"map_b": {Name: "map_b", Kind: ebpf.Hash, KeyType: keyB, ValueBTF: u32, Sizes: sizes, MaxEntries: 8},
		},
		binary.LittleEndian,
		"ruraq.dev",
	)
	if err != nil {
		t.Fatalf("BuildBTFObjectSections: %v", err)
	}
	spec, err := btf.LoadSpecFromReader(bytes.NewReader(btfData))
	if err != nil {
		t.Fatalf("btf.LoadSpecFromReader: %v", err)
	}
	var td1, td2 *btf.Typedef
	if err := spec.TypeByName("FlowKey", &td1); err != nil {
		t.Fatalf("missing FlowKey typedef: %v", err)
	}
	if err := spec.TypeByName("FlowKey_2", &td2); err != nil {
		t.Fatalf("missing disambiguated FlowKey_2 typedef: %v", err)
	}
	for _, dsName := range []string{".maps", ".rodata"} {
		var ds *btf.Datasec
		if err := spec.TypeByName(dsName, &ds); err != nil {
			t.Errorf("Datasec %q was altered or missing: %v", dsName, err)
		}
	}
	for _, kernelName := range []string{"task_struct", "bpf_sock"} {
		var st *btf.Struct
		if err := spec.TypeByName(kernelName, &st); err != nil {
			t.Errorf("kernel projection %q was altered or missing: %v", kernelName, err)
		}
	}
}

func TestBuildArenaTypeBTFAndNullableProjection(t *testing.T) {
	fset := token.NewFileSet()
	file, err := parser.ParseFile(fset, filepath.Join("testdata", "arena_types.go"), nil, 0)
	if err != nil {
		t.Fatalf("parse arena.go: %v", err)
	}
	pkg, err := (&types.Config{}).Check("example.com/arena_test", fset, []*ast.File{file}, nil)
	if err != nil {
		t.Fatalf("typecheck arena.go: %v", err)
	}
	sizes := types.SizesFor("gc", "amd64")

	nodeTyp, err := BuildArenaTypeBTF(pkg.Scope().Lookup("Node").Type(), "ruraq.dev", sizes)
	if err != nil {
		t.Fatalf("BuildArenaTypeBTF(Node): %v", err)
	}
	nodeSt, ok := nodeTyp.(*btf.Struct)
	if !ok || nodeSt.Name != "Node" || len(nodeSt.Members) != 2 {
		t.Fatalf("Node BTF = %#v, want struct Node with 2 members", nodeTyp)
	}
	nextPtr, ok := nodeSt.Members[1].Type.(*btf.Pointer)
	if !ok {
		t.Fatalf("Node.Next type = %T, want *btf.Pointer", nodeSt.Members[1].Type)
	}
	arenaTag, ok := nextPtr.Target.(*btf.TypeTag)
	if !ok || arenaTag.Value != "arena" {
		t.Fatalf("Node.Next target = %#v, want btf.TypeTag{Value: \"arena\"}", nextPtr.Target)
	}
	if arenaTag.Type != nodeSt {
		t.Fatalf("Node.Next arena tag target = %#v, want recursive pointer to Node struct", arenaTag.Type)
	}

	treeTyp, err := BuildArenaTypeBTF(pkg.Scope().Lookup("Tree").Type(), "ruraq.dev", sizes)
	if err != nil {
		t.Fatalf("BuildArenaTypeBTF(Tree): %v", err)
	}
	treeSt, ok := treeTyp.(*btf.Struct)
	if !ok || treeSt.Name != "Tree" || len(treeSt.Members) != 3 {
		t.Fatalf("Tree BTF = %#v, want struct Tree with 3 members", treeTyp)
	}
	for _, idx := range []int{1, 2} {
		ptr, ok := treeSt.Members[idx].Type.(*btf.Pointer)
		if !ok {
			t.Fatalf("Tree.%s type = %T, want *btf.Pointer", treeSt.Members[idx].Name, treeSt.Members[idx].Type)
		}
		tag, ok := ptr.Target.(*btf.TypeTag)
		if !ok || tag.Value != "arena" || tag.Type != treeSt {
			t.Fatalf("Tree.%s target = %#v, want arena tag pointing to Tree", treeSt.Members[idx].Name, ptr.Target)
		}
	}

	// Verify round-trip encoding through BuildBTFObjectSections.
	fn := Function{
		Name:         "entry",
		Section:      "xdp",
		Instructions: asm.Instructions{asm.Return()},
		Source:       SourceLocation{FileName: "arena.go", Line: "func entry()", LineCol: 1 << 10},
	}
	btfData, _, _, err := BuildBTFObjectSections([]Function{fn}, nil, []btf.Type{nodeSt, treeSt}, nil, nil, binary.LittleEndian, "ruraq.dev")
	if err != nil {
		t.Fatalf("BuildBTFObjectSections(arena types): %v", err)
	}
	spec, err := btf.LoadSpecFromReader(bytes.NewReader(btfData))
	if err != nil {
		t.Fatalf("btf.LoadSpecFromReader: %v", err)
	}
	var decodedNode *btf.Struct
	if err := spec.TypeByName("Node", &decodedNode); err != nil {
		t.Fatalf("missing Node in encoded BTF: %v", err)
	}
	decodedPtr, ok := decodedNode.Members[1].Type.(*btf.Pointer)
	if !ok {
		t.Fatalf("decoded Node.Next = %T, want *btf.Pointer", decodedNode.Members[1].Type)
	}
	if decodedTag, ok := decodedPtr.Target.(*btf.TypeTag); !ok || decodedTag.Value != "arena" {
		t.Fatalf("decoded Node.Next target = %#v, want arena TypeTag", decodedPtr.Target)
	}

	// Verify TagNullableProjectionPointers wraps pointer fields with "nullable" and is idempotent.
	u32 := btfInt("u32", 4, 0)
	proj := &KernelProjection{
		GoName: "ProjTask",
		Root: kpS("task_struct", 16,
			kpM("pid", 0, u32),
			kpM("mm", 64, btfPtr(&btf.Struct{Name: "mm_struct"})),
		),
		FieldTypes: map[string]btf.Type{
			"PID": u32,
			"MM":  btfPtr(&btf.Struct{Name: "mm_struct"}),
		},
	}
	TagNullableProjectionPointers(proj)
	TagNullableProjectionPointers(proj)
	mmPtr, ok := proj.Root.Members[1].Type.(*btf.Pointer)
	if !ok {
		t.Fatalf("proj mm member = %T, want *btf.Pointer", proj.Root.Members[1].Type)
	}
	nullTag, ok := mmPtr.Target.(*btf.TypeTag)
	if !ok || nullTag.Value != "nullable" {
		t.Fatalf("proj mm target = %#v, want nullable TypeTag", mmPtr.Target)
	}
	if _, nested := nullTag.Type.(*btf.TypeTag); nested {
		t.Fatalf("TagNullableProjectionPointers was not idempotent: %#v", nullTag)
	}
}

func TestBuildBTFKsymVarsAndWeakSymtab(t *testing.T) {
	u64 := btfInt("u64", 8, 0)
	u32 := btfInt("u32", 4, 0)
	fn := Function{
		Name:    "entry",
		Symbol:  "entry",
		Section: "xdp",
		Global:  true,
		Instructions: asm.Instructions{
			asm.LoadImm(asm.R0, 0, asm.DWord).WithSymbol("entry").WithReference("optional_flag"),
			asm.Return(),
		},
		Source: SourceLocation{FileName: "ksym.go", Line: "func entry()", LineCol: 1 << 10},
	}

	// Negative case: missing BTF type must fail cleanly.
	if _, _, _, err := BuildBTFObjectSections([]Function{fn}, nil, nil, nil, nil, binary.LittleEndian, "ruraq.dev", []KsymVar{{Name: "bad_sym", Weak: true}}); err == nil || !strings.Contains(err.Error(), "missing BTF type") {
		t.Fatalf("BuildBTFObjectSections(nil ksym type) err = %v, want missing BTF type", err)
	}

	// Positive case: strong + weak KsymVars round-trip through .BTF (.ksyms Datasec) and .symtab.
	ksymVars := []KsymVar{
		{Name: "jiffies", Type: u64, Weak: false},
		{Name: "optional_flag", Type: u32, Weak: true},
	}
	btfData, _, _, err := BuildBTFObjectSections([]Function{fn}, nil, nil, nil, nil, binary.LittleEndian, "ruraq.dev", ksymVars)
	if err != nil {
		t.Fatalf("BuildBTFObjectSections(ksymVars): %v", err)
	}
	spec, err := btf.LoadSpecFromReader(bytes.NewReader(btfData))
	if err != nil {
		t.Fatalf("btf.LoadSpecFromReader: %v", err)
	}
	var ds *btf.Datasec
	if err := spec.TypeByName(".ksyms", &ds); err != nil {
		t.Fatalf("missing .ksyms Datasec in BTF: %v", err)
	}
	if len(ds.Vars) != 2 {
		t.Fatalf(".ksyms vars = %d, want 2", len(ds.Vars))
	}
	for i, wantName := range []string{"jiffies", "optional_flag"} {
		v, ok := ds.Vars[i].Type.(*btf.Var)
		if !ok || v.Name != wantName || v.Linkage != btf.ExternVar {
			t.Fatalf(".ksyms[%d] = %#v, want ExternVar %q", i, ds.Vars[i].Type, wantName)
		}
	}

	// Full ELF emission: verify STB_GLOBAL vs STB_WEAK and R_BPF_64_64 relocation.
	prog := Program{
		Program: &ebpf.ProgramSpec{
			Name:         "entry",
			Type:         ebpf.XDP,
			AttachType:   ebpf.AttachXDP,
			SectionName:  "xdp",
			License:      "Dual BSD/GPL",
			Instructions: fn.Instructions,
		},
		HasContract:     true,
		FunctionSymbols: []string{"entry"},
		IncludeBTF:      true,
		BTFSources:      map[string]SourceLocation{"entry": fn.Source},
		KsymVars:        ksymVars,
	}
	elfBytes, err := WriteELFPrograms([]Program{prog}, nil, nil, binary.LittleEndian, true, "ruraq.dev")
	if err != nil {
		t.Fatalf("WriteELFPrograms(ksymVars): %v", err)
	}
	ef, err := elf.NewFile(bytes.NewReader(elfBytes))
	if err != nil {
		t.Fatalf("elf.NewFile: %v", err)
	}
	defer func() { _ = ef.Close() }()
	syms, err := ef.Symbols()
	if err != nil {
		t.Fatalf("elf.Symbols: %v", err)
	}
	binds := map[string]elf.SymBind{}
	for _, s := range syms {
		if s.Name == "jiffies" || s.Name == "optional_flag" {
			binds[s.Name] = elf.ST_BIND(s.Info)
		}
	}
	if binds["jiffies"] != elf.STB_GLOBAL {
		t.Fatalf("jiffies bind = %v, want STB_GLOBAL", binds["jiffies"])
	}
	if binds["optional_flag"] != elf.STB_WEAK {
		t.Fatalf("optional_flag bind = %v, want STB_WEAK", binds["optional_flag"])
	}
	if relSec := ef.Section(".relxdp"); relSec == nil {
		t.Fatalf("missing .relxdp relocation section for ksym reference")
	}
}

func TestBTFEnum64TypeTagOrderAndPointerTagRejection(t *testing.T) {
	// BTFTagPointer must always place TypeTag outside Const/Volatile (PTR -> TYPE_TAG -> CONST -> T).
	inner := &btf.Const{Type: &btf.TypeTag{Value: "inner", Type: btfInt("u32", 4, 0)}}
	tagged := BTFTagPointer(btfPtr(inner), "outer")
	tt1, ok := tagged.Target.(*btf.TypeTag)
	if !ok || tt1.Value != "outer" {
		t.Fatalf("outer target = %#v, want TypeTag(outer)", tagged.Target)
	}
	tt2, ok := tt1.Type.(*btf.TypeTag)
	if !ok || tt2.Value != "inner" {
		t.Fatalf("second target = %#v, want hoisted TypeTag(inner)", tt1.Type)
	}
	if _, ok := tt2.Type.(*btf.Const); !ok {
		t.Fatalf("qualifier = %T, want *btf.Const inside TypeTag chain", tt2.Type)
	}

	// BTFTypeForGoWithEnum64 emits 8-byte btf.Enum when enabled, and falls back to Typedef->Int when disabled.
	pkg := types.NewPackage("example.com/e64", "e64")
	tn := types.NewTypeName(token.NoPos, pkg, "Mode64", nil)
	named := types.NewNamed(tn, types.Typ[types.Int64], nil)
	pkg.Scope().Insert(tn)
	pkg.Scope().Insert(types.NewConst(token.NoPos, pkg, "ModeA", named, constant.MakeInt64(-1)))
	pkg.Scope().Insert(types.NewConst(token.NoPos, pkg, "ModeB", named, constant.MakeInt64(1<<40)))
	sizes := types.SizesFor("gc", "amd64")

	fallback, err := BTFTypeForGoWithEnum64(named, "ruraq.dev", sizes, false)
	if err != nil {
		t.Fatalf("BTFTypeForGoWithEnum64(false): %v", err)
	}
	if _, ok := fallback.(*btf.Typedef); !ok {
		t.Fatalf("disabled enum64 fallback = %T, want *btf.Typedef", fallback)
	}

	enum64, err := BTFTypeForGoWithEnum64(named, "ruraq.dev", sizes, true)
	if err != nil {
		t.Fatalf("BTFTypeForGoWithEnum64(true): %v", err)
	}
	ev, ok := enum64.(*btf.Enum)
	if !ok || ev.Size != 8 || !ev.Signed || len(ev.Values) != 2 {
		t.Fatalf("enabled enum64 = %#v, want signed 8-byte Enum with 2 values", enum64)
	}

	// ResolveKernelProjectionFromReference rejects direct deref of __user and __percpu pointers,
	// while permitting raw uintptr address reads.
	u32 := btfInt("u32", 4, 0)
	u64 := btfInt("u64", 8, 0)
	leafStruct := kpS("user_buf", 4, kpM("val", 0, u32))
	refRoot := kpS("task_like", 16,
		kpM("uptr", 0, btfPtr(&btf.TypeTag{Value: "user", Type: leafStruct})),
		kpM("pcpu", 64, btfPtr(&btf.TypeTag{Value: "percpu", Type: leafStruct})),
	)

	// Direct deref of __user pointer must fail.
	userProj := &KernelProjection{
		GoName:     "UserDeref",
		Root:       &btf.Struct{Name: "task_like"},
		Fields:     map[string]string{"Val": "uptr.val"},
		FieldTypes: map[string]btf.Type{"Val": u32},
	}
	if err := ResolveKernelProjectionFromReference(userProj, btfPtr(refRoot)); err == nil || !strings.Contains(err.Error(), "__user") {
		t.Fatalf("ResolveKernelProjectionFromReference(__user deref) = %v, want __user error", err)
	}

	// Direct deref of __percpu pointer must fail.
	percpuProj := &KernelProjection{
		GoName:     "PercpuDeref",
		Root:       &btf.Struct{Name: "task_like"},
		Fields:     map[string]string{"Val": "pcpu.val"},
		FieldTypes: map[string]btf.Type{"Val": u32},
	}
	if err := ResolveKernelProjectionFromReference(percpuProj, btfPtr(refRoot)); err == nil || !strings.Contains(err.Error(), "__percpu") {
		t.Fatalf("ResolveKernelProjectionFromReference(__percpu deref) = %v, want __percpu error", err)
	}

	// Raw uintptr read of __user pointer must succeed.
	rawAddrProj := &KernelProjection{
		GoName:     "UserRawAddr",
		Root:       &btf.Struct{Name: "task_like"},
		Fields:     map[string]string{"Addr": "uptr"},
		FieldTypes: map[string]btf.Type{"Addr": u64},
	}
	if err := ResolveKernelProjectionFromReference(rawAddrProj, btfPtr(refRoot)); err != nil {
		t.Fatalf("ResolveKernelProjectionFromReference(raw uintptr) unexpected error: %v", err)
	}
}

func TestStripFlavorSuffixAndMMapable(t *testing.T) {
	if got := StripFlavorSuffix("bpf_sock_destroy___v2"); got != "bpf_sock_destroy" {
		t.Fatalf("StripFlavorSuffix = %q, want bpf_sock_destroy", got)
	}
	if got := StripFlavorSuffix("bpf_sock_destroy"); got != "bpf_sock_destroy" {
		t.Fatalf("StripFlavorSuffix(plain) = %q, want bpf_sock_destroy", got)
	}
	rcu := KptrRCUType(&btf.Struct{Name: "task_struct"})
	ptr, ok := rcu.(*btf.Pointer)
	if !ok {
		t.Fatalf("KptrRCUType returned %T, want *btf.Pointer", rcu)
	}
	tag, ok := ptr.Target.(*btf.TypeTag)
	if !ok || tag.Value != "kptr_rcu" {
		t.Fatalf("KptrRCUType target = %#v, want TypeTag(kptr_rcu)", ptr.Target)
	}

	// BPF_F_MMAPABLE (1<<10) is set iff DataSection has Variables.
	maps := map[string]*ebpf.MapSpec{
		".rodata": {Name: ".rodata", Type: ebpf.Array, KeySize: 4},
		".bss":    {Name: ".bss", Type: ebpf.Array, KeySize: 4},
	}
	descs := map[string]MapDescriptor{
		".rodata": {Name: ".rodata", DataSection: true},
		".bss":    {Name: ".bss", DataSection: true},
	}
	secs := []DataSection{
		{Name: ".rodata", Data: make([]byte, 8), Size: 8, Align: 8, Variables: []DataVariable{{Name: "cfg", Offset: 0, Size: 8}}},
		{Name: ".bss", Size: 8, Align: 8, NoBits: true},
	}
	normMaps, _, err := normDataMaps(maps, descs, secs)
	if err != nil {
		t.Fatalf("normDataMaps: %v", err)
	}
	const bpfFMMapable uint32 = 1 << 10
	if normMaps[".rodata"].Flags&bpfFMMapable == 0 {
		t.Fatalf(".rodata with vars missing BPF_F_MMAPABLE: flags=%#x", normMaps[".rodata"].Flags)
	}
	if normMaps[".bss"].Flags&bpfFMMapable != 0 {
		t.Fatalf(".bss without vars unexpectedly set BPF_F_MMAPABLE: flags=%#x", normMaps[".bss"].Flags)
	}
}

func TestGlobalSubprogArgTagsAndPercpuKptr(t *testing.T) {
	pkg := types.NewPackage("ruraq.dev", "ruraq")
	xdpObj := types.NewTypeName(0, pkg, "XDP", nil)
	xdpNamed := types.NewNamed(xdpObj, types.NewStruct(nil, nil), nil)
	taskObj := types.NewTypeName(0, pkg, "Task", nil)
	taskNamed := types.NewNamed(taskObj, types.NewStruct(nil, nil), nil)

	params := []FuncParam{
		{Name: "ctx", Type: types.NewPointer(xdpNamed)},
		{Name: "t", Type: types.NewPointer(taskNamed)},
		{Name: "arenaPtr", Type: types.NewPointer(types.Typ[types.Uint64])},
		{Name: "optPtr", Type: types.NewPointer(types.Typ[types.Uint32])},
		{Name: "reqPtr", Type: types.NewPointer(types.Typ[types.Uint32])},
		{Name: "scalar", Type: types.Typ[types.Uint64]},
	}
	paramTags := BuildGlobalSubprogArgTags(params, "ruraq.dev", map[int]bool{2: true}, map[int]bool{3: true})
	if len(paramTags) != len(params) {
		t.Fatalf("paramTags len = %d, want %d", len(paramTags), len(params))
	}
	wantTags := [][]string{
		{"arg:ctx"},
		{"arg:trusted"},
		{"arg:arena"},
		{"arg:nullable"},
		{"arg:nonnull"},
		nil,
	}
	for i, want := range wantTags {
		if !slices.Equal(paramTags[i], want) {
			t.Fatalf("paramTags[%d] = %v, want %v", i, paramTags[i], want)
		}
	}

	fn, err := FunctionBTFMetadata(FuncSignature{
		Name:      "global_helper",
		Params:    params,
		ParamTags: paramTags,
		Tags:      []string{"bpf_fastcall"},
		Result:    types.Typ[types.Uint32],
	}, "ruraq.dev", types.SizesFor("gc", "amd64"))
	if err != nil {
		t.Fatalf("FunctionBTFMetadata: %v", err)
	}
	b, err := btf.NewBuilder([]btf.Type{fn}, nil)
	if err != nil {
		t.Fatalf("btf.NewBuilder: %v", err)
	}
	raw, err := b.Marshal(nil, nil)
	if err != nil {
		t.Fatalf("b.Marshal: %v", err)
	}
	spec, err := btf.LoadSpecFromReader(bytes.NewReader(raw))
	if err != nil {
		t.Fatalf("btf.LoadSpecFromReader: %v", err)
	}
	var decoded *btf.Func
	if err := spec.TypeByName("global_helper", &decoded); err != nil {
		t.Fatalf("TypeByName(global_helper): %v", err)
	}
	if !slices.Equal(decoded.Tags, []string{"bpf_fastcall"}) {
		t.Fatalf("decoded.Tags = %v, want [bpf_fastcall]", decoded.Tags)
	}
	for i, want := range wantTags {
		if !slices.Equal(decoded.ParamTags[i], want) {
			t.Fatalf("decoded.ParamTags[%d] = %v, want %v", i, decoded.ParamTags[i], want)
		}
	}

	pk := PercpuKptrType(&btf.Struct{Name: "my_percpu"})
	pPtr, ok := pk.(*btf.Pointer)
	if !ok {
		t.Fatalf("PercpuKptrType returned %T, want *btf.Pointer", pk)
	}
	pTag, ok := pPtr.Target.(*btf.TypeTag)
	if !ok || pTag.Value != "percpu_kptr" {
		t.Fatalf("PercpuKptrType target = %#v, want TypeTag(percpu_kptr)", pPtr.Target)
	}

	up := UptrType(&btf.Struct{Name: "user_state"})
	uPtr, ok := up.(*btf.Pointer)
	if !ok {
		t.Fatalf("UptrType returned %T, want *btf.Pointer", up)
	}
	uTag, ok := uPtr.Target.(*btf.TypeTag)
	if !ok || uTag.Value != "uptr" {
		t.Fatalf("UptrType target = %#v, want TypeTag(uptr)", uPtr.Target)
	}
}

func TestBuildBTFObjectSectionsPrunesAndDeduplicatesExternKfuncs(t *testing.T) {
	u32 := btfInt("u32", 4, 0)
	s32 := btfInt("int", 4, btf.Signed)

	// Build a deep kernel-like transitive graph behind struct bpf_ksock *
	// (including a recursive struct node -> node * cycle).
	recNode := &btf.Struct{Name: "recursive_node", Size: 8}
	recNode.Members = []btf.Member{{Name: "next", Type: btfPtr(recNode)}}
	deepNet := &btf.Struct{Name: "net", Size: 16, Members: []btf.Member{
		{Name: "head", Type: btfPtr(recNode)},
		{Name: "count", Type: u32, Offset: 64},
	}}
	fullKsock := &btf.Struct{Name: "bpf_ksock", Size: 16, Members: []btf.Member{
		{Name: "net", Type: btfPtr(deepNet)},
		{Name: "flags", Type: u32, Offset: 64},
	}}
	fullAddrUnion := &btf.Union{Name: "bpf_ksock_addr", Size: 16, Members: []btf.Member{
		{Name: "v4", Type: u32},
		{Name: "raw", Type: btfInt("u64", 8, 0)},
	}}
	byValUnion := &btf.Union{Name: "val_union", Size: 8, Members: []btf.Member{
		{Name: "a", Type: s32},
		{Name: "b", Type: btfInt("u64", 8, 0)},
	}}
	sharedTask := &btf.Struct{Name: "task_struct", Size: 16, Members: []btf.Member{
		{Name: "pid", Type: s32},
		{Name: "tgid", Type: s32, Offset: 32},
	}}

	fullKsockSend := &btf.Func{
		Name:    "bpf_ksock_send",
		Linkage: btf.ExternFunc,
		Tags:    []string{"bpf_kfunc"},
		Type: &btf.FuncProto{
			Return: s32,
			Params: []btf.FuncParam{
				{Name: "ks", Type: btfPtr(fullKsock)},
				{Name: "addr", Type: btfPtr(&btf.Const{Type: fullAddrUnion})},
				{Name: "data__sz", Type: u32},
			},
		},
		ParamTags: [][]string{{"trusted"}, nil, nil},
	}
	opaqueKsockSend := &btf.Func{
		Name:    "bpf_ksock_send",
		Linkage: btf.ExternFunc,
		Type: &btf.FuncProto{
			Return: s32,
			Params: []btf.FuncParam{
				{Name: "ks", Type: btfPtr(&btf.Struct{Name: "bpf_ksock"})},
				{Name: "addr", Type: btfPtr(&btf.Const{Type: &btf.Union{Name: "bpf_ksock_addr"}})},
				{Name: "data__sz", Type: u32},
			},
		},
	}
	valAndTaskKfunc := &btf.Func{
		Name:    "bpf_task_helper",
		Linkage: btf.ExternFunc,
		Type: &btf.FuncProto{
			Return: s32,
			Params: []btf.FuncParam{
				{Name: "t", Type: btfPtr(sharedTask)},
				{Name: "u", Type: byValUnion}, // passed by value: must keep full layout
			},
		},
	}

	entryFn := Function{
		Name:    "entry",
		Section: "lsm.s/socket_bind",
		Source:  SourceLocation{FileName: "test.go", Line: "func entry()", LineCol: 1 << 10},
		Instructions: asm.Instructions{
			asm.Mov.Imm(asm.R0, 0).WithSymbol("entry"),
			asm.Return(),
		},
	}
	relos := []CORERelocation{{
		Symbol:     "entry",
		TargetType: sharedTask,
		Accessor:   "0:0",
		Kind:       0,
	}}
	// Map with a kptr field to verify kptr TypeTag survives intact.
	kptrVal := &btf.Struct{Name: "sock_slot", Size: 8, Members: []btf.Member{
		{Name: "conn", Type: btfPtr(&btf.TypeTag{Value: "kptr", Type: &btf.Struct{Name: "bpf_ksock"}})},
	}}
	maps := map[string]MapDescriptor{
		"sockets": {
			Kind:       ebpf.Array,
			MaxEntries: 1,
			KeyBTF:     u32,
			ValueBTF:   kptrVal,
		},
	}
	kfuncs := []string{"bpf_ksock_send", "bpf_task_helper"}

	// 1. Reversed arrival order ([full, opaque] vs [opaque, full]) must produce
	// byte-for-byte identical .BTF output.
	btfAB, _, _, err := BuildBTFObjectSections([]Function{entryFn}, relos, []btf.Type{fullKsockSend, opaqueKsockSend, valAndTaskKfunc}, kfuncs, maps, binary.LittleEndian, "ruraq.dev")
	if err != nil {
		t.Fatalf("BuildBTFObjectSections(full, opaque): %v", err)
	}
	btfBA, _, _, err := BuildBTFObjectSections([]Function{entryFn}, relos, []btf.Type{opaqueKsockSend, fullKsockSend, valAndTaskKfunc}, kfuncs, maps, binary.LittleEndian, "ruraq.dev")
	if err != nil {
		t.Fatalf("BuildBTFObjectSections(opaque, full): %v", err)
	}
	if !bytes.Equal(btfAB, btfBA) {
		t.Fatalf("BTF output depended on extern arrival order: len %d vs %d", len(btfAB), len(btfBA))
	}

	spec, err := btf.LoadSpecFromReader(bytes.NewReader(btfAB))
	if err != nil {
		t.Fatalf("LoadSpecFromReader: %v", err)
	}

	// 2. Transitive kernel types behind bpf_ksock* (net, recursive_node) must NOT appear.
	var leakedNet *btf.Struct
	if err := spec.TypeByName("net", &leakedNet); err == nil {
		t.Fatalf("transitive kernel struct net leaked into .BTF")
	}
	var leakedNode *btf.Struct
	if err := spec.TypeByName("recursive_node", &leakedNode); err == nil {
		t.Fatalf("transitive recursive_node leaked into .BTF")
	}

	// 3. Exactly one bpf_ksock_send extern func, compatible with the full kernel
	// prototype and preserving tags + param tags + param names.
	var sendFn *btf.Func
	if err := spec.TypeByName("bpf_ksock_send", &sendFn); err != nil {
		t.Fatalf("missing bpf_ksock_send: %v", err)
	}
	if err := btf.CheckTypeCompatibility(sendFn.Type, fullKsockSend.Type); err != nil {
		t.Fatalf("pruned bpf_ksock_send incompatible with full kernel proto: %v", err)
	}
	if !slices.Equal(sendFn.Tags, []string{"bpf_kfunc"}) || len(sendFn.ParamTags) != 3 || !slices.Equal(sendFn.ParamTags[0], []string{"trusted"}) {
		t.Fatalf("tags/paramTags lost on bpf_ksock_send: tags=%v paramTags=%v", sendFn.Tags, sendFn.ParamTags)
	}
	sendProto := sendFn.Type.(*btf.FuncProto)
	if sendProto.Params[2].Name != "data__sz" {
		t.Fatalf("param name = %q, want data__sz", sendProto.Params[2].Name)
	}
	// Verify zero duplicate bpf_ksock_send declarations exist anywhere in the spec.
	sendCount := 0
	for typ, iterErr := range spec.All() {
		if iterErr != nil {
			t.Fatal(iterErr)
		}
		if fn, ok := typ.(*btf.Func); ok && fn.Name == "bpf_ksock_send" {
			sendCount++
		}
	}
	if sendCount != 1 {
		t.Fatalf("found %d bpf_ksock_send BTF entries, want 1", sendCount)
	}

	// 4. Shared CO-RE type (task_struct) must keep its full layout (pid/tgid members).
	var decTask *btf.Struct
	if err := spec.TypeByName("task_struct", &decTask); err != nil {
		t.Fatalf("missing shared CO-RE task_struct: %v", err)
	}
	if len(decTask.Members) != 2 || decTask.Size != 16 {
		t.Fatalf("shared CO-RE task_struct was pruned: size=%d members=%d", decTask.Size, len(decTask.Members))
	}

	// 5. Value-passed union (val_union) must keep its full layout, while
	// pointer-referenced union (bpf_ksock_addr) is pruned to an empty union stub.
	var decValUnion *btf.Union
	if err := spec.TypeByName("val_union", &decValUnion); err != nil {
		t.Fatalf("missing by-value union val_union: %v", err)
	}
	if len(decValUnion.Members) != 2 || decValUnion.Size != 8 {
		t.Fatalf("by-value union was pruned: size=%d members=%d", decValUnion.Size, len(decValUnion.Members))
	}
	var decAddrUnion *btf.Union
	if err := spec.TypeByName("bpf_ksock_addr", &decAddrUnion); err != nil {
		t.Fatalf("missing pointer-referenced union bpf_ksock_addr: %v", err)
	}
	if len(decAddrUnion.Members) != 0 {
		t.Fatalf("pointer-referenced bpf_ksock_addr not pruned: members=%d", len(decAddrUnion.Members))
	}

	// 6. kptr TypeTag in map value must remain intact.
	var decSlot *btf.Struct
	if err := spec.TypeByName("sock_slot", &decSlot); err != nil {
		t.Fatalf("missing map value struct sock_slot: %v", err)
	}
	ptr, ok := decSlot.Members[0].Type.(*btf.Pointer)
	if !ok {
		t.Fatalf("sock_slot.conn = %T, want *btf.Pointer", decSlot.Members[0].Type)
	}
	tt, ok := ptr.Target.(*btf.TypeTag)
	if !ok || tt.Value != "kptr" {
		t.Fatalf("sock_slot.conn target = %#v, want TypeTag(kptr)", ptr.Target)
	}
}

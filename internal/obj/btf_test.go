// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package obj

import (
	"bytes"
	"encoding/binary"
	"fmt"
	"strings"
	"testing"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/asm"
	"github.com/cilium/ebpf/btf"
	"golang.org/x/sys/unix"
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
			functions := []Function{{Name: "fixture", Section: "xdp", Value: test.base,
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

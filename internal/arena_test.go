// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package internal

import (
	"bytes"
	"encoding/binary"
	"go/constant"
	"go/token"
	"go/types"
	"testing"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/asm"
)

func TestArenaOwnershipUsesMIRValueIDs(t *testing.T) {
	function := &FunctionIR{Values: []*ValueIR{nil}}
	allocation := &InstructionIR{ID: 1, Operation: IROpCall}
	function.Values = append(function.Values, &ValueIR{
		ID: 1, Kind: ValInstr, Function: function, Def: allocation,
		Type: types.NewPointer(types.Typ[types.Uint32]),
	})
	fieldAddress := &InstructionIR{ID: 2, Operation: IROpFieldAddr, Args: []ValueID{allocation.ID}}
	function.Values = append(function.Values, &ValueIR{
		ID: 2, Kind: ValInstr, Function: function, Def: fieldAddress,
		Type: types.NewPointer(types.Typ[types.Uint32]),
	})
	phi := &InstructionIR{
		ID: 3, Operation: IROpPhi,
		PhiEdges: []PhiEdgeIR{{Value: fieldAddress.ID}, {Value: allocation.ID}},
	}
	function.Values = append(function.Values, &ValueIR{
		ID: 3, Kind: ValInstr, Function: function, Def: phi,
		Type: types.NewPointer(types.Typ[types.Uint32]),
	})
	plan := &arenaFunctionPlan{calls: map[*InstructionIR]arenaOperation{
		allocation: {Kind: arenaAllocatePages},
	}}

	if got := arenaAllocationOrigin(function, allocation.ID, plan); got != allocation {
		t.Fatalf("arenaAllocationOrigin() = %p, want allocation %p", got, allocation)
	}
	if !arenaValueHasOrigin(function, phi.ID, allocation.ID, make(map[ValueID]bool)) {
		t.Fatal("arenaValueHasOrigin() = false for phi containing an arena pointer")
	}
	if arenaValueHasOrigin(function, fieldAddress.ID, ValueID(99), make(map[ValueID]bool)) {
		t.Fatal("arenaValueHasOrigin() = true for an unrelated allocation")
	}
}

func TestArenaPageCountUsesMIRConstants(t *testing.T) {
	function := &FunctionIR{Values: []*ValueIR{nil}}
	pages := function.NewConst(constant.MakeInt64(4), types.Typ[types.Int])
	got, err := arenaPageCount(function, pages, 16)
	if err != nil || got != 4 {
		t.Fatalf("arenaPageCount() = (%d, %v), want (4, nil)", got, err)
	}
	if _, err := arenaPageCount(function, pages, 3); err == nil {
		t.Fatal("arenaPageCount() accepted a count above the map capacity")
	}
	if _, err := arenaPageCount(function, NoValue, 16); err == nil {
		t.Fatal("arenaPageCount() accepted a missing value")
	}
}

func TestArenaNilCheckUsesMIRValues(t *testing.T) {
	function := &FunctionIR{Values: []*ValueIR{nil}}
	allocation := &InstructionIR{ID: 1, Operation: IROpCall}
	function.Values = append(function.Values, &ValueIR{ID: 1, Kind: ValInstr, Function: function, Def: allocation})
	nilValue := function.NewConst(nil, types.NewPointer(types.Typ[types.Byte]))
	comparison := &InstructionIR{ID: 3, Operation: IROpBinOp, Token: token.NEQ, Args: []ValueID{allocation.ID, nilValue}}
	function.Values = append(function.Values, &ValueIR{ID: 3, Kind: ValInstr, Function: function, Def: comparison})
	if !arenaIsNilComparison(function, comparison, allocation.ID) {
		t.Fatal("arenaIsNilComparison() = false for pointer != nil")
	}
	if got, want := splitArenaLife(function, objectLifeNil|objectLifeOwned, comparison.ID, allocation.ID); got != objectLifeOwned || want != objectLifeNil {
		t.Fatalf("splitArenaLife() = (%b, %b), want (%b, %b)", got, want, objectLifeOwned, objectLifeNil)
	}
}

func TestArenaAllocationObjectMetadata(t *testing.T) {
	object, err := testCompileObject("testdata/objects.go", "ArenaAllocateRelease", ebpf.Syscall, &Options{License: "GPL", EnableBTF: true})
	if err != nil {
		t.Fatalf("compile arena entry: %v", err)
	}
	collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("parse arena ELF and BTF: %v", err)
	}
	program := collection.Programs["ArenaAllocateRelease"]
	if program == nil {
		t.Fatalf("programs = %v, want ArenaAllocateRelease", collection.Programs)
	}
	arena := collection.Maps["ArenaRecords"]
	if arena == nil || arena.Type != ebpf.Arena || arena.KeySize != 0 || arena.ValueSize != 0 || arena.MaxEntries != 16 || arena.MapExtra != 0x1_0000_0000 || arena.Flags&bpfFlagMMapable == 0 {
		t.Fatalf("ArenaRecords spec = %#v, want arena map with 16 pages and BPF_F_MMAPABLE", arena)
	}
	var allocate, release, casts int
	allocateIndex, nilCheckIndex, firstCastIndex, releaseIndex := -1, -1, -1, -1
	for index, instruction := range program.Instructions {
		if instruction.IsKfuncCall() {
			switch instruction.Reference() {
			case "bpf_arena_alloc_pages":
				allocate++
				allocateIndex = index
			case "bpf_arena_free_pages":
				release++
				releaseIndex = index
			}
		}
		if instruction.OpCode.Class().IsJump() && instruction.OpCode.JumpOp() == asm.JEq && instruction.Constant == 0 && allocateIndex >= 0 && nilCheckIndex < 0 {
			nilCheckIndex = index
		}
		if isArenaAddressSpaceCast(instruction) {
			casts++
			if firstCastIndex < 0 {
				firstCastIndex = index
			}
		}
	}
	if allocate != 1 || release != 1 {
		t.Fatalf("arena kfunc calls = alloc:%d free:%d, want exactly one each", allocate, release)
	}
	if casts < 2 {
		t.Fatalf("arena address-space casts = %d, want a cast before memory access and before release; instructions:\n%s", casts, program.Instructions)
	}
	if nilCheckIndex < 0 || firstCastIndex <= nilCheckIndex {
		t.Fatalf("first arena cast index = %d, nil check index = %d; cast must follow the allocation's nil check", firstCastIndex, nilCheckIndex)
	}
	if releaseIndex <= firstCastIndex {
		t.Fatalf("arena release index = %d, first cast index = %d; arena pointer must be classified before release", releaseIndex, firstCastIndex)
	}
}

func TestArenaDeferredRelease(t *testing.T) {
	object, err := testCompileObject("testdata/objects.go", "ArenaDeferredRelease", ebpf.Syscall, &Options{License: "GPL", EnableBTF: true})
	if err != nil {
		t.Fatalf("compile deferred arena release: %v", err)
	}
	collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("parse deferred arena release object: %v", err)
	}
	program := collection.Programs["ArenaDeferredRelease"]
	if program == nil {
		t.Fatalf("programs = %v, want ArenaDeferredRelease", collection.Programs)
	}
	var allocate, release int
	for _, instruction := range program.Instructions {
		if !instruction.IsKfuncCall() {
			continue
		}
		switch instruction.Reference() {
		case "bpf_arena_alloc_pages":
			allocate++
		case "bpf_arena_free_pages":
			release++
		}
	}
	if allocate != 1 || release != 3 {
		t.Fatalf("deferred arena kfunc calls = alloc:%d free:%d, want one allocation and a release on each of three return paths", allocate, release)
	}
}

func TestArenaAllocPagesSupportsLargerObjects(t *testing.T) {
	object, err := testCompileObject("testdata/objects.go", "ArenaAllocPagesLarge", ebpf.Syscall, &Options{License: "GPL", EnableBTF: true})
	if err != nil {
		t.Fatalf("compile multi-page arena allocation: %v", err)
	}
	collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("parse multi-page arena object: %v", err)
	}
	program := collection.Programs["ArenaAllocPagesLarge"]
	if program == nil {
		t.Fatalf("programs = %v, want ArenaAllocPagesLarge", collection.Programs)
	}
	var allocate, release bool
	for _, instruction := range program.Instructions {
		if !instruction.IsKfuncCall() {
			continue
		}
		switch instruction.Reference() {
		case "bpf_arena_alloc_pages":
			allocate = true
		case "bpf_arena_free_pages":
			release = true
		}
	}
	if !allocate || !release {
		t.Fatalf("multi-page arena kfuncs = (allocate %t, release %t), want both", allocate, release)
	}
}

func TestMarshalArenaAddressSpaceCast(t *testing.T) {
	for _, test := range []struct {
		name      string
		byteOrder binary.ByteOrder
		want      []byte
	}{
		{
			name:      "little endian",
			byteOrder: binary.LittleEndian,
			want:      []byte{0xbf, 0x11, 0x01, 0x00, 0x01, 0x00, 0x00, 0x00},
		},
		{
			name:      "big endian",
			byteOrder: binary.BigEndian,
			want:      []byte{0xbf, 0x11, 0x00, 0x01, 0x00, 0x00, 0x00, 0x01},
		},
	} {
		t.Run(test.name, func(t *testing.T) {
			instructions, _, err := marshalObjectFunction(
				objectFunction{Instructions: asm.Instructions{
					asm.LoadImm(asm.R0, 1<<40, asm.DWord),
					arenaAddressSpaceCast(asm.R1),
				}},
				nil,
				nil,
				nil,
				nil,
				nil,
				"",
				0,
				test.byteOrder,
			)
			if err != nil {
				t.Fatalf("marshal arena address-space cast: %v", err)
			}
			if len(instructions) != 3*asm.InstructionSize {
				t.Fatalf("encoded instruction size = %d, want one wide load and one cast", len(instructions))
			}
			cast := instructions[len(instructions)-asm.InstructionSize:]
			if !bytes.Equal(cast, test.want) {
				t.Fatalf("encoded arena address-space cast = % x, want % x", cast, test.want)
			}
		})
	}
}

func TestRestoreArenaAddressSpaceCastAfterNormalizedMarshal(t *testing.T) {
	// Cilium v0.22 normalizes this MOV's reserved offset to zero. The object
	// writer must restore it after Marshal and before writing the ELF section.
	encoded := []byte{
		0x18, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00,
		0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
		0xbf, 0x11, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00,
	}
	code := asm.Instructions{asm.LoadImm(asm.R0, 1, asm.DWord), arenaAddressSpaceCast(asm.R1)}
	if err := restoreArenaAddressSpaceCasts(code, encoded, binary.LittleEndian); err != nil {
		t.Fatalf("restore arena address-space cast: %v", err)
	}
	want := []byte{
		0x18, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00,
		0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
		0xbf, 0x11, 0x01, 0x00, 0x01, 0x00, 0x00, 0x00,
	}
	if !bytes.Equal(encoded, want) {
		t.Fatalf("restored arena address-space cast = % x, want % x", encoded, want)
	}
}

func TestArenaOwnershipRejectsUnprovenLifetimes(t *testing.T) {
	tests := []struct {
		entry string
		want  string
	}{
		{entry: "ArenaLeakRejected", want: "not freed"},
		{entry: "ArenaDeferredDoubleReleaseRejected", want: "registered more than once"},
		{entry: "ArenaDeferredAndManualReleaseRejected", want: "conflicts with a deferred release"},
		{entry: "ArenaDoubleFreeRejected", want: "release the same allocation more than once"},
		{entry: "ArenaUseAfterFreeRejected", want: "dereference requires a non-nil check and a live allocation"},
		{entry: "ArenaDerivedPointerUseAfterFreeRejected", want: "dereference requires a non-nil check and a live allocation"},
		{entry: "ArenaEscapeRejected", want: "aliases, returns, stores"},
		{entry: "ArenaWrongMapRejected", want: "receiver and pointer type must match"},
		{entry: "ArenaDynamicPageCountRejected", want: "compile-time constant"},
		{entry: "ArenaAllocLargeRejected", want: "fit in one 4 KiB page"},
		{entry: "ArenaTooManyPagesRejected", want: "MaxPages must not exceed 65536"},
		{entry: "ArenaBadMapExtraRejected", want: "aligned to 64 KiB"},
		{entry: "ArenaCrossMapExtraRejected", want: "within one 4 GiB address window"},
	}
	for _, test := range tests {
		t.Run(test.entry, func(t *testing.T) {
			_, err := testCompileObject("testdata/objects.go", test.entry, ebpf.Syscall, &Options{License: "GPL", EnableBTF: true})
			if err == nil {
				t.Fatal("CompileObject() succeeded; want ownership rejection")
			}
			if !bytes.Contains([]byte(err.Error()), []byte(test.want)) {
				t.Fatalf("CompileObject() error = %v, want substring %q", err, test.want)
			}
		})
	}
}

func TestArenaRequiresObjectOutput(t *testing.T) {
	_, err := testCompileFile("testdata/objects.go", "ArenaAllocateRelease", ebpf.Syscall)
	if err == nil {
		t.Fatal("CompileFile() succeeded; want arena object-output requirement")
	}
	if !bytes.Contains([]byte(err.Error()), []byte("requires CompileObject")) {
		t.Fatalf("CompileFile() error = %v, want CompileObject requirement", err)
	}
	collection, err := testCompileCollection("testdata/objects.go", "ArenaAllocateRelease", ebpf.Syscall)
	if err == nil || collection != nil {
		t.Fatalf("CompileCollection() = (%v, %v), want arena object-output rejection", collection, err)
	}
	if !bytes.Contains([]byte(err.Error()), []byte("requires CompileObject")) {
		t.Fatalf("CompileCollection() error = %v, want CompileObject requirement", err)
	}
}

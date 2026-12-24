// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package internal

import (
	"bytes"
	"encoding/binary"
	"go/types"
	"path/filepath"
	"strings"
	"testing"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/asm"
)

func TestKernel_Globals_PackageState(t *testing.T) {
	subject(t, subjectGlobals)
	t.Parallel()
	requireKernelTests(t)

	root := materializeModule(t, "globals_package")
	directory := filepath.Join(root, "app", "kernel")
	options := &Options{License: "GPL"}
	objects, err := CompilePackageELFs(directory, nil, "", options)
	if err != nil {
		t.Fatalf("compile globals package ELF: %v", err)
	}
	if len(objects) != 1 {
		t.Fatalf("globals package ELF count = %d, want one", len(objects))
	}
	object := objects[0].Object
	recordKernelPackageELF(t, "globals_package", objects[0])
	spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("parse globals package ELF: %v", err)
	}
	collection, err := ebpf.NewCollection(spec)
	recordKernelVerifierOutcome(t, err)
	if permissionUnavailable(err) {
		t.Fatalf("kernel XDP collection loading is unavailable in the enabled integration job: %s", formatKernelLoadError(err))
	}
	if err != nil {
		t.Fatalf("load globals package ELF: %s", formatKernelLoadError(err))
	}
	t.Cleanup(collection.Close)

	run := func(entry string, input []uint32, want uint32) {
		t.Helper()
		packet := xdpPacketWords(input...)
		output := make([]byte, len(packet))
		action, err := kernelProgramRun(t, collection.Programs[entry], &ebpf.RunOptions{Data: packet, DataOut: output})
		if err != nil {
			t.Fatalf("run %s with input %v: %v", entry, input, err)
		}
		if action != testXDPPass {
			t.Fatalf("%s action = %d, want XDP_PASS (%d)", entry, action, testXDPPass)
		}
		if got := binary.NativeEndian.Uint32(output[:4]); got != want {
			t.Fatalf("%s output word 0 with input %v = %d, want %d", entry, input, got, want)
		}
	}

	// The Go reference initializes derived from initial and reads the aggregate
	// settings value. Keep the literal result so fixture drift is visible.
	nativeDerived := uint32(9) + 3
	limits := [2]uint16{3, 7}
	nativeRead := nativeDerived + uint32(limits[0])
	if nativeRead != 15 {
		t.Fatalf("native global reference = %d, want 15", nativeRead)
	}
	run("ReadGlobals", []uint32{0, 0, 0}, 15)
	policySeed, policyDerived := uint32(6), uint32(0)
	policyDerived = policySeed * 4
	rootImported := policyDerived
	if rootImported != 24 {
		t.Fatalf("native cross-package initialization reference = %d, want 24", rootImported)
	}
	run("ReadImported", []uint32{0, 0, 0}, rootImported)
	run("ReadPolicyGlobal", []uint32{0, 0, 0}, policyDerived)

	// These are separate BPF entries in one package ELF. They must observe the
	// same .bss-backed counter, with no cross-entry helper calls.
	run("WriteGlobals", []uint32{0, 3, 0}, 3)
	run("ReadCounter", []uint32{0, 0, 0}, 3)
	run("WriteGlobals", []uint32{0, 2, 0}, 5)
	run("ReadCounter", []uint32{0, 0, 0}, 5)
}

func TestCompilePackageGlobals(t *testing.T) {
	root := materializeModule(t, "globals_package")
	stateFile := filepath.Join(root, "app", "kernel", "state.go")
	object, err := CompileObject(stateFile, "ReadGlobals", ebpf.XDP, &Options{License: "GPL"})
	if err != nil {
		t.Fatalf("compile ReadGlobals object: %v", err)
	}
	read, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("parse ReadGlobals ELF: %v", err)
	}
	if read.Programs["ReadGlobals"] == nil {
		t.Fatal("collection has no ReadGlobals program")
	}
	if _, ok := read.Maps[".rodata"]; !ok {
		t.Fatalf("GlobalStateRead maps = %v, want initialized .rodata", mapsNames(read.Maps))
	}
	if _, ok := read.Maps[".bss"]; ok {
		t.Fatalf("GlobalStateRead unexpectedly references .bss: %v", mapsNames(read.Maps))
	}
	rodataMap := read.Maps[".rodata"]
	if rodataMap.Flags&(1<<7) == 0 {
		t.Fatalf(".rodata flags = %#x, want BPF_F_RDONLY_PROG", rodataMap.Flags)
	}
	data := rodataMap.Contents
	if len(data) != 1 {
		t.Fatalf(".rodata contents = %v, want one initialized map value", data)
	}
	initial, ok := data[0].Value.([]byte)
	if !ok {
		t.Fatalf(".rodata initial value has type %T, want []byte", data[0].Value)
	}
	if len(initial) != 32 {
		t.Fatalf(".rodata initial value = % x, length %d; want 32 bytes", initial, len(initial))
	}
	want := make([]byte, 32)
	binary.LittleEndian.PutUint32(want[0:], 9)   // initial
	binary.LittleEndian.PutUint32(want[4:], 12)  // derived after package initialization
	binary.LittleEndian.PutUint32(want[8:], 5)   // config.Count
	want[12] = 2                                 // config.Mode
	binary.LittleEndian.PutUint16(want[14:], 3)  // config.Limits[0]
	binary.LittleEndian.PutUint16(want[16:], 7)  // config.Limits[1]
	binary.LittleEndian.PutUint32(want[20:], 24) // imported policy.Derived after dependency init
	binary.LittleEndian.PutUint32(want[24:], 6)  // policy.Seed
	binary.LittleEndian.PutUint32(want[28:], 24) // policy.Derived after init
	if !bytes.Equal(initial, want) {
		t.Fatalf(".rodata bytes = % x, want % x", initial, want)
	}
	initialVariable := read.Variables["initial"]
	if initialVariable == nil || !initialVariable.Constant() {
		t.Fatalf("initial variable = %v, want a .rodata variable; available variables = %v", initialVariable, read.Variables)
	}
	if err := initialVariable.Set(uint32(33)); err != nil {
		t.Fatalf("VariableSpec.Set() for .rodata global: %v", err)
	}
	if binary.LittleEndian.Uint32(initialVariable.Value) != 33 {
		t.Fatalf("rewritten .rodata initial = %v, want uint32(33)", initialVariable.Value)
	}

	write, err := CompileCollection(stateFile, "WriteGlobals", ebpf.XDP)
	if err != nil {
		t.Fatalf("compile WriteGlobals: %v", err)
	}
	if write.Programs["WriteGlobals"] == nil {
		t.Fatal("collection has no WriteGlobals program")
	}
	if write.Maps[".bss"] == nil {
		t.Errorf("WriteGlobals maps = %v, want .bss", mapsNames(write.Maps))
	}
	if write.Maps[".bss"].ValueSize != 4 || len(write.Maps[".bss"].Contents) != 0 {
		t.Errorf(".bss map = %#v, want four zero-initialized bytes without ELF file contents", write.Maps[".bss"])
	}

	program, err := CompileFile(stateFile, "ReadGlobals", ebpf.XDP)
	if err == nil || program != nil || !strings.Contains(err.Error(), "use CompileCollection or CompileObject") {
		t.Fatalf("CompileFile() = (%v, %v), want a global-state API diagnostic", program, err)
	}
}

func TestCompilePackageGlobalsRejectUnsupportedInitAtSource(t *testing.T) {
	root := materializeModule(t, "globals_init_unsupported")
	stateFile := filepath.Join(root, "app", "kernel", "state.go")
	collection, err := CompileCollection(stateFile, "ReadInitializedGlobal", ebpf.XDP)
	if err == nil || collection != nil {
		t.Fatalf("CompileCollection() = (%v, %v), want source-located unsupported-init error", collection, err)
	}
	if !strings.Contains(err.Error(), "state.go:") || !strings.Contains(err.Error(), "init assignment to value") || !strings.Contains(err.Error(), "*ast.CallExpr") {
		t.Fatalf("CompileCollection() error = %v, want source-located rejection of calculate() in init", err)
	}
}

func TestCompilePackageELFsSharesGlobalStorageAcrossEntries(t *testing.T) {
	root := materializeModule(t, "globals_package")
	directory := filepath.Join(root, "app", "kernel")
	objects, err := CompilePackageELFs(directory, nil, "", &Options{License: "GPL"})
	if err != nil {
		t.Fatalf("CompilePackageELFs(): %v", err)
	}
	if len(objects) != 1 {
		t.Fatalf("package ELF count = %d, want one", len(objects))
	}
	collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(objects[0].Object))
	if err != nil {
		t.Fatalf("parse package ELF through Cilium: %v", err)
	}
	if len(collection.Programs) != 5 {
		t.Fatalf("package ELF programs = %v, want five independent entries", collection.Programs)
	}
	if len(collection.Maps) != 3 || collection.Maps[".rodata"] == nil || collection.Maps[".data"] == nil || collection.Maps[".bss"] == nil {
		t.Fatalf("package ELF maps = %v, want shared .rodata, .data, and .bss", mapsNames(collection.Maps))
	}
	if collection.Maps[".rodata"].ValueSize != 32 || collection.Maps[".data"].ValueSize != 4 || collection.Maps[".bss"].ValueSize != 4 {
		t.Fatalf("package data map sizes = .rodata:%d .data:%d .bss:%d, want 32, 4, and 4", collection.Maps[".rodata"].ValueSize, collection.Maps[".data"].ValueSize, collection.Maps[".bss"].ValueSize)
	}
	for name, want := range map[string][]string{
		"ReadGlobals":      {".rodata"},
		"WriteGlobals":     {".bss", ".data"},
		"ReadCounter":      {".bss"},
		"ReadImported":     {".rodata"},
		"ReadPolicyGlobal": {".rodata"},
	} {
		program := collection.Programs[name]
		if program == nil || program.Type != ebpf.XDP {
			t.Fatalf("package ELF program %q = %#v, want independent XDP program", name, program)
		}
		got := make(map[string]bool)
		for _, instruction := range program.Instructions {
			if instruction.IsLoadFromMap() {
				got[instruction.Reference()] = true
			}
		}
		if len(got) != len(want) {
			t.Errorf("program %q map references = %v, want %v", name, got, want)
			continue
		}
		for _, reference := range want {
			if !got[reference] {
				t.Errorf("program %q does not reference shared %s map", name, reference)
			}
		}
	}
}

func TestGlobalOrParameterRootIRUsesValueIDs(t *testing.T) {
	global := &GlobalIR{Name: "counter"}
	fn := &FunctionIR{Values: []*ValueIR{
		nil,
		{ID: 1, Kind: ValGlobal, Global: global},
		{ID: 2, Kind: ValParam},
		{ID: 3, Kind: ValInstr, Def: &InstructionIR{
			ID: 3, Operation: IROpFieldAddr, Args: []ValueID{1},
		}},
		{ID: 4, Kind: ValInstr, Def: &InstructionIR{
			ID: 4, Operation: IROpPhi,
			PhiEdges: []PhiEdgeIR{{Value: 1}, {Value: 3}},
		}},
	}}

	gotGlobal, gotParameter, ok := globalOrParameterRootIR(fn, 3, make(map[ValueID]bool))
	if !ok || gotGlobal != global || gotParameter != NoValue {
		t.Fatalf("field address root = (%v, %d, %t), want (%p, 0, true)", gotGlobal, gotParameter, ok, global)
	}
	gotGlobal, gotParameter, ok = globalOrParameterRootIR(fn, 4, make(map[ValueID]bool))
	if !ok || gotGlobal != global || gotParameter != NoValue {
		t.Fatalf("same-root phi = (%v, %d, %t), want (%p, 0, true)", gotGlobal, gotParameter, ok, global)
	}
	fn.Values = append(fn.Values, &ValueIR{ID: 5, Kind: ValInstr, Def: &InstructionIR{
		ID: 5, Operation: IROpPhi,
		PhiEdges: []PhiEdgeIR{{Value: 1}, {Value: 2}},
	}})
	gotGlobal, gotParameter, ok = globalOrParameterRootIR(fn, 5, make(map[ValueID]bool))
	if ok || gotGlobal != nil || gotParameter != NoValue {
		t.Fatalf("mixed-root phi = (%v, %d, %t), want no proven root", gotGlobal, gotParameter, ok)
	}
}

func TestModifiedPackageGlobalsIRPropagatesThroughCalls(t *testing.T) {
	global := &GlobalIR{Name: "counter"}
	callee := &FunctionIR{
		Params: []ValueID{1},
		Values: []*ValueIR{
			nil,
			{ID: 1, Kind: ValParam},
			{ID: 2, Kind: ValInstr, Def: &InstructionIR{
				ID: 2, Operation: IROpStore, Args: []ValueID{1},
			}},
		},
		Blocks: []*BlockIR{{Instructions: []*InstructionIR{{
			ID: 2, Operation: IROpStore, Args: []ValueID{1},
		}}}},
	}
	caller := &FunctionIR{
		Values: []*ValueIR{
			nil,
			{ID: 1, Kind: ValGlobal, Global: global},
			{ID: 2, Kind: ValInstr, Def: &InstructionIR{
				ID: 2, Operation: IROpCall, Call: &CallCommonIR{
					StaticCallee: callee, Args: []ValueID{1},
				},
			}},
		},
		Blocks: []*BlockIR{{Instructions: []*InstructionIR{{
			ID: 2, Operation: IROpCall, Call: &CallCommonIR{
				StaticCallee: callee, Args: []ValueID{1},
			},
		}}}},
	}

	modified := modifiedPackageGlobalsIR([]*FunctionIR{caller, callee})
	if !modified[global] {
		t.Fatal("callee write through a parameter was not propagated to the package global")
	}
}

func TestGlobalLayoutStoresNativeAddresses(t *testing.T) {
	global := &GlobalIR{Name: "counter"}
	layout := newGlobalLayout()
	want := globalAddress{Section: ".bss", Offset: 8, Size: 4, Alignment: 4}
	layout.SetAddress(global, want)
	layout.MarkUsed(global)

	got, ok := layout.Address(global)
	if !ok || got != want {
		t.Fatalf("addressIR() = (%+v, %t), want (%+v, true)", got, ok, want)
	}
	if !layout.HasUsedGlobals() {
		t.Fatal("hasUsedGlobals() = false after marking a native global with a section")
	}
}

func TestRodataBuilderDedupAlignAndEmpty(t *testing.T) {
	empty := newRodataBuilder(nil)
	if _, ok := empty.Section(); ok {
		t.Fatal("empty rodataBuilder unexpectedly emitted a .rodata section")
	}

	b := newRodataBuilder(nil)
	off1, err := b.Intern(1, []byte("0123456789abcdefX")) // 17 bytes
	if err != nil || off1 != 0 {
		t.Fatalf("intern(17-byte string) = (%d, %v), want (0, nil)", off1, err)
	}
	offDup, err := b.Intern(1, []byte("0123456789abcdefX"))
	if err != nil || offDup != off1 {
		t.Fatalf("duplicate intern = (%d, %v), want (%d, nil)", offDup, err, off1)
	}
	arrBytes, align, ok := serializeRodataScalarArray(types.Typ[types.Uint32], make([]int64, 64), binary.LittleEndian)
	if !ok || align != 4 || len(arrBytes) != 256 {
		t.Fatalf("serializeRodataScalarArray([64]uint32) = (len=%d, align=%d, ok=%v), want (256, 4, true)", len(arrBytes), align, ok)
	}
	off2, err := b.Intern(align, arrBytes)
	if err != nil || off2 != 20 {
		t.Fatalf("intern([64]uint32 after 17-byte string) = (%d, %v), want (20, nil)", off2, err)
	}
	sec, ok := b.Section()
	if !ok || sec.Name != ".rodata" || sec.Align != 4 || len(sec.Data) != 276 {
		t.Fatalf("rodata section = (%+v, %v), want name=.rodata align=4 len=276", sec, ok)
	}
}

func TestRodataELFProperties(t *testing.T) {
	// 1. Deduplication & instruction budget: 4 lookups into 256-byte pop8tab -> 256-byte .rodata, < 250 insns.
	obj, err := testCompileObject("testdata/stdlib_math.go", "StdlibBitsOnesCount32", ebpf.XDP, &Options{License: "GPL"})
	if err != nil {
		t.Fatalf("compile StdlibBitsOnesCount32: %v", err)
	}
	spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(obj))
	if err != nil {
		t.Fatalf("load StdlibBitsOnesCount32 spec: %v", err)
	}
	ro := spec.Maps[".rodata"]
	if ro == nil || ro.ValueSize != 256 {
		t.Fatalf("StdlibBitsOnesCount32 .rodata = %+v, want ValueSize=256", ro)
	}
	if insns := len(spec.Programs["StdlibBitsOnesCount32"].Instructions); insns >= 250 {
		t.Fatalf("StdlibBitsOnesCount32 program.insns = %d, want < 250", insns)
	}

	// 2. Alignment: 17-byte string + [64]uint32 -> array at offset 20 and emits LDXW.
	alignObj, err := testCompileObject("testdata/stdlib_bytes.go", "RodataStringAndUint32Array", ebpf.XDP, &Options{License: "GPL"})
	if err != nil {
		t.Fatalf("compile RodataStringAndUint32Array: %v", err)
	}
	alignSpec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(alignObj))
	if err != nil {
		t.Fatalf("load RodataStringAndUint32Array spec: %v", err)
	}
	if ro := alignSpec.Maps[".rodata"]; ro == nil || ro.ValueSize != 276 {
		t.Fatalf("RodataStringAndUint32Array .rodata = %+v, want ValueSize=276 (17 + 3 pad + 256)", ro)
	}
	foundOffset20 := false
	foundLDXW := false
	for _, ins := range alignSpec.Programs["RodataStringAndUint32Array"].Instructions {
		if ins.IsLoadFromMap() && ins.Reference() == ".rodata" && uint64(ins.Constant)>>32 == 20 {
			foundOffset20 = true
		}
		if ins.OpCode.Class() == asm.LdXClass && ins.OpCode.Mode() == asm.MemMode && ins.OpCode.Size() == asm.Word {
			foundLDXW = true
		}
	}
	if !foundOffset20 || !foundLDXW {
		t.Fatalf("RodataStringAndUint32Array foundOffset20=%v foundLDXW=%v, want both true", foundOffset20, foundLDXW)
	}

	// 3. Constant-index folding: constStr[5] folds to immediate with no .rodata map.
	foldObj, err := testCompileObject("testdata/stdlib_bytes.go", "RodataConstIndexFold", ebpf.XDP, &Options{License: "GPL"})
	if err != nil {
		t.Fatalf("compile RodataConstIndexFold: %v", err)
	}
	foldSpec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(foldObj))
	if err != nil {
		t.Fatalf("load RodataConstIndexFold spec: %v", err)
	}
	if _, exists := foldSpec.Maps[".rodata"]; exists {
		t.Fatalf("RodataConstIndexFold emitted unexpected .rodata map")
	}

	// 4. Mutability guard: written package-level [32]uint32 stays in .data, not .rodata.
	mutObj, err := testCompileObject("testdata/stdlib_bytes.go", "RodataMutableArrayNotFrozen", ebpf.XDP, &Options{License: "GPL"})
	if err != nil {
		t.Fatalf("compile RodataMutableArrayNotFrozen: %v", err)
	}
	mutSpec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(mutObj))
	if err != nil {
		t.Fatalf("load RodataMutableArrayNotFrozen spec: %v", err)
	}
	if _, exists := mutSpec.Maps[".rodata"]; exists {
		t.Fatalf("RodataMutableArrayNotFrozen placed mutable array in .rodata")
	}
	if mutSpec.Maps[".data"] == nil {
		t.Fatalf("RodataMutableArrayNotFrozen missing expected .data map")
	}
}

// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package internal_test

import (
	"bytes"
	"debug/elf"
	"encoding/binary"
	"strings"
	"sync"
	"testing"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/asm"
	"github.com/cilium/ebpf/btf"
	"golang.org/x/sys/unix"
	ruraq "ruraq.dev"
	"ruraq.dev/internal"
)

func testCompileObject(path, entry string, kind ebpf.ProgramType, opts *internal.Options) ([]byte, error) {
	return internal.NewCompiler("ruraq.dev").CompileObject(path, entry, kind, opts)
}

func testCompileCollection(path, entry string, kind ebpf.ProgramType) (*ebpf.CollectionSpec, error) {
	return internal.NewCompiler("ruraq.dev").CompileCollection(path, entry, kind)
}

func TestPublicCompileRoundTrip(t *testing.T) {
	objects, err := ruraq.Compile(&ruraq.Options{
		Dir:     "testdata",
		Entry:   "XDPFilterMarker",
		License: "GPL",
	})
	if err != nil {
		t.Fatalf("ruraq.Compile(): %v", err)
	}
	if len(objects) != 1 {
		t.Fatalf("len(objects) = %d, want 1", len(objects))
	}
	for _, object := range objects {
		if _, err := elf.NewFile(bytes.NewReader(object)); err != nil {
			t.Fatalf("elf.NewFile(): %v", err)
		}
		spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
		if err != nil {
			t.Fatalf("LoadCollectionSpecFromReader(): %v", err)
		}
		if spec.Programs["XDPFilterMarker"] == nil {
			t.Fatal("missing XDPFilterMarker program in compiled ELF")
		}
	}
}

type nativeSpinStats struct {
	mu    sync.Mutex
	count uint64
}

func TestGoNativeSpinLockCollections(t *testing.T) {
	queue := make(chan uint32, 2)
	queue <- 7
	select {
	case got := <-queue:
		if got != 7 {
			t.Fatalf("queue value = %d, want 7", got)
		}
	default:
		t.Fatal("buffered queue send was not available to receive")
	}

	var task *ruraq.Task
	tasks := make(map[*ruraq.Task]*nativeSpinStats)
	shared := &nativeSpinStats{}
	tasks[task] = shared
	if got, ok := tasks[task]; !ok || got != shared {
		t.Fatalf("task storage lookup = (%p, %t), want (%p, true)", got, ok, shared)
	}

	var arrays [1]map[uint32]uint64
	arrays[0] = make(map[uint32]uint64)
	arrays[0][9] = 11
	nested := make(map[uint32]map[uint32]uint64)
	nested[3] = make(map[uint32]uint64)
	nested[3][9] = 12
	if arrays[0][9] != 11 || nested[3][9] != 12 {
		t.Fatalf("nested Go maps = (%d, %d), want (11, 12)", arrays[0][9], nested[3][9])
	}

	flows := make(map[uint32]*nativeSpinStats)
	flows[1] = shared
	var slots [1]nativeSpinStats
	var workers sync.WaitGroup
	for range 8 {
		workers.Add(1)
		go func() {
			defer workers.Done()
			flow := flows[1]
			flow.mu.Lock()
			flow.count++
			flow.mu.Unlock()
			slot := &slots[0]
			slot.mu.Lock()
			slot.count++
			slot.mu.Unlock()
		}()
	}
	workers.Wait()
	if shared.count != 8 || slots[0].count != 8 {
		t.Fatalf("locked counts = (%d, %d), want (8, 8)", shared.count, slots[0].count)
	}
}

func TestCompileObjectCiliumRoundTrip(t *testing.T) {
	object, err := testCompileObject("testdata/tracepoint.go", "TracepointRingbufEvent", ebpf.TracePoint, &internal.Options{
		License: "GPL",
	})
	if err != nil {
		t.Fatal(err)
	}

	file, err := elf.NewFile(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("parse ELF: %v", err)
	}
	if file.Class != elf.ELFCLASS64 || file.Machine != elf.EM_BPF || file.Type != elf.ET_REL || file.ByteOrder != binary.LittleEndian {
		t.Fatalf("ELF header = class %s, machine %s, type %s, byte order %T", file.Class, file.Machine, file.Type, file.ByteOrder)
	}
	if file.Section("tracepoint") == nil || file.Section("license") == nil {
		t.Fatalf("ELF lacks tracepoint or license section")
	}

	collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("Cilium ELF round trip: %v", err)
	}
	program := collection.Programs["TracepointRingbufEvent"]
	if program == nil {
		t.Fatalf("program names = %v, want TracepointRingbufEvent", collection.Programs)
	}
	if program.Type != ebpf.TracePoint || program.Name != "TracepointRingbufEvent" || program.SectionName != "tracepoint" || program.License != "GPL" {
		t.Fatalf("recovered program metadata = %#v", program)
	}
	if len(collection.Maps) != 1 {
		t.Fatalf("recovered maps = %v, want only HelloEvents", collection.Maps)
	}
	events := collection.Maps["HelloEvents"]
	if events == nil || events.Type != ebpf.RingBuf || events.MaxEntries != 1<<20 {
		t.Fatalf("recovered HelloEvents map = %#v, want a 1 MiB ring buffer", events)
	}

	inMemoryCollection, err := testCompileCollection("testdata/tracepoint.go", "TracepointRingbufEvent", ebpf.TracePoint)
	if err != nil {
		t.Fatal(err)
	}
	inMemory := inMemoryCollection.Programs["TracepointRingbufEvent"]
	if inMemory == nil {
		t.Fatalf("in-memory collection programs = %v, want TracepointRingbufEvent", inMemoryCollection.Programs)
	}
	if got, want := marshalForTest(t, program.Instructions), marshalForTest(t, inMemory.Instructions); !bytes.Equal(got, want) {
		t.Fatalf("round-trip instructions differ:\n got %x\nwant %x", got, want)
	}
}

func TestCompileObjectTracepointAttachSection(t *testing.T) {
	const section = "tracepoint/sched/sched_process_exec"
	object, err := testCompileObject("testdata/tracepoint.go", "TracepointRingbufEvent", ebpf.TracePoint, &internal.Options{
		License: "GPL",
		Section: section,
	})
	if err != nil {
		t.Fatal(err)
	}
	collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("Cilium ELF round trip: %v", err)
	}
	program := collection.Programs["TracepointRingbufEvent"]
	if program == nil || program.Type != ebpf.TracePoint || program.SectionName != section {
		t.Fatalf("recovered program = %#v, want tracepoint section %q", program, section)
	}
}

func TestCompileXDPObjectCiliumRoundTrip(t *testing.T) {
	object, err := testCompileObject("testdata/xdp.go", "XDPFilterMarker", ebpf.XDP, &internal.Options{License: "GPL"})
	if err != nil {
		t.Fatal(err)
	}
	collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("Cilium ELF round trip: %v", err)
	}
	program := collection.Programs["XDPFilterMarker"]
	if program == nil || program.Type != ebpf.XDP || program.SectionName != "xdp" || program.License != "GPL" {
		t.Fatalf("recovered XDP program = %#v", program)
	}
}

func TestCompileObjectBTFMapsRoundTrip(t *testing.T) {
	for _, test := range []struct {
		name       string
		file       string
		entry      string
		mapName    string
		kind       ebpf.MapType
		keySize    uint32
		valueSize  uint32
		maxEntries uint32
	}{
		{name: "array", file: "testdata/bpf_maps.go", entry: "ArrayUpdate", mapName: "Results", kind: ebpf.Array, keySize: 4, valueSize: 4, maxEntries: 8},
		{name: "ring buffer", file: "testdata/bpf_maps.go", entry: "EmitEvent", mapName: "Events", kind: ebpf.RingBuf, maxEntries: 1 << 20},
		{name: "program array", file: "testdata/calls.go", entry: "TCTailCaller", mapName: "TCProgramArray", kind: ebpf.ProgramArray, keySize: 4, valueSize: 4, maxEntries: 4},
	} {
		t.Run(test.name, func(t *testing.T) {
			programType := ebpf.TracePoint
			if test.kind == ebpf.ProgramArray {
				programType = ebpf.SchedCLS
			}
			object, err := testCompileObject(test.file, test.entry, programType, &internal.Options{License: "GPL"})
			if err != nil {
				t.Fatal(err)
			}
			elfFile, err := elf.NewFile(bytes.NewReader(object))
			if err != nil {
				t.Fatalf("read ELF sections: %v", err)
			}
			defer elfFile.Close()
			mapsSection := elfFile.Section(".maps")
			if mapsSection == nil || mapsSection.Flags&elf.SHF_WRITE == 0 {
				t.Fatalf(".maps section = %#v, want writable section", mapsSection)
			}
			collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
			if err != nil {
				t.Fatalf("read BTF map object with Cilium: %v", err)
			}
			mapSpec := collection.Maps[test.mapName]
			if mapSpec == nil || mapSpec.Type != test.kind || mapSpec.KeySize != test.keySize ||
				mapSpec.ValueSize != test.valueSize || mapSpec.MaxEntries != test.maxEntries {
				t.Fatalf("map spec = %#v, want type %v key %d value %d max entries %d", mapSpec, test.kind, test.keySize, test.valueSize, test.maxEntries)
			}
			var mapReference bool
			for _, instruction := range collection.Programs[test.entry].Instructions {
				mapReference = mapReference || (instruction.IsLoadFromMap() && instruction.Reference() == test.mapName)
			}
			if !mapReference {
				t.Fatalf("program has no relocation to map %q", test.mapName)
			}
		})
	}
}

func TestCompileObjectImplicitMapBTFMatchesExplicitBTF(t *testing.T) {
	const source = "testdata/bpf_maps.go"
	const entry = "ArrayUpdate"
	options := &internal.Options{License: "GPL"}
	implicit, err := testCompileObject(source, entry, ebpf.TracePoint, options)
	if err != nil {
		t.Fatalf("compile object with implicit map BTF: %v", err)
	}

	explicit, err := testCompileObject(source, entry, ebpf.TracePoint, &internal.Options{
		License:   options.License,
		EnableBTF: true,
	})
	if err != nil {
		t.Fatalf("compile object with explicit BTF: %v", err)
	}
	if !bytes.Equal(implicit, explicit) {
		t.Fatal("implicit map BTF object differs from the explicit-BTF reference object")
	}
}

func TestCompileObjectPacketResultsDoNotAddMapDependencies(t *testing.T) {
	for _, test := range []struct {
		file  string
		entry string
	}{
		{file: "testdata/calls.go", entry: "StaticInterfaceCall"},
		{file: "testdata/calls.go", entry: "ClosureCapture"},
	} {
		t.Run(test.entry, func(t *testing.T) {
			object, err := testCompileObject(test.file, test.entry, ebpf.XDP, &internal.Options{
				License: "GPL",
			})
			if err != nil {
				t.Fatalf("compile packet-result object: %v", err)
			}
			collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
			if err != nil {
				t.Fatalf("parse packet-result object: %v", err)
			}
			if len(collection.Maps) != 0 {
				t.Fatalf("packet-result object has %d maps, want none", len(collection.Maps))
			}
			if collection.Programs[test.entry] == nil {
				t.Fatalf("packet-result object has no %q program", test.entry)
			}
		})
	}
}

func TestCompileObjectBTFMetadata(t *testing.T) {
	object, err := testCompileObject("testdata/abi.go", "CallABIRegisters", ebpf.TracePoint, &internal.Options{
		License:   "GPL",
		EnableBTF: true,
	})
	if err != nil {
		t.Fatal(err)
	}
	localSpec, extInfo, err := btf.LoadSpecAndExtInfosFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("read BTF metadata: %v", err)
	}
	if _, _, relos := extInfo.Section("tracepoint"); len(relos) != 0 {
		t.Fatalf("unexpected CO-RE metadata in BTF-only object: %v", relos)
	}
	entryFuncs, entryLines, _ := extInfo.Section("tracepoint")
	textFuncs, textLines, _ := extInfo.Section(".text")
	if len(entryFuncs) != 1 || len(textFuncs) != 1 {
		t.Fatalf("BTF function records = entry %d, text %d; want one each", len(entryFuncs), len(textFuncs))
	}
	if len(entryLines) != 1 || len(textLines) != 1 {
		t.Fatalf("BTF source records = entry %d, text %d; want one each", len(entryLines), len(textLines))
	}
	for _, function := range append(entryFuncs, textFuncs...) {
		if function.Func == nil || function.Func.Name == "" {
			t.Fatal("BTF function record has no function type")
		}
	}
	for _, line := range append(entryLines, textLines...) {
		if line.Line == nil || line.Line.FileName() == "" || line.Line.LineNumber() == 0 || line.Line.Line() == "" {
			t.Fatalf("BTF source record is incomplete: %#v", line)
		}
	}
	if _, err := localSpec.AnyTypeByName("task_struct"); err == nil {
		t.Fatal("BTF-only object unexpectedly contains task_struct")
	}
}

func TestCompileObjectCOREMetadataAndRelocation(t *testing.T) {
	if object, err := testCompileObject("testdata/core_task_portability.go", "CoreTaskPortability", ebpf.TracePoint, &internal.Options{
		License: "GPL",
	}); err == nil || object != nil ||
		!strings.Contains(err.Error(), "requires CompileObject with CompileOptions.EnableCORE") {
		t.Fatalf("CompileObject() without CO-RE = (%v, %v), want explicit CO-RE option error", object, err)
	}

	object, err := testCompileObject("testdata/core_task_portability.go", "CoreTaskPortability", ebpf.TracePoint, &internal.Options{
		License:    "GPL",
		EnableCORE: true,
	})
	if err != nil {
		t.Fatal(err)
	}
	localSpec, extInfo, err := btf.LoadSpecAndExtInfosFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("read BTF and CO-RE metadata: %v", err)
	}
	_, _, fields := extInfo.Section("tracepoint")
	_, _, registers := extInfo.Section(".text")
	if len(fields) != 2 || len(registers) != 1 {
		t.Fatalf("CO-RE relocations: entry=%d subprogram=%d, want PID and TGID in entry and instruction pointer in subprogram", len(fields), len(registers))
	}
	relos := append(append(btf.CORERelocationOffsets(nil), fields...), registers...)
	localTaskType, err := localSpec.AnyTypeByName("task_struct")
	if err != nil {
		t.Fatalf("find local task_struct BTF: %v", err)
	}

	targetTaskType := &btf.Struct{
		Name: "task_struct",
		Size: 16,
		Members: []btf.Member{
			{Name: "state", Type: &btf.Int{Name: "long", Size: 8, Encoding: btf.Signed}, Offset: 0},
			{Name: "tgid", Type: &btf.Int{Name: "int", Size: 4, Encoding: btf.Signed}, Offset: 64},
			{Name: "pid", Type: &btf.Int{Name: "int", Size: 4, Encoding: btf.Signed}, Offset: 96},
		},
	}
	targetRegisters := &btf.Struct{
		Name: "pt_regs",
		Size: 24,
		Members: []btf.Member{
			{Name: "sp", Type: &btf.Int{Name: "unsigned long", Size: 8}},
			{Name: "ip", Type: &btf.Int{Name: "unsigned long", Size: 8}, Offset: 128},
		},
	}
	targetBuilder, err := btf.NewBuilder([]btf.Type{targetTaskType, targetRegisters}, nil)
	if err != nil {
		t.Fatal(err)
	}
	targetSpec, err := targetBuilder.Spec()
	if err != nil {
		t.Fatal(err)
	}
	fixups, err := btf.CORERelocate(relocationTypes(relos), []*btf.Spec{targetSpec}, binary.LittleEndian, localSpec.TypeID)
	if err != nil {
		t.Fatalf("calculate CO-RE field offsets: %v", err)
	}
	if len(fixups) != 3 {
		t.Fatalf("CO-RE fixups = %d, want three", len(fixups))
	}
	file, err := elf.NewFile(bytes.NewReader(object))
	if err != nil {
		t.Fatal(err)
	}
	entry, err := file.Section("tracepoint").Data()
	if err != nil {
		t.Fatal(err)
	}
	text, err := file.Section(".text").Data()
	if err != nil {
		t.Fatal(err)
	}
	wantOffsets := []int16{12, 8, 16}
	for index, fixup := range fixups {
		var instruction asm.Instruction
		section := entry
		if index >= len(fields) {
			section = text
		}
		reader := bytes.NewReader(section[relos[index].Offset.Bytes():])
		if err := instruction.Unmarshal(reader, binary.LittleEndian, "linux"); err != nil {
			t.Fatal(err)
		}
		if err := fixup.Apply(&instruction); err != nil {
			t.Fatalf("apply CO-RE fixup %d: %v", index, err)
		}
		isAddImm := instruction.OpCode.Class() == asm.ALU64Class && instruction.OpCode.ALUOp() == asm.Add &&
			instruction.OpCode.Source() == asm.ImmSource && instruction.Constant == int64(wantOffsets[index])
		isLoadOff := instruction.OpCode.Class() == asm.LdXClass && instruction.Offset == wantOffsets[index]
		if !isAddImm && !isLoadOff {
			t.Errorf("CO-RE field %d instruction = %v, want an immediate add or load offset of %d (%v)", index, instruction, wantOffsets[index], fixup)
		}
	}
	if _, ok := localTaskType.(*btf.Struct); !ok {
		t.Fatalf("task_struct BTF type = %T, want struct", localTaskType)
	}
}

func TestCompileObjectCOREPortabilityMap(t *testing.T) {
	object, err := testCompileObject("testdata/core_task_portability.go", "CoreTaskPortability", ebpf.TracePoint, &internal.Options{
		License:    "GPL",
		EnableCORE: true,
	})
	if err != nil {
		t.Fatal(err)
	}
	spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("parse CO-RE portability object: %v", err)
	}
	if _, ok := spec.Programs["CoreTaskPortability"]; !ok {
		t.Fatalf("CO-RE portability program missing; got %v", spec.Programs)
	}
	mapSpec := spec.Maps["CoreTaskIDs"]
	if mapSpec == nil {
		t.Fatalf("CO-RE output map missing; got %v", spec.Maps)
	}
	if mapSpec.Type != ebpf.Array || mapSpec.KeySize != 4 || mapSpec.ValueSize != 4 || mapSpec.MaxEntries != 3 {
		t.Fatalf("CO-RE output map spec = %+v, want three-entry uint32 array", mapSpec)
	}
	localSpec, extInfo, err := btf.LoadSpecAndExtInfosFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("read CO-RE portability BTF: %v", err)
	}
	_, _, fields := extInfo.Section("tracepoint")
	_, _, registers := extInfo.Section(".text")
	if len(fields) != 2 || len(registers) != 1 {
		t.Fatalf("CO-RE portability relocations: entry=%d subprogram=%d, want 2 and 1", len(fields), len(registers))
	}
	if _, err := localSpec.AnyTypeByName("task_struct"); err != nil {
		t.Fatalf("CO-RE portability object has no local task_struct BTF: %v", err)
	}
	if _, err := localSpec.AnyTypeByName("pt_regs"); err != nil {
		t.Fatalf("CO-RE portability object has no local pt_regs BTF: %v", err)
	}
}

func TestCompileKernelFieldProvenance(t *testing.T) {
	const source = "testdata/core_task_portability.go"
	options := &internal.Options{License: "GPL", EnableCORE: true}
	for _, test := range []struct {
		entry string
		want  string
	}{
		{entry: "CoreTaskUncheckedNil", want: "requires a non-nil borrowed reference"},
		{entry: "CoreTaskMixedProvenance", want: "Phi value has no supported scalar representation"},
		{entry: "CoreTaskWrite", want: "kernel fields are read-only"},
		{entry: "CoreTaskFabricated", want: "requires a trusted, non-nil borrowed reference"},
		{entry: "CoreTaskUnsafe", want: "unsafe.Pointer conversion requires a proven local stack pointer"},
		{entry: "CoreTaskAddressEscape", want: "kernel fields are read-only and their addresses cannot escape"},
	} {
		t.Run(test.entry, func(t *testing.T) {
			object, err := testCompileObject(source, test.entry, ebpf.TracePoint, options)
			if object != nil || err == nil || !strings.Contains(err.Error(), test.want) {
				t.Fatalf("CompileObject(%s) = (%d bytes, %v), want error containing %q", test.entry, len(object), err, test.want)
			}
		})
	}
	for _, test := range []struct {
		entry       string
		relocations int
	}{
		{entry: "CoreTaskLocalMemory", relocations: 0},
		{entry: "CoreTaskBranch", relocations: 1},
	} {
		t.Run(test.entry, func(t *testing.T) {
			object, err := testCompileObject(source, test.entry, ebpf.TracePoint, options)
			if err != nil {
				t.Fatal(err)
			}
			_, extInfo, err := btf.LoadSpecAndExtInfosFromReader(bytes.NewReader(object))
			if err != nil {
				t.Fatal(err)
			}
			_, _, relocations := extInfo.Section("tracepoint")
			if len(relocations) != test.relocations {
				t.Fatalf("CO-RE relocations = %d, want %d", len(relocations), test.relocations)
			}
		})
	}
}

func TestCompileKernelFieldReferenceBTF(t *testing.T) {
	const source, entry = "testdata/core_task_portability.go", "CoreTaskBranch"
	for _, member := range []btf.Member{
		{Name: "pid", Type: &btf.Int{Name: "long", Size: 8, Encoding: btf.Signed}},
		{Name: "pid", Type: &btf.Int{Name: "unsigned int", Size: 4}},
		{Name: "pid", Type: &btf.Int{Name: "int", Size: 4, Encoding: btf.Signed}, BitfieldSize: 20},
	} {
		structure := &btf.Struct{Name: "task_struct", Size: 8, Members: []btf.Member{member}}
		builder, err := btf.NewBuilder([]btf.Type{structure}, nil)
		if err != nil {
			t.Fatal(err)
		}
		ref, err := builder.Spec()
		if err != nil {
			t.Fatal(err)
		}
		object, err := testCompileObject(source, entry, ebpf.TracePoint, &internal.Options{
			License: "GPL", EnableCORE: true, KernelBTF: ref,
		})
		if object != nil || err == nil || !strings.Contains(err.Error(), "incompatible width, signedness or encoding") {
			t.Errorf("CompileObject with %#v = (%d bytes, %v), want projection compatibility error", member, len(object), err)
		}
	}
	object, err := testCompileObject(source, entry, ebpf.TracePoint, &internal.Options{
		License: "Proprietary", EnableCORE: true,
	})
	if object != nil || err == nil || !strings.Contains(err.Error(), "requires a GPL-compatible BPF object license") {
		t.Errorf("CompileObject with incompatible license = (%d bytes, %v), want GPL error", len(object), err)
	}
}

func TestCompileNetfilterContextContract(t *testing.T) {
	const source = "testdata/tc.go"
	options := &internal.Options{License: "GPL", EnableCORE: true}
	object, err := testCompileObject(source, "NetfilterPacketPolicy", ebpf.Netfilter, options)
	if err != nil {
		t.Fatal(err)
	}
	spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatal(err)
	}
	program := spec.Programs["NetfilterPacketPolicy"]
	if program == nil || program.Type != ebpf.Netfilter || program.AttachType != ebpf.AttachNetfilter || program.SectionName != "netfilter" {
		t.Fatalf("loaded Netfilter contract = %+v", program)
	}
	for _, name := range []string{"bpf_nf_ctx", "sk_buff"} {
		if _, err := spec.Types.AnyTypeByName(name); err != nil {
			t.Errorf("object does not contain BTF projection root %s: %v", name, err)
		}
	}
}

func relocationTypes(relocations btf.CORERelocationOffsets) []*btf.CORERelocation {
	types := make([]*btf.CORERelocation, len(relocations))
	for index, relocation := range relocations {
		types[index] = relocation.Relo
	}
	return types
}

func TestCompileObjectDeterministic(t *testing.T) {
	options := &internal.Options{License: "GPL"}
	first, err := testCompileObject("testdata/tracepoint.go", "TracepointRingbufEvent", ebpf.TracePoint, options)
	if err != nil {
		t.Fatal(err)
	}
	second, err := testCompileObject("testdata/tracepoint.go", "TracepointRingbufEvent", ebpf.TracePoint, options)
	if err != nil {
		t.Fatal(err)
	}
	if !bytes.Equal(first, second) {
		t.Fatal("repeated object compilation returned different bytes")
	}
}

func TestCompileObjectOptions(t *testing.T) {
	tests := []struct {
		name    string
		path    string
		entry   string
		options *internal.Options
		wantErr string
	}{
		{
			name:    "missing license",
			path:    "testdata/tracepoint.go",
			entry:   "TracepointRingbufEvent",
			options: &internal.Options{},
			wantErr: "requires an explicit license",
		},
		{
			name:    "big endian",
			path:    "testdata/tracepoint.go",
			entry:   "TracepointRingbufEvent",
			options: &internal.Options{License: "GPL", ByteOrder: binary.BigEndian},
			wantErr: "only little-endian",
		},
		{
			name:    "wrong section",
			path:    "testdata/tracepoint.go",
			entry:   "TracepointRingbufEvent",
			options: &internal.Options{License: "GPL", Section: "xdp"},
			wantErr: "incompatible with tracepoint",
		},
		{
			name:    "incomplete tracepoint attachment section",
			path:    "testdata/tracepoint.go",
			entry:   "TracepointRingbufEvent",
			options: &internal.Options{License: "GPL", Section: "tracepoint/sched"},
			wantErr: "incompatible with tracepoint",
		},
		{
			name:    "tracepoint section with empty event",
			path:    "testdata/tracepoint.go",
			entry:   "TracepointRingbufEvent",
			options: &internal.Options{License: "GPL", Section: "tracepoint/sched/"},
			wantErr: "incompatible with tracepoint",
		},
		{
			name:    "section containing NUL",
			path:    "testdata/tracepoint.go",
			entry:   "TracepointRingbufEvent",
			options: &internal.Options{License: "GPL", Section: "tracepoint\x00/sched/exec"},
			wantErr: "section contains a NUL byte",
		},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			object, err := testCompileObject(test.path, test.entry, ebpf.TracePoint, test.options)
			if err == nil || object != nil || !strings.Contains(err.Error(), test.wantErr) {
				t.Fatalf("CompileObject() = (%d bytes, %v), want error containing %q", len(object), err, test.wantErr)
			}
		})
	}
}

func marshalForTest(t *testing.T, instructions []asm.Instruction) []byte {
	t.Helper()
	encoded := append(asm.Instructions(nil), instructions...)
	var buffer bytes.Buffer
	if err := encoded.Marshal(&buffer, binary.LittleEndian); err != nil {
		t.Fatalf("marshal instructions: %v", err)
	}
	return buffer.Bytes()
}

func TestComm(t *testing.T) {
	for _, want := range []string{"", "abc", "0123456789abcdef"} {
		var c [16]byte
		copy(c[:], want)
		if len(want)+1 < len(c) {
			c[len(want)+1] = 'x'
		}
		trimmed, _, _ := bytes.Cut(c[:], []byte{0})
		if got := unix.ByteSliceToString(c[:]); got != want || string(trimmed) != want {
			t.Fatalf("Comm %x returned %q and %q, want %q", c[:], got, trimmed, want)
		}
	}
}

type dropEvent struct{ Protocol uint16 }

func inspect(pkt []byte, seen map[uint16]uint64, drops chan<- dropEvent) bool {
	if len(pkt) < 14 {
		return false
	}
	protocol := binary.BigEndian.Uint16(pkt[12:14])
	seen[protocol]++
	if protocol == 0x0800 {
		return true
	}
	select {
	case drops <- dropEvent{protocol}:
	default:
	}
	return false
}

func TestMapsInspect(t *testing.T) {
	seen := make(map[uint16]uint64, 64)
	drops := make(chan dropEvent, 1)
	pkt := make([]byte, 14)
	binary.BigEndian.PutUint16(pkt[12:], 0x0800)
	if !inspect(pkt, seen, drops) || len(drops) != 0 {
		t.Fatal("IPv4 packet dropped")
	}
	binary.BigEndian.PutUint16(pkt[12:], 0x86dd)
	firstDrop := inspect(pkt, seen, drops)
	secondDrop := inspect(pkt, seen, drops)
	if firstDrop || secondDrop || len(drops) != 1 || (<-drops).Protocol != 0x86dd || seen[0x86dd] != 2 {
		t.Fatal("unexpected IPv6 counters or event")
	}
	if inspect(pkt[:13], seen, drops) || len(seen) != 2 {
		t.Fatal("short packet affected counters")
	}
}

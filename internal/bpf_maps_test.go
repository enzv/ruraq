// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package internal

import (
	"bytes"
	"errors"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/asm"
	"github.com/cilium/ebpf/btf"
	"github.com/cilium/ebpf/link"
	"github.com/cilium/ebpf/ringbuf"
	"golang.org/x/sys/unix"
	"golang.org/x/tools/txtar"
)

func TestCompileCollection(t *testing.T) {
	tests := []struct {
		file       string
		entry      string
		kind       ebpf.ProgramType
		mapName    string
		dataMaps   int
		mapType    ebpf.MapType
		keySize    uint32
		valueSize  uint32
		maxEntries uint32
		helper     asm.BuiltinFunc
	}{
		{file: "testdata/bpf_maps.go", entry: "HashLookup", kind: ebpf.XDP, mapName: "Counts", mapType: ebpf.Hash, keySize: 4, valueSize: 8, maxEntries: 128, helper: asm.FnMapLookupElem},
		{file: "testdata/bpf_maps.go", entry: "ArrayUpdate", kind: ebpf.TracePoint, mapName: "Results", mapType: ebpf.Array, keySize: 4, valueSize: 4, maxEntries: 8, helper: asm.FnMapUpdateElem},
		{file: "testdata/bpf_maps.go", entry: "EmitEvent", kind: ebpf.TracePoint, mapName: "Events", mapType: ebpf.RingBuf, maxEntries: 1 << 20, helper: asm.FnRingbufSubmit},
		{file: "testdata/tracepoint.go", entry: "TracepointRingbufEvent", kind: ebpf.TracePoint, mapName: "HelloEvents", dataMaps: 1, mapType: ebpf.RingBuf, maxEntries: 1 << 20, helper: asm.FnRingbufSubmit},
		{file: "testdata/tracepoint_process.go", entry: "TracepointProcessEvent", kind: ebpf.TracePoint, mapName: "ProcessEvents", dataMaps: 1, mapType: ebpf.RingBuf, maxEntries: 1 << 20, helper: asm.FnRingbufSubmit},
	}
	for _, test := range tests {
		t.Run(test.entry, func(t *testing.T) {
			collection, err := testCompileCollection(test.file, test.entry, test.kind)
			if err != nil {
				t.Fatal(err)
			}
			if len(collection.Programs) != 1 || collection.Programs[test.entry] == nil {
				t.Fatalf("programs = %#v, want only %q", collection.Programs, test.entry)
			}
			if len(collection.Maps) != 1+test.dataMaps {
				t.Fatalf("maps = %#v, want %q and %d compiler data sections", collection.Maps, test.mapName, test.dataMaps)
			}
			mapSpec := collection.Maps[test.mapName]
			if mapSpec == nil || mapSpec.Type != test.mapType || mapSpec.KeySize != test.keySize ||
				mapSpec.ValueSize != test.valueSize || mapSpec.MaxEntries != test.maxEntries {
				t.Fatalf("map spec = %#v, want type %v, key %d, value %d, entries %d", mapSpec, test.mapType, test.keySize, test.valueSize, test.maxEntries)
			}
			var mapReference, helperCall bool
			for index := range collection.Programs[test.entry].Instructions {
				instruction := &collection.Programs[test.entry].Instructions[index]
				mapReference = mapReference || (instruction.IsLoadFromMap() && instruction.Reference() == test.mapName)
				helperCall = helperCall || (instruction.IsBuiltinCall() && instruction.Constant == int64(test.helper))
			}
			if !mapReference || !helperCall {
				t.Fatalf("program lacks map reference or helper call: map=%v helper=%v", mapReference, helperCall)
			}
		})
	}
}

func TestCompileCollectionSpinLocks(t *testing.T) {
	for _, test := range []struct {
		entry   string
		mapName string
		kind    ebpf.ProgramType
		mapType ebpf.MapType
		core    bool
	}{
		{entry: "SpinLockHash", mapName: "SpinHash", kind: ebpf.XDP, mapType: ebpf.Hash},
		{entry: "SpinLockHashDefer", mapName: "SpinHash", kind: ebpf.XDP, mapType: ebpf.Hash},
		{entry: "SpinLockArray", mapName: "SpinArray", kind: ebpf.XDP, mapType: ebpf.Array},
	} {
		t.Run(test.entry, func(t *testing.T) {
			object, err := testCompileObject("testdata/bpf_maps.go", test.entry, test.kind, &Options{License: "GPL", EnableBTF: true, EnableCORE: test.core})
			if err != nil {
				t.Fatal(err)
			}
			collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
			if err != nil {
				t.Fatalf("load BTF map spec: %v", err)
			}
			mapSpec := collection.Maps[test.mapName]
			if mapSpec == nil || mapSpec.Type != test.mapType || mapSpec.ValueSize != 24 || mapSpec.Value == nil {
				t.Fatalf("spin-lock map spec = %#v, want a BTF-described 24-byte map value", mapSpec)
			}
			value, ok := btf.UnderlyingType(mapSpec.Value).(*btf.Struct)
			if !ok {
				t.Fatalf("spin-lock value BTF = %T, want struct", mapSpec.Value)
			}
			lockFound := false
			for _, member := range value.Members {
				if member.Name != "mu" {
					continue
				}
				lock, ok := btf.UnderlyingType(member.Type).(*btf.Struct)
				lockFound = ok && lock.Name == "bpf_spin_lock" && lock.Size == 4
			}
			if !lockFound {
				t.Fatalf("spin-lock BTF value = %v, want a four-byte bpf_spin_lock member", value)
			}
			var lock, unlock bool
			for _, instruction := range collection.Programs[test.entry].Instructions {
				if !instruction.IsBuiltinCall() {
					continue
				}
				lock = lock || instruction.Constant == int64(asm.FnSpinLock)
				unlock = unlock || instruction.Constant == int64(asm.FnSpinUnlock)
			}
			if !lock || !unlock {
				t.Fatalf("spin-lock helpers = (lock %t, unlock %t), want both", lock, unlock)
			}
		})
	}
}

func TestCompileCollectionRejectsInvalidSpinLocks(t *testing.T) {
	for _, test := range []struct {
		entry string
		kind  ebpf.ProgramType
		want  string
	}{
		{entry: "SpinLockBadByValue", kind: ebpf.XDP, want: "require pointer values"},
		{entry: "SpinLockBadPerCPU", kind: ebpf.XDP, want: "not supported by percpu map"},
		{entry: "SpinLockBadLRU", kind: ebpf.XDP, want: "not supported by lru map"},
		{entry: "SpinLockBadRingBuffer", kind: ebpf.XDP, want: "not supported by chan<-"},
		{entry: "SpinLockBadQueue", kind: ebpf.XDP, want: "not supported by chan"},
		{entry: "SpinLockBadStack", kind: ebpf.XDP, want: "not supported by stack"},
		{entry: "SpinLockBadLPMTrie", kind: ebpf.XDP, want: "not supported by LPMTrie"},
		{entry: "SpinLockMapPointerEscape", kind: ebpf.XDP, want: "pointer retention would require unsupported heap allocation"},
		{entry: "SpinLockArrayPointerEscape", kind: ebpf.XDP, want: "BPF array element address cannot escape"},
		{entry: "SpinLockHashPointerReturn", kind: ebpf.XDP, want: "called functions may return one supported scalar"},
		{entry: "SpinLockArrayPointerReturn", kind: ebpf.XDP, want: "called functions may return one supported scalar"},
		{entry: "SpinLockBadTwoFields", kind: ebpf.XDP, want: "at most one bpf_spin_lock"},
		{entry: "SpinLockCallsHelper", kind: ebpf.XDP, want: "calls are not allowed while a BPF spin lock is held"},
		{entry: "SpinLockNested", kind: ebpf.XDP, want: "nested sync.Mutex.Lock"},
		{entry: "SpinLockMissingUnlock", kind: ebpf.XDP, want: "held on a function exit path"},
		{entry: "SpinLockTracepoint", kind: ebpf.TracePoint, want: "target that supports BPF spin locks"},
		{entry: "SpinLockKprobe", kind: ebpf.Kprobe, want: "target that supports BPF spin locks"},
		{entry: "SpinLockPerfEvent", kind: ebpf.PerfEvent, want: "target that supports BPF spin locks"},
		{entry: "SpinLockTaskStorage", kind: ebpf.TracePoint, want: "sync.Mutex is not supported by task storage map values"},
	} {
		t.Run(test.entry, func(t *testing.T) {
			collection, err := testCompileCollection("testdata/bpf_maps.go", test.entry, test.kind)
			if err == nil || collection != nil || !strings.Contains(err.Error(), test.want) {
				t.Fatalf("CompileCollection() = (%v, %v), want error containing %q", collection, err, test.want)
			}
		})
	}
}

func TestCompileFileRejectsMapDependencies(t *testing.T) {
	tests := []struct {
		file  string
		entry string
		kind  ebpf.ProgramType
	}{
		{file: "testdata/bpf_maps.go", entry: "HashLookup", kind: ebpf.XDP},
		{file: "testdata/bpf_maps.go", entry: "EmitEvent", kind: ebpf.TracePoint},
	}
	for _, test := range tests {
		t.Run(test.entry, func(t *testing.T) {
			spec, err := testCompileFile(test.file, test.entry, test.kind)
			if err == nil || spec != nil || !strings.Contains(err.Error(), "use CompileCollection") {
				t.Fatalf("CompileFile() = (%v, %v), want collection guidance", spec, err)
			}
		})
	}
}

func TestCompileCollectionRejectsInvalidMapAndRingBufferOperations(t *testing.T) {
	tests := []struct {
		file  string
		entry string
		want  string
	}{
		{file: "testdata/bpf_maps.go", entry: "UncheckedLookup", want: "checked against nil"},
		{file: "testdata/bpf_maps.go", entry: "DynamicMapLookup", want: "positive constant MaxEntries"},
		{file: "testdata/bpf_maps.go", entry: "StringKeyLookup", want: "fixed-layout keys"},
		{file: "testdata/bpf_maps.go", entry: "InvalidEvent", want: "event composed of fixed-size scalar fields"},
		{file: "testdata/bpf_maps.go", entry: "InvalidRingCapacity", want: "positive constant"},
	}
	for _, test := range tests {
		t.Run(test.entry, func(t *testing.T) {
			collection, err := testCompileCollection(test.file, test.entry, ebpf.TracePoint)
			if err == nil || collection != nil || !strings.Contains(err.Error(), test.want) {
				t.Fatalf("CompileCollection() = (%v, %v), want error containing %q", collection, err, test.want)
			}
		})
	}
}

func TestKernel_BPFMaps_ArrayUpdate(t *testing.T) {
	subject(t, subjectMapArray)
	t.Parallel()
	requireKernelTests(t)

	collection, err := kernelTestCollection(t, "internal/testdata/bpf_maps.go", "ArrayUpdate", ebpf.TracePoint)
	if permissionUnavailable(err) {
		t.Fatalf("kernel collection loading is unavailable in the enabled integration job: %v", err)
	}
	if err != nil {
		t.Fatal(err)
	}

	attachment, err := link.Tracepoint("syscalls", "sys_enter_execve", collection.Programs["ArrayUpdate"], nil)
	if permissionUnavailable(err) || errors.Is(err, unix.ENOENT) || errors.Is(err, unix.EOPNOTSUPP) {
		t.Fatalf("tracepoint attachment is unavailable in the enabled integration job: %v", err)
	}
	if err != nil {
		t.Fatal(err)
	}
	defer attachment.Close()

	command := exec.Command("true")
	if err := command.Start(); err != nil {
		t.Fatalf("trigger execve tracepoint: %v", err)
	}
	wantPID := uint32(command.Process.Pid)
	if err := command.Wait(); err != nil {
		t.Fatalf("wait for tracepoint trigger: %v", err)
	}
	var results [8]uint32
	for index := range results {
		if err := collection.Maps["Results"].Lookup(uint32(index), &results[index]); err != nil {
			t.Fatalf("read result map entry %d: %v", index, err)
		}
	}
	wantResults := [8]uint32{}
	wantResults[1] = wantPID
	if results != wantResults {
		t.Fatalf("result map = %v, want %v", results, wantResults)
	}
}

func TestKernel_BPFMaps_HashLookup(t *testing.T) {
	subject(t, subjectMapHash)
	t.Parallel()
	requireKernelTests(t)
	collection, err := kernelTestCollection(t, "internal/testdata/bpf_maps.go", "HashLookup", ebpf.XDP)
	if permissionUnavailable(err) {
		t.Fatalf("kernel XDP collection loading is unavailable in the enabled integration job: %v", err)
	}
	if err != nil {
		t.Fatalf("load hash lookup collection: %v", err)
	}
	program := collection.Programs["HashLookup"]
	if err := collection.Maps["Counts"].Update(uint32(7), uint64(0x1_0000_002a), ebpf.UpdateAny); err != nil {
		t.Fatalf("seed hash map: %v", err)
	}
	for _, test := range []struct {
		name string
		key  uint32
		want uint32
	}{
		{name: "present key truncates to packet width", key: 7, want: 42},
		{name: "missing key returns zero", key: 99, want: 0},
	} {
		t.Run(test.name, func(t *testing.T) {
			got, err := kernelProgramResult(t, program, xdpPacketWords(0, test.key))
			if err != nil {
				t.Fatalf("run hash lookup: %v", err)
			}
			if got != test.want {
				t.Fatalf("packet result = %d, want %d", got, test.want)
			}
		})
	}
}

func TestKernel_BPFMaps_CollectionIsolation(t *testing.T) {
	subject(t, subjectMapArray)
	t.Parallel()
	requireKernelTests(t)

	load := func(t *testing.T) (*ebpf.Collection, *ebpf.Program) {
		t.Helper()
		collection, err := kernelTestCollection(t, "internal/testdata/bpf_maps.go", "ArrayUpdateXDP", ebpf.XDP)
		if err != nil {
			t.Fatalf("load isolated collection: %v", err)
		}
		return collection, collection.Programs["ArrayUpdateXDP"]
	}

	first, firstProgram := load(t)
	second, secondProgram := load(t)
	var value uint32
	if err := second.Maps["Results"].Lookup(uint32(2), &value); err != nil {
		t.Fatal(err)
	}
	if value != 0 {
		t.Fatalf("new collection map value = %d, want zero", value)
	}
	packet := networkTestRunPacket(make([]byte, 14))
	if action, output, err := kernelProgramTest(t, firstProgram, packet); err != nil || action != testXDPPass {
		t.Fatalf("run first collection: action=%d error=%v", action, err)
	} else if !bytes.Equal(output, packet) {
		t.Fatalf("first collection packet output = %x, want unchanged %x", output, packet)
	}
	if err := first.Maps["Results"].Lookup(uint32(2), &value); err != nil {
		t.Fatal(err)
	}
	if value != 42 {
		t.Fatalf("first collection map value = %d, want 42", value)
	}
	if err := second.Maps["Results"].Lookup(uint32(2), &value); err != nil {
		t.Fatal(err)
	}
	if value != 0 {
		t.Fatalf("second collection map value = %d after first run, want zero", value)
	}
	if action, output, err := kernelProgramTest(t, secondProgram, packet); err != nil || action != testXDPPass {
		t.Fatalf("run second collection: action=%d error=%v", action, err)
	} else if !bytes.Equal(output, packet) {
		t.Fatalf("second collection packet output = %x, want unchanged %x", output, packet)
	}
}

func TestKernel_BPFMaps_RingBuffer(t *testing.T) {
	subject(t, subjectMapRingBuffer)
	t.Parallel()
	requireKernelTests(t)

	collection, err := kernelTestCollection(t, "internal/testdata/bpf_maps.go", "EmitEvent", ebpf.TracePoint)
	if permissionUnavailable(err) {
		t.Fatalf("kernel collection loading is unavailable in the enabled integration job: %v", err)
	}
	if err != nil {
		t.Fatal(err)
	}

	reader, err := ringbuf.NewReader(collection.Maps["Events"])
	if permissionUnavailable(err) {
		t.Fatalf("ring buffer reading is unavailable in the enabled integration job: %v", err)
	}
	if err != nil {
		t.Fatal(err)
	}
	defer reader.Close()

	attachment, err := link.Tracepoint("syscalls", "sys_enter_execve", collection.Programs["EmitEvent"], nil)
	if permissionUnavailable(err) || errors.Is(err, unix.ENOENT) || errors.Is(err, unix.EOPNOTSUPP) {
		t.Fatalf("tracepoint attachment is unavailable in the enabled integration job: %v", err)
	}
	if err != nil {
		t.Fatal(err)
	}
	defer attachment.Close()

	command := exec.Command("true")
	if err := command.Start(); err != nil {
		t.Fatalf("trigger execve tracepoint: %v", err)
	}
	wantPID := uint32(command.Process.Pid)
	if err := command.Wait(); err != nil {
		t.Fatalf("wait for tracepoint trigger: %v", err)
	}
	readSingleKernelTraceEvent(t, reader, kernelTraceEvent{PID: wantPID, Kind: 1, Value: 42})
}

func TestCompileMapOperationContracts(t *testing.T) {
	tests := []struct {
		entry      string
		kind       ebpf.ProgramType
		section    string
		core       bool
		wantMap    string
		wantType   ebpf.MapType
		wantKey    uint32
		wantVal    uint32
		wantFlags  uint32
		wantHelper asm.BuiltinFunc
		wantInner  bool
	}{
		{entry: "HashDeleteOp", kind: ebpf.XDP, wantMap: "DelMap", wantType: ebpf.Hash, wantKey: 4, wantVal: 8, wantHelper: asm.FnMapDeleteElem},
		{entry: "HashDeleteKeepsUnrelatedLookup", kind: ebpf.XDP, wantMap: "DelMap", wantType: ebpf.Hash, wantKey: 4, wantVal: 8, wantHelper: asm.FnMapDeleteElem},
		{entry: "AggregateMapOp", kind: ebpf.XDP, wantMap: "AggMap", wantType: ebpf.Hash, wantKey: 8, wantVal: 16, wantHelper: asm.FnMapUpdateElem},
		{entry: "PerCPUHashOp", kind: ebpf.XDP, wantMap: "PCPUHash", wantType: ebpf.PerCPUHash, wantKey: 4, wantVal: 8, wantHelper: asm.FnMapDeleteElem},
		{entry: "PerCPUArrayOp", kind: ebpf.XDP, wantMap: "PCPUArr", wantType: ebpf.PerCPUArray, wantKey: 4, wantVal: 8, wantHelper: asm.FnMapUpdateElem},
		{entry: "LRUHashOp", kind: ebpf.XDP, wantMap: "LRUHash", wantType: ebpf.LRUHash, wantKey: 4, wantVal: 8, wantHelper: asm.FnMapDeleteElem},
		{entry: "LRUPerCPUHashOp", kind: ebpf.XDP, wantMap: "LRUPCPU", wantType: ebpf.LRUCPUHash, wantKey: 4, wantVal: 8, wantHelper: asm.FnMapDeleteElem},
		{entry: "LPMTrieIPv4Op", kind: ebpf.XDP, wantMap: "Routes4", wantType: ebpf.LPMTrie, wantKey: 8, wantVal: 4, wantFlags: bpfFlagNoPrealloc, wantHelper: asm.FnMapLookupElem},
		{entry: "LPMTrieIPv6Op", kind: ebpf.XDP, wantMap: "Routes6", wantType: ebpf.LPMTrie, wantKey: 20, wantVal: 4, wantFlags: bpfFlagNoPrealloc, wantHelper: asm.FnMapDeleteElem},
		{entry: "XDPDevMapRedirect", kind: ebpf.XDP, wantMap: "Devs", wantType: ebpf.DevMap, wantKey: 4, wantVal: 4, wantHelper: asm.FnRedirectMap},
		{entry: "XDPDevMapHashRedirect", kind: ebpf.XDP, wantMap: "DevHashes", wantType: ebpf.DevMapHash, wantKey: 4, wantVal: 4, wantHelper: asm.FnRedirectMap},
		{entry: "XDPCPUMapRedirect", kind: ebpf.XDP, wantMap: "CPUs", wantType: ebpf.CPUMap, wantKey: 4, wantVal: 4, wantHelper: asm.FnRedirectMap},
		{entry: "XDPXSKMapRedirect", kind: ebpf.XDP, wantMap: "XSKs", wantType: ebpf.XSKMap, wantKey: 4, wantVal: 4, wantHelper: asm.FnRedirectMap},
		{entry: "QueueOps", kind: ebpf.XDP, wantMap: "WorkQueue", wantType: ebpf.Queue, wantKey: 0, wantVal: 4, wantHelper: asm.FnMapPopElem},
		{entry: "StackOps", kind: ebpf.XDP, wantMap: "WorkStack", wantType: ebpf.Stack, wantKey: 0, wantVal: 4, wantHelper: asm.FnMapPeekElem},
		{entry: "BloomFilterOps", kind: ebpf.XDP, wantMap: "SeenBloom", wantType: ebpf.BloomFilter, wantKey: 0, wantVal: 4, wantHelper: asm.FnMapPeekElem},
		{entry: "PerfEventOutputOp", kind: ebpf.TracePoint, wantMap: "PerfOut", wantType: ebpf.PerfEventArray, wantKey: 4, wantVal: 0, wantHelper: asm.FnPerfEventOutput},
		{entry: "StackTraceCaptureOp", kind: ebpf.TracePoint, wantMap: "", wantHelper: asm.FnGetStack},
		{entry: "RingSend", kind: ebpf.XDP, wantMap: "Events", wantType: ebpf.RingBuf, wantKey: 0, wantVal: 0, wantHelper: asm.FnRingbufSubmit},
		{entry: "RingSendZero", kind: ebpf.XDP, wantMap: "Events", wantType: ebpf.RingBuf, wantKey: 0, wantVal: 0, wantHelper: asm.FnRingbufReserve},
		{entry: "SockMapRedirectSKBOp", kind: ebpf.SkSKB, section: "sk_skb/stream_verdict", wantMap: "SockArr", wantType: ebpf.SockMap, wantKey: 4, wantVal: 4, wantHelper: asm.FnSkRedirectMap},
		{entry: "SockHashRedirectMsgOp", kind: ebpf.SkMsg, section: "sk_msg", wantMap: "SockTbl", wantType: ebpf.SockHash, wantKey: 4, wantVal: 4, wantHelper: asm.FnMsgRedirectHash},
		{entry: "ArrayOfHashMapsOp", kind: ebpf.XDP, wantMap: "NestedArr", wantType: ebpf.ArrayOfMaps, wantKey: 4, wantVal: 4, wantHelper: asm.FnMapUpdateElem, wantInner: true},
		{entry: "HashOfHashMapsOp", kind: ebpf.XDP, wantMap: "NestedHash", wantType: ebpf.HashOfMaps, wantKey: 4, wantVal: 4, wantHelper: asm.FnMapDeleteElem, wantInner: true},
		{entry: "TaskStorageOp", kind: ebpf.TracePoint, core: true, wantMap: "TaskData", wantType: ebpf.TaskStorage, wantKey: 4, wantVal: 8, wantFlags: bpfFlagNoPrealloc, wantHelper: asm.FnTaskStorageGet},
	}

	for _, tc := range tests {
		t.Run(tc.entry, func(t *testing.T) {
			opts := &Options{License: "GPL", Section: tc.section, EnableBTF: true, EnableCORE: tc.core}
			obj, err := testCompileObject("testdata/bpf_maps.go", tc.entry, tc.kind, opts)
			if err != nil {
				t.Fatalf("CompileObject(%s): %v", tc.entry, err)
			}
			spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(obj))
			if err != nil {
				t.Fatalf("LoadCollectionSpecFromReader(%s): %v", tc.entry, err)
			}
			if tc.wantMap != "" {
				m := spec.Maps[tc.wantMap]
				if m == nil {
					t.Fatalf("missing map %q in compiled ELF (got %v)", tc.wantMap, spec.Maps)
				}
				if m.Type != tc.wantType || m.KeySize != tc.wantKey || m.ValueSize != tc.wantVal || m.Flags != tc.wantFlags {
					t.Fatalf("map %q = {Type:%v Key:%d Val:%d Flags:%#x}, want {Type:%v Key:%d Val:%d Flags:%#x}",
						tc.wantMap, m.Type, m.KeySize, m.ValueSize, m.Flags, tc.wantType, tc.wantKey, tc.wantVal, tc.wantFlags)
				}
				if tc.wantInner && m.InnerMap == nil {
					t.Fatalf("map-in-map %q missing reconstructed InnerMap template in ELF", tc.wantMap)
				}
			}
			prog := spec.Programs[tc.entry]
			if prog == nil {
				t.Fatalf("missing program %q in compiled ELF", tc.entry)
			}
			foundHelper := false
			for _, ins := range prog.Instructions {
				if ins.IsBuiltinCall() && asm.BuiltinFunc(ins.Constant) == tc.wantHelper {
					foundHelper = true
					break
				}
			}
			if !foundHelper {
				t.Fatalf("program %q did not emit expected helper %v", tc.entry, tc.wantHelper)
			}
		})
	}
}

func TestCompileMapRejectsInvalidOperationContracts(t *testing.T) {
	tests := []struct {
		entry   string
		kind    ebpf.ProgramType
		section string
		want    string
	}{
		{entry: "HashDeleteTransitiveInvalidates", kind: ebpf.XDP, want: "not checked against nil"},
		{entry: "LPMTrieBadKeyOp", kind: ebpf.XDP, want: "ParsePrefix"},
		{entry: "XDPDevMapBadFallback", kind: ebpf.XDP, want: "Aborted, Drop, Pass, or Tx"},
		{entry: "DevMapWrongContext", kind: ebpf.TracePoint, want: "XDP entry contract"},
		{entry: "RingBlocking", kind: ebpf.XDP, want: "blocking"},
		{entry: "QueueBlockingSend", kind: ebpf.XDP, want: "blocking"},
		{entry: "QueueBlockingReceive", kind: ebpf.XDP, want: "may block"},
		{entry: "RingCross", kind: ebpf.XDP, want: "single send"},
		{entry: "SockMapRedirectSKBOp", kind: ebpf.SchedCLS, section: "tc", want: "TC entry must be func(*ruraq.TC) ruraq.Verdict"},
		{entry: "ArrayOfHashMapsUnchecked", kind: ebpf.XDP, want: "non-nil handle"},
		{entry: "NestedHashUpdateRejected", kind: ebpf.XDP, want: "map-of-maps outer"},
		{entry: "NestedHashDeleteRejected", kind: ebpf.XDP, want: "map-of-maps outer"},
		{entry: "NestedHashHandleEscapeRejected", kind: ebpf.XDP, want: "called functions may return one supported"},
		{entry: "TaskStorageUntrusted", kind: ebpf.TracePoint, want: "trusted, non-nil"},
		{entry: "TaskStorageCapacityRejected", kind: ebpf.TracePoint, want: "max_entries == 0"},
		{entry: "TaskStorageMissingMakeRejected", kind: ebpf.TracePoint, want: "initialized with make"},
	}
	for _, tc := range tests {
		t.Run(tc.entry, func(t *testing.T) {
			opts := &Options{License: "GPL", Section: tc.section, EnableBTF: true, EnableCORE: true}
			obj, err := testCompileObject("testdata/bpf_maps.go", tc.entry, tc.kind, opts)
			if err == nil || obj != nil || !strings.Contains(err.Error(), tc.want) {
				t.Fatalf("CompileObject(%s) = (%d bytes, %v), want error containing %q", tc.entry, len(obj), err, tc.want)
			}
		})
	}
}

func TestAggregateMapUpdateKeepsHelperArgumentsLive(t *testing.T) {
	obj, err := testCompileObject("testdata/bpf_maps.go", "AggregateMapOp", ebpf.XDP, &Options{License: "GPL", EnableBTF: true})
	if err != nil {
		t.Fatal(err)
	}
	spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(obj))
	if err != nil {
		t.Fatal(err)
	}
	program := spec.Programs["AggregateMapOp"]
	if program == nil {
		t.Fatal("missing AggregateMapOp")
	}
	active := false
	r2Setup := 0
	for _, ins := range program.Instructions {
		if ins.IsLoadFromMap() && ins.Reference() == "AggMap" {
			active = true
			continue
		}
		if active && ins.IsBuiltinCall() && asm.BuiltinFunc(ins.Constant) == asm.FnMapUpdateElem {
			if r2Setup != 2 {
				t.Fatalf("map update reached helper after %d key-pointer setup instructions, want 2", r2Setup)
			}
			return
		}
		class := ins.OpCode.Class()
		writesDst := class == asm.ALUClass || class == asm.ALU64Class || class == asm.LdXClass
		if active && writesDst {
			if ins.Dst == asm.R1 {
				t.Fatalf("instruction %q clobbers map-update map register before helper call", ins)
			}
			if ins.Dst == asm.R2 {
				r2Setup++
				switch r2Setup {
				case 1:
					if ins.Src != asm.R10 {
						t.Fatalf("first R2 setup instruction %q does not copy the frame pointer", ins)
					}
				case 2:
					if ins.Src != asm.R0 {
						t.Fatalf("second R2 setup instruction %q is not an immediate add", ins)
					}
				default:
					t.Fatalf("instruction %q clobbers map-update key register before helper call", ins)
				}
			}
		}
	}
	t.Fatal("AggregateMapOp did not emit bpf_map_update_elem for AggMap")
}

func TestKernel_BPFMaps_HashDelete(t *testing.T) {
	subject(t, subjectMapHash)
	t.Parallel()
	requireKernelTests(t)
	coll, err := kernelTestCollection(t, "internal/testdata/bpf_maps.go", "HashDeleteOp", ebpf.XDP)
	if err != nil {
		t.Fatal(err)
	}
	var key uint32 = 7
	var val uint64 = 123
	if err := coll.Maps["DelMap"].Put(key, val); err != nil {
		t.Fatal(err)
	}
	pkt := make([]byte, 64)
	pkt[0] = 7
	// Present key -> Delete returns true -> XDPDrop (1).
	if action, _, err := kernelProgramTest(t, coll.Programs["HashDeleteOp"], pkt); err != nil || action != 1 {
		t.Fatalf("delete present key: action=%d err=%v, want XDPDrop(1)", action, err)
	}
	// Absent key -> Delete returns false -> XDPPass (2).
	if action, _, err := kernelProgramTest(t, coll.Programs["HashDeleteOp"], pkt); err != nil || action != testXDPPass {
		t.Fatalf("delete absent key: action=%d err=%v, want XDPPass(2)", action, err)
	}
}

func TestKernel_BPFMaps_AggregateLayout(t *testing.T) {
	subject(t, subjectMapHash)
	t.Parallel()
	requireKernelTests(t)
	coll, err := kernelTestCollection(t, "internal/testdata/bpf_maps.go", "AggregateMapOp", ebpf.XDP)
	if err != nil {
		t.Fatal(err)
	}
	pkt := make([]byte, 64)
	if action, _, err := kernelProgramTest(t, coll.Programs["AggregateMapOp"], pkt); err != nil || action != testXDPPass {
		t.Fatalf("aggregate map op: action=%d err=%v, want XDPPass(2)", action, err)
	}
}

func TestKernel_BPFMaps_PerCPUAndLRU(t *testing.T) {
	subject(t, subjectMapHash)
	t.Parallel()
	requireKernelTests(t)
	for _, entry := range []string{"PerCPUHashOp", "PerCPUArrayOp", "LRUHashOp", "LRUPerCPUHashOp"} {
		t.Run(entry, func(t *testing.T) {
			coll, err := kernelTestCollection(t, "internal/testdata/bpf_maps.go", entry, ebpf.XDP)
			if err != nil {
				t.Fatal(err)
			}
			pkt := make([]byte, 64)
			if action, _, err := kernelProgramTest(t, coll.Programs[entry], pkt); err != nil || action != testXDPPass {
				t.Fatalf("%s: action=%d err=%v, want XDPPass(2)", entry, action, err)
			}
		})
	}
}

func TestKernel_BPFMaps_LPMTrie(t *testing.T) {
	subject(t, subjectMapLPMTrie)
	t.Parallel()
	requireKernelTests(t)
	coll, err := kernelTestCollection(t, "internal/testdata/bpf_maps.go", "LPMTrieIPv4Op", ebpf.XDP)
	if err != nil {
		t.Fatal(err)
	}
	type lpmKey4 struct {
		PrefixLen uint32
		Addr      [4]byte
	}
	if err := coll.Maps["Routes4"].Put(lpmKey4{PrefixLen: 8, Addr: [4]byte{10, 0, 0, 0}}, uint32(testXDPPass)); err != nil {
		t.Fatal(err)
	}
	pkt := make([]byte, 64)
	pkt[0] = 10 // 10.1.2.3 matches 10.0.0.0/8 route
	if action, _, err := kernelProgramTest(t, coll.Programs["LPMTrieIPv4Op"], pkt); err != nil || action != testXDPPass {
		t.Fatalf("LPMTrie match: action=%d err=%v, want XDPPass(2)", action, err)
	}
	pkt[0] = 192 // 192.1.2.3 misses 10.0.0.0/8 route -> XDPDrop(1)
	if action, _, err := kernelProgramTest(t, coll.Programs["LPMTrieIPv4Op"], pkt); err != nil || action != 1 {
		t.Fatalf("LPMTrie miss: action=%d err=%v, want XDPDrop(1)", action, err)
	}
}

func TestKernel_BPFMaps_QueueStackBloom(t *testing.T) {
	subject(t, subjectMapQueueStackBloom)
	t.Parallel()
	requireKernelTests(t)
	for _, entry := range []string{"QueueOps", "StackOps", "BloomFilterOps"} {
		t.Run(entry, func(t *testing.T) {
			if entry == "BloomFilterOps" {
				m, probeErr := ebpf.NewMap(&ebpf.MapSpec{Type: ebpf.BloomFilter, ValueSize: 4, MaxEntries: 4})
				if probeErr != nil {
					skipUnsupported(t, "map.bloom_filter", "kernel does not support BPF_MAP_TYPE_BLOOM_FILTER: %v", probeErr)
				}
				m.Close()
			}
			coll, err := kernelTestCollection(t, "internal/testdata/bpf_maps.go", entry, ebpf.XDP)
			if err != nil {
				t.Fatal(err)
			}
			pkt := make([]byte, 64)
			if action, _, err := kernelProgramTest(t, coll.Programs[entry], pkt); err != nil || action != testXDPPass {
				t.Fatalf("%s: action=%d err=%v, want XDPPass(2)", entry, action, err)
			}
		})
	}
}

func TestKernel_BPFMaps_RingSend(t *testing.T) {
	subject(t, subjectMapRingBuffer)
	t.Parallel()
	requireKernelTests(t)
	coll, err := kernelTestCollection(t, "internal/testdata/bpf_maps.go", "RingSend", ebpf.XDP)
	if err != nil {
		t.Fatal(err)
	}
	reader, err := ringbuf.NewReader(coll.Maps["Events"])
	if err != nil {
		t.Fatal(err)
	}
	defer reader.Close()
	pkt := make([]byte, 64)
	if action, _, err := kernelProgramTest(t, coll.Programs["RingSend"], pkt); err != nil || action != testXDPPass {
		t.Fatalf("RingSend: action=%d err=%v", action, err)
	}
	readSingleKernelTraceEvent(t, reader, kernelTraceEvent{PID: 1, Kind: 9, Value: 42})
}

func TestKernel_Packets_XDPAdjustHeadTail(t *testing.T) {
	subject(t, subjectProgramXDP)
	t.Parallel()
	requireKernelTests(t)
	coll, err := kernelTestCollection(t, "internal/testdata/xdp.go", "XDPAdjustHeadTail", ebpf.XDP)
	if err != nil {
		t.Fatal(err)
	}
	pkt := make([]byte, 64)
	pkt[4] = 1
	action, out, err := kernelProgramTest(t, coll.Programs["XDPAdjustHeadTail"], pkt)
	if err != nil || action != testXDPPass {
		t.Fatalf("XDPAdjustHeadTail: action=%d err=%v", action, err)
	}
	if len(out) != 56 {
		t.Fatalf("XDPAdjustHeadTail output len = %d, want 56", len(out))
	}
}

func TestMapsNativeOperations(t *testing.T) {
	for _, entry := range []string{"NativeMapCount", "NativeMapArray", "NativeMapPerCPU", "NativeMapShared"} {
		t.Run(entry, func(t *testing.T) {
			spec, err := testCompileCollection("testdata/bpf_maps.go", entry, ebpf.TracePoint)
			if err != nil {
				t.Fatal(err)
			}
			var atomic, lookups int
			for _, ins := range spec.Programs[entry].Instructions {
				if ins.OpCode == asm.StoreXAdd(asm.R0, asm.R1, asm.DWord).OpCode {
					atomic++
				}
				if ins.IsBuiltinCall() && ins.Constant == int64(asm.FnMapLookupElem) {
					lookups++
				}
			}
			if (entry == "NativeMapPerCPU" && atomic != 0) || (entry != "NativeMapPerCPU" && atomic != 1) || lookups < 2 {
				t.Fatalf("atomics=%d lookups=%d", atomic, lookups)
			}
		})
	}
}

func TestMapsRingSelect(t *testing.T) {
	for _, name := range []string{"NativeRingEmit", "NativeRingShared"} {
		t.Run(name, func(t *testing.T) {
			spec, err := testCompileCollection("testdata/bpf_maps.go", name, ebpf.TracePoint)
			if err != nil {
				t.Fatal(err)
			}
			if len(spec.Maps) != 1 || spec.Maps["nativeDrops"] == nil || spec.Maps["nativeDrops"].MaxEntries != 4096 {
				t.Fatalf("maps = %v", spec.Maps)
			}
			var reserve, submit int
			for _, ins := range spec.Programs[name].Instructions {
				if ins.IsBuiltinCall() {
					switch asm.BuiltinFunc(ins.Constant) {
					case asm.FnRingbufReserve:
						reserve++
					case asm.FnRingbufSubmit:
						submit++
					}
				}
			}
			if reserve != 1 || submit != 1 {
				t.Fatalf("reserve=%d submit=%d", reserve, submit)
			}
		})
	}
}

func TestMapsInspectPacket(t *testing.T) {
	spec, err := testCompileCollection("testdata/bpf_maps.go", "NativeInspectPacketEntry", ebpf.XDP)
	if err != nil {
		t.Fatal(err)
	}
	if len(spec.Maps) != 2 {
		t.Fatalf("unexpected map set %v", spec.Maps)
	}
}

func TestMapsResourceRejections(t *testing.T) {
	cases := []struct{ entry, want string }{
		{"NativeMapRejectDynamic", "positive constant"},
		{"NativeMapRejectZero", "positive constant"},
		{"NativeMapRejectMissing", "positive constant"},
		{"NativeMapRejectInvalidRing", "positive constant"},
		{"NativeMapRejectReassign", "reassign"},
		{"NativeMapRejectLength", "unsupported"},
		{"NativeMapRejectRange", "range over"},
		{"NativeMapRejectDistinctPhi", "distinct identities"},
		{"NativeMapRejectMixedPhi", "distinct identities"},
	}
	for _, tc := range cases {
		t.Run(tc.entry, func(t *testing.T) {
			_, err := testCompileCollection("testdata/bpf_maps.go", tc.entry, ebpf.TracePoint)
			if err == nil || !strings.Contains(err.Error(), tc.want) {
				t.Fatalf("compile error = %v, want substring %q", err, tc.want)
			}
		})
	}
}

func TestMapDirectiveGrammarAndAntiAbuse(t *testing.T) {
	archive, err := txtar.ParseFile("loader/testdata/map_directives.txtar")
	if err != nil {
		t.Fatal(err)
	}
	files := make(map[string]string, len(archive.Files))
	for _, f := range archive.Files {
		files[f.Name] = strings.TrimSpace(string(f.Data)) + "\n"
	}

	valid := []struct {
		name     string
		mapName  string
		wantType ebpf.MapType
		wantMax  uint32
	}{
		{"lru_map", "m", ebpf.LRUHash, 32},
		{"percpu_map", "m", ebpf.PerCPUHash, 16},
		{"lru_percpu_map", "m", ebpf.LRUCPUHash, 64},
		{"percpu_array", "a", ebpf.PerCPUArray, 8},
		{"bloom_set", "seen", ebpf.BloomFilter, 32},
		{"queue_chan", "q", ebpf.Queue, 8},
		{"perf_chan", "ev", ebpf.PerfEventArray, 16},
	}
	for _, tc := range valid {
		t.Run("valid/"+tc.name, func(t *testing.T) {
			src, ok := files["valid/"+tc.name+".go"]
			if !ok {
				t.Fatalf("missing valid/%s.go in testdata/map_directives.txt", tc.name)
			}
			dir := writeTempRURAQModule(t, map[string]string{"entry.go": src})
			obj, err := testCompileObject(filepath.Join(dir, "entry.go"), "Entry", ebpf.XDP, &Options{License: "GPL"})
			if err != nil {
				t.Fatalf("compile %s: %v", tc.name, err)
			}
			spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(obj))
			if err != nil {
				t.Fatalf("load spec: %v", err)
			}
			ms := spec.Maps[tc.mapName]
			if ms == nil || ms.Type != tc.wantType || ms.MaxEntries != tc.wantMax {
				t.Fatalf("map %q = %+v, want type=%v max=%d", tc.mapName, ms, tc.wantType, tc.wantMax)
			}
		})
	}

	invalid := []struct {
		name string
		want string
	}{
		{"semantic_lpm", "unknown or unsupported option"},
		{"bloom_non_empty_val", "map[V]struct{}"},
		{"redundant_hash", "unknown or unsupported option"},
		{"redundant_array", "unknown or unsupported option"},
		{"dup_lru", "duplicate option"},
		{"lru_on_array", "only percpu is supported on array"},
		{"percpu_on_ringbuf", "not supported on channels"},
		{"lru_on_taskstorage", "not supported on task storage"},
		{"max_rejected", "max=<N> is not supported"},
		{"max_conflict_array", "max=<N> is not supported"},
		{"on_func", "single package-level var"},
		{"on_var_block_header", "single package-level var"},
	}
	for _, tc := range invalid {
		t.Run("invalid/"+tc.name, func(t *testing.T) {
			src, ok := files["invalid/"+tc.name+".go"]
			if !ok {
				t.Fatalf("missing invalid/%s.go in testdata/map_directives.txt", tc.name)
			}
			dir := writeTempRURAQModule(t, map[string]string{"entry.go": src})
			_, err := testCompileObject(filepath.Join(dir, "entry.go"), "Entry", ebpf.XDP, &Options{License: "GPL"})
			if err == nil || !strings.Contains(err.Error(), tc.want) {
				t.Fatalf("compile %s error = %v, want substring %q", tc.name, err, tc.want)
			}
		})
	}
}

func TestNativePointerMapValue(t *testing.T) {
	if _, err := testCompileObject("testdata/bpf_maps.go", "NativePointerMapInPlace", ebpf.XDP, &Options{License: "GPL"}); err != nil {
		t.Fatalf("NativePointerMapInPlace compile error: %v", err)
	}
	if _, err := testCompileObject("testdata/bpf_maps.go", "NativePointerMapNilStoreRejected", ebpf.XDP, &Options{License: "GPL"}); err == nil || !strings.Contains(err.Error(), "nil") {
		t.Fatalf("NativePointerMapNilStoreRejected error = %v, want nil rejection", err)
	}
	if _, err := testCompileObject("testdata/bpf_maps.go", "NativePointerMapCrossMapStoreRejected", ebpf.XDP, &Options{License: "GPL"}); err == nil || !strings.Contains(err.Error(), "local value address") {
		t.Fatalf("NativePointerMapCrossMapStoreRejected error = %v, want cross-map pointer rejection", err)
	}
}

func TestNativeStackLPMBloomAndCallers(t *testing.T) {
	if _, err := testCompileObject("testdata/bpf_maps.go", "StackBadIndex", ebpf.XDP, &Options{License: "GPL"}); err == nil {
		t.Fatal("StackBadIndex unexpectedly compiled")
	}
	if _, err := testCompileObject("testdata/bpf_maps.go", "LPMDirectLookupRejected", ebpf.XDP, &Options{License: "GPL"}); err == nil {
		t.Fatal("LPMDirectLookupRejected unexpectedly compiled")
	}
	if _, err := testCompileObject("testdata/bpf_maps.go", "BloomDeleteRejected", ebpf.XDP, &Options{License: "GPL"}); err == nil {
		t.Fatal("BloomDeleteRejected unexpectedly compiled")
	}
	if _, err := testCompileObject("testdata/bpf_maps.go", "CallersNonZeroSkipRejected", ebpf.TracePoint, &Options{License: "GPL"}); err == nil {
		t.Fatal("CallersNonZeroSkipRejected unexpectedly compiled")
	}
}

// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package internal

import (
	"bytes"
	"encoding/binary"
	"errors"
	"os"
	"path/filepath"
	"runtime"
	"slices"
	"sort"
	"strings"
	"sync"
	"testing"
	"time"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/asm"
	"github.com/cilium/ebpf/btf"
	"golang.org/x/sys/unix"
)

const channelLockProfileResultMap = "lprof_result"

func profileChannelLockAcquisition(t *testing.T) {
	t.Helper()
	if os.Getenv(kernelVMProfilesEnv) != "1" {
		return
	}
	requireKernelChannelLockSupport(t)

	object, err := testCompileObject("testdata/channels.go", "ChannelRoundTrip", ebpf.XDP, &Options{License: "GPL"})
	if err != nil {
		t.Fatalf("compile resilient-lock profile fixture: %v", err)
	}
	spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("parse resilient-lock profile fixture: %v", err)
	}
	var channelMapName string
	for name, mapSpec := range spec.Maps {
		if mapSpec.Type == ebpf.Array && len(name) >= 4 && name[:4] == "obc_" {
			if channelMapName != "" {
				t.Fatalf("lock profile fixture has multiple channel maps: %q and %q", channelMapName, name)
			}
			channelMapName = name
		}
	}
	if channelMapName == "" {
		t.Fatalf("lock profile fixture has no generated channel map: %v", mapsNames(spec.Maps))
	}

	const keyOffset = int16(-4)
	const flagsOffset = int16(-8)
	lockPointer := func() asm.Instructions {
		return asm.Instructions{
			asm.Mov.Reg(asm.R1, asm.R6),
			asm.Mov.Reg(asm.R2, asm.R10),
			asm.Add.Imm(asm.R2, int32(flagsOffset)),
		}
	}
	instructions := asm.Instructions{
		asm.StoreImm(asm.R10, keyOffset, 0, asm.Word),
		asm.LoadMapPtr(asm.R1, 0).WithReference(channelMapName),
		asm.Mov.Reg(asm.R2, asm.R10),
		asm.Add.Imm(asm.R2, int32(keyOffset)),
		asm.FnMapLookupElem.Call(),
		asm.JEq.Imm(asm.R0, 0, "lock_profile_drop"),
		asm.Mov.Reg(asm.R6, asm.R0),
		asm.FnKtimeGetNs.Call(),
		asm.Mov.Reg(asm.R7, asm.R0),
	}
	instructions = append(instructions, lockPointer()...)
	instructions = append(instructions,
		kfuncCall(bpfResLockKfunc),
		asm.JNE.Imm(asm.R0, 0, "lock_profile_drop"),
	)
	instructions = append(instructions, lockPointer()...)
	instructions = append(instructions,
		kfuncCall(bpfResUnlockKfunc),
		asm.FnKtimeGetNs.Call(),
		asm.Sub.Reg(asm.R0, asm.R7),
		asm.Mov.Reg(asm.R8, asm.R0),
		asm.StoreImm(asm.R10, keyOffset, 0, asm.Word),
		asm.LoadMapPtr(asm.R1, 0).WithReference(channelLockProfileResultMap),
		asm.Mov.Reg(asm.R2, asm.R10),
		asm.Add.Imm(asm.R2, int32(keyOffset)),
		asm.FnMapLookupElem.Call(),
		asm.JEq.Imm(asm.R0, 0, "lock_profile_drop"),
		asm.StoreMem(asm.R0, 0, asm.R8, asm.DWord),
		asm.Mov.Imm(asm.R0, testXDPPass),
		asm.Return(),
		asm.Mov.Imm(asm.R0, testXDPDrop).WithSymbol("lock_profile_drop"),
		asm.Return(),
	)

	profileSpec := spec.Copy()
	profileSpec.Programs = map[string]*ebpf.ProgramSpec{
		"LockAcquireReleaseProfile": {
			Name:         "lock_profile",
			Type:         ebpf.XDP,
			SectionName:  "xdp",
			License:      "GPL",
			Instructions: instructions,
		},
	}
	profileSpec.Maps[channelLockProfileResultMap] = &ebpf.MapSpec{
		Name:       channelLockProfileResultMap,
		Type:       ebpf.Array,
		KeySize:    4,
		ValueSize:  8,
		MaxEntries: 1,
	}
	if err := resolveAsyncKfuncCalls(profileSpec.Programs["LockAcquireReleaseProfile"]); err != nil {
		t.Fatalf("resolve resilient channel lock kfuncs: %v", err)
	}
	collection, err := ebpf.NewCollection(profileSpec)
	if permissionUnavailable(err) {
		t.Fatalf("load resilient-lock timing probe: %v", err)
	}
	if err != nil {
		t.Fatalf("load resilient-lock timing probe: %s", formatKernelLoadError(err))
	}
	t.Cleanup(collection.Close)
	program := collection.Programs["LockAcquireReleaseProfile"]
	const samples = 256
	latencies := make([]time.Duration, 0, samples)
	for range samples {
		packet := xdpPacketWords(0)
		output := make([]byte, len(packet))
		action, err := program.Run(&ebpf.RunOptions{Data: packet, DataOut: output})
		if err != nil || action != testXDPPass {
			t.Fatalf("run resilient-lock timing probe action/error = %d/%v", action, err)
		}
		var elapsed uint64
		if err := collection.Maps[channelLockProfileResultMap].Lookup(uint32(0), &elapsed); err != nil {
			t.Fatalf("read resilient-lock timing sample: %v", err)
		}
		latencies = append(latencies, time.Duration(elapsed))
	}
	sort.Slice(latencies, func(i, j int) bool { return latencies[i] < latencies[j] })
	t.Logf("profile phase=resilient-lock-acquire-release samples=%d p50=%s p95=%s p99=%s scope=%q",
		len(latencies), latencyQuantile(latencies, 50), latencyQuantile(latencies, 95), latencyQuantile(latencies, 99),
		"bpf_ktime_get_ns around bpf_res_spin_lock_irqsave plus immediate bpf_res_spin_unlock_irqrestore; no critical-section work; excludes BPF_PROG_TEST_RUN overhead")
}

func latencyQuantile(sorted []time.Duration, percentile int) time.Duration {
	if len(sorted) == 0 {
		return 0
	}
	index := (len(sorted)*percentile+99)/100 - 1
	return sorted[index]
}

const (
	persistentChannelReferenceOK uint32 = iota
	persistentChannelReferenceFull
	persistentChannelReferenceEmpty
)

type persistentChannelTryOperation struct {
	entry string
	input uint32
}

type persistentChannelTryResult struct {
	value  uint32
	status uint32
}

func persistentChannelTryReference() []persistentChannelTryResult {
	queue := make(chan uint32, 2)
	operations := []persistentChannelTryOperation{
		{entry: "PersistentChannelReceive", input: 99},
		{entry: "PersistentChannelSend", input: 11},
		{entry: "PersistentChannelSend", input: 22},
		{entry: "PersistentChannelSend", input: 33},
		{entry: "PersistentChannelReceive", input: 77},
		{entry: "PersistentChannelSend", input: 44},
		{entry: "PersistentChannelReceive", input: 88},
		{entry: "PersistentChannelReceive", input: 66},
		{entry: "PersistentChannelReceive", input: 77},
	}
	results := make([]persistentChannelTryResult, 0, len(operations))
	for _, operation := range operations {
		if operation.entry == "PersistentChannelSend" {
			status := persistentChannelReferenceFull
			select {
			case queue <- operation.input:
				status = persistentChannelReferenceOK
			default:
			}
			results = append(results, persistentChannelTryResult{value: operation.input, status: status})
			continue
		}

		value := operation.input
		status := persistentChannelReferenceEmpty
		select {
		case value = <-queue:
			status = persistentChannelReferenceOK
		default:
		}
		results = append(results, persistentChannelTryResult{value: value, status: status})
	}
	return results
}

func TestKernel_Channels_PersistentTry(t *testing.T) {
	subject(t, subjectChannels)
	t.Parallel()
	requireKernelTests(t)
	requireKernelChannelLockSupport(t)

	moduleRoot := materializeModule(t, "channel_api_package")
	packageDir := filepath.Join(moduleRoot, "app", "kernel")
	options := &Options{License: "GPL"}
	objects, err := CompilePackageELFs(packageDir, nil, "", options)
	if err != nil {
		t.Fatalf("compile persistent channel package ELF: %v", err)
	}
	if len(objects) != 1 {
		t.Fatalf("package ELF count = %d, want one", len(objects))
	}
	recordKernelPackageELF(t, "channel_api_package", objects[0])
	spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(objects[0].Object))
	if err != nil {
		t.Fatalf("read persistent channel package ELF: %v", err)
	}
	if len(spec.Programs) != 2 || len(spec.Maps) != 2 || spec.Maps["ruraq_cdiag"] == nil {
		t.Fatalf("package ELF has %d programs and maps %v, want two entries sharing one queue map", len(spec.Programs), mapsNames(spec.Maps))
	}
	var queueMap string
	for name := range spec.Maps {
		if len(name) >= len("obc_") && name[:len("obc_")] == "obc_" {
			if queueMap != "" {
				t.Fatalf("queue maps = %q and %q, want one shared channel identity", queueMap, name)
			}
			queueMap = name
		}
	}
	if queueMap == "" {
		t.Fatalf("package maps %v contain no generated persistent channel", mapsNames(spec.Maps))
	}
	for _, entry := range []string{"PersistentChannelSend", "PersistentChannelReceive"} {
		program := spec.Programs[entry]
		if program == nil || program.Type != ebpf.XDP || program.SectionName != "xdp" {
			t.Fatalf("program %q = %#v, want an independent XDP entry", entry, program)
		}
		foundQueue := false
		for _, instruction := range program.Instructions {
			foundQueue = foundQueue || instruction.IsLoadFromMap() && instruction.Reference() == queueMap
		}
		if !foundQueue {
			t.Errorf("entry %q does not reference the package's shared queue map %q", entry, queueMap)
		}
	}

	collection, err := ebpf.NewCollection(spec)
	recordKernelVerifierOutcome(t, err)
	if permissionUnavailable(err) {
		t.Fatalf("kernel XDP collection loading is unavailable in the enabled integration job: %v", err)
	}
	if err != nil {
		t.Fatalf("load persistent channel package ELF: %s", formatKernelLoadError(err))
	}
	t.Cleanup(collection.Close)

	want := persistentChannelTryReference()
	expectedValues := []uint32{99, 11, 22, 33, 11, 44, 22, 44, 77}
	expectedStatuses := []uint32{
		persistentChannelReferenceEmpty,
		persistentChannelReferenceOK,
		persistentChannelReferenceOK,
		persistentChannelReferenceFull,
		persistentChannelReferenceOK,
		persistentChannelReferenceOK,
		persistentChannelReferenceOK,
		persistentChannelReferenceOK,
		persistentChannelReferenceEmpty,
	}
	for index, operation := range []persistentChannelTryOperation{
		{entry: "PersistentChannelReceive", input: 99},
		{entry: "PersistentChannelSend", input: 11},
		{entry: "PersistentChannelSend", input: 22},
		{entry: "PersistentChannelSend", input: 33},
		{entry: "PersistentChannelReceive", input: 77},
		{entry: "PersistentChannelSend", input: 44},
		{entry: "PersistentChannelReceive", input: 88},
		{entry: "PersistentChannelReceive", input: 66},
		{entry: "PersistentChannelReceive", input: 77},
	} {
		packet := xdpPacketWords(operation.input, 0)
		output := make([]byte, len(packet))
		program := collection.Programs[operation.entry]
		action, err := kernelProgramRun(t, program, &ebpf.RunOptions{Data: packet, DataOut: output})
		if err != nil || action != testXDPPass {
			t.Fatalf("operation %d (%s, input %d) action/error = %d/%v, want XDP_PASS/nil", index, operation.entry, operation.input, action, err)
		}
		got := persistentChannelTryResult{
			value:  binary.NativeEndian.Uint32(output[:4]),
			status: binary.NativeEndian.Uint32(output[4:8]),
		}
		if got != want[index] {
			t.Errorf("operation %d (%s, input %d) result = %+v, want native Go result %+v", index, operation.entry, operation.input, got, want[index])
		}
		if got.value != expectedValues[index] || got.status != expectedStatuses[index] {
			t.Errorf("operation %d result = [%d %d], want [%d %d]", index, got.value, got.status, expectedValues[index], expectedStatuses[index])
		}
	}
}

func TestPersistentChannelSelectCompile(t *testing.T) {
	source := filepath.Join(materializeModule(t, "channel_api_package"), "app", "kernel", "entry.go")
	for _, entry := range []string{"PersistentChannelSend", "PersistentChannelReceive"} {
		t.Run(entry, func(t *testing.T) {
			collection, err := testCompileCollection(source, entry, ebpf.XDP)
			if err != nil {
				t.Fatalf("CompileCollection() error = %v", err)
			}
			program := collection.Programs[entry]
			if len(collection.Programs) != 1 || program == nil || len(program.Instructions) == 0 {
				t.Fatalf("compiled %d programs with selected program %#v, want one nonempty program", len(collection.Programs), program)
			}
			if len(collection.Maps) != 2 || collection.Maps["ruraq_cdiag"] == nil {
				t.Fatalf("collection maps = %v, want persistent channel state and diagnostic maps", mapsNames(collection.Maps))
			}
		})
	}
}

func TestPersistentChannelRejectsClose(t *testing.T) {
	collection, err := testCompileCollection("testdata/channels.go", "PersistentChannelCloseRejected", ebpf.XDP)
	if err == nil || collection != nil {
		t.Fatalf("CompileCollection() = (%v, %v), want a persistent channel close rejection", collection, err)
	}
	if !strings.Contains(err.Error(), "close is supported only") ||
		!strings.Contains(err.Error(), "channels.go:") {
		t.Fatalf("CompileCollection() error = %q, want a source-located close diagnostic", err)
	}
}

func TestPersistentChannelSelectRejectUnsupportedProgramType(t *testing.T) {
	collection, err := testCompileCollection("testdata/channels.go", "PersistentChannelSendTracepointRejected", ebpf.TracePoint)
	if err == nil || collection != nil {
		t.Fatalf("CompileCollection() = (%v, %v), want a program-type rejection", collection, err)
	}
	if !strings.Contains(err.Error(), "cannot use BPF spin locks") ||
		!strings.Contains(err.Error(), "channels.go:") {
		t.Fatalf("CompileCollection() error = %q, want a source-located program-type diagnostic", err)
	}
}

func nativeRecoveredClosedChannelSend() (result uint32) {
	queue := make(chan uint32, 1)
	defer func() {
		result = 42
		_ = recover()
	}()
	close(queue)
	queue <- 7
	result = 99
	return
}

func TestLocalChannelSendClosedRecoveryCompilation(t *testing.T) {
	want := nativeRecoveredClosedChannelSend()
	if want != 42 {
		t.Fatalf("native Go recovered result = %d, want 42", want)
	}
	collection, err := testCompileCollection("testdata/channels.go", "ChannelSendClosedRecovered", ebpf.XDP)
	if err != nil {
		t.Fatalf("CompileCollection() error = %v", err)
	}
	program := collection.Programs["ChannelSendClosedRecovered"]
	if program == nil || len(program.Instructions) == 0 {
		t.Fatalf("compiled entry = %#v, want nonempty program", program)
	}
}

func TestLocalChannelSendClosedWithoutRecoveryRejected(t *testing.T) {
	collection, err := testCompileCollection("testdata/channels.go", "ChannelSendClosedUnrecoveredRejected", ebpf.XDP)
	if err == nil || collection != nil || !strings.Contains(err.Error(), "send to a closed channel requires one statically proven recovery defer") {
		t.Fatalf("CompileCollection() = (%v, %v), want an explicit recovered-panic rejection", collection, err)
	}
	if !strings.Contains(err.Error(), "channels.go:") {
		t.Fatalf("compile error %q does not identify the source location", err)
	}
}

func TestCompileObjectBufferedChannelParameterUsesStaticIdentityBTF(t *testing.T) {
	object, err := testCompileObject("testdata/channels.go", "ChannelCallsiteIdentity", ebpf.XDP, &Options{
		License:   "GPL",
		EnableBTF: true,
	})
	if err != nil {
		t.Fatalf("CompileObject() error = %v", err)
	}
	collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("parse compiled object: %v", err)
	}
	typ, err := collection.Types.AnyTypeByName("ruraq_func_1")
	if err != nil {
		t.Fatalf("look up channel helper BTF function: %v", err)
	}
	function, ok := typ.(*btf.Func)
	if !ok {
		t.Fatalf("channel helper BTF type = %T, want *btf.Func", typ)
	}
	prototype, ok := function.Type.(*btf.FuncProto)
	if !ok || len(prototype.Params) != 2 {
		t.Fatalf("channel helper BTF prototype = %#v, want channel identity and scalar parameters", function.Type)
	}
	if prototype.Params[0].Name != "queue" {
		t.Fatalf("channel ABI parameter name = %q, want queue", prototype.Params[0].Name)
	}
	identity, ok := prototype.Params[0].Type.(*btf.Int)
	if !ok || identity.Size != 8 || identity.Encoding != btf.Unsigned {
		t.Fatalf("channel ABI parameter type = %#v, want an unsigned 64-bit static identity", prototype.Params[0].Type)
	}
}

func TestSemanticValidationAcceptsProvenLocalChannelSend(t *testing.T) {
	program, err := testCompileFile("testdata/semantic.go", "ReachableChannelSend", ebpf.TracePoint)
	if err != nil {
		t.Fatalf("CompileFile() error = %v, want a proven ready local send to compile", err)
	}
	if len(program.Instructions) == 0 {
		t.Fatal("CompileFile() returned an empty program for a proven local send")
	}
}

func TestBufferedChannelCompilation(t *testing.T) {
	tests := []struct {
		entry       string
		programType ebpf.ProgramType
		channelMaps int
	}{
		{entry: "ChannelRoundTrip", programType: ebpf.XDP, channelMaps: 1},
		{entry: "ChannelSelectDefaultWhenFull", programType: ebpf.XDP, channelMaps: 1},
		{entry: "ChannelSelectDefaultWhenEmpty", programType: ebpf.XDP, channelMaps: 1},
		{entry: "ChannelLengthCapacity", programType: ebpf.XDP, channelMaps: 1},
		{entry: "ChannelAliasIdentity", programType: ebpf.XDP, channelMaps: 1},
		{entry: "ChannelLocalAliasIdentity", programType: ebpf.XDP, channelMaps: 1},
		{entry: "ChannelCallsiteIdentity", programType: ebpf.XDP, channelMaps: 1},
		{entry: "ChannelIndependentStorage", programType: ebpf.XDP, channelMaps: 2},
		{entry: "PersistentChannelFIFO", programType: ebpf.XDP, channelMaps: 1},
		{entry: "ChannelAggregateSnapshot", programType: ebpf.XDP, channelMaps: 1},
		{entry: "ChannelPaddedSnapshot", programType: ebpf.XDP, channelMaps: 1},
		{entry: "ChannelNestedArraySnapshot", programType: ebpf.XDP, channelMaps: 1},
		{entry: "ChannelNilSendEvaluatesOperand", programType: ebpf.XDP},
		{entry: "ChannelSendOperandEvaluationOrder", programType: ebpf.XDP, channelMaps: 1},
		{entry: "ChannelReceiveLHSSelected", programType: ebpf.XDP, channelMaps: 1},
		{entry: "ChannelReceiveLHSDefault", programType: ebpf.XDP, channelMaps: 1},
		{entry: "ChannelNilLengthCapacity", programType: ebpf.XDP},
		{entry: "ChannelMultipleSelectCases", programType: ebpf.XDP, channelMaps: 1},
		{entry: "ChannelConcurrentOperations", programType: ebpf.XDP, channelMaps: 1},
		{entry: "ChannelAsyncCallbackReceive", programType: ebpf.XDP, channelMaps: 1},
		{entry: "ChannelAsyncCallbackMultiSelect", programType: ebpf.XDP, channelMaps: 2},
		{entry: "ChannelTCBuffered", programType: ebpf.SchedCLS, channelMaps: 1},
	}
	for _, test := range tests {
		t.Run(test.entry, func(t *testing.T) {
			collection, err := testCompileCollection("testdata/channels.go", test.entry, test.programType)
			if err != nil {
				t.Fatalf("CompileCollection() error = %v", err)
			}
			program := collection.Programs[test.entry]
			if program == nil || len(program.Instructions) == 0 {
				t.Fatalf("compiled entry = %#v, want nonempty program", program)
			}

			channelMaps := 0
			for name, mapSpec := range collection.Maps {
				if !strings.HasPrefix(name, "obc_") {
					continue
				}
				channelMaps++
				if mapSpec.Flags&channelMapReadOnlyUser == 0 {
					t.Errorf("channel map %q is writable from userspace, want BPF_F_RDONLY", name)
				}
				if mapSpec.Type != ebpf.Array || mapSpec.KeySize != 4 || mapSpec.MaxEntries != 1 || mapSpec.ValueSize < channelSlotsOffset {
					t.Errorf("channel map %q has invalid layout: %#v", name, mapSpec)
				}
				value, ok := mapSpec.Value.(*btf.Struct)
				if !ok || len(value.Members) < 4 || value.Members[0].Name != "lock" {
					t.Errorf("channel map %q value BTF = %#v, want a struct beginning with bpf_res_spin_lock", name, mapSpec.Value)
				}
			}
			if channelMaps != test.channelMaps {
				t.Errorf("generated channel maps = %d, want %d", channelMaps, test.channelMaps)
			}
		})
	}
}

func TestLocalBufferedChannelCompilation(t *testing.T) {
	const localSource = "testdata/channels.go"
	const closeSource = "testdata/channels.go"
	tests := []struct {
		source string
		entry  string
	}{
		{source: localSource, entry: "LocalChannelRoundTrip"},
		{source: localSource, entry: "LocalChannelFIFO"},
		{source: localSource, entry: "LocalChannelDirectAggregate"},
		{source: closeSource, entry: "LocalChannelDirectCloseDrain"},
		{source: localSource, entry: "LocalChannelAliasIdentity"},
		{source: localSource, entry: "LocalChannelLengthCapacity"},
		{source: localSource, entry: "LocalChannelAggregateSnapshot"},
		{source: localSource, entry: "LocalChannelMultipleReady"},
		{source: closeSource, entry: "LocalChannelAliasCloseDrain"},
		{source: closeSource, entry: "LocalChannelRangeClosedValues"},
		{source: closeSource, entry: "LocalChannelRangeClosedEmpty"},
	}
	for _, test := range tests {
		t.Run(test.entry, func(t *testing.T) {
			collection, err := testCompileCollection(test.source, test.entry, ebpf.XDP)
			if err != nil {
				t.Fatalf("CompileCollection() error = %v", err)
			}
			program := collection.Programs[test.entry]
			if program == nil || len(program.Instructions) == 0 {
				t.Fatalf("compiled entry = %#v, want nonempty program", program)
			}
			for name := range collection.Maps {
				if strings.HasPrefix(name, "obc_") {
					t.Errorf("local channel generated persistent map %q", name)
				}
			}
		})
	}
}

func TestBufferedChannelCompilationRejectsUnsupportedSemantics(t *testing.T) {
	tests := []struct {
		entry       string
		programType ebpf.ProgramType
		want        string
	}{
		{entry: "ChannelBlockingSend", programType: ebpf.XDP, want: "channel send may block unless a local buffered channel has proven free capacity"},
		{entry: "ChannelBlockingReceive", programType: ebpf.XDP, want: "channel receive may block unless a local buffered channel has proven queued data or closed state"},
		{entry: "ChannelBlockingSelect", programType: ebpf.XDP, want: "blocking select requires channel suspension"},
		{entry: "ChannelBlockingSendSelect", programType: ebpf.XDP, want: "blocking select requires channel suspension"},
		{entry: "ChannelBlockingMultiSelect", programType: ebpf.XDP, want: "blocking select requires channel suspension"},
		{entry: "ChannelUnbufferedSelect", programType: ebpf.XDP, want: "channel global must be initialized by make(chan T, positiveConstant)"},
		{entry: "ChannelPointerElement", programType: ebpf.XDP, want: "channel elements must be fixed-size values without pointers"},
		{entry: "ChannelInitMutationUnsupported", programType: ebpf.XDP, want: "channel global mutation is unsupported because package initialization and later assignments are not modeled"},
		{entry: "ChannelCloseUnsupported", programType: ebpf.XDP, want: "close is supported only for a proven invocation-local buffered channel"},
		{entry: "ChannelRangeUnsupported", programType: ebpf.XDP, want: "range over channels requires a single-pass invocation-local buffered channel closed before iteration"},
		{entry: "ChannelAmbiguousLocalIdentity", programType: ebpf.XDP, want: "channel Phi must preserve one static channel identity"},
		{entry: "ChannelAmbiguousParameter", programType: ebpf.XDP, want: "select channel must resolve to one static buffered channel identity"},
		{entry: "ChannelTracepointLockUnsupported", programType: ebpf.TracePoint, want: "buffered channel operations require an XDP or TC program"},
	}
	for _, test := range tests {
		t.Run(test.entry, func(t *testing.T) {
			collection, err := testCompileCollection("testdata/channels.go", test.entry, test.programType)
			if err == nil || collection != nil || !strings.Contains(err.Error(), test.want) {
				t.Fatalf("CompileCollection() = (%v, %v), want error containing %q", collection, err, test.want)
			}
			if !strings.Contains(err.Error(), "channels.go:") {
				t.Fatalf("error %q does not identify the source location", err)
			}
		})
	}
}

func TestPotentiallyBlockingChannelDiagnosticsIncludeIdentityAndWitness(t *testing.T) {
	tests := []struct {
		file     string
		entry    string
		kind     ebpf.ProgramType
		identity string
		message  string
		details  []string
	}{
		{file: "testdata/semantic.go", entry: "ReachableChannelReceive", kind: ebpf.TracePoint, identity: "invocation-local channel", message: "channel identity:"},
		{file: "testdata/semantic.go", entry: "ReachableSelect", kind: ebpf.TracePoint, identity: "RuntimeChannel", message: "communications:", details: []string{"there is no default"}},
		{file: "testdata/channels.go", entry: "ChannelBlockingSend", kind: ebpf.XDP, identity: "ChannelFullQueue", message: "channel identity:"},
		{file: "testdata/channels.go", entry: "ChannelBlockingReceive", kind: ebpf.XDP, identity: "ChannelFullQueue", message: "channel identity:"},
		{file: "testdata/channels.go", entry: "ChannelBlockingSelect", kind: ebpf.XDP, identity: "ChannelFullQueue", message: "communications:", details: []string{"there is no default"}},
		{file: "testdata/channels.go", entry: "ChannelBlockingSendSelect", kind: ebpf.XDP, identity: "ChannelFullQueue", message: "communications:", details: []string{"send on persistent channel ChannelFullQueue", "there is no default"}},
		{file: "testdata/channels.go", entry: "ChannelBlockingMultiSelect", kind: ebpf.XDP, identity: "ChannelFullQueue", message: "communications:", details: []string{"receive on persistent channel ChannelFullQueue", "send on persistent channel ChannelSelectQueue", "there is no default"}},
	}
	for _, test := range tests {
		t.Run(test.entry, func(t *testing.T) {
			program, err := testCompileFile(test.file, test.entry, test.kind)
			if err == nil || program != nil {
				t.Fatalf("compile result = (%v, %v), want explicit may-block rejection", program, err)
			}
			for _, required := range []string{test.message, "proof witness:", test.identity} {
				if !strings.Contains(err.Error(), required) {
					t.Errorf("compile error %q does not contain %q", err, required)
				}
			}
			for _, required := range test.details {
				if !strings.Contains(err.Error(), required) {
					t.Errorf("compile error %q does not contain %q", err, required)
				}
			}
		})
	}
}

func TestLocalBufferedChannelCompilationRejectsUnprovenLifetime(t *testing.T) {
	const localSource = "testdata/channels.go"
	const closeSource = "testdata/channels.go"
	tests := []struct {
		source string
		entry  string
		want   string
	}{
		{source: localSource, entry: "LocalChannelDynamicCapacityRejected", want: "local buffered channel capacity must have a statically proven range within 1..2147483647"},
		{source: localSource, entry: "LocalChannelCallEscapeRejected", want: "local channel identity cannot cross a function call"},
		{source: localSource, entry: "LocalChannelLoopAllocationRejected", want: "local channel allocation is repeated by a loop"},
		{source: localSource, entry: "LocalChannelInterfaceEscapeRejected", want: "local channel identity cannot cross an interface value"},
		{source: closeSource, entry: "LocalChannelSendAfterCloseRejected", want: "a send select may run after close and requires Go panic/recovery semantics"},
		{source: closeSource, entry: "LocalChannelCloseNilRejected", want: "close is supported only for a proven invocation-local buffered channel"},
		{source: closeSource, entry: "LocalChannelCloseRepeatedRejected", want: "multiple close sites for one local channel require Go panic/recovery semantics"},
		{source: closeSource, entry: "LocalChannelCloseLoopedRejected", want: "local channel close may execute more than once through a loop"},
		{source: localSource, entry: "LocalChannelReceiveMayBlockRejected", want: "channel receive may block unless a local buffered channel has proven queued data or closed state"},
		{source: localSource, entry: "LocalChannelSendMayBlockRejected", want: "channel send may block unless a local buffered channel has proven free capacity"},
		{source: closeSource, entry: "LocalChannelRangeMayBlockRejected", want: "range over channels requires a single-pass invocation-local buffered channel closed before iteration"},
	}
	for _, test := range tests {
		t.Run(test.entry, func(t *testing.T) {
			collection, err := testCompileCollection(test.source, test.entry, ebpf.XDP)
			if err == nil || collection != nil || !strings.Contains(err.Error(), test.want) {
				t.Fatalf("CompileCollection() = (%v, %v), want error containing %q", collection, err, test.want)
			}
			if !strings.Contains(err.Error(), filepath.Base(test.source)+":") {
				t.Fatalf("error %q does not identify the source location", err)
			}
		})
	}
}

func TestLocalBufferedChannelCompilationAcceptsProvenDynamicCapacity(t *testing.T) {
	collection, err := testCompileCollection("testdata/channels.go", "LocalChannelBoundedDynamicCapacity", ebpf.XDP)
	if err != nil || collection == nil {
		t.Fatalf("CompileCollection() = (%v, %v), want a compiled local channel with proven capacity bounds", collection, err)
	}
	if len(collection.Maps) != 0 {
		t.Fatalf("local buffered channel generated persistent maps; want stack-owned storage")
	}
}

func TestBufferedChannelObjectPreservesSpinLockBTF(t *testing.T) {
	object, err := testCompileObject("testdata/channels.go", "ChannelRoundTrip", ebpf.XDP, &Options{
		License:   "GPL",
		EnableBTF: true,
	})
	if err != nil {
		t.Fatalf("CompileObject() error = %v", err)
	}
	collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("parse channel object: %v", err)
	}
	if collection.Programs["ChannelRoundTrip"] == nil {
		t.Fatal("channel object has no ChannelRoundTrip program")
	}
	channelMaps := 0
	for name, mapSpec := range collection.Maps {
		if !strings.HasPrefix(name, "obc_") {
			continue
		}
		channelMaps++
		value, ok := mapSpec.Value.(*btf.Struct)
		if !ok || len(value.Members) < 4 {
			t.Fatalf("channel map %q has invalid BTF value type %#v", name, mapSpec.Value)
		}
		lock, ok := value.Members[0].Type.(*btf.Struct)
		if !ok || lock.Name != "bpf_res_spin_lock" || value.Members[0].Offset != 0 || lock.Size != 4 {
			t.Fatalf("channel map %q lock BTF = %#v, want 4-byte bpf_res_spin_lock at offset 0", name, value.Members[0])
		}
	}
	if channelMaps != 1 {
		t.Fatalf("channel maps in object = %d, want 1", channelMaps)
	}
}

type localChannelOracleValue[T comparable] struct {
	received      T
	initialLength int
	capacity      int
	finalLength   int
	ok            bool
}

type localChannelOracleRecord struct {
	kind     uint8
	sequence uint32
	pair     [2]uint16
}

func nativeLocalChannelRoundTrip[T comparable](source T, mutate func(*T)) localChannelOracleValue[T] {
	queue := make(chan T, 1)
	alias := queue
	result := localChannelOracleValue[T]{initialLength: len(queue), capacity: cap(queue)}
	select {
	case alias <- source:
	default:
		return result
	}
	mutate(&source)
	select {
	case result.received, result.ok = <-queue:
	default:
	}
	result.finalLength = len(alias)
	return result
}

func nativeLocalChannelDirectFIFO() [5]uint32 {
	queue := make(chan uint32, 2)
	queue <- 11
	queue <- 22
	first := <-queue
	queue <- 33
	second := <-queue
	third := <-queue
	return [5]uint32{first, second, third, uint32(len(queue)), uint32(cap(queue))}
}

func nativeLocalChannelDirectAggregate() [6]uint32 {
	queue := make(chan localChannelOracleRecord, 1)
	source := localChannelOracleRecord{kind: 7, sequence: 0x12345678, pair: [2]uint16{12, 34}}
	queue <- source
	source = localChannelOracleRecord{kind: 99}
	_ = source
	received := <-queue
	return [6]uint32{
		uint32(received.kind), received.sequence, uint32(received.pair[0]), uint32(received.pair[1]),
		uint32(len(queue)), uint32(cap(queue)),
	}
}

func nativeLocalChannelDirectClosedDrain() [5]uint32 {
	queue := make(chan uint32, 1)
	queue <- 42
	close(queue)
	first, firstOK := <-queue
	second, secondOK := <-queue
	return [5]uint32{
		first, boolToUint32(firstOK), second, boolToUint32(secondOK), uint32(len(queue)),
	}
}

func nativeLocalChannelLengthCapacity() [4]int {
	queue := make(chan uint32, 2)
	observed := [4]int{len(queue), cap(queue)}
	select {
	case queue <- 17:
	default:
		return observed
	}
	observed[2] = len(queue)
	select {
	case <-queue:
	default:
	}
	observed[3] = len(queue)
	return observed
}

func nativeLocalChannelMultipleReady() [6]uint32 {
	queue := make(chan uint32, 2)
	queue <- 7
	var result [6]uint32
	select {
	case result[1] = <-queue:
		result[0] = 1
	case queue <- 9:
		result[0] = 2
	default:
		result[0] = 3
	}
	result[2] = uint32(len(queue))
	select {
	case result[3] = <-queue:
	default:
	}
	select {
	case result[4] = <-queue:
	default:
	}
	result[5] = uint32(len(queue))
	return result
}

func nativeBoundedDynamicLocalChannel(request uint32) [4]uint32 {
	capacity := request
	if capacity < 1 {
		capacity = 1
	}
	if capacity > 3 {
		capacity = 3
	}
	queue := make(chan uint32, int(capacity))
	var accepted uint32
	select {
	case queue <- 11:
		accepted |= 1
	default:
	}
	select {
	case queue <- 22:
		accepted |= 2
	default:
	}
	select {
	case queue <- 33:
		accepted |= 4
	default:
	}
	length := uint32(len(queue))
	actualCapacity := uint32(cap(queue))
	var first uint32
	select {
	case first = <-queue:
	default:
	}
	return [4]uint32{actualCapacity, accepted, length, first}
}

func nativeLocalChannelCloseDrain() [6]uint32 {
	queue := make(chan uint32, 1)
	alias := queue
	queue <- 42
	close(alias)
	first, firstOK := <-queue
	second, secondOK := <-alias
	return [6]uint32{first, boolToUint32(firstOK), second, boolToUint32(secondOK), uint32(len(queue)), uint32(cap(queue))}
}

func nativeLocalChannelRangeClosedValues() [4]uint32 {
	queue := make(chan uint32, 3)
	queue <- 11
	queue <- 22
	queue <- 33
	close(queue)

	var sum, count uint32
	for value := range queue {
		sum += value
		count++
	}
	return [4]uint32{sum, count, uint32(len(queue)), uint32(cap(queue))}
}

func nativeLocalChannelRangeClosedEmpty() [3]uint32 {
	queue := make(chan uint32, 1)
	close(queue)

	var sum, count uint32
	for value := range queue {
		sum += value
		count++
	}
	return [3]uint32{count, sum, uint32(len(queue))}
}

func boolToUint32(value bool) uint32 {
	if value {
		return 1
	}
	return 0
}

func localChannelMultipleReadyIsValid(result [6]uint32) bool {
	switch result[0] {
	case 1:
		return result == [6]uint32{1, 7, 0, 0, 0, 0}
	case 2:
		return result == [6]uint32{2, 0, 2, 7, 9, 0}
	default:
		return false
	}
}

func TestLocalBufferedChannelGoOracle(t *testing.T) {
	t.Run("generic alias and value copy", func(t *testing.T) {
		value := uint32(0x89abcdef)
		got := nativeLocalChannelRoundTrip(value, func(source *uint32) { *source = 0 })
		if got.received != value || !got.ok || got.initialLength != 0 || got.capacity != 1 || got.finalLength != 0 {
			t.Fatalf("native Go channel observation = %+v, want value %#x and state 0/1/0", got, value)
		}
	})
	t.Run("length and capacity transitions", func(t *testing.T) {
		if got, want := nativeLocalChannelLengthCapacity(), [4]int{0, 2, 1, 0}; got != want {
			t.Fatalf("native Go len/cap observations = %v, want %v", got, want)
		}
	})
	t.Run("aggregate send snapshots the value", func(t *testing.T) {
		source := localChannelOracleRecord{kind: 7, sequence: 0x12345678, pair: [2]uint16{12, 34}}
		want := source
		got := nativeLocalChannelRoundTrip(source, func(value *localChannelOracleRecord) {
			value.kind = 99
			value.sequence = 0
			value.pair = [2]uint16{}
		})
		if got.received != want || !got.ok || got.finalLength != 0 {
			t.Fatalf("native Go aggregate channel observation = %+v, want snapshot %+v", got, want)
		}
	})
	t.Run("multiple ready cases", func(t *testing.T) {
		var selected [2]int
		for range 256 {
			result := nativeLocalChannelMultipleReady()
			if !localChannelMultipleReadyIsValid(result) {
				t.Fatalf("native Go select result = %v, violates one-commit FIFO state", result)
			}
			selected[result[0]-1]++
		}
		for index, count := range selected {
			if count < 96 || count > 160 {
				t.Errorf("native Go select case %d selected %d times in 256 runs; want [96, 160]", index+1, count)
			}
		}
	})
	t.Run("bounded dynamic capacity", func(t *testing.T) {
		for _, request := range []uint32{0, 1, 2, 3, 4, ^uint32(0)} {
			got := nativeBoundedDynamicLocalChannel(request)
			capacity := min(max(request, 1), 3)
			want := [4]uint32{capacity, (1 << capacity) - 1, capacity, 11}
			if got != want {
				t.Errorf("native Go channel result for request %d = %v, want %v", request, got, want)
			}
		}
	})
	t.Run("close drains values then returns zero and false", func(t *testing.T) {
		if got, want := nativeLocalChannelCloseDrain(), [6]uint32{42, 1, 0, 0, 0, 1}; got != want {
			t.Fatalf("native Go closed-channel observations = %v, want %v", got, want)
		}
	})
	t.Run("range over closed channel drains every queued value", func(t *testing.T) {
		if got, want := nativeLocalChannelRangeClosedValues(), [4]uint32{66, 3, 0, 3}; got != want {
			t.Fatalf("native Go closed-channel range = %v, want %v", got, want)
		}
	})
	t.Run("range over closed empty channel executes zero times", func(t *testing.T) {
		if got, want := nativeLocalChannelRangeClosedEmpty(), [3]uint32{0, 0, 0}; got != want {
			t.Fatalf("native Go empty closed-channel range = %v, want %v", got, want)
		}
	})
}

func requireKernelChannelLockSupport(t *testing.T) {
	t.Helper()
	kernelTypes, err := btf.LoadKernelSpec()
	if err != nil {
		t.Fatalf("load kernel BTF for resilient channel-lock resolution: %v", err)
	}
	var lock *btf.Struct
	if err := kernelTypes.TypeByName(bpfResSpinLockTypeName, &lock); err != nil {
		if errors.Is(err, btf.ErrNotFound) {
			skipUnsupported(t, "channel-lock", "kernel does not expose %s: %v", bpfResSpinLockTypeName, err)
		}
		t.Fatalf("look up resilient channel lock type: %v", err)
	}
	for _, name := range []string{bpfResLockKfunc, bpfResUnlockKfunc} {
		var function *btf.Func
		if err := kernelTypes.TypeByName(name, &function); err != nil {
			if errors.Is(err, btf.ErrNotFound) {
				skipUnsupported(t, "channel-lock", "kernel does not expose resilient channel-lock kfunc %s: %v", name, err)
			}
			t.Fatalf("look up resilient channel-lock kfunc %s: %v", name, err)
		}
	}
}

func TestKernel_Channels_Buffered(t *testing.T) {
	subject(t, subjectChannels)
	t.Parallel()
	requireKernelTests(t)

	tests := []struct {
		entry      string
		name       string
		input      []uint32
		wantAction uint32
		wantWords  []uint32
	}{
		{entry: "ChannelRoundTrip", input: []uint32{0, 0x89abcdef}, wantAction: testXDPPass, wantWords: []uint32{0x89abcdef, 0x89abcdef}},
		{entry: "ChannelSelectDefaultWhenFull", name: "SelectDefaultWhenFull", wantAction: testXDPPass, wantWords: []uint32{3, 2}},
		{entry: "ChannelSelectDefaultWhenEmpty", name: "SelectDefaultWhenEmpty", wantAction: testXDPPass, wantWords: []uint32{99}},
		{entry: "ChannelLengthCapacity", wantAction: testXDPPass, wantWords: []uint32{0, 3, 1, 0}},
		{entry: "ChannelAliasIdentity", wantAction: testXDPPass, wantWords: []uint32{41}},
		{entry: "ChannelLocalAliasIdentity", wantAction: testXDPPass, wantWords: []uint32{43}},
		{entry: "ChannelCallsiteIdentity", wantAction: testXDPPass, wantWords: []uint32{47}},
		{entry: "ChannelIndependentStorage", wantAction: testXDPPass, wantWords: []uint32{11, 22}},
		{entry: "PersistentChannelFIFO", wantAction: testXDPPass, wantWords: []uint32{11, 22, 33}},
		{entry: "ChannelPaddedSnapshot", wantAction: testXDPPass, wantWords: []uint32{7, 0x12345678}},
		{entry: "ChannelNestedArraySnapshot", wantAction: testXDPPass, wantWords: []uint32{0x77880003, 0x99aa0004}},
		{entry: "ChannelNilLengthCapacity", wantAction: testXDPPass, wantWords: []uint32{0, 0}},
		{entry: "ChannelSendOperandEvaluationOrder", wantAction: testXDPPass},
		{entry: "ChannelReceiveLHSSelected", wantAction: testXDPPass, wantWords: []uint32{77, 5}},
		{entry: "ChannelReceiveLHSDefault", wantAction: testXDPPass, wantWords: []uint32{0, 0}},
	}
	for _, test := range tests {
		name := test.name
		if name == "" {
			name = test.entry
		}
		t.Run(name, func(t *testing.T) {
			if test.entry != "ChannelNilLengthCapacity" {
				requireKernelChannelLockSupport(t)
			}
			collection, err := kernelTestCollection(t, "internal/testdata/channels.go", test.entry, ebpf.XDP)
			if permissionUnavailable(err) {
				t.Fatalf("kernel XDP collection loading is unavailable in the enabled integration job: %v", err)
			}
			if err != nil {
				t.Fatalf("load channel collection: %v", err)
			}
			packet := xdpPacketWords(test.input...)
			if outputSize := len(test.wantWords) * 4; len(packet) < outputSize {
				packet = append(packet, make([]byte, outputSize-len(packet))...)
			}
			output := make([]byte, len(packet))
			action, err := kernelProgramRun(t, collection.Programs[test.entry], &ebpf.RunOptions{Data: packet, DataOut: output})
			if err != nil {
				t.Fatalf("run channel entry: %v", err)
			}
			wantOutput := bytes.Clone(packet)
			for index, word := range test.wantWords {
				binary.NativeEndian.PutUint32(wantOutput[index*4:], word)
			}
			if action != test.wantAction || !bytes.Equal(output, wantOutput) {
				t.Fatalf("XDP action/output = %d/%x, want %d/%x", action, output, test.wantAction, wantOutput)
			}
			if test.entry == "ChannelSendOperandEvaluationOrder" || test.entry == "ChannelReceiveLHSSelected" || test.entry == "ChannelReceiveLHSDefault" {
				var sequence uint32
				if err := collection.Maps["ChanEffects"].Lookup(uint32(0), &sequence); err != nil {
					t.Fatalf("read channel operand evaluation sequence: %v", err)
				}
				wantSequence := uint32(1234)
				if test.entry == "ChannelReceiveLHSSelected" {
					wantSequence = 5
				} else if test.entry == "ChannelReceiveLHSDefault" {
					wantSequence = 0
				}
				if sequence != wantSequence {
					t.Fatalf("channel operand evaluation sequence = %d, want %d", sequence, wantSequence)
				}
			}
			if test.entry == "ChannelRoundTrip" && os.Getenv(kernelVMProfilesEnv) == "1" {
				latencies := profileKernelProgramRuns(t, test.entry, collection.Programs[test.entry], &ebpf.RunOptions{
					Data: packet, DataOut: output,
				}, test.wantAction, 512)
				logKernelLatencySummary(t, "xdp-channel-roundtrip", "BPF_PROG_TEST_RUN", 2, latencies)
			}
		})
	}

	t.Run("ChannelMultipleSelectCases", func(t *testing.T) {
		requireKernelChannelLockSupport(t)
		collection, err := kernelTestCollection(t, "internal/testdata/channels.go", "ChannelMultipleSelectCases", ebpf.XDP)
		if permissionUnavailable(err) {
			t.Fatalf("kernel XDP collection loading is unavailable in the enabled integration job: %v", err)
		}
		if err != nil {
			t.Fatalf("load multicase channel collection: %v", err)
		}
		packet := xdpPacketWords(0, 0, 0)
		output := make([]byte, len(packet))
		action, err := kernelProgramRun(t, collection.Programs["ChannelMultipleSelectCases"], &ebpf.RunOptions{Data: packet, DataOut: output})
		if err != nil {
			t.Fatalf("run multicase select entry: %v", err)
		}
		if action != testXDPPass {
			t.Fatalf("XDP action = %d, want %d", action, testXDPPass)
		}
		selected := binary.NativeEndian.Uint32(output[0:4])
		queueLength := binary.NativeEndian.Uint32(output[4:8])
		received := binary.NativeEndian.Uint32(output[8:12])
		switch selected {
		case 1:
			if queueLength != 0 || received != 1 {
				t.Fatalf("receive case result = len %d, value %d; want len 0, value 1", queueLength, received)
			}
		case 2:
			if queueLength != 2 || received != 0 {
				t.Fatalf("send case result = len %d, value %d; want len 2, value 0", queueLength, received)
			}
		default:
			t.Fatalf("selected case = %d, want receive case 1 or send case 2", selected)
		}
	})

	t.Run("ChannelAggregateSnapshot", func(t *testing.T) {
		requireKernelChannelLockSupport(t)
		collection, err := kernelTestCollection(t, "internal/testdata/channels.go", "ChannelAggregateSnapshot", ebpf.XDP)
		if permissionUnavailable(err) {
			t.Fatalf("kernel XDP collection loading is unavailable in the enabled integration job: %v", err)
		}
		if err != nil {
			t.Fatalf("load aggregate channel collection: %v", err)
		}
		packet := xdpPacketWords(0, 0, 0)
		output := make([]byte, len(packet))
		action, err := kernelProgramRun(t, collection.Programs["ChannelAggregateSnapshot"], &ebpf.RunOptions{Data: packet, DataOut: output})
		if err != nil {
			t.Fatalf("run aggregate channel entry: %v", err)
		}
		wantOutput := bytes.Clone(packet)
		binary.NativeEndian.PutUint32(wantOutput[0:], 51)
		binary.NativeEndian.PutUint16(wantOutput[4:], 12)
		binary.NativeEndian.PutUint16(wantOutput[6:], 34)
		if action != testXDPPass || !bytes.Equal(output, wantOutput) {
			t.Fatalf("XDP action/output = %d/%x, want %d/%x", action, output, testXDPPass, wantOutput)
		}
	})

	t.Run("ChannelNilSendEvaluatesOperand", func(t *testing.T) {
		collection, err := kernelTestCollection(t, "internal/testdata/channels.go", "ChannelNilSendEvaluatesOperand", ebpf.XDP)
		if permissionUnavailable(err) {
			t.Fatalf("kernel XDP collection loading is unavailable in the enabled integration job: %v", err)
		}
		if err != nil {
			t.Fatalf("load nil-channel collection: %v", err)
		}
		packet := xdpPacketWords(0)
		output := make([]byte, len(packet))
		action, err := kernelProgramRun(t, collection.Programs["ChannelNilSendEvaluatesOperand"], &ebpf.RunOptions{Data: packet, DataOut: output})
		if err != nil {
			t.Fatalf("run nil-channel entry: %v", err)
		}
		if action != testXDPPass || !bytes.Equal(output, packet) {
			t.Fatalf("XDP action/output = %d/%x, want %d/unchanged packet", action, output, testXDPPass)
		}
		var effect uint32
		if err := collection.Maps["ChanEffects"].Lookup(uint32(0), &effect); err != nil {
			t.Fatalf("read send operand effect: %v", err)
		}
		if effect != 0xc0ffee {
			t.Fatalf("send operand effect = %#x, want %#x", effect, uint32(0xc0ffee))
		}
	})

	t.Run("ChannelAsyncCallbackReceive", func(t *testing.T) {
		requireKernelWorkqueueSupport(t)
		requireKernelChannelLockSupport(t)
		collection, err := kernelTestCollection(t, "internal/testdata/channels.go", "ChannelAsyncCallbackReceive", ebpf.XDP)
		if permissionUnavailable(err) {
			t.Fatalf("kernel XDP collection loading is unavailable in the enabled integration job: %v", err)
		}
		if err != nil {
			t.Fatalf("load callback channel collection: %s", formatKernelLoadError(err))
		}
		const wantValue = uint32(0x12345678)
		packet := xdpPacketWords(0, wantValue)
		output := make([]byte, len(packet))
		action, err := kernelProgramRun(t, collection.Programs["ChannelAsyncCallbackReceive"], &ebpf.RunOptions{Data: packet, DataOut: output})
		if err != nil {
			t.Fatalf("run callback channel entry: %v", err)
		}
		if action != testXDPPass || !bytes.Equal(output, packet) {
			t.Fatalf("XDP action/output = %d/%x, want %d/unchanged packet", action, output, testXDPPass)
		}
		deadline := time.Now().Add(5 * time.Second)
		for time.Now().Before(deadline) {
			var got uint32
			if err := collection.Maps["ChanAsync"].Lookup(uint32(0), &got); err != nil {
				t.Fatalf("read asynchronous channel result: %v", err)
			}
			if got == wantValue {
				return
			}
			time.Sleep(10 * time.Millisecond)
		}
		var got uint32
		if err := collection.Maps["ChanAsync"].Lookup(uint32(0), &got); err != nil {
			t.Fatalf("read asynchronous channel result after timeout: %v", err)
		}
		t.Fatalf("callback channel result = %#x, want %#x", got, wantValue)
	})

	t.Run("ChannelAsyncCallbackMultiSelect", func(t *testing.T) {
		requireKernelWorkqueueSupport(t)
		requireKernelChannelLockSupport(t)
		collection, err := kernelTestCollection(t, "internal/testdata/channels.go", "ChannelAsyncCallbackMultiSelect", ebpf.XDP)
		if permissionUnavailable(err) {
			t.Fatalf("kernel XDP collection loading is unavailable in the enabled integration job: %v", err)
		}
		if err != nil {
			t.Fatalf("load multi-channel callback collection: %s", formatKernelLoadError(err))
		}
		program := collection.Programs["ChannelAsyncCallbackMultiSelect"]
		results := collection.Maps["ChanAsyncSelect"]
		if program == nil || results == nil {
			t.Fatalf("loaded multi-channel callback program/map = %v/%v, want both", program, results)
		}

		var seen [3]int
		latencies := make([]time.Duration, 0, 32)
		for request := uint32(1); request <= 32; request++ {
			packet := xdpPacketWords(0, request)
			output := make([]byte, len(packet))
			started := time.Now()
			action, err := program.Run(&ebpf.RunOptions{Data: packet, DataOut: output})
			if err != nil {
				t.Fatalf("run multi-channel callback entry for request %d: %v", request, err)
			}
			if action != testXDPPass || !bytes.Equal(output, packet) {
				t.Fatalf("request %d entry action/output = %d/%x, want pass/unchanged packet", request, action, output)
			}

			deadline := time.Now().Add(5 * time.Second)
			var completed uint32
			for time.Now().Before(deadline) {
				if err := results.Lookup(uint32(5), &completed); err != nil {
					t.Fatalf("read callback completion marker for request %d: %v", request, err)
				}
				if completed == request {
					break
				}
				time.Sleep(time.Millisecond)
			}
			if completed != request {
				t.Fatalf("callback completion marker = %d after %s, want request %d", completed, 5*time.Second, request)
			}
			latencies = append(latencies, time.Since(started))

			var selected, low, high, left, right uint32
			for index, destination := range []*uint32{&selected, &low, &high, &left, &right} {
				if err := results.Lookup(uint32(index), destination); err != nil {
					t.Fatalf("read callback result index %d for request %d: %v", index, request, err)
				}
			}
			switch selected {
			case 1:
				seen[1]++
				if low != request || high != 0 || left != 0 || right != 1 {
					t.Fatalf("request %d selected left result = [%d %d %d %d], want [%d 0 0 1]", request, low, high, left, right, request)
				}
			case 2:
				seen[2]++
				if low != request^0xffffffff || high != request || left != 1 || right != 0 {
					t.Fatalf("request %d selected right result = [%d %d %d %d], want [%d %d 1 0]", request, low, high, left, right, request^0xffffffff, request)
				}
			default:
				seen[0]++
				t.Fatalf("request %d selected case = %d, want ready case 1 or 2", request, selected)
			}
		}
		if os.Getenv(kernelVMProfilesEnv) == "1" {
			logKernelLatencySummary(t, "callback-select-two-maps-end-to-end", "entry plus callback completion and userspace polling", 3, latencies)
		}
		if seen[1]+seen[2] != 32 {
			t.Fatalf("callback selected-case counts = %v, want 32 committed communications", seen)
		}
	})
	t.Run("ChannelLockAcquisitionProfile", profileChannelLockAcquisition)
}

func TestKernel_Channels_LocalBuffered(t *testing.T) {
	subject(t, subjectChannels)
	t.Parallel()
	requireKernelTests(t)

	const localSource = "internal/testdata/channels.go"
	const closeSource = "internal/testdata/channels.go"
	run := func(t *testing.T, source, entry string, input, want []uint32) (*ebpf.Collection, []byte) {
		t.Helper()
		collection, err := kernelTestCollection(t, source, entry, ebpf.XDP)
		if permissionUnavailable(err) {
			t.Fatalf("kernel XDP collection loading is unavailable in the enabled integration job: %v", err)
		}
		if err != nil {
			t.Fatalf("load local channel collection: %v", err)
		}
		packet := xdpPacketWords(input...)
		if outputSize := len(want) * 4; len(packet) < outputSize {
			packet = append(packet, make([]byte, outputSize-len(packet))...)
		}
		output := make([]byte, len(packet))
		action, err := kernelProgramRun(t, collection.Programs[entry], &ebpf.RunOptions{Data: packet, DataOut: output})
		if err != nil {
			t.Fatalf("run local channel entry: %v", err)
		}
		wantOutput := bytes.Clone(packet)
		for index, word := range want {
			binary.NativeEndian.PutUint32(wantOutput[index*4:], word)
		}
		if action != testXDPPass || !bytes.Equal(output, wantOutput) {
			t.Fatalf("XDP action/output = %d/%x, want %d/%x", action, output, testXDPPass, wantOutput)
		}
		return collection, output
	}

	t.Run("LocalChannelRoundTrip", func(t *testing.T) {
		value := uint32(0x89abcdef)
		oracle := nativeLocalChannelRoundTrip(value, func(source *uint32) { *source = 0 })
		if !oracle.ok || oracle.received != value || oracle.initialLength != 0 || oracle.capacity != 1 || oracle.finalLength != 0 {
			t.Fatalf("native Go round-trip oracle = %+v, want value %#x and state 0/1/0", oracle, value)
		}
		run(t, localSource, "LocalChannelRoundTrip", []uint32{0, value}, []uint32{oracle.received, value})
	})
	t.Run("LocalChannelFIFO", func(t *testing.T) {
		oracle := nativeLocalChannelDirectFIFO()
		if want := [5]uint32{11, 22, 33, 0, 2}; oracle != want {
			t.Fatalf("native Go direct FIFO oracle = %v, want %v", oracle, want)
		}
		run(t, localSource, "LocalChannelFIFO", nil, oracle[:])
	})
	t.Run("LocalChannelDirectAggregate", func(t *testing.T) {
		oracle := nativeLocalChannelDirectAggregate()
		if want := [6]uint32{7, 0x12345678, 12, 34, 0, 1}; oracle != want {
			t.Fatalf("native Go direct aggregate oracle = %v, want %v", oracle, want)
		}
		run(t, localSource, "LocalChannelDirectAggregate", nil, oracle[:])
	})
	t.Run("LocalChannelDirectCloseDrain", func(t *testing.T) {
		oracle := nativeLocalChannelDirectClosedDrain()
		if want := [5]uint32{42, 1, 0, 0, 0}; oracle != want {
			t.Fatalf("native Go direct closed-drain oracle = %v, want %v", oracle, want)
		}
		run(t, closeSource, "LocalChannelDirectCloseDrain", nil, oracle[:])
	})
	t.Run("LocalChannelAliasIdentity", func(t *testing.T) {
		value := uint32(0x12345678)
		oracle := nativeLocalChannelRoundTrip(value, func(source *uint32) { *source = 0 })
		if !oracle.ok || oracle.received != value || oracle.finalLength != 0 {
			t.Fatalf("native Go alias oracle = %+v, want value %#x and empty queue", oracle, value)
		}
		run(t, localSource, "LocalChannelAliasIdentity", []uint32{0, 0}, []uint32{oracle.received, uint32(oracle.finalLength)})
	})
	t.Run("LocalChannelLengthCapacity", func(t *testing.T) {
		observed := nativeLocalChannelLengthCapacity()
		want := make([]uint32, len(observed))
		for index, value := range observed {
			want[index] = uint32(value)
		}
		run(t, localSource, "LocalChannelLengthCapacity", []uint32{0, 0, 0, 0}, want)
	})
	t.Run("LocalChannelAggregateSnapshot", func(t *testing.T) {
		source := localChannelOracleRecord{kind: 7, sequence: 0x12345678, pair: [2]uint16{12, 34}}
		oracle := nativeLocalChannelRoundTrip(source, func(value *localChannelOracleRecord) {
			value.kind = 99
			value.sequence = 0
			value.pair = [2]uint16{}
		})
		if !oracle.ok || oracle.received != source || oracle.capacity != 1 || oracle.finalLength != 0 {
			t.Fatalf("native Go aggregate snapshot oracle = %+v, want %+v", oracle, source)
		}
		want := []uint32{
			uint32(oracle.received.kind), oracle.received.sequence,
			uint32(oracle.received.pair[0]), uint32(oracle.received.pair[1]),
			uint32(oracle.finalLength), uint32(oracle.capacity),
		}
		run(t, localSource, "LocalChannelAggregateSnapshot", make([]uint32, 6), want)
	})
	t.Run("LocalChannelBoundedDynamicCapacity", func(t *testing.T) {
		collection, err := kernelTestCollection(t, "internal/testdata/channels.go", "LocalChannelBoundedDynamicCapacity", ebpf.XDP)
		if permissionUnavailable(err) {
			t.Fatalf("kernel XDP collection loading is unavailable in the enabled integration job: %v", err)
		}
		if err != nil {
			t.Fatalf("load bounded dynamic local channel collection: %v", err)
		}
		for _, request := range []uint32{0, 1, 2, 3, 4, ^uint32(0)} {
			oracle := nativeBoundedDynamicLocalChannel(request)
			packet := xdpPacketWords(0, request, 0, 0)
			output := make([]byte, len(packet))
			action, err := kernelProgramRun(t, collection.Programs["LocalChannelBoundedDynamicCapacity"], &ebpf.RunOptions{Data: packet, DataOut: output})
			if err != nil || action != testXDPPass {
				t.Fatalf("request %d run action/error = %d/%v, want pass/nil", request, action, err)
			}
			for index, want := range oracle {
				if got := binary.NativeEndian.Uint32(output[index*4:]); got != want {
					t.Errorf("request %d output word %d = %d, want %d (Go oracle %v)", request, index, got, want, oracle)
				}
			}
		}
	})
	t.Run("LocalChannelAliasCloseDrain", func(t *testing.T) {
		oracle := nativeLocalChannelCloseDrain()
		if want := [6]uint32{42, 1, 0, 0, 0, 1}; oracle != want {
			t.Fatalf("native Go close oracle = %v, want %v", oracle, want)
		}
		run(t, closeSource, "LocalChannelAliasCloseDrain", make([]uint32, 3), []uint32{oracle[2], oracle[3], oracle[4]})
	})
	t.Run("LocalChannelRangeClosedValues", func(t *testing.T) {
		oracle := nativeLocalChannelRangeClosedValues()
		if want := [4]uint32{66, 3, 0, 3}; oracle != want {
			t.Fatalf("native Go closed-channel range oracle = %v, want %v", oracle, want)
		}
		run(t, closeSource, "LocalChannelRangeClosedValues", make([]uint32, 4), oracle[:])
	})
	t.Run("LocalChannelRangeClosedEmpty", func(t *testing.T) {
		oracle := nativeLocalChannelRangeClosedEmpty()
		if want := [3]uint32{0, 0, 0}; oracle != want {
			t.Fatalf("native Go empty closed-channel range oracle = %v, want %v", oracle, want)
		}
		run(t, closeSource, "LocalChannelRangeClosedEmpty", make([]uint32, 3), oracle[:])
	})
	t.Run("LocalChannelMultipleReady", func(t *testing.T) {
		collection, err := kernelTestCollection(t, "internal/testdata/channels.go", "LocalChannelMultipleReady", ebpf.XDP)
		if permissionUnavailable(err) {
			t.Fatalf("kernel XDP collection loading is unavailable in the enabled integration job: %v", err)
		}
		if err != nil {
			t.Fatalf("load multi-ready local channel collection: %v", err)
		}
		program := collection.Programs["LocalChannelMultipleReady"]
		var selectedCounts [2]int
		for range 256 {
			packet := xdpPacketWords(0, 0, 0, 0, 0, 0)
			output := make([]byte, len(packet))
			action, err := kernelProgramRun(t, program, &ebpf.RunOptions{Data: packet, DataOut: output})
			if err != nil || action != testXDPPass {
				t.Fatalf("run multi-ready local select = action %d, err %v; want pass/nil", action, err)
			}
			words := [6]uint32{}
			for index := range words {
				words[index] = binary.NativeEndian.Uint32(output[index*4:])
			}
			if !localChannelMultipleReadyIsValid(words) {
				t.Fatalf("local BPF select result = %v, violates native Go one-commit FIFO behavior", words)
			}
			switch words[0] {
			case 1:
				selectedCounts[0]++
			case 2:
				selectedCounts[1]++
			}
		}
		for index, count := range selectedCounts {
			if count < 96 || count > 160 {
				t.Errorf("local select case %d selected %d times in 256 runs; want [96, 160]", index+1, count)
			}
		}
	})
}

func TestKernel_Channels_SharedAcrossPrograms(t *testing.T) {
	subject(t, subjectChannels)
	t.Parallel()
	requireKernelTests(t)
	requireKernelChannelLockSupport(t)

	moduleRoot := materializeModule(t, "package_elf")
	compileStarted := time.Now()
	options := &Options{License: "GPL"}
	objects, err := CompilePackageELFs(filepath.Join(moduleRoot, "app", "kernel"), nil, "", options)
	if err != nil {
		t.Fatalf("compile multi-program package ELF: %v", err)
	}
	logKernelPhase(t, "compile-package", "package_elf", time.Since(compileStarted))
	if len(objects) != 1 {
		t.Fatalf("package ELF count = %d, want one", len(objects))
	}
	recordKernelPackageELF(t, "package_elf", objects[0])
	logKernelObjectFootprint(t, "package_elf", objects[0].Object)
	spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(objects[0].Object))
	if err != nil {
		t.Fatalf("read multi-program package ELF: %v", err)
	}
	if len(spec.Programs) != 12 || len(spec.Maps) != 7 || spec.Maps["ruraq_cdiag"] == nil {
		t.Fatalf("package ELF has %d programs and maps %v, want twelve separate programs, six shared channels, and their diagnostic map", len(spec.Programs), mapsNames(spec.Maps))
	}
	loadStarted := time.Now()
	var collection *ebpf.Collection
	if os.Getenv(kernelVMProfilesEnv) == "1" {
		collection, err = ebpf.NewCollectionWithOptions(spec, ebpf.CollectionOptions{
			Programs: ebpf.ProgramOptions{LogLevel: ebpf.LogLevelStats},
		})
	} else {
		collection, err = ebpf.NewCollection(spec)
	}
	recordKernelVerifierOutcome(t, err)
	logKernelPhase(t, "load-package", "package_elf", time.Since(loadStarted))
	if err != nil {
		t.Fatalf("load multi-program package ELF: %s", formatKernelLoadError(err))
	}
	t.Cleanup(collection.Close)
	if os.Getenv(kernelVMProfilesEnv) == "1" {
		programNames := make([]string, 0, len(collection.Programs))
		for name := range collection.Programs {
			programNames = append(programNames, name)
		}
		sort.Strings(programNames)
		for _, name := range programNames {
			recordKernelVerifierStats(t, name, collection.Programs[name])
		}
	}

	run := func(name string, input []byte) (uint32, []byte, error) {
		program := collection.Programs[name]
		if program == nil {
			return 0, nil, FormatError("collection has no independent program %q", name)
		}
		output := make([]byte, len(input))
		action, err := program.Run(&ebpf.RunOptions{Data: input, DataOut: output})
		return action, output, err
	}
	defaultAction, defaultOutput, err := run("SelectNoReadyAcrossChannels", xdpPacketWords(0, 0, 0, 0))
	if err != nil || defaultAction != testXDPPass {
		t.Fatalf("no-ready multi-channel select action/error = %d/%v, want pass/nil", defaultAction, err)
	}
	defaultResult := []uint32{
		binary.NativeEndian.Uint32(defaultOutput),
		binary.NativeEndian.Uint32(defaultOutput[4:]),
		binary.NativeEndian.Uint32(defaultOutput[8:]),
		binary.NativeEndian.Uint32(defaultOutput[12:]),
	}
	if !slices.Equal(defaultResult, []uint32{3, 0xdeadbeef, 0, 0}) {
		t.Fatalf("no-ready multi-channel select result = %v, want [3 0xdeadbeef 0 0]", defaultResult)
	}
	onlyWideAction, _, err := run("SeedOnlyWide", xdpPacketWords(0))
	if err != nil || onlyWideAction != testXDPPass {
		t.Fatalf("seed one-ready select action/error = %d/%v, want pass/nil", onlyWideAction, err)
	}
	onlyWideSelectAction, onlyWideOutput, err := run("SelectFourReady", xdpPacketWords(0, 0, 0, 0, 0, 0))
	if err != nil || onlyWideSelectAction != testXDPPass {
		t.Fatalf("one-ready four-case select action/error = %d/%v, want pass/nil", onlyWideSelectAction, err)
	}
	onlyWideResult := []uint32{
		binary.NativeEndian.Uint32(onlyWideOutput),
		binary.NativeEndian.Uint32(onlyWideOutput[4:]),
		binary.NativeEndian.Uint32(onlyWideOutput[8:]),
		binary.NativeEndian.Uint32(onlyWideOutput[12:]),
		binary.NativeEndian.Uint32(onlyWideOutput[16:]),
		binary.NativeEndian.Uint32(onlyWideOutput[20:]),
	}
	if !slices.Equal(onlyWideResult, []uint32{2, 0x55667788, 0, 0, 0, 0}) {
		t.Fatalf("one-ready four-case select result = %v, want [2 0x55667788 0 0 0 0]", onlyWideResult)
	}
	for range 32 {
		input := xdpPacketWords(0, 0, 0)
		action, output, err := run("SelectCasesOnOneChannel", input)
		if err != nil || action != testXDPPass {
			t.Fatalf("same-channel select action/error = %d/%v, want pass/nil", action, err)
		}
		selected, value, remaining := binary.NativeEndian.Uint32(output), binary.NativeEndian.Uint32(output[4:]), binary.NativeEndian.Uint32(output[8:])
		if (selected != 1 && selected != 2) || value != 73 || remaining != 0 {
			t.Fatalf("same-channel select result = case %d, value %d, len %d; want case 1 or 2, value 73, len 0", selected, value, remaining)
		}
	}

	const selectSamples = 256
	var selectedLeft, selectedRight int
	selectTwoLatencies := make([]time.Duration, 0, selectSamples)
	var selectTwoCaseLatencies [2][]time.Duration
	for range selectSamples {
		seedAction, _, err := run("SeedConcurrentSelect", xdpPacketWords(0, 0))
		if err != nil || seedAction != testXDPPass {
			t.Fatalf("seed multi-channel select action/error = %d/%v, want pass/nil", seedAction, err)
		}
		input := xdpPacketWords(0, 0, 0, 0)
		started := time.Now()
		action, output, err := run("SelectAcrossChannels", input)
		elapsed := time.Since(started)
		selectTwoLatencies = append(selectTwoLatencies, elapsed)
		if err != nil || action != testXDPPass {
			t.Fatalf("multi-channel select action/error = %d/%v, want pass/nil", action, err)
		}
		selected := binary.NativeEndian.Uint32(output)
		value := binary.NativeEndian.Uint32(output[4:])
		left := binary.NativeEndian.Uint32(output[8:])
		right := binary.NativeEndian.Uint32(output[12:])
		switch selected {
		case 1:
			selectedLeft++
			selectTwoCaseLatencies[0] = append(selectTwoCaseLatencies[0], elapsed)
			if value != 101 || left != 0 || right != 1 {
				t.Fatalf("left select result = value %d, lengths %d/%d; want 101, 0/1", value, left, right)
			}
		case 2:
			selectedRight++
			selectTwoCaseLatencies[1] = append(selectTwoCaseLatencies[1], elapsed)
			if value != 202 || left != 1 || right != 0 {
				t.Fatalf("right select result = value %d, lengths %d/%d; want 202, 1/0", value, left, right)
			}
		default:
			t.Fatalf("selected multi-channel case = %d, want 1 or 2", selected)
		}
	}
	if selectedLeft < 96 || selectedLeft > 160 || selectedRight < 96 || selectedRight > 160 {
		t.Fatalf("two-case selection counts = left %d, right %d across %d runs; want each count in [96, 160]", selectedLeft, selectedRight, selectSamples)
	}

	var selectedThree [3]int
	selectThreeLatencies := make([]time.Duration, 0, selectSamples)
	var selectThreeCaseLatencies [3][]time.Duration
	for range selectSamples {
		seedAction, _, err := run("SeedThreeReady", xdpPacketWords(0, 0, 0))
		if err != nil || seedAction != testXDPPass {
			t.Fatalf("seed heterogeneous three-case select action/error = %d/%v, want pass/nil", seedAction, err)
		}
		started := time.Now()
		action, output, err := run("SelectThreeReady", xdpPacketWords(0, 0, 0, 0, 0))
		elapsed := time.Since(started)
		selectThreeLatencies = append(selectThreeLatencies, elapsed)
		if err != nil || action != testXDPPass {
			t.Fatalf("heterogeneous three-case select action/error = %d/%v, want pass/nil", action, err)
		}
		selected := binary.NativeEndian.Uint32(output)
		value := binary.NativeEndian.Uint32(output[4:])
		left := binary.NativeEndian.Uint32(output[8:])
		wide := binary.NativeEndian.Uint32(output[12:])
		narrow := binary.NativeEndian.Uint32(output[16:])
		switch selected {
		case 1:
			selectedThree[0]++
			selectThreeCaseLatencies[0] = append(selectThreeCaseLatencies[0], elapsed)
			if value != 303 || left != 0 || wide != 1 || narrow != 1 {
				t.Fatalf("uint32 case result = value %#x, lengths %d/%d/%d; want %#x, 0/1/1", value, left, wide, narrow, 303)
			}
		case 2:
			selectedThree[1]++
			selectThreeCaseLatencies[1] = append(selectThreeCaseLatencies[1], elapsed)
			if value != 0x12345678 || left != 1 || wide != 0 || narrow != 1 {
				t.Fatalf("uint64 case result = value %#x, lengths %d/%d/%d; want %#x, 1/0/1", value, left, wide, narrow, 0x12345678)
			}
		case 3:
			selectedThree[2]++
			selectThreeCaseLatencies[2] = append(selectThreeCaseLatencies[2], elapsed)
			if value != 0x3456 || left != 1 || wide != 1 || narrow != 0 {
				t.Fatalf("uint16 case result = value %#x, lengths %d/%d/%d; want %#x, 1/1/0", value, left, wide, narrow, 0x3456)
			}
		default:
			t.Fatalf("selected heterogeneous case = %d, want 1, 2, or 3", selected)
		}
	}
	for index, count := range selectedThree {
		if count < 55 || count > 116 {
			t.Errorf("heterogeneous three-case case %d selected %d times across %d runs; want a count in [55, 116]", index+1, count, selectSamples)
		}
	}

	var selectedFour [4]int
	selectFourLatencies := make([]time.Duration, 0, selectSamples)
	var selectFourCaseLatencies [4][]time.Duration
	for range selectSamples {
		for range 4 {
			drainAction, _, err := run("DrainOneOfFourReady", xdpPacketWords(0))
			if err != nil || drainAction != testXDPPass {
				t.Fatalf("drain heterogeneous four-case select action/error = %d/%v, want pass/nil", drainAction, err)
			}
		}
		for range 4 {
			seedAction, _, err := run("SeedOneOfFourReady", xdpPacketWords(0))
			if err != nil || seedAction != testXDPPass {
				t.Fatalf("seed heterogeneous four-case select action/error = %d/%v, want pass/nil", seedAction, err)
			}
		}
		started := time.Now()
		action, output, err := run("SelectFourReady", xdpPacketWords(0, 0, 0, 0, 0, 0))
		elapsed := time.Since(started)
		selectFourLatencies = append(selectFourLatencies, elapsed)
		if err != nil || action != testXDPPass {
			t.Fatalf("heterogeneous four-case select action/error = %d/%v, want pass/nil", action, err)
		}
		selected := binary.NativeEndian.Uint32(output)
		value := binary.NativeEndian.Uint32(output[4:])
		lengths := []uint32{
			binary.NativeEndian.Uint32(output[8:]),
			binary.NativeEndian.Uint32(output[12:]),
			binary.NativeEndian.Uint32(output[16:]),
			binary.NativeEndian.Uint32(output[20:]),
		}
		wantValues := []uint32{404, 0x55667788, 0x3456, 0xa5}
		if selected < 1 || selected > uint32(len(selectedFour)) {
			t.Fatalf("selected heterogeneous four-case select = %d, want 1 through 4", selected)
		}
		index := int(selected - 1)
		selectedFour[index]++
		selectFourCaseLatencies[index] = append(selectFourCaseLatencies[index], elapsed)
		wantLengths := []uint32{1, 1, 1, 1}
		wantLengths[index] = 0
		if value != wantValues[index] || !slices.Equal(lengths, wantLengths) {
			t.Fatalf("four-case result = case %d, value %#x, lengths %v; want value %#x, lengths %v", selected, value, lengths, wantValues[index], wantLengths)
		}
	}
	for index, count := range selectedFour {
		if count < 36 || count > 92 {
			t.Errorf("heterogeneous four-case case %d selected %d times across %d runs; want a count in [36, 92]", index+1, count, selectSamples)
		}
	}
	if os.Getenv(kernelVMProfilesEnv) == "1" {
		t.Logf("profile phase=select-distribution cases=2 samples=%d counts=%v", selectSamples, []int{selectedLeft, selectedRight})
		t.Logf("profile phase=select-distribution cases=3 samples=%d counts=%v", selectSamples, selectedThree)
		t.Logf("profile phase=select-distribution cases=4 samples=%d counts=%v", selectSamples, selectedFour)
		logKernelLatencySummary(t, "xdp-select-two-cases-two-distinct-locks", "BPF_PROG_TEST_RUN; one selected receive", 1, selectTwoLatencies)
		logKernelLatencySummary(t, "xdp-select-three-cases-three-distinct-locks-copy-bytes-2-4-8", "BPF_PROG_TEST_RUN; one selected receive", 1, selectThreeLatencies)
		logKernelLatencySummary(t, "xdp-select-four-cases-four-distinct-locks-copy-bytes-1-2-4-8", "BPF_PROG_TEST_RUN; one selected receive", 1, selectFourLatencies)
		for index, name := range []string{"uint32-4B", "uint64-8B", "uint16-2B"} {
			logKernelLatencySummary(t, "xdp-select-three-case-"+name, "BPF_PROG_TEST_RUN; one selected receive; three distinct locks", 1, selectThreeCaseLatencies[index])
		}
		for index, name := range []string{"uint32-4B", "uint64-8B", "uint16-2B", "uint8-1B"} {
			logKernelLatencySummary(t, "xdp-select-four-case-"+name, "BPF_PROG_TEST_RUN; one selected receive; four distinct locks", 1, selectFourCaseLatencies[index])
		}
		for index, name := range []string{"left-4B", "right-4B"} {
			logKernelLatencySummary(t, "xdp-select-two-case-"+name, "BPF_PROG_TEST_RUN; one selected receive; two distinct locks", 1, selectTwoCaseLatencies[index])
		}
	}

	seedAction, _, err := run("SeedConcurrentSelect", xdpPacketWords(0, 0))
	if err != nil || seedAction != testXDPPass {
		t.Fatalf("seed reverse-order select action/error = %d/%v, want pass/nil", seedAction, err)
	}
	type selectResult struct {
		name   string
		action uint32
		value  uint32
		err    error
	}
	start := make(chan struct{})
	results := make(chan selectResult, 2)
	var workers sync.WaitGroup
	for _, name := range []string{"SelectLeftThenRight", "SelectRightThenLeft"} {
		name := name
		workers.Add(1)
		go func() {
			defer workers.Done()
			<-start
			input := xdpPacketWords(0)
			action, output, err := run(name, input)
			if err != nil {
				results <- selectResult{name: name, action: action, err: err}
				return
			}
			results <- selectResult{name: name, action: action, value: binary.NativeEndian.Uint32(output)}
		}()
	}
	close(start)
	workers.Wait()
	close(results)
	values := make([]uint32, 0, 2)
	for result := range results {
		if result.err != nil || result.action != testXDPPass {
			t.Fatalf("concurrent %s action/error = %d/%v, want pass/nil", result.name, result.action, result.err)
		}
		values = append(values, result.value)
	}
	sort.Slice(values, func(i, j int) bool { return values[i] < values[j] })
	if !slices.Equal(values, []uint32{101, 202}) {
		t.Fatalf("concurrent opposite-order select results = %v, want [101 202]", values)
	}
}

func TestKernel_Channels_SharedAcrossPackages(t *testing.T) {
	subject(t, subjectChannels)
	t.Parallel()
	requireKernelTests(t)
	requireKernelChannelLockSupport(t)

	moduleRoot := materializeModule(t, "channel_cross_package")
	options := &Options{License: "GPL"}
	objects, err := CompilePackageELFs(filepath.Join(moduleRoot, "app", "kernel"), nil, "", options)
	if err != nil {
		t.Fatalf("compile cross-package channel ELF: %v", err)
	}
	if len(objects) != 1 {
		t.Fatalf("package ELF count = %d, want one", len(objects))
	}
	recordKernelPackageELF(t, "channel_cross_package", objects[0])
	spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(objects[0].Object))
	if err != nil {
		t.Fatalf("read cross-package channel ELF: %v", err)
	}
	collection, err := ebpf.NewCollection(spec)
	recordKernelVerifierOutcome(t, err)
	if permissionUnavailable(err) {
		t.Fatalf("kernel XDP/TC collection loading is unavailable in the enabled integration job: %v", err)
	}
	if err != nil {
		t.Fatalf("load cross-package channel ELF: %s", formatKernelLoadError(err))
	}
	t.Cleanup(collection.Close)

	const want = uint32(0x12345678)
	packet := xdpPacketWords(want)
	output := make([]byte, len(packet))
	action, err := kernelProgramRun(t, collection.Programs["SendSharedQueue"], &ebpf.RunOptions{Data: packet, DataOut: output})
	if err != nil || action != testXDPPass || !bytes.Equal(output, packet) {
		t.Fatalf("XDP shared-channel send action/output/error = %d/%x/%v, want pass/unchanged/nil", action, output, err)
	}
	tcPacket := networkTestRunPacket(bytes.Clone(packet))
	tcOutput := make([]byte, len(tcPacket))
	result, err := kernelProgramRun(t, collection.Programs["ReceiveSharedQueue"], &ebpf.RunOptions{Data: tcPacket, DataOut: tcOutput})
	if err != nil || result != testTCOK || !bytes.Equal(tcOutput, tcPacket) {
		t.Fatalf("TC shared-channel receive result/output/error = %d/%x/%v, want TC_ACT_OK/unchanged/nil", result, tcOutput, err)
	}
	var got uint32
	if err := collection.Maps["Received"].Lookup(want, &got); err != nil {
		t.Fatalf("read cross-package channel result: %v", err)
	}
	if got != want {
		t.Fatalf("cross-package channel result = %#x, want %#x", got, want)
	}
	result, err = kernelProgramRun(t, collection.Programs["ReceiveSharedQueue"], &ebpf.RunOptions{Data: tcPacket, DataOut: tcOutput})
	if err != nil || result != testTCShot {
		t.Fatalf("TC receive on empty shared queue result/error = %d/%v, want TC_ACT_SHOT/nil", result, err)
	}
	if err := collection.Maps["Received"].Lookup(want, &got); err != nil || got != want {
		t.Fatalf("empty receive changed shared result = %#x, lookup error %v; want %#x and no error", got, err, want)
	}

	values := []uint32{0xa001, 0xa002, 0xa003, 0xa004}
	type hookResult struct {
		hook    string
		value   uint32
		action  uint32
		elapsed time.Duration
		err     error
	}
	start := make(chan struct{})
	results := make(chan hookResult, len(values)*2)
	var workers sync.WaitGroup
	for _, value := range values {
		value := value
		workers.Add(1)
		go func() {
			defer workers.Done()
			<-start
			packet := xdpPacketWords(value)
			output := make([]byte, len(packet))
			started := time.Now()
			action, err := collection.Programs["SendSharedQueue"].Run(&ebpf.RunOptions{Data: packet, DataOut: output})
			results <- hookResult{hook: "xdp-send", value: value, action: action, elapsed: time.Since(started), err: err}
		}()
	}
	for range values {
		workers.Add(1)
		go func() {
			defer workers.Done()
			<-start
			packet := networkTestRunPacket(nil)
			var result hookResult
			result.hook = "tc-receive"
			deadline := time.Now().Add(2 * time.Second)
			completed := false
			for time.Now().Before(deadline) {
				output := make([]byte, len(packet))
				started := time.Now()
				action, err := collection.Programs["ReceiveSharedQueue"].Run(&ebpf.RunOptions{Data: packet, DataOut: output})
				result.elapsed += time.Since(started)
				if err != nil {
					result.err = err
					break
				}
				if action == testTCOK {
					result.action = action
					completed = true
					break
				}
				if action != testTCShot {
					result.err = FormatError("unexpected TC action %d", action)
					break
				}
				time.Sleep(50 * time.Microsecond)
			}
			if !completed && result.err == nil {
				result.err = errors.New("no message received within two seconds of nonblocking retries")
			}
			results <- result
		}()
	}
	contentionStarted := time.Now()
	close(start)
	workers.Wait()
	contentionElapsed := time.Since(contentionStarted)
	close(results)
	var sendLatencies, receiveLatencies []time.Duration
	var sends, receives int
	for result := range results {
		if result.err != nil {
			t.Errorf("concurrent %s for %#x: %v", result.hook, result.value, result.err)
			continue
		}
		switch result.hook {
		case "xdp-send":
			sends++
			sendLatencies = append(sendLatencies, result.elapsed)
			if result.action != testXDPPass {
				t.Errorf("concurrent XDP send %#x action = %d, want XDP_PASS", result.value, result.action)
			}
		case "tc-receive":
			receives++
			receiveLatencies = append(receiveLatencies, result.elapsed)
			if result.action != testTCOK {
				t.Errorf("concurrent TC receive action = %d, want TC_ACT_OK", result.action)
			}
		}
	}
	if sends != len(values) || receives != len(values) {
		t.Fatalf("concurrent cross-hook completions = %d XDP sends/%d TC receives, want %d/%d", sends, receives, len(values), len(values))
	}
	for _, value := range values {
		var received uint32
		if err := collection.Maps["Received"].Lookup(value, &received); err != nil || received != value {
			t.Errorf("cross-hook concurrent message %#x = %#x, lookup error %v; want exact once", value, received, err)
		}
	}
	if os.Getenv(kernelVMProfilesEnv) == "1" {
		t.Logf("profile phase=cross-hook-concurrency producers=%d consumers=%d committed_messages=%d elapsed_ns=%d messages_per_second=%.2f",
			len(values), len(values), receives, contentionElapsed.Nanoseconds(), float64(receives)/contentionElapsed.Seconds())
		logKernelLatencySummary(t, "xdp-cross-package-channel-concurrent-send", "BPF_PROG_TEST_RUN; one committed enqueue", 1, sendLatencies)
		logKernelLatencySummary(t, "tc-cross-package-channel-concurrent-receive", "BPF_PROG_TEST_RUN; one committed dequeue; includes nonblocking retries", 1, receiveLatencies)
	}
	result, err = collection.Programs["ReceiveSharedQueue"].Run(&ebpf.RunOptions{Data: tcPacket, DataOut: tcOutput})
	if err != nil || result != testTCShot {
		t.Fatalf("TC receive after concurrent drain result/error = %d/%v, want TC_ACT_SHOT/nil", result, err)
	}
}

func TestKernel_Channels_SelectLockFailure(t *testing.T) {
	subject(t, subjectChannels)
	t.Parallel()
	requireKernelTests(t)
	requireKernelChannelLockSupport(t)

	moduleRoot := materializeModule(t, "package_elf")
	options := &Options{License: "GPL"}
	objects, err := CompilePackageELFs(filepath.Join(moduleRoot, "app", "kernel"), nil, "", options)
	if err != nil {
		t.Fatalf("compile package channel ELF: %v", err)
	}
	if len(objects) != 1 {
		t.Fatalf("package ELF count = %d, want one", len(objects))
	}
	recordKernelPackageELF(t, "package_elf", objects[0])
	spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(objects[0].Object))
	if err != nil {
		t.Fatalf("read package channel ELF: %v", err)
	}

	faultSpec := spec.Copy()
	program := faultSpec.Programs["SelectAcrossChannels"]
	if program == nil {
		t.Fatal("package ELF has no SelectAcrossChannels program")
	}
	program = program.Copy()
	firstLock := -1
	for index, instruction := range program.Instructions {
		if instruction.Src == asm.PseudoKfuncCall && instruction.Reference() == bpfResLockKfunc {
			firstLock = index
			break
		}
	}
	if firstLock < 0 {
		t.Fatal("SelectAcrossChannels has no resilient lock call")
	}
	var channelLookups []int
	for index := 0; index < firstLock; index++ {
		instruction := program.Instructions[index]
		if instruction.IsLoadFromMap() && strings.HasPrefix(instruction.Reference(), "obc_") {
			channelLookups = append(channelLookups, index)
		}
	}
	if len(channelLookups) != 2 {
		t.Fatalf("channel map lookups before first lock = %d at %v, want two distinct static channel maps", len(channelLookups), channelLookups)
	}
	firstReference := program.Instructions[channelLookups[0]].Reference()
	secondReference := program.Instructions[channelLookups[1]].Reference()
	if firstReference == secondReference {
		t.Fatalf("SelectAcrossChannels channel references = %q/%q, want distinct maps before injected failure", firstReference, secondReference)
	}
	program.Instructions[channelLookups[1]] = program.Instructions[channelLookups[1]].WithReference(firstReference)
	program.Name = "SelectAcrossChannelsLockFailure"
	faultSpec.Programs["SelectAcrossChannelsLockFailure"] = program

	collection, err := ebpf.NewCollection(faultSpec)
	recordKernelVerifierOutcome(t, err)
	if permissionUnavailable(err) {
		t.Fatalf("kernel channel-lock collection loading is unavailable in the enabled integration job: %v", err)
	}
	if err != nil {
		t.Fatalf("load deadlock-injection collection: %s", formatKernelLoadError(err))
	}
	t.Cleanup(collection.Close)

	fault := collection.Programs["SelectAcrossChannelsLockFailure"]
	if fault == nil {
		t.Fatal("loaded collection has no injected lock-failure entry")
	}
	packet := xdpPacketWords(0, 0, 0, 0)
	for attempt := range 2 {
		output := make([]byte, len(packet))
		action, err := kernelProgramRun(t, fault, &ebpf.RunOptions{Data: packet, DataOut: output})
		if err != nil || action != testXDPDrop || !bytes.Equal(output, packet) {
			t.Fatalf("injected deadlock attempt %d action/output/error = %d/%x/%v, want XDP_DROP/unchanged/nil", attempt+1, action, output, err)
		}
	}

	diagnostics := collection.Maps[channelDiagnosticsMap]
	if diagnostics == nil {
		t.Fatal("loaded collection has no channel diagnostic map")
	}
	iterator := diagnostics.Iterate()
	var key uint32
	var errno int32
	entries := 0
	foundDeadlock := false
	for iterator.Next(&key, &errno) {
		entries++
		foundDeadlock = foundDeadlock || errno == -35
	}
	if err := iterator.Err(); err != nil {
		t.Fatalf("iterate channel diagnostics: %v", err)
	}
	if entries != 1 || !foundDeadlock {
		t.Fatalf("lock diagnostics contain %d entries and EDEADLK=%v, want one entry with -35", entries, foundDeadlock)
	}

	noReady := collection.Programs["SelectNoReadyAcrossChannels"]
	output := make([]byte, len(packet))
	action, err := kernelProgramRun(t, noReady, &ebpf.RunOptions{Data: packet, DataOut: output})
	if err != nil || action != testXDPPass {
		t.Fatalf("post-failure no-ready select action/error = %d/%v, want XDP_PASS/nil", action, err)
	}
	want := bytes.Clone(packet)
	for index, value := range []uint32{3, 0xdeadbeef, 0, 0} {
		binary.NativeEndian.PutUint32(want[index*4:], value)
	}
	if !bytes.Equal(output, want) {
		t.Fatalf("post-failure queue state output = %x, want %x", output, want)
	}

	seed := collection.Programs["SeedConcurrentSelect"]
	if action, err := kernelProgramRun(t, seed, &ebpf.RunOptions{Data: packet, DataOut: make([]byte, len(packet))}); err != nil || action != testXDPPass {
		t.Fatalf("post-failure queue seed action/error = %d/%v, want XDP_PASS/nil", action, err)
	}
	selectProgram := collection.Programs["SelectAcrossChannels"]
	output = make([]byte, len(packet))
	action, err = kernelProgramRun(t, selectProgram, &ebpf.RunOptions{Data: packet, DataOut: output})
	if err != nil || action != testXDPPass {
		t.Fatalf("post-failure normal select action/error = %d/%v, want XDP_PASS/nil", action, err)
	}
	selected := binary.NativeEndian.Uint32(output)
	if selected != 1 && selected != 2 {
		t.Fatalf("post-failure normal select chose case %d, want 1 or 2", selected)
	}
}

func TestKernel_Channels_SendBeforeWorkqueueFailure(t *testing.T) {
	subject(t, subjectChannels)
	t.Parallel()
	requireKernelTests(t)
	requireKernelWorkqueueSupport(t)
	requireKernelChannelLockSupport(t)
	collection, err := kernelTestCollection(t, "internal/testdata/channels.go", "ChannelSendThenLaunchFailure", ebpf.XDP)
	if err != nil {
		t.Fatalf("load channel/workqueue failure collection: %s", formatKernelLoadError(err))
	}
	workMap := generatedWorkItemMap(t, collection)
	setAsyncWorkItemPoolBusy(t, workMap)

	const wantValue = uint32(0x89abcdef)
	packet := xdpPacketWords(wantValue)
	output := make([]byte, len(packet))
	action, err := kernelProgramRun(t, collection.Programs["ChannelSendThenLaunchFailure"], &ebpf.RunOptions{
		Data:    packet,
		DataOut: output,
	})
	if err != nil {
		t.Fatalf("run send-then-failed-launch entry: %v", err)
	}
	if action != testXDPDrop || !bytes.Equal(output, packet) {
		t.Fatalf("XDP action/output = %d/%x, want %d/unchanged packet", action, output, testXDPDrop)
	}
	for index, want := range []uint32{1, wantValue, 1} {
		var got uint32
		if err := collection.Maps["ChanLaunchFail"].Lookup(uint32(index), &got); err != nil {
			t.Fatalf("read channel state observation %d: %v", index, err)
		}
		if got != want {
			t.Fatalf("channel state observation %d = %#x, want %#x", index, got, want)
		}
	}
	if states := readAsyncWorkItemStates(t, workMap); !slices.Equal(states, repeatedAsyncState(asyncStateBusy)) {
		t.Fatalf("failed launch changed seeded work-item state: %v", states)
	}
}

func TestKernel_Channels_ConcurrentOperations(t *testing.T) {
	subject(t, subjectChannels)
	t.Parallel()
	requireKernelTests(t)
	requireKernelChannelLockSupport(t)
	collection, err := kernelTestCollection(t, "internal/testdata/channels.go", "ChannelConcurrentOperations", ebpf.XDP)
	if permissionUnavailable(err) {
		t.Fatalf("kernel XDP collection loading is unavailable in the enabled integration job: %v", err)
	}
	if err != nil {
		t.Fatalf("load concurrent channel collection: %v", err)
	}
	program := collection.Programs["ChannelConcurrentOperations"]
	run := func(operation, value uint32) (uint32, []byte, error) {
		packet := xdpPacketWords(operation, value)
		output := make([]byte, len(packet))
		action, err := program.Run(&ebpf.RunOptions{Data: packet, DataOut: output})
		return action, output, err
	}
	for _, value := range []uint32{101, 102, 103, 104} {
		action, output, err := run(0, value)
		if err != nil || action != testXDPPass || binary.NativeEndian.Uint32(output) != 1 {
			t.Fatalf("initial producer (%d) action/output/error = %d/%x/%v, want pass/1/nil", value, action, output[:4], err)
		}
	}

	type result struct {
		operation uint32
		action    uint32
		output    []byte
		err       error
	}
	type operationRequest struct {
		operation uint32
		value     uint32
	}
	requests := []operationRequest{
		{operation: 0, value: 201},
		{operation: 0, value: 202},
		{operation: 1},
		{operation: 1},
	}
	start := make(chan struct{})
	results := make(chan result, len(requests))
	var workers sync.WaitGroup
	for workerIndex, request := range requests {
		workers.Add(1)
		go func(workerIndex int, request operationRequest) {
			defer workers.Done()
			restoreAffinity := pinKernelWorkerToCPU(t, workerIndex)
			if restoreAffinity != nil {
				defer restoreAffinity()
			}
			<-start
			action, output, err := run(request.operation, request.value)
			results <- result{operation: request.operation, action: action, output: output, err: err}
		}(workerIndex, request)
	}
	started := time.Now()
	close(start)
	workers.Wait()
	contentionElapsed := time.Since(started)
	var contentionLatencies []time.Duration
	if os.Getenv(kernelVMProfilesEnv) == "1" {
		contentionLatencies = append(contentionLatencies, contentionElapsed)
		t.Logf("profile phase=contention-config entry=ChannelConcurrentOperations workers=%d go_max_procs=%d guest_cpus=%d cpu_pinning=alternating-guest-cpus",
			len(requests), runtime.GOMAXPROCS(0), runtime.NumCPU())
	}
	close(results)
	var consumed []uint32
	for result := range results {
		if result.err != nil || result.action != testXDPPass {
			t.Fatalf("concurrent operation %d action/error = %d/%v, want pass/nil", result.operation, result.action, result.err)
		}
		if result.operation == 0 {
			if got := binary.NativeEndian.Uint32(result.output); got != 1 {
				t.Fatalf("concurrent producer result = %d, want 1", got)
			}
			continue
		}
		if got := binary.NativeEndian.Uint32(result.output[4:]); got != 1 {
			t.Fatalf("concurrent receive ok = %d, want 1", got)
		}
		consumed = append(consumed, binary.NativeEndian.Uint32(result.output))
	}
	for range 4 {
		action, output, err := run(1, 0)
		if err != nil || action != testXDPPass || binary.NativeEndian.Uint32(output[4:]) != 1 {
			t.Fatalf("drain receive action/output/error = %d/%x/%v, want pass/ok/nil", action, output, err)
		}
		consumed = append(consumed, binary.NativeEndian.Uint32(output))
	}
	sort.Slice(consumed, func(i, j int) bool { return consumed[i] < consumed[j] })
	want := []uint32{101, 102, 103, 104, 201, 202}
	if !slices.Equal(consumed, want) {
		t.Fatalf("concurrently consumed values = %v, want %v", consumed, want)
	}
	action, output, err := run(2, 0)
	if err != nil || action != testXDPPass {
		t.Fatalf("read remaining channel length action/error = %d/%v, want pass/nil", action, err)
	}
	remaining := binary.NativeEndian.Uint32(output)
	if remaining != 0 {
		t.Fatalf("remaining buffered messages = %d, want 0", remaining)
	}
	if accepted, completed := uint32(6), uint32(len(consumed)); accepted != completed+remaining {
		t.Fatalf("channel accounting = %d accepted, %d completed, %d remaining", accepted, completed, remaining)
	}
	if os.Getenv(kernelVMProfilesEnv) == "1" {
		for batch := range 31 {
			base := uint32(1000 + batch*10)
			for index := range 4 {
				value := base + uint32(index)
				action, output, err := run(0, value)
				if err != nil || action != testXDPPass || binary.NativeEndian.Uint32(output) != 1 {
					t.Fatalf("profile batch %d seed %d action/output/error = %d/%x/%v, want pass/1/nil", batch, value, action, output[:4], err)
				}
			}

			batchRequests := []operationRequest{
				{operation: 0, value: base + 4},
				{operation: 0, value: base + 5},
				{operation: 1},
				{operation: 1},
			}
			batchStart := make(chan struct{})
			batchResults := make(chan result, len(batchRequests))
			for workerIndex, request := range batchRequests {
				workers.Add(1)
				go func(workerIndex int, request operationRequest) {
					defer workers.Done()
					restoreAffinity := pinKernelWorkerToCPU(t, workerIndex)
					if restoreAffinity != nil {
						defer restoreAffinity()
					}
					<-batchStart
					action, output, err := run(request.operation, request.value)
					batchResults <- result{operation: request.operation, action: action, output: output, err: err}
				}(workerIndex, request)
			}
			batchStarted := time.Now()
			close(batchStart)
			workers.Wait()
			contentionLatencies = append(contentionLatencies, time.Since(batchStarted))
			close(batchResults)

			batchValues := make([]uint32, 0, 6)
			for result := range batchResults {
				if result.err != nil || result.action != testXDPPass {
					t.Fatalf("profile batch %d concurrent operation %d action/error = %d/%v, want pass/nil", batch, result.operation, result.action, result.err)
				}
				if result.operation == 0 {
					if got := binary.NativeEndian.Uint32(result.output); got != 1 {
						t.Fatalf("profile batch %d concurrent producer result = %d, want 1", batch, got)
					}
					continue
				}
				if got := binary.NativeEndian.Uint32(result.output[4:]); got != 1 {
					t.Fatalf("profile batch %d concurrent receive ok = %d, want 1", batch, got)
				}
				batchValues = append(batchValues, binary.NativeEndian.Uint32(result.output))
			}

			action, output, err := run(2, 0)
			if err != nil || action != testXDPPass {
				t.Fatalf("profile batch %d read queue length action/error = %d/%v, want pass/nil", batch, action, err)
			}
			remaining := binary.NativeEndian.Uint32(output)
			for range remaining {
				action, output, err := run(1, 0)
				if err != nil || action != testXDPPass || binary.NativeEndian.Uint32(output[4:]) != 1 {
					t.Fatalf("profile batch %d drain action/output/error = %d/%x/%v, want pass/ok/nil", batch, action, output, err)
				}
				batchValues = append(batchValues, binary.NativeEndian.Uint32(output))
			}
			sort.Slice(batchValues, func(i, j int) bool { return batchValues[i] < batchValues[j] })
			wantBatch := make([]uint32, 6)
			for index := range wantBatch {
				wantBatch[index] = base + uint32(index)
			}
			if !slices.Equal(batchValues, wantBatch) {
				t.Fatalf("profile batch %d consumed values = %v, want %v", batch, batchValues, wantBatch)
			}
		}
		logKernelLatencySummary(t, "xdp-channel-contention-four-workers", "four simultaneous BPF_PROG_TEST_RUN calls; workers pinned alternately across guest CPUs", 4, contentionLatencies)
	}
}

func TestKernel_Channels_TCBuffered(t *testing.T) {
	subject(t, subjectChannels)
	t.Parallel()
	requireKernelTests(t)
	requireKernelChannelLockSupport(t)
	collection, err := kernelTestCollection(t, "internal/testdata/channels.go", "ChannelTCBuffered", ebpf.SchedCLS)
	if permissionUnavailable(err) {
		t.Fatalf("kernel TC collection loading is unavailable in the enabled integration job: %v", err)
	}
	if err != nil {
		t.Fatalf("load TC channel collection: %v", err)
	}
	packet := xdpPacketWords(0x12345678)
	output := make([]byte, len(packet))
	action, err := kernelProgramRun(t, collection.Programs["ChannelTCBuffered"], &ebpf.RunOptions{Data: packet, DataOut: output})
	if err != nil {
		t.Fatalf("run TC channel program: %v", err)
	}
	if action != testTCOK || !bytes.Equal(output, packet) {
		t.Fatalf("TC action/output = %d/%x, want %d/unchanged packet", action, output, testTCOK)
	}
	if os.Getenv(kernelVMProfilesEnv) == "1" {
		latencies := profileKernelProgramRuns(t, "ChannelTCBuffered", collection.Programs["ChannelTCBuffered"], &ebpf.RunOptions{
			Data: packet, DataOut: output,
		}, testTCOK, 512)
		logKernelLatencySummary(t, "tc-channel-roundtrip", "BPF_PROG_TEST_RUN", 2, latencies)
	}
}

func logKernelLatencySummary(t *testing.T, entry, scope string, operationsPerSample uint64, samples []time.Duration) {
	t.Helper()
	if len(samples) == 0 || os.Getenv(kernelVMProfilesEnv) != "1" {
		return
	}
	sorted := slices.Clone(samples)
	sort.Slice(sorted, func(i, j int) bool { return sorted[i] < sorted[j] })
	percentile := func(percent int) time.Duration {
		index := (len(sorted)*percent+99)/100 - 1
		return sorted[max(0, index)]
	}
	var total time.Duration
	for _, sample := range samples {
		total += sample
	}
	throughput := float64(len(samples)) / total.Seconds()
	t.Logf("profile phase=run-distribution entry=%q samples=%d p50=%s p95=%s p99=%s invocations_per_second=%.1f channel_operations_per_second=%.1f scope=%q",
		entry, len(samples), percentile(50), percentile(95), percentile(99), throughput,
		throughput*float64(operationsPerSample), scope)
}

func profileKernelProgramRuns(t *testing.T, entry string, program *ebpf.Program, options *ebpf.RunOptions, wantAction uint32, iterations int) []time.Duration {
	t.Helper()
	if os.Getenv(kernelVMProfilesEnv) != "1" {
		return nil
	}
	latencies := make([]time.Duration, 0, iterations)
	for range iterations {
		started := time.Now()
		action, err := program.Run(options)
		latencies = append(latencies, time.Since(started))
		if err != nil {
			t.Fatalf("profile %s program run: %v", entry, err)
		}
		if action != wantAction {
			t.Fatalf("profile %s program action = %d, want %d", entry, action, wantAction)
		}
	}
	return latencies
}

func pinKernelWorkerToCPU(t *testing.T, worker int) func() {
	t.Helper()
	if os.Getenv(kernelVMProfilesEnv) != "1" {
		return nil
	}
	runtime.LockOSThread()
	var original unix.CPUSet
	if err := unix.SchedGetaffinity(0, &original); err != nil {
		runtime.UnlockOSThread()
		t.Fatalf("read profile worker CPU affinity: %v", err)
	}
	cpuCount := original.Count()
	if cpuCount < 2 {
		runtime.UnlockOSThread()
		return nil
	}
	cpu := 0
	for index := worker % cpuCount; ; cpu++ {
		if !original.IsSet(cpu) {
			continue
		}
		if index == 0 {
			break
		}
		index--
	}
	var target unix.CPUSet
	target.Set(cpu)
	if err := unix.SchedSetaffinity(0, &target); err != nil {
		runtime.UnlockOSThread()
		t.Fatalf("pin profile worker %d to CPU %d: %v", worker, cpu, err)
	}
	return func() {
		if err := unix.SchedSetaffinity(0, &original); err != nil {
			t.Errorf("restore profile worker CPU affinity: %v", err)
		}
		runtime.UnlockOSThread()
	}
}

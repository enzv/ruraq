// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package internal

import (
	"bytes"
	"encoding/binary"
	"errors"
	"fmt"
	"go/importer"
	"go/types"
	"slices"
	"sort"
	"strings"
	"sync"
	"testing"
	"time"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/asm"
	"github.com/cilium/ebpf/btf"
)

const (
	workqueueMapName       = "WorkItems"
	workqueueTriggerName   = "WorkqueueTrigger"
	workqueueCallbackName  = "workqueue_callback"
	workqueueInputOffset   = 16
	workqueueResultOffset  = 20
	workqueueCountOffset   = 24
	workqueueValueSize     = 32
	workqueueItemCount     = 3
	workqueueCallbackLimit = 5 * time.Second
)

func TestAsyncPlannerUsesModuleIRCallTargets(t *testing.T) {
	t.Run("direct launch", func(t *testing.T) {
		module := buildIRFixtureFrom(t, "testdata/async.go", "AsyncHelperLaunch")
		parent, launch := findIRInstruction(t, module, IROpGo)
		target, closure, err := asyncLaunchTargetIR(parent, launch.Call)
		if err != nil {
			t.Fatalf("resolve MIR go target: %v", err)
		}
		if target.Name != "asyncStoreScalar" || closure != nil {
			t.Fatalf("resolved target = %s with closure %p, want direct asyncStoreScalar", asyncQualifiedFunction(target), closure)
		}
		planned, err := compileAsyncSitesIR(module, nil, module.SourcePackagePath, ebpf.XDP, make(map[string]mapResource), make(map[string]*ebpf.MapSpec))
		if err != nil {
			t.Fatalf("plan MIR asynchronous launch: %v", err)
		}
		site := planned.ByLaunchIR[launch]
		if site == nil || site.ParentIR != parent || site.TargetIR != target || len(site.Arguments) != 1 {
			t.Fatalf("MIR launch site = %#v, want parent/target and one argument", site)
		}
		argument := site.Arguments[0]
		if argument.ValueID == NoValue || parent.Value(argument.ValueID) == nil || argument.Capture {
			t.Fatalf("MIR launch argument = %#v, want a source ValueID and no capture", argument)
		}
	})

	t.Run("closure launch", func(t *testing.T) {
		module := buildIRFixtureFrom(t, "testdata/async.go", "AsyncScalarClosure")
		parent, launch := findIRInstruction(t, module, IROpGo)
		target, closure, err := asyncLaunchTargetIR(parent, launch.Call)
		if err != nil {
			t.Fatalf("resolve MIR closure target: %v", err)
		}
		if closure == nil || len(asyncClosureBindings(closure)) != 1 || len(target.FreeVars) != 1 || !supportedAsyncClosureIR(parent, closure, target) {
			t.Fatalf("MIR closure target/captures are invalid: target=%s closure=%#v", asyncQualifiedFunction(target), closure)
		}
		resources := make(map[string]mapResource)
		mapSpecs := make(map[string]*ebpf.MapSpec)
		planned, err := compileAsyncSitesIR(module, nil, module.SourcePackagePath, ebpf.XDP, resources, mapSpecs)
		if err != nil {
			t.Fatalf("plan MIR asynchronous closure: %v", err)
		}
		if len(planned.Sites) != 1 || planned.ByLaunchIR[launch] == nil || len(planned.CapturedValues) != 1 || !planned.FailureFunctionsIR[module.Entry] {
			t.Fatalf("MIR async plan = sites %d, launches %d, captures %d, entry failure flag %t; want 1/1/1/true", len(planned.Sites), len(planned.ByLaunchIR), len(planned.CapturedValues), planned.FailureFunctionsIR[module.Entry])
		}
	})

	t.Run("timer callback", func(t *testing.T) {
		module := buildIRFixtureFrom(t, "testdata/async.go", "AsyncAfterFunc")
		var parent *FunctionIR
		var timerCall *InstructionIR
		for _, function := range module.Functions {
			for _, block := range function.Blocks {
				for _, instruction := range block.Instructions {
					if instruction.Operation == IROpCall && isTimeAfterFuncCallIR(function, instruction.Call) {
						parent, timerCall = function, instruction
						break
					}
				}
			}
		}
		if parent == nil || timerCall == nil {
			t.Fatal("MIR contains no time.AfterFunc call")
		}
		callback, closure, ok := asyncStaticFunctionArgument(parent, timerCall.Call.Args[1])
		if !ok || closure != nil || callback.Name != "asyncTimerStore" {
			t.Fatalf("MIR timer callback = %s, closure=%p, ok=%t; want direct asyncTimerStore", asyncQualifiedFunction(callback), closure, ok)
		}
	})
}

func TestAsyncTimeCallIdentityUsesExternalFunc(t *testing.T) {
	standardTime, err := importer.Default().Import("time")
	if err != nil {
		t.Fatalf("import time types: %v", err)
	}

	timeType, ok := standardTime.Scope().Lookup("Time").Type().(*types.Named)
	if !ok {
		t.Fatal("time.Time is not a named type")
	}
	unixSelection := types.NewMethodSet(timeType).Lookup(standardTime, "Unix")
	if unixSelection == nil {
		t.Fatal("time.Time.Unix method is missing")
	}
	unix := unixSelection.Obj().(*types.Func)
	unixCall := &ExternalFunc{PkgPath: "time", Name: unix.Name(), Signature: unix.Type().(*types.Signature), Object: unix}
	if reason, rejected := resolveTimeOperationExternal(unixCall); !rejected || !strings.Contains(reason, "wall-clock") {
		t.Fatalf("time.Time.Unix resolution = %q, %t; want a wall-clock rejection", reason, rejected)
	}

	afterFunc, ok := standardTime.Scope().Lookup("AfterFunc").(*types.Func)
	if !ok {
		t.Fatal("time.AfterFunc function is missing")
	}
	afterFuncCall := &ExternalFunc{PkgPath: "time", Name: afterFunc.Name(), Signature: afterFunc.Type().(*types.Signature), Object: afterFunc}
	if !isTimeAfterFuncExternal(afterFuncCall) || !isTimeAfterFuncCallIR(nil, &CallCommonIR{StaticExt: afterFuncCall}) {
		t.Fatal("time.AfterFunc was not recognized from ExternalFunc identity")
	}
	if isTimeAfterFuncExternal(&ExternalFunc{PkgPath: "example.test/other", Name: "AfterFunc"}) {
		t.Fatal("non-time AfterFunc was recognized as time.AfterFunc")
	}
}

func findIRInstruction(t *testing.T, module *ModuleIR, operation IROperation) (*FunctionIR, *InstructionIR) {
	t.Helper()
	for _, function := range module.Functions {
		for _, block := range function.Blocks {
			for _, instruction := range block.Instructions {
				if instruction.Operation == operation {
					return function, instruction
				}
			}
		}
	}
	t.Fatalf("module contains no %v instruction", operation)
	return nil, nil
}

// TestKernel_Async_WorkqueueCallbacks verifies that three separately initialized
// BPF work items execute their callback and publish their own input exactly
// once. The matrix kernels before workqueue support skip this case.
func TestKernel_Async_WorkqueueCallbacks(t *testing.T) {
	subject(t, subjectAsync)
	t.Parallel()
	requireKernelTests(t)
	kernelTypes, err := btf.LoadKernelSpec()
	if err != nil {
		t.Fatalf("load kernel BTF for workqueue kfunc resolution: %v", err)
	}
	kfuncIDs, err := resolveWorkqueueKfuncIDs(kernelTypes)
	if errors.Is(err, btf.ErrNotFound) {
		skipUnsupported(t, "workqueue", "kernel does not expose the BPF workqueue kfuncs: %v", err)
	}
	if err != nil {
		t.Fatalf("resolve BPF workqueue kfuncs from kernel BTF: %v", err)
	}
	t.Logf("kernel workqueue kfunc BTF IDs: init=%d %s=%d start=%d",
		kfuncIDs.init, kfuncIDs.setCallbackName, kfuncIDs.setCallback, kfuncIDs.start)

	spec := workqueueCollectionSpec(kfuncIDs)
	recordCollection(t, spec)
	collection, err := ebpf.NewCollection(spec)
	recordKernelVerifierOutcome(t, err)
	if err != nil {
		t.Fatalf("load BPF workqueue program and map: %s", formatKernelLoadError(err))
	}
	defer collection.Close()

	items := collection.Maps[workqueueMapName]
	inputs := [...]uint32{11, 22, 33}
	for index, input := range inputs {
		value := make([]byte, workqueueValueSize)
		binary.NativeEndian.PutUint32(value[workqueueInputOffset:], input)
		if err := items.Update(int32(index), value, ebpf.UpdateAny); err != nil {
			t.Fatalf("seed work item %d: %v", index, err)
		}
	}

	packet := networkTestRunPacket(nil)
	program := collection.Programs[workqueueTriggerName]
	gotAction, err := kernelProgramRun(t, program, &ebpf.RunOptions{Data: packet})
	if err != nil {
		t.Fatalf("run workqueue trigger: %v", err)
	}
	if gotAction != testTCOK {
		t.Fatalf("trigger action = %d, want TC_ACT_OK (%d)", gotAction, testTCOK)
	}

	deadline := time.Now().Add(workqueueCallbackLimit)
	results := make([][]byte, workqueueItemCount)
	for {
		complete := true
		for index := range results {
			results[index] = make([]byte, workqueueValueSize)
			if err := items.Lookup(int32(index), &results[index]); err != nil {
				t.Fatalf("read work item %d: %v", index, err)
			}
			result := binary.NativeEndian.Uint32(results[index][workqueueResultOffset:])
			count := binary.NativeEndian.Uint32(results[index][workqueueCountOffset:])
			if count != 1 || result != inputs[index] {
				complete = false
			}
		}
		if complete {
			break
		}
		if time.Now().After(deadline) {
			t.Fatalf("callback results after %s = %+v, want one result for each input %v", workqueueCallbackLimit, results, inputs)
		}
		time.Sleep(time.Millisecond)
	}

	for index, result := range results {
		resultValue := binary.NativeEndian.Uint32(result[workqueueResultOffset:])
		count := binary.NativeEndian.Uint32(result[workqueueCountOffset:])
		if resultValue != inputs[index] || count != 1 {
			t.Errorf("work item %d result/count = %d/%d, want %d/1", index, resultValue, count, inputs[index])
		}
	}
}

type asyncKernelCase struct {
	name       string
	packet     []byte
	wantResult map[uint32]uint32
	wantCalls  map[uint32]uint32
}

func TestKernel_Async_WorkqueueLaunches(t *testing.T) {
	subject(t, subjectAsync)
	t.Parallel()
	requireKernelTests(t)
	requireKernelWorkqueueSupport(t)
	tests := []struct {
		entry string
		cases []asyncKernelCase
	}{
		{
			entry: "AsyncDirectNoArgs",
			cases: []asyncKernelCase{{
				name:       "publishes one result",
				packet:     networkTestRunPacket(nil),
				wantResult: map[uint32]uint32{0: 101},
				wantCalls:  map[uint32]uint32{0: 1},
			}},
		},
		{
			entry: "AsyncScalarArgument",
			cases: []asyncKernelCase{
				{
					name:       "preserves zero",
					packet:     asyncPacketWords(0),
					wantResult: map[uint32]uint32{1: 0},
					wantCalls:  map[uint32]uint32{1: 1},
				},
				{
					name:       "preserves mixed bits",
					packet:     asyncPacketWords(0x78563412),
					wantResult: map[uint32]uint32{1: 0x78563412},
					wantCalls:  map[uint32]uint32{1: 1},
				},
				{
					name:       "preserves all data bits",
					packet:     asyncPacketWords(0xffffffff),
					wantResult: map[uint32]uint32{1: 0xffffffff},
					wantCalls:  map[uint32]uint32{1: 1},
				},
			},
		},
		{
			entry: "AsyncHelperLaunch",
			cases: []asyncKernelCase{{
				name:       "forwards the packet value through a helper",
				packet:     asyncPacketWords(0x10293847),
				wantResult: map[uint32]uint32{1: 0x10293847},
				wantCalls:  map[uint32]uint32{1: 1},
			}},
		},
		{
			entry: "AsyncScalarClosure",
			cases: []asyncKernelCase{
				{
					name:       "captures zero",
					packet:     asyncPacketWords(0),
					wantResult: map[uint32]uint32{2: 0},
					wantCalls:  map[uint32]uint32{2: 1},
				},
				{
					name:       "captures mixed bits",
					packet:     asyncPacketWords(0xabcdef01),
					wantResult: map[uint32]uint32{2: 0xabcdef01},
					wantCalls:  map[uint32]uint32{2: 1},
				},
			},
		},
		{
			entry: "AsyncDistinctCallSites",
			cases: []asyncKernelCase{{
				name:       "publishes the complete result set",
				packet:     networkTestRunPacket(nil),
				wantResult: map[uint32]uint32{3: 11, 4: 22, 5: 33},
				wantCalls:  map[uint32]uint32{3: 1, 4: 1, 5: 1},
			}},
		},
	}
	for _, test := range tests {
		t.Run(test.entry, func(t *testing.T) {
			collection, err := kernelTestCollection(t, "internal/testdata/async.go", test.entry, ebpf.XDP)
			if err != nil {
				t.Fatalf("load %s: %s", test.entry, formatKernelLoadError(err))
			}
			program := collection.Programs[test.entry]
			for _, testCase := range test.cases {
				t.Run(testCase.name, func(t *testing.T) {
					runAsyncKernelCase(t, collection, program, testCase, testXDPPass)
				})
			}
		})
	}
}

func TestKernel_Async_Timers(t *testing.T) {
	subject(t, subjectAsync)
	t.Parallel()
	requireKernelTests(t)
	tests := []struct {
		entry       string
		wantResults map[uint32]uint32
		wantCalls   map[uint32]uint32
	}{
		{
			entry:       "AsyncAfterFunc",
			wantResults: map[uint32]uint32{10: 73},
			wantCalls:   map[uint32]uint32{10: 1},
		},
		{
			entry:       "AsyncAfterFuncDistinctSites",
			wantResults: map[uint32]uint32{10: 73, 11: 83, 12: 93},
			wantCalls:   map[uint32]uint32{10: 1, 11: 1, 12: 1},
		},
	}
	for _, test := range tests {
		t.Run(test.entry, func(t *testing.T) {
			collection, err := kernelTestCollection(t, "internal/testdata/async.go", test.entry, ebpf.XDP)
			if err != nil {
				t.Fatalf("load %s: %s", test.entry, formatKernelLoadError(err))
			}
			runAsyncKernelCase(t, collection, collection.Programs[test.entry], asyncKernelCase{
				name:       "timer callback publishes the exact record once",
				packet:     networkTestRunPacket(nil),
				wantResult: test.wantResults,
				wantCalls:  test.wantCalls,
			}, testXDPPass)
		})
	}
}

func TestKernel_Async_TimerAdmissionFailure(t *testing.T) {
	subject(t, subjectAsync)
	t.Parallel()
	requireKernelTests(t)
	for _, test := range []struct {
		name  string
		setup func(*testing.T, *ebpf.Map)
	}{
		{
			name: "no free timer slot",
			setup: func(t *testing.T, timerMap *ebpf.Map) {
				setAsyncWorkItemPoolBusy(t, timerMap)
			},
		},
		{
			name: "start on an uninitialized timer",
			setup: func(t *testing.T, timerMap *ebpf.Map) {
				value := make([]byte, timerMap.ValueSize())
				binary.NativeEndian.PutUint32(value[asyncStateOffset:], asyncStateIdle)
				if err := timerMap.Update(uint32(0), value, ebpf.UpdateAny); err != nil {
					t.Fatalf("seed idle uninitialized timer: %v", err)
				}
			},
		},
	} {
		t.Run(test.name, func(t *testing.T) {
			collection, err := kernelTestCollection(t, "internal/testdata/async.go", "AsyncAfterFunc", ebpf.XDP)
			if err != nil {
				t.Fatalf("load AsyncAfterFunc: %s", formatKernelLoadError(err))
			}
			resetAsyncObservations(t, collection)
			timerMap := generatedWorkItemMap(t, collection)
			test.setup(t, timerMap)
			action, err := kernelProgramRun(t, collection.Programs["AsyncAfterFunc"], &ebpf.RunOptions{Data: networkTestRunPacket(nil)})
			if err != nil {
				t.Fatalf("run timer admission failure case: %v", err)
			}
			if action != testXDPDrop {
				t.Fatalf("timer admission failure action = %d, want XDP_DROP (%d)", action, testXDPDrop)
			}
			waitForAsyncObservations(t, collection, test.name, nil, nil)
			if test.name == "no free timer slot" {
				if got := readAsyncWorkItemStates(t, timerMap); !slices.Equal(got, repeatedAsyncState(asyncStateBusy)) {
					t.Fatalf("timer states after pool exhaustion = %v, want all busy", got)
				}
			} else {
				states := readAsyncWorkItemStates(t, timerMap)
				if states[0] != asyncStateIdle || !slices.Equal(states[1:], repeatedAsyncState(asyncStateUninitialized)[:asyncWorkItemCount-1]) {
					t.Fatalf("timer states after start failure = %v, want reserved slot released and remaining slots uninitialized", states)
				}
			}
		})
	}
}

func runAsyncKernelCase(t *testing.T, collection *ebpf.Collection, program *ebpf.Program, testCase asyncKernelCase, wantAction uint32) {
	t.Helper()
	resetAsyncObservations(t, collection)
	action, err := kernelProgramRun(t, program, &ebpf.RunOptions{Data: testCase.packet})
	if err != nil {
		t.Fatalf("run with packet % x: %v", testCase.packet, err)
	}
	if action != wantAction {
		t.Fatalf("action for packet % x = %d, want %d", testCase.packet, action, wantAction)
	}
	caseDescription := fmt.Sprintf("%s packet % x", testCase.name, testCase.packet)
	waitForAsyncObservations(t, collection, caseDescription, testCase.wantResult, testCase.wantCalls)
	waitForAsyncWorkItemPoolsIdle(t, collection)
}

func formatKernelLoadError(err error) string {
	var verifierError *ebpf.VerifierError
	if errors.As(err, &verifierError) {
		return fmt.Sprintf("%v\n%s", err, strings.Join(verifierError.Log, "\n"))
	}
	return fmt.Sprintf("%+v", err)
}

func TestKernel_Async_WorkqueueTC(t *testing.T) {
	subject(t, subjectAsync)
	t.Parallel()
	requireKernelTests(t)
	requireKernelWorkqueueSupport(t)
	collection, err := kernelTestCollection(t, "internal/testdata/async.go", "AsyncTCNoArgs", ebpf.SchedCLS)
	if err != nil {
		t.Fatalf("load internal/testdata/async.go:AsyncTCNoArgs: %s", formatKernelLoadError(err))
	}
	resetAsyncObservations(t, collection)
	packet := networkTestRunPacket(nil)
	action, err := kernelProgramRun(t, collection.Programs["AsyncTCNoArgs"], &ebpf.RunOptions{Data: packet})
	if err != nil {
		t.Fatalf("run TC entry with packet % x: %v", packet, err)
	}
	if action != testTCOK {
		t.Fatalf("TC action with packet % x = %d, want TC_ACT_OK (%d)", packet, action, testTCOK)
	}
	waitForAsyncObservations(t, collection, fmt.Sprintf("TC packet % x", packet), map[uint32]uint32{0: 101}, map[uint32]uint32{0: 1})
	waitForAsyncWorkItemPoolsIdle(t, collection)
}

func TestKernel_Async_WorkqueueConcurrentTriggers(t *testing.T) {
	subject(t, subjectAsync)
	t.Parallel()
	requireKernelTests(t)
	requireKernelWorkqueueSupport(t)
	collection, err := kernelTestCollection(t, "internal/testdata/async.go", "AsyncConcurrentEvents", ebpf.XDP)
	if err != nil {
		t.Fatalf("load internal/testdata/async.go:AsyncConcurrentEvents: %s", formatKernelLoadError(err))
	}
	program := collection.Programs["AsyncConcurrentEvents"]
	resetAsyncObservations(t, collection)
	const launchCount = asyncWorkItemCount
	var wait sync.WaitGroup
	runErrors := make(chan error, launchCount)
	start := make(chan struct{})
	wait.Add(launchCount)
	for index := range launchCount {
		index := uint32(index)
		value := 0x1000 + index*17
		go func() {
			defer wait.Done()
			<-start
			packet := asyncPacketWords(index, value)
			result, err := program.Run(&ebpf.RunOptions{Data: packet})
			if err != nil {
				runErrors <- WrapError(fmt.Sprintf("run event for key %d value %#x", index, value), err)
				return
			}
			if result != testXDPPass {
				runErrors <- FormatError("event key %d value %#x action = %d, want XDP_PASS (%d)", index, value, result, testXDPPass)
			}
		}()
	}
	close(start)
	wait.Wait()
	close(runErrors)
	for err := range runErrors {
		t.Error(err)
	}
	want := make(map[uint32]uint32, launchCount)
	for index := range launchCount {
		key := uint32(index)
		want[key] = 0x1000 + key*17
	}
	wantCalls := make(map[uint32]uint32, launchCount)
	for index := range launchCount {
		wantCalls[uint32(index)] = 1
	}
	waitForAsyncObservations(t, collection, fmt.Sprintf("concurrent packets with expected values %#v", want), want, wantCalls)
	waitForAsyncWorkItemPoolsIdle(t, collection)
}

func TestKernel_Async_WorkqueueRepeatedScheduling(t *testing.T) {
	subject(t, subjectAsync)
	t.Parallel()
	requireKernelTests(t)
	requireKernelWorkqueueSupport(t)
	collection, err := kernelTestCollection(t, "internal/testdata/async.go", "AsyncRepeatedScheduling", ebpf.XDP)
	if err != nil {
		t.Fatalf("load internal/testdata/async.go:AsyncRepeatedScheduling: %s", formatKernelLoadError(err))
	}
	program := collection.Programs["AsyncRepeatedScheduling"]
	resetAsyncObservations(t, collection)
	for expected := uint32(1); expected <= 20; expected++ {
		result, err := kernelProgramRun(t, program, &ebpf.RunOptions{Data: networkTestRunPacket(nil)})
		if err != nil {
			t.Fatalf("run scheduling attempt %d: %v", expected, err)
		}
		if result != testXDPPass {
			t.Fatalf("scheduling attempt %d for index 7 returned %d, want XDP_PASS (%d); work-item states: %v", expected, result, testXDPPass, readAsyncWorkItemStates(t, generatedWorkItemMap(t, collection)))
		}
		want := map[uint32]uint32{7: expected}
		waitForAsyncObservations(t, collection, fmt.Sprintf("sequential launch %d for key 7", expected), want, want)
		workMap := generatedWorkItemMap(t, collection)
		waitForAsyncWorkItemPoolIdle(t, workMap)
	}
}

func TestKernel_Async_WorkqueueELF(t *testing.T) {
	subject(t, subjectAsync)
	t.Parallel()
	requireKernelTests(t)
	requireKernelWorkqueueSupport(t)
	artifact := kernelProgramArtifact{
		source: "internal/testdata/async.go",
		entry:  "AsyncScalarClosure",
		kind:   ebpf.XDP,
	}
	object, err := kernelTestObject(t, artifact, &Options{License: "GPL"})
	if err != nil {
		t.Fatalf("compile async ELF object: %v", err)
	}
	spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("parse async ELF object: %v", err)
	}
	collection, err := ebpf.NewCollection(spec)
	recordKernelVerifierOutcome(t, err)
	if err != nil {
		t.Fatalf("load async ELF object on kernel: %s", formatKernelLoadError(err))
	}
	closed := false
	t.Cleanup(func() {
		if !closed {
			collection.Close()
		}
	})
	runAsyncKernelCase(t, collection, collection.Programs["AsyncScalarClosure"], asyncKernelCase{
		name:       "ELF closure capture",
		packet:     asyncPacketWords(0x76543210),
		wantResult: map[uint32]uint32{2: 0x76543210},
		wantCalls:  map[uint32]uint32{2: 1},
	}, testXDPPass)
	collection.Close()
	closed = true
}

func TestKernel_Async_WorkqueueOccupiedPool(t *testing.T) {
	subject(t, subjectAsync)
	t.Parallel()
	requireKernelTests(t)
	requireKernelWorkqueueSupport(t)
	for _, test := range []struct {
		entry      string
		program    ebpf.ProgramType
		packet     []byte
		wantAction uint32
	}{
		{entry: "AsyncScalarArgument", program: ebpf.XDP, packet: asyncPacketWords(0xfeed), wantAction: testXDPDrop},
		{entry: "AsyncTCNoArgs", program: ebpf.SchedCLS, packet: networkTestRunPacket(nil), wantAction: testTCShot},
	} {
		t.Run(test.entry, func(t *testing.T) {
			collection, err := kernelTestCollection(t, "internal/testdata/async.go", test.entry, test.program)
			if err != nil {
				t.Fatalf("load %s: %s", test.entry, formatKernelLoadError(err))
			}
			resetAsyncObservations(t, collection)
			workMaps := generatedWorkItemMaps(t, collection)
			if len(workMaps) != 1 {
				t.Fatalf("generated work maps = %d, want 1 for %s", len(workMaps), test.entry)
			}
			setAsyncWorkItemPoolBusy(t, workMaps[0])
			action, err := kernelProgramRun(t, collection.Programs[test.entry], &ebpf.RunOptions{Data: test.packet})
			if err != nil {
				t.Fatalf("run %s with packet % x: %v", test.entry, test.packet, err)
			}
			if action != test.wantAction {
				t.Fatalf("%s action with all slots busy = %d, want %d", test.entry, action, test.wantAction)
			}
			waitForAsyncObservations(t, collection, fmt.Sprintf("%s packet % x with all slots busy", test.entry, test.packet), nil, nil)
			if got := readAsyncWorkItemStates(t, workMaps[0]); !slices.Equal(got, repeatedAsyncState(asyncStateBusy)) {
				t.Fatalf("work item states after rejected launch = %v, want all busy", got)
			}
		})
	}
}

func TestKernel_Async_WorkqueueStartFailure(t *testing.T) {
	subject(t, subjectAsync)
	t.Parallel()
	requireKernelTests(t)
	requireKernelWorkqueueSupport(t)
	collection, err := kernelTestCollection(t, "internal/testdata/async.go", "AsyncScalarArgument", ebpf.XDP)
	if err != nil {
		t.Fatalf("load internal/testdata/async.go:AsyncScalarArgument: %s", formatKernelLoadError(err))
	}
	workMap := generatedWorkItemMap(t, collection)
	resetAsyncObservations(t, collection)
	value := make([]byte, workMap.ValueSize())
	binary.NativeEndian.PutUint32(value[asyncStateOffset:], asyncStateIdle)
	if err := workMap.Update(uint32(0), value, ebpf.UpdateAny); err != nil {
		t.Fatalf("seed uninitialized work item: %v", err)
	}
	packet := asyncPacketWords(0xfeed)
	action, err := kernelProgramRun(t, collection.Programs["AsyncScalarArgument"], &ebpf.RunOptions{Data: packet})
	if err != nil {
		t.Fatalf("run entry with packet % x and an uninitialized idle work item: %v", packet, err)
	}
	if action != testXDPDrop {
		t.Fatalf("entry action after bpf_wq_start failure = %d, want XDP_DROP (%d)", action, testXDPDrop)
	}
	states := readAsyncWorkItemStates(t, workMap)
	if states[0] != asyncStateIdle {
		t.Fatalf("failed work item state = %d, want idle (%d)", states[0], asyncStateIdle)
	}
	waitForAsyncObservations(t, collection, fmt.Sprintf("start-failure packet % x", packet), nil, nil)
	waitForAsyncWorkItemPoolIdle(t, workMap)
}

func TestKernel_Async_WorkqueuePartialAdmission(t *testing.T) {
	subject(t, subjectAsync)
	t.Parallel()
	requireKernelTests(t)
	requireKernelWorkqueueSupport(t)
	collection, err := kernelTestCollection(t, "internal/testdata/async.go", "AsyncEarlierSubmissionSurvivesLaterFailure", ebpf.XDP)
	if err != nil {
		t.Fatalf("load partial-admission entry: %s", formatKernelLoadError(err))
	}
	resetAsyncObservations(t, collection)
	workMaps := generatedWorkItemMaps(t, collection)
	if len(workMaps) != 2 {
		t.Fatalf("generated work maps = %d, want one for each launch site", len(workMaps))
	}
	setAsyncWorkItemPoolBusy(t, workMaps[1])
	packet := networkTestRunPacket(nil)
	action, err := kernelProgramRun(t, collection.Programs["AsyncEarlierSubmissionSurvivesLaterFailure"], &ebpf.RunOptions{Data: packet})
	if err != nil {
		t.Fatalf("run partial-admission entry with packet % x: %v", packet, err)
	}
	if action != testXDPDrop {
		t.Fatalf("action after second launch site found a busy pool = %d, want XDP_DROP (%d)", action, testXDPDrop)
	}
	waitForAsyncObservations(t, collection, fmt.Sprintf("partial-admission packet % x", packet), map[uint32]uint32{8: 41}, map[uint32]uint32{8: 1})
	waitForAsyncWorkItemPoolIdle(t, workMaps[0])
	if got := readAsyncWorkItemStates(t, workMaps[1]); !slices.Equal(got, repeatedAsyncState(asyncStateBusy)) {
		t.Fatalf("second launch site's states = %v, want all busy", got)
	}
}

func generatedWorkItemMap(t *testing.T, collection *ebpf.Collection) *ebpf.Map {
	t.Helper()
	workMaps := generatedWorkItemMaps(t, collection)
	if len(workMaps) != 1 {
		t.Fatalf("generated work maps = %d, want 1", len(workMaps))
	}
	return workMaps[0]
}

func generatedWorkItemMaps(t *testing.T, collection *ebpf.Collection) []*ebpf.Map {
	t.Helper()
	names := make([]string, 0, len(collection.Maps))
	for name := range collection.Maps {
		if strings.HasPrefix(name, asyncMapNamePrefix) {
			names = append(names, name)
		}
	}
	sort.Strings(names)
	if len(names) == 0 {
		t.Fatalf("collection maps %v contain no generated work map", collection.Maps)
	}
	workMaps := make([]*ebpf.Map, 0, len(names))
	for _, name := range names {
		workMaps = append(workMaps, collection.Maps[name])
	}
	return workMaps
}

// setAsyncWorkItemPoolBusy injects allocator state for deterministic failure tests.
// It does not model callbacks that are active in the kernel workqueue.
func setAsyncWorkItemPoolBusy(t *testing.T, workMap *ebpf.Map) {
	t.Helper()
	for key := range asyncWorkItemCount {
		value := make([]byte, workMap.ValueSize())
		binary.NativeEndian.PutUint32(value[asyncStateOffset:], asyncStateBusy)
		if err := workMap.Update(uint32(key), value, ebpf.UpdateAny); err != nil {
			t.Fatalf("set generated work item %d busy: %v", key, err)
		}
	}
}

func repeatedAsyncState(state uint32) []uint32 {
	states := make([]uint32, asyncWorkItemCount)
	for index := range states {
		states[index] = state
	}
	return states
}

func waitForAsyncWorkItemPoolIdle(t *testing.T, workMap *ebpf.Map) {
	t.Helper()
	deadline := time.Now().Add(workqueueCallbackLimit)
	for {
		idle := true
		for _, state := range readAsyncWorkItemStates(t, workMap) {
			if state != asyncStateUninitialized && state != asyncStateIdle {
				idle = false
			}
		}
		if idle {
			return
		}
		if time.Now().After(deadline) {
			t.Fatalf("generated work item pool did not become idle after callback completion; states: %v", readAsyncWorkItemStates(t, workMap))
		}
		time.Sleep(time.Millisecond)
	}
}

func waitForAsyncWorkItemPoolsIdle(t *testing.T, collection *ebpf.Collection) {
	t.Helper()
	for _, workMap := range generatedWorkItemMaps(t, collection) {
		waitForAsyncWorkItemPoolIdle(t, workMap)
	}
}

func readAsyncWorkItemStates(t *testing.T, workMap *ebpf.Map) []uint32 {
	t.Helper()
	states := make([]uint32, asyncWorkItemCount)
	for key := range asyncWorkItemCount {
		value := make([]byte, workMap.ValueSize())
		if err := workMap.Lookup(uint32(key), &value); err != nil {
			t.Fatalf("read generated work item %d: %v", key, err)
		}
		states[key] = binary.NativeEndian.Uint32(value[asyncStateOffset:])
	}
	return states
}

func requireKernelWorkqueueSupport(t *testing.T) {
	t.Helper()
	kernelTypes, err := btf.LoadKernelSpec()
	if err != nil {
		t.Fatalf("load kernel BTF for workqueue kfunc resolution: %v", err)
	}
	if _, err := resolveAsyncKfuncIDs(kernelTypes); err != nil {
		if errors.Is(err, btf.ErrNotFound) {
			skipUnsupported(t, "workqueue", "kernel does not expose the required BPF workqueue kfuncs: %v", err)
		}
		t.Fatalf("resolve BPF workqueue kfuncs: %v", err)
	}
}

func asyncPacketWords(words ...uint32) []byte {
	packet := make([]byte, 14+4*len(words))
	for index, word := range words {
		binary.LittleEndian.PutUint32(packet[14+4*index:], word)
	}
	return packet
}

const asyncUnwrittenResult uint32 = 0xdeadbeef

func resetAsyncObservations(t *testing.T, collection *ebpf.Collection) {
	t.Helper()
	resultMap := collection.Maps["AsyncResults"]
	countMap := collection.Maps["AsyncCalls"]
	if resultMap == nil || countMap == nil {
		t.Fatalf("async output maps are missing: results=%v call-counts=%v", resultMap, countMap)
	}
	for index := range asyncWorkItemCount {
		key := uint32(index)
		if err := resultMap.Update(key, asyncUnwrittenResult, ebpf.UpdateAny); err != nil {
			t.Fatalf("seed async result %d: %v", key, err)
		}
		if err := countMap.Update(key, uint32(0), ebpf.UpdateAny); err != nil {
			t.Fatalf("reset callback count %d: %v", key, err)
		}
	}
}

func waitForAsyncObservations(t *testing.T, collection *ebpf.Collection, caseDescription string, wantResults, wantCalls map[uint32]uint32) {
	t.Helper()
	resultMap := collection.Maps["AsyncResults"]
	countMap := collection.Maps["AsyncCalls"]
	if resultMap == nil || countMap == nil {
		t.Fatalf("async output maps are missing for %s: results=%v call-counts=%v", caseDescription, resultMap, countMap)
	}
	wantResultSnapshot := asyncObservationSnapshot(t, wantResults, asyncUnwrittenResult)
	wantCallSnapshot := asyncObservationSnapshot(t, wantCalls, 0)
	deadline := time.Now().Add(workqueueCallbackLimit)
	for {
		gotResults := readAsyncObservationMap(t, resultMap, caseDescription+" result")
		gotCalls := readAsyncObservationMap(t, countMap, caseDescription+" callback count")
		if slices.Equal(gotResults, wantResultSnapshot) && slices.Equal(gotCalls, wantCallSnapshot) {
			return
		}
		if time.Now().After(deadline) {
			t.Fatalf("async observations for %s = results %#v, callback counts %#v; want results %#v, callback counts %#v", caseDescription, gotResults, gotCalls, wantResultSnapshot, wantCallSnapshot)
		}
		time.Sleep(time.Millisecond)
	}
}

func asyncObservationSnapshot(t *testing.T, values map[uint32]uint32, defaultValue uint32) []uint32 {
	t.Helper()
	snapshot := make([]uint32, asyncWorkItemCount)
	for index := range snapshot {
		snapshot[index] = defaultValue
	}
	for index, value := range values {
		if index >= asyncWorkItemCount {
			t.Fatalf("async observation index %d exceeds the result array", index)
		}
		snapshot[index] = value
	}
	return snapshot
}

func readAsyncObservationMap(t *testing.T, observationMap *ebpf.Map, label string) []uint32 {
	t.Helper()
	values := make([]uint32, asyncWorkItemCount)
	for index := range values {
		if err := observationMap.Lookup(uint32(index), &values[index]); err != nil {
			t.Fatalf("read async %s at index %d: %v", label, index, err)
		}
	}
	return values
}

type workqueueKfuncIDs struct {
	init            btf.TypeID
	setCallback     btf.TypeID
	setCallbackName string
	start           btf.TypeID
}

func resolveWorkqueueKfuncIDs(kernelTypes *btf.Spec) (workqueueKfuncIDs, error) {
	lookup := func(name string) (btf.TypeID, error) {
		var function *btf.Func
		if err := kernelTypes.TypeByName(name, &function); err != nil {
			return 0, WrapError(fmt.Sprintf("look up %s", name), err)
		}
		return kernelTypes.TypeID(function)
	}

	initID, err := lookup("bpf_wq_init")
	if err != nil {
		return workqueueKfuncIDs{}, err
	}
	setCallbackName := "bpf_wq_set_callback"
	setCallbackID, err := lookup(setCallbackName)
	if errors.Is(err, btf.ErrNotFound) {
		// Kernels before v7.0 expose the implementation kfunc directly. The
		// public wrapper was added later; both have the same three explicit
		// arguments because the implementation's program argument is implicit.
		setCallbackName = "bpf_wq_set_callback_impl"
		setCallbackID, err = lookup(setCallbackName)
	}
	if err != nil {
		return workqueueKfuncIDs{}, err
	}
	startID, err := lookup("bpf_wq_start")
	if err != nil {
		return workqueueKfuncIDs{}, err
	}
	return workqueueKfuncIDs{
		init:            initID,
		setCallback:     setCallbackID,
		setCallbackName: setCallbackName,
		start:           startID,
	}, nil
}

func workqueueCollectionSpec(kfuncIDs workqueueKfuncIDs) *ebpf.CollectionSpec {
	uint32Type := &btf.Int{Name: "unsigned int", Size: 4, Encoding: btf.Unsigned}
	int32Type := &btf.Int{Name: "int", Size: 4, Encoding: btf.Signed}
	uint64Type := &btf.Int{Name: "unsigned long long", Size: 8, Encoding: btf.Unsigned}
	workqueueType := &btf.Struct{
		Name: "bpf_wq",
		Size: 16,
		Members: []btf.Member{{
			Name:   "__opaque",
			Type:   &btf.Array{Index: int32Type, Type: uint64Type, Nelems: 2},
			Offset: 0,
		}},
	}
	valueType := &btf.Struct{
		Name: "workqueue_test_value",
		Size: workqueueValueSize,
		Members: []btf.Member{
			{Name: "work", Type: workqueueType, Offset: 0},
			{Name: "input", Type: uint32Type, Offset: btf.Bits(workqueueInputOffset * 8)},
			{Name: "result", Type: uint32Type, Offset: btf.Bits(workqueueResultOffset * 8)},
			{Name: "count", Type: uint32Type, Offset: btf.Bits(workqueueCountOffset * 8)},
		},
	}
	workItems := &ebpf.MapSpec{
		Name:       workqueueMapName,
		Type:       ebpf.Array,
		KeySize:    4,
		ValueSize:  workqueueValueSize,
		MaxEntries: workqueueItemCount,
		Key:        int32Type,
		Value:      valueType,
	}
	trigger := &ebpf.ProgramSpec{
		Name:         "wq_trigger",
		Type:         ebpf.SchedCLS,
		SectionName:  "tc",
		License:      "GPL",
		Instructions: workqueueInstructions(kfuncIDs),
	}
	return &ebpf.CollectionSpec{
		Maps:     map[string]*ebpf.MapSpec{workqueueMapName: workItems},
		Programs: map[string]*ebpf.ProgramSpec{workqueueTriggerName: trigger},
	}
}

func workqueueInstructions(kfuncIDs workqueueKfuncIDs) asm.Instructions {
	var instructions asm.Instructions
	for index := range workqueueItemCount {
		instructions = append(instructions,
			asm.StoreImm(asm.RFP, -4, int64(index), asm.Word),
			asm.LoadMapPtr(asm.R1, 0).WithReference(workqueueMapName),
			asm.Mov.Reg(asm.R2, asm.RFP),
			asm.Add.Imm(asm.R2, -4),
			asm.FnMapLookupElem.Call(),
			asm.JEq.Imm(asm.R0, 0, "workqueue_setup_failed"),
			asm.Mov.Reg(asm.R6, asm.R0),
			asm.Mov.Reg(asm.R1, asm.R6),
			asm.LoadMapPtr(asm.R2, 0).WithReference(workqueueMapName),
			asm.Mov.Imm(asm.R3, 0),
			workqueueKfuncCall(kfuncIDs.init),
			asm.JNE.Imm(asm.R0, 0, "workqueue_setup_failed"),
			asm.Mov.Reg(asm.R1, asm.R6),
		)

		callback := asm.LoadImm(asm.R2, -1, asm.DWord).WithReference(workqueueCallbackName)
		callback.Src = asm.PseudoFunc
		instructions = append(instructions,
			callback,
			asm.Mov.Imm(asm.R3, 0),
			workqueueKfuncCall(kfuncIDs.setCallback),
			asm.JNE.Imm(asm.R0, 0, "workqueue_setup_failed"),
			asm.Mov.Reg(asm.R1, asm.R6),
			asm.Mov.Imm(asm.R2, 0),
			workqueueKfuncCall(kfuncIDs.start),
			asm.JNE.Imm(asm.R0, 0, "workqueue_setup_failed"),
		)
	}

	instructions[0] = instructions[0].WithSymbol(workqueueTriggerName)
	instructions[0] = btf.WithFuncMetadata(instructions[0], workqueueEntryBTF())
	instructions = append(instructions, asm.Mov.Imm(asm.R0, testTCOK), asm.Return())

	failed := asm.Mov.Imm(asm.R0, testTCShot).WithSymbol("workqueue_setup_failed")
	instructions = append(instructions, failed, asm.Return())

	callback := asm.LoadMem(asm.R4, asm.R3, workqueueInputOffset, asm.Word).WithSymbol(workqueueCallbackName)
	callback = btf.WithFuncMetadata(callback, workqueueCallbackBTF())
	instructions = append(instructions,
		callback,
		asm.StoreMem(asm.R3, workqueueResultOffset, asm.R4, asm.Word),
		asm.LoadMem(asm.R4, asm.R3, workqueueCountOffset, asm.Word),
		asm.Add.Imm(asm.R4, 1),
		asm.StoreMem(asm.R3, workqueueCountOffset, asm.R4, asm.Word),
		asm.Mov.Imm(asm.R0, 0),
		asm.Return(),
	)
	return instructions
}

func workqueueKfuncCall(id btf.TypeID) asm.Instruction {
	return asm.Instruction{
		OpCode:   asm.OpCode(asm.JumpClass).SetJumpOp(asm.Call),
		Src:      asm.PseudoKfuncCall,
		Constant: int64(id),
	}
}

func workqueueEntryBTF() *btf.Func {
	return &btf.Func{
		Name:    workqueueTriggerName,
		Linkage: btf.GlobalFunc,
		Type: &btf.FuncProto{
			Return: &btf.Int{Name: "int", Size: 4, Encoding: btf.Signed},
			Params: []btf.FuncParam{{Name: "ctx", Type: &btf.Pointer{Target: &btf.Void{}}}},
		},
	}
}

func workqueueCallbackBTF() *btf.Func {
	intType := &btf.Int{Name: "int", Size: 4, Encoding: btf.Signed}
	voidPointer := &btf.Pointer{Target: &btf.Void{}}
	return &btf.Func{
		Name:    workqueueCallbackName,
		Linkage: btf.StaticFunc,
		Type: &btf.FuncProto{
			Return: intType,
			Params: []btf.FuncParam{
				{Name: "map", Type: voidPointer},
				{Name: "key", Type: &btf.Pointer{Target: intType}},
				{Name: "value", Type: voidPointer},
			},
		},
	}
}

func TestNestedWorkqueueCallbackRejectsUnreportableAdmissionFailure(t *testing.T) {
	object, err := testCompileObject("testdata/async.go", "AsyncNestedCallback", ebpf.XDP, &Options{License: "GPL", EnableBTF: true})
	if err == nil || !strings.Contains(err.Error(), "an asynchronous callback cannot launch further asynchronous work because it has no packet entry to report admission failure") {
		t.Fatalf("CompileObject() error = %v, want the source-located nested-callback admission rejection", err)
	}
	if object != nil {
		t.Fatalf("CompileObject() returned %d bytes despite the nested-callback rejection", len(object))
	}
}

func TestAsyncCompareAndSwapInstructionEncoding(t *testing.T) {
	var encoded bytes.Buffer
	if _, err := asyncCompareAndSwapInstruction(asm.R1, asm.R2, asm.Word, 0).Marshal(&encoded, binary.LittleEndian); err != nil {
		t.Fatalf("marshal compare-and-swap instruction: %v", err)
	}
	got := binary.LittleEndian.Uint32(encoded.Bytes()[4:])
	want := uint32(asm.CmpXchg >> 8)
	if got != want {
		t.Fatalf("atomic immediate = %#x, want BPF_CMPXCHG %#x", got, want)
	}
}

func TestCompileAsyncWorkqueuePrograms(t *testing.T) {
	requireAsyncWorkqueueKernel(t)
	for _, test := range []struct {
		entry       string
		launchSites int
	}{
		{entry: "AsyncDirectNoArgs", launchSites: 1},
		{entry: "AsyncScalarArgument", launchSites: 1},
		{entry: "AsyncHelperLaunch", launchSites: 1},
		{entry: "AsyncScalarClosure", launchSites: 1},
		{entry: "AsyncDistinctCallSites", launchSites: 3},
		{entry: "AsyncEarlierSubmissionSurvivesLaterFailure", launchSites: 2},
		{entry: "AsyncConcurrentEvents", launchSites: 1},
		{entry: "AsyncRepeatedScheduling", launchSites: 1},
	} {
		t.Run(test.entry, func(t *testing.T) {
			collection, err := testCompileCollection("testdata/async.go", test.entry, ebpf.XDP)
			if err != nil {
				t.Fatalf("CompileCollection() error = %v", err)
			}
			if len(collection.Programs) != 1 || collection.Programs[test.entry] == nil {
				t.Fatalf("programs = %#v, want only %q", collection.Programs, test.entry)
			}
			program := collection.Programs[test.entry]
			wantMaps := 2 + test.launchSites
			if len(collection.Maps) != wantMaps {
				t.Fatalf("map count = %d, want result, callback-count, and %d work-item maps: %v", len(collection.Maps), test.launchSites, collection.Maps)
			}
			var workqueueCalls, callbackReferences int
			for _, instruction := range program.Instructions {
				if instruction.Src == asm.PseudoKfuncCall {
					workqueueCalls++
				}
				if instruction.IsFunctionReference() && instruction.Src == asm.PseudoFunc {
					callbackReferences++
				}
			}
			if workqueueCalls == 0 || callbackReferences == 0 {
				t.Fatalf("program has %d workqueue calls and %d callback references", workqueueCalls, callbackReferences)
			}
		})
	}
}

func TestCompileAsyncTCProgram(t *testing.T) {
	requireAsyncWorkqueueKernel(t)
	collection, err := testCompileCollection("testdata/async.go", "AsyncTCNoArgs", ebpf.SchedCLS)
	if err != nil {
		t.Fatalf("CompileCollection() error = %v", err)
	}
	if collection.Programs["AsyncTCNoArgs"] == nil || len(collection.Maps) != 3 {
		t.Fatalf("TC program/maps = %v/%v", collection.Programs, collection.Maps)
	}
}

func TestCompileAsyncELFObject(t *testing.T) {
	object, err := testCompileObject("testdata/async.go", "AsyncScalarClosure", ebpf.XDP, &Options{
		License:   "GPL",
		EnableBTF: true,
	})
	if err != nil {
		t.Fatalf("CompileObject() error = %v", err)
	}
	collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("parse async object through Cilium: %v", err)
	}
	if collection.Programs["AsyncScalarClosure"] == nil || len(collection.Maps) != 3 {
		t.Fatalf("object has program/maps %v/%v", collection.Programs, collection.Maps)
	}
	program := collection.Programs["AsyncScalarClosure"]
	kfuncs := make(map[string]bool)
	callbackReference := false
	for _, instruction := range program.Instructions {
		if instruction.IsKfuncCall() {
			kfuncs[instruction.Reference()] = true
		}
		callbackReference = callbackReference || instruction.Src == asm.PseudoFunc && instruction.Reference() == "ruraq_async_cb_0000"
	}
	for _, name := range []string{bpfWQInitKfunc, bpfWQSetCallbackKfunc, bpfWQStartKfunc} {
		if !kfuncs[name] {
			t.Errorf("object has no relocated call to %s: %v", name, kfuncs)
		}
	}
	if !callbackReference {
		t.Fatal("object has no relocated callback function reference")
	}
}

func TestWorkqueueELFCallbackABISelection(t *testing.T) {
	var implementation *btf.Func
	for _, function := range workqueueKfuncMetadata() {
		if function.Name == bpfWQSetCallbackImpl {
			implementation = function
		}
	}
	if implementation == nil {
		t.Fatal("legacy callback is missing BTF metadata")
	}
	builder, err := btf.NewBuilder([]btf.Type{implementation}, nil)
	if err != nil {
		t.Fatal(err)
	}
	data, err := builder.Marshal(nil, nil)
	if err != nil {
		t.Fatal(err)
	}
	reference, err := btf.LoadSpecFromReader(bytes.NewReader(data))
	if err != nil {
		t.Fatal(err)
	}
	for _, test := range []struct {
		name      string
		reference *btf.Spec
		want      string
	}{
		{name: "portable default", want: bpfWQSetCallbackKfunc},
		{name: "reference BTF", reference: reference, want: bpfWQSetCallbackImpl},
	} {
		t.Run(test.name, func(t *testing.T) {
			program := &ebpf.ProgramSpec{Type: ebpf.XDP, Instructions: asm.Instructions{kfuncCall(bpfWQSetCallbackKfunc)}}
			if err := resolveAsyncKfuncObjectReferences(program, test.reference); err != nil {
				t.Fatal(err)
			}
			instruction := program.Instructions[0]
			if instruction.Reference() != test.want || instruction.Constant != -1 {
				t.Fatalf("callback call = %v, want symbolic kfunc reference %q", instruction, test.want)
			}
		})
	}
}

func TestCompileAsyncAfterFuncELFObject(t *testing.T) {
	object, err := testCompileObject("testdata/async.go", "AsyncAfterFunc", ebpf.XDP, &Options{
		License:   "GPL",
		EnableBTF: true,
	})
	if err != nil {
		t.Fatalf("CompileObject() error = %v", err)
	}
	collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("parse timer object through Cilium: %v", err)
	}
	if collection.Programs["AsyncAfterFunc"] == nil || len(collection.Programs) != 1 {
		t.Fatalf("object programs = %v, want only AsyncAfterFunc", collection.Programs)
	}
	if len(collection.Maps) != 3 {
		t.Fatalf("object maps = %v, want two observation maps and one timer map", collection.Maps)
	}

	var timerMap *ebpf.MapSpec
	for name, mapSpec := range collection.Maps {
		if strings.HasPrefix(name, asyncMapNamePrefix) {
			timerMap = mapSpec
		}
	}
	if timerMap == nil || timerMap.Type != ebpf.Array || timerMap.KeySize != 4 ||
		timerMap.ValueSize != uint32(alignTo(asyncPayloadOffset, 8)) || timerMap.MaxEntries != asyncWorkItemCount {
		t.Fatalf("timer map = %#v, want fixed array with %d independent timer slots", timerMap, asyncWorkItemCount)
	}
	value, ok := timerMap.Value.(*btf.Struct)
	if !ok || len(value.Members) < 3 || value.Members[0].Name != "timer" {
		t.Fatalf("timer map value BTF = %#v, want bpf_timer special field first", timerMap.Value)
	}
	timer, ok := value.Members[0].Type.(*btf.Struct)
	if !ok || timer.Name != "bpf_timer" || timer.Size != 16 {
		t.Fatalf("timer field BTF = %#v, want 16-byte bpf_timer", value.Members[0].Type)
	}

	var helpers = make(map[int64]bool)
	callbackReference := false
	for _, instruction := range collection.Programs["AsyncAfterFunc"].Instructions {
		if instruction.IsBuiltinCall() {
			helpers[instruction.Constant] = true
		}
		callbackReference = callbackReference || instruction.Src == asm.PseudoFunc && instruction.Reference() == "ruraq_async_cb_0000"
	}
	for _, helper := range []asm.BuiltinFunc{asm.FnTimerInit, asm.FnTimerSetCallback, asm.FnTimerStart} {
		if !helpers[int64(helper)] {
			t.Errorf("object has no call to timer helper %s", helper)
		}
	}
	if !callbackReference {
		t.Fatal("object has no relocated timer callback function reference")
	}
}

func TestCompileAsyncAfterFuncDistinctSitesELFObject(t *testing.T) {
	object, err := testCompileObject("testdata/async.go", "AsyncAfterFuncDistinctSites", ebpf.XDP, &Options{
		License:   "GPL",
		EnableBTF: true,
	})
	if err != nil {
		t.Fatalf("CompileObject() error = %v", err)
	}
	collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("parse timer object through Cilium: %v", err)
	}
	if collection.Programs["AsyncAfterFuncDistinctSites"] == nil || len(collection.Programs) != 1 {
		t.Fatalf("object programs = %v, want only AsyncAfterFuncDistinctSites", collection.Programs)
	}
	if len(collection.Maps) != 5 {
		t.Fatalf("object maps = %v, want two observation maps and three timer maps", collection.Maps)
	}
	helperCalls := make(map[int64]int)
	callbackReferences := make(map[string]bool)
	for _, instruction := range collection.Programs["AsyncAfterFuncDistinctSites"].Instructions {
		if instruction.IsBuiltinCall() {
			helperCalls[instruction.Constant]++
		}
		if instruction.Src == asm.PseudoFunc {
			callbackReferences[instruction.Reference()] = true
		}
	}
	for _, helper := range []asm.BuiltinFunc{asm.FnTimerInit, asm.FnTimerSetCallback, asm.FnTimerStart} {
		wantCalls := 3 * asyncWorkItemCount
		if helperCalls[int64(helper)] != wantCalls {
			t.Errorf("timer helper %s call count = %d, want %d calls across the three 16-slot pools", helper, helperCalls[int64(helper)], wantCalls)
		}
	}
	for _, callback := range []string{"ruraq_async_cb_0000", "ruraq_async_cb_0001", "ruraq_async_cb_0002"} {
		if !callbackReferences[callback] {
			t.Errorf("object has no callback reference to %s", callback)
		}
	}
}

func TestCompileAsyncAfterFuncRejectsUnprovenInputs(t *testing.T) {
	for _, test := range []struct {
		entry string
		want  string
	}{
		{entry: "AsyncAfterFuncDynamicDurationUnsupported", want: "duration must be a constant nanosecond value"},
		{entry: "AsyncAfterFuncCaptureUnsupported", want: "callback must be one statically known function with no captures"},
		{entry: "AsyncAfterFuncTimerResultUnsupported", want: "timer result must be discarded"},
	} {
		t.Run(test.entry, func(t *testing.T) {
			collection, err := testCompileCollection("testdata/async.go", test.entry, ebpf.XDP)
			if err == nil || collection != nil || !strings.Contains(err.Error(), test.want) || !strings.Contains(err.Error(), "async.go:") {
				t.Fatalf("CompileCollection() = (%v, %v), want source-located error containing %q", collection, err, test.want)
			}
		})
	}
}

func requireAsyncWorkqueueKernel(t *testing.T) {
	t.Helper()
	kernelTypes, err := btf.LoadKernelSpec()
	if err != nil {
		skipUnavailable(t, "kernel BTF is unavailable for workqueue lowering: %v", err)
	}
	if _, err := resolveAsyncKfuncIDs(kernelTypes); err != nil {
		if errors.Is(err, btf.ErrNotFound) {
			skipUnsupported(t, "workqueue", "kernel does not expose the required workqueue kfuncs: %v", err)
		}
		t.Fatalf("resolve workqueue kfuncs from kernel BTF: %v", err)
	}
}

func TestCompileAsyncRejectsUnsafeCaptures(t *testing.T) {
	for _, test := range []struct {
		entry string
		want  string
	}{
		{entry: "AsyncContextCaptureUnsupported", want: "asynchronous argument 1 must be assignable to a boolean or integer scalar parameter"},
		{entry: "AsyncMutatedCaptureUnsupported", want: "asynchronous closure capture is written outside the launch's straight-line block"},
	} {
		t.Run(test.entry, func(t *testing.T) {
			collection, err := testCompileCollection("testdata/async.go", test.entry, ebpf.XDP)
			if err == nil || collection != nil || !strings.Contains(err.Error(), test.want) {
				t.Fatalf("CompileCollection() = (%v, %v), want %q", collection, err, test.want)
			}
		})
	}
}

func TestCompileAsyncRejectsUnsupportedProgramTypeAtLaunch(t *testing.T) {
	_, err := testCompileCollection("testdata/async.go", "AsyncTracepointUnsupported", ebpf.TracePoint)
	if err == nil || !strings.Contains(err.Error(), "async.go:") ||
		!strings.Contains(err.Error(), "asynchronous work requires an XDP or TC entry") {
		t.Fatalf("CompileCollection() error = %v, want a source-located XDP/TC requirement at the go statement", err)
	}
}

func TestUnsupportedConcurrencyCallsHaveSourceLocations(t *testing.T) {
	tests := []struct {
		entry string
		want  string
	}{
		{entry: "GoClosure", want: "asynchronous work requires an XDP or TC entry"},
		{entry: "GoClosureCapture", want: "asynchronous work requires an XDP or TC entry"},
		{entry: "TimeAfterFunc", want: "time.AfterFunc requires an XDP or TC entry"},
		{entry: "TimeTimerStop", want: "time.Timer.Stop requires Go timer lifecycle"},
		{entry: "TimeTimerReset", want: "time.Timer.Reset requires Go timer lifecycle"},
		{entry: "TimeTickerStop", want: "time.Ticker.Stop requires Go timer lifecycle"},
		{entry: "TimeSleep", want: "time.Sleep requires goroutine suspension"},
		{entry: "TimeAfter", want: "time.After requires Go runtime timer and channel semantics"},
	}
	for _, test := range tests {
		t.Run(test.entry, func(t *testing.T) {
			spec, err := testCompileFile("testdata/async.go", test.entry, ebpf.TracePoint)
			if err == nil || spec != nil || !strings.Contains(err.Error(), test.want) {
				t.Fatalf("CompileFile() = (%v, %v), want error containing %q", spec, err, test.want)
			}
			if !strings.Contains(err.Error(), "async.go:") {
				t.Fatalf("error %q does not identify a source position", err)
			}
		})
	}
}

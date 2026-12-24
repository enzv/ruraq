// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package internal

import (
	"bytes"
	"fmt"
	"go/token"
	"go/types"
	"testing"

	"github.com/cilium/ebpf"

	"ruraq.dev/internal/bpf"
	"github.com/cilium/ebpf/asm"
	"golang.org/x/tools/go/packages"
)

func TestCompileObjectMetricsMatchInstructionStream(t *testing.T) {
	const entry = "TracepointRingbufEvent"
	object, metrics, err := newCompiler().CompileObjectWithMetrics(
		"testdata/tracepoint.go",
		entry,
		ebpf.TracePoint,
		&Options{License: "GPL"},
	)
	if err != nil {
		t.Fatal(err)
	}
	collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("read measured object: %v", err)
	}
	program := collection.Programs[entry]
	if program == nil {
		t.Fatalf("measured object has no %s program", entry)
	}

	wide := false
	for _, instruction := range program.Instructions {
		if instruction.Size() > asm.InstructionSize {
			wide = true
			break
		}
	}
	if !wide {
		t.Fatal("measured instruction stream contains no wide instruction")
	}
	inspection, err := InspectELF(object)
	if err != nil {
		t.Fatal(err)
	}
	if len(inspection.Programs) != 1 || inspection.Programs[0].Name != entry {
		t.Fatalf("inspected programs = %+v, want only %s", inspection.Programs, entry)
	}
	inspected := inspection.Programs[0]

	var instructionCount, instructionSlots, registerMoves, stackLoads, stackStores int
	for _, function := range metrics {
		if function.Function == "" {
			t.Fatal("function metrics have no symbol")
		}
		if function.InstructionCount < 0 || function.InstructionSlots < 0 || function.StackBytes < 0 {
			t.Fatalf("negative metrics for %s: %+v", function.Function, function)
		}
		instructionCount += function.InstructionCount
		instructionSlots += function.InstructionSlots
		registerMoves += function.RegisterMoves
		stackLoads += function.StackLoads
		stackStores += function.StackStores
	}
	linkedCount := len(program.Instructions)
	if instructionCount != linkedCount || inspected.Instructions != linkedCount {
		t.Errorf("logical instructions = backend %d, inspection %d, linked stream %d", instructionCount, inspected.Instructions, linkedCount)
	}
	codeBytes := program.Instructions.Size()
	backendBytes := uint64(instructionSlots) * asm.InstructionSize
	inspectedBytes := inspected.InstructionSlots * asm.InstructionSize
	if backendBytes != codeBytes || inspectedBytes != codeBytes {
		t.Errorf("encoded bytes from instruction slots = backend %d, inspection %d, linked stream %d", backendBytes, inspectedBytes, codeBytes)
	}
	if inspected.RegisterMoves != registerMoves || inspected.FramePointerLoads != stackLoads || inspected.FramePointerStores != stackStores {
		t.Errorf("linked moves, frame-pointer loads and stores = %d, %d, %d; backend = %d, %d, %d",
			inspected.RegisterMoves, inspected.FramePointerLoads, inspected.FramePointerStores, registerMoves, stackLoads, stackStores)
	}

	for _, test := range []struct {
		name         string
		instructions asm.Instructions
		moves        int
		loads        int
		stores       int
	}{
		{
			name: "plain register moves",
			instructions: asm.Instructions{
				asm.Mov.Reg(asm.R0, asm.R1).WithSymbol("entry"),
				asm.Mov.Reg32(asm.R1, asm.R1),
				asm.Mov.Imm(asm.R0, 1),
				asm.MovSX8.Reg(asm.R0, asm.R1),
				asm.Add.Reg(asm.R0, asm.R1),
			},
			moves: 2,
		},
		{
			name: "direct frame-pointer loads",
			instructions: asm.Instructions{
				asm.LoadMem(asm.R0, asm.R10, -8, asm.DWord),
				asm.LoadMemSX(asm.R0, asm.R10, -8, asm.Word),
				asm.LoadAcquire(asm.R0, asm.R10, asm.Word, -8),
				asm.LoadMem(asm.R0, asm.R1, 0, asm.DWord),
				asm.LoadAcquire(asm.R0, asm.R1, asm.Word, 0),
				asm.LoadInd(asm.R0, asm.R10, 0, asm.Word),
			},
			loads: 3,
		},
		{
			name: "direct frame-pointer stores",
			instructions: asm.Instructions{
				asm.StoreMem(asm.R10, -8, asm.R1, asm.DWord),
				asm.StoreImm(asm.R10, -8, 0, asm.DWord),
				asm.CmpXchg.Mem(asm.R10, asm.R1, asm.DWord, -8),
				asm.StoreRelease(asm.R10, asm.R1, asm.Word, -8),
				asm.StoreMem(asm.R1, 0, asm.R10, asm.DWord),
				asm.StoreRelease(asm.R1, asm.R2, asm.Word, 0),
			},
			stores: 4,
		},
	} {
		t.Run(test.name, func(t *testing.T) {
			var info ELFProgramInfo
			info.MeasureInstructions(test.instructions)
			if info.RegisterMoves != test.moves || info.FramePointerLoads != test.loads || info.FramePointerStores != test.stores {
				t.Errorf("moves, frame-pointer loads and stores = %d, %d, %d, want %d, %d, %d",
					info.RegisterMoves, info.FramePointerLoads, info.FramePointerStores, test.moves, test.loads, test.stores)
			}
		})
	}
}

func TestPlanModuleResourcesPrecomputesSubprogramABIs(t *testing.T) {
	sizes := types.SizesFor("gc", "amd64")
	entryIR := testFunctionIR("Entry", testFunctionSignature(nil), nil)
	registerFunction := testFunctionIR("registerCall", testFunctionSignature(make([]*types.Var, 5)), resourceTestSource(sizes))
	frameParams := make([]*types.Var, 12)
	for index := range frameParams {
		frameParams[index] = types.NewVar(token.NoPos, nil, fmt.Sprintf("arg%d", index), types.Typ[types.Int])
	}
	frameFunction := testFunctionIR("frameCall", testFunctionSignature(frameParams), resourceTestSource(sizes))
	pointerFunction := testFunctionIR("pointerCall", testFunctionSignature([]*types.Var{
		types.NewVar(token.NoPos, nil, "value", types.NewPointer(types.Typ[types.Uint32])),
	}), resourceTestSource(sizes))

	module := &ModuleIR{
		Entry: entryIR,
		Functions: []*FunctionIR{
			entryIR,
			registerFunction,
			frameFunction,
			pointerFunction,
		},
	}

	plan, err := PlanModuleResources(module, ebpf.XDP, nil, nil, nil)
	if err != nil {
		t.Fatal(err)
	}

	registerPlan, ok := plan.FunctionPlans[module.Functions[1]]
	if !ok || !registerPlan.HasABI {
		t.Fatal("resource plan omitted register ABI")
	}
	if registerPlan.ABI.Kind != RegABI {
		t.Errorf("register ABI kind = %v, want RegABI", registerPlan.ABI.Kind)
	}
	framePlan, ok := plan.FunctionPlans[module.Functions[2]]
	if !ok || !framePlan.HasABI {
		t.Fatal("resource plan omitted frame ABI")
	}
	if framePlan.ABI.Kind != FrameABI || len(framePlan.ABI.Arguments.Fields) != 12 {
		t.Errorf("frame ABI = kind %v with %d argument fields, want FrameABI with 12", framePlan.ABI.Kind, len(framePlan.ABI.Arguments.Fields))
	}
	pointerPlan, ok := plan.FunctionPlans[module.Functions[3]]
	if !ok || !pointerPlan.HasABI {
		t.Fatal("resource plan omitted pointer-parameter ABI")
	}
	if pointerPlan.ABI.Kind != FrameABI || len(pointerPlan.ABI.Arguments.Fields) != 1 || !types.Identical(pointerPlan.ABI.Arguments.Fields[0].Storage, types.NewPointer(types.Typ[types.Uint32])) {
		t.Errorf("pointer ABI = %+v, want a one-field FrameABI with typed *uint32 storage", pointerPlan.ABI)
	}
	if pointerPlan.Function != module.Functions[3] || pointerPlan.Budget.StackLimit != maxStackBytes || pointerPlan.Budget.CallDepthLimit != maxCallDepth {
		t.Errorf("pointer FunctionPlan does not bind function and target limits: %+v", pointerPlan)
	}
	if len(pointerPlan.Proofs) != 1 || pointerPlan.Proofs[0].Rule != ProofSubprogramABI {
		t.Errorf("pointer FunctionPlan proofs = %+v, want its ABI proof", pointerPlan.Proofs)
	}
	if len(plan.Proofs) != 3 {
		t.Fatalf("ABI proof count = %d, want 3", len(plan.Proofs))
	}
	for _, proof := range plan.Proofs {
		if proof.Rule != ProofSubprogramABI {
			t.Errorf("proof rule = %v, want ProofSubprogramABI", proof.Rule)
		}
		if proof.Function == "" || proof.Subject == "" || proof.Reason == "" {
			t.Errorf("ABI proof is incomplete: %+v", proof)
		}
	}
}

func TestResourcePlanAccountsForSharedAndMeasuredResources(t *testing.T) {
	entryIR := testFunctionIR("Entry", testFunctionSignature(nil), nil)
	module := &ModuleIR{Entry: entryIR, Functions: []*FunctionIR{entryIR}}
	mapSpecs := map[string]*ebpf.MapSpec{
		"shared_state": {ValueSize: 8, MaxEntries: 32},
	}

	plan, err := PlanModuleResources(module, ebpf.XDP, nil, nil, mapSpecs)
	if err != nil {
		t.Fatal(err)
	}
	if plan.MapPayloadBytes != 8*32 || plan.MapEntries != 32 {
		t.Errorf("map commitments = (%d bytes, %d entries), want (256 bytes, 32 entries)", plan.MapPayloadBytes, plan.MapEntries)
	}
	if plan.Reentrancy != reentrancySharedState {
		t.Errorf("reentrancy class = %v, want shared state", plan.Reentrancy)
	}
	if plan.MaxCallDepth != 1 || plan.StackPeak != 0 || plan.LockIntervals != 0 || plan.ScratchSlots != 0 {
		t.Errorf("initial resource peaks = depth %d, stack %d, locks %d, scratch %d; want (1, 0, 0, 0)", plan.MaxCallDepth, plan.StackPeak, plan.LockIntervals, plan.ScratchSlots)
	}

	for index, function := range []*FunctionIR{entryIR} {
		if err := plan.RecordFunctionUsage(function, 48+index*8, 17+index); err != nil {
			t.Fatal(err)
		}
	}
	if err := plan.VerifyEmitted(23); err != nil {
		t.Fatal(err)
	}
	if plan.StackPeak != 48 || plan.InstructionEstimate != 23 {
		t.Errorf("measured resource peaks = stack %d, instruction count %d; want (48, 23)", plan.StackPeak, plan.InstructionEstimate)
	}
}

func TestResourcePlanChecksVerifierStackBoundary(t *testing.T) {
	for _, test := range []struct {
		stackBytes int
		wantErr    bool
	}{
		{stackBytes: 511},
		{stackBytes: 512},
		{stackBytes: 513, wantErr: true},
	} {
		t.Run(fmt.Sprintf("%d_bytes", test.stackBytes), func(t *testing.T) {
			entryIR := testFunctionIR("Entry", testFunctionSignature(nil), nil)
			module := &ModuleIR{Entry: entryIR, Functions: []*FunctionIR{entryIR}}
			plan, err := PlanModuleResources(module, ebpf.XDP, nil, nil, nil)
			if err != nil {
				t.Fatal(err)
			}
			err = plan.RecordFunctionUsage(entryIR, test.stackBytes, 1)
			if test.wantErr {
				if err == nil {
					t.Fatalf("RecordFunctionUsage accepted %d stack bytes above the target limit", test.stackBytes)
				}
				return
			}
			if err != nil {
				t.Fatalf("RecordFunctionUsage(%d): %v", test.stackBytes, err)
			}
			if err := plan.VerifyEmitted(1); err != nil {
				t.Fatalf("VerifyEmitted() at %d stack bytes: %v", test.stackBytes, err)
			}
			if plan.StackPeak != test.stackBytes {
				t.Fatalf("stack peak = %d, want %d", plan.StackPeak, test.stackBytes)
			}
		})
	}
}

func TestResourcePlanEnforcesCallDepthAtBoundary(t *testing.T) {
	for _, test := range []struct {
		depth   int
		wantErr bool
	}{
		{depth: maxCallDepth},
		{depth: maxCallDepth + 1, wantErr: true},
	} {
		t.Run(fmt.Sprintf("depth_%d", test.depth), func(t *testing.T) {
			functions := make([]*FunctionIR, test.depth)
			source := &sourcePackage{Package: &packages.Package{TypesSizes: types.SizesFor("gc", "amd64")}}
			for index := range functions {
				functions[index] = testFunctionIR(fmt.Sprintf("Depth%d", index), testFunctionSignature(nil), source)
			}
			for index := 0; index+1 < len(functions); index++ {
				functions[index].Calls = []*CallEdgeIR{{Caller: functions[index], Callee: functions[index+1], CallSite: &InstructionIR{Operation: IROpCall}}}
			}
			module := &ModuleIR{Entry: functions[0], Functions: functions}
			plan, err := PlanModuleResources(module, ebpf.XDP, nil, nil, nil)
			if test.wantErr {
				if err == nil {
					t.Fatalf("PlanModuleResources accepted call depth %d above limit %d", test.depth, maxCallDepth)
				}
				return
			}
			if err != nil {
				t.Fatalf("PlanModuleResources at call depth %d: %v", test.depth, err)
			}
			if plan.MaxCallDepth != test.depth {
				t.Fatalf("planned call depth = %d, want %d", plan.MaxCallDepth, test.depth)
			}
		})
	}
}

func TestFunctionPlanBindsIRSummariesProofsABIAndBudget(t *testing.T) {
	sizes := types.SizesFor("gc", "amd64")
	entryIR := testFunctionIR("Entry", testFunctionSignature(nil), nil)
	helperIR := testFunctionIR("helper", testFunctionSignature(nil), resourceTestSource(sizes))
	helperEffects := newEffectSummary()
	helperEffects.MayPanic = true
	helperEffects.ReadParameters[0] = struct{}{}
	helperIR.Effects = helperEffects
	callSite := &InstructionIR{Operation: IROpCall}
	entryIR.Calls = []*CallEdgeIR{{Caller: entryIR, Callee: helperIR, CallSite: callSite}}
	escapes := newEscapeSummary()
	escapes.Parameters[1] = struct{}{}
	escapes.Unknown = true
	moduleProof := ProofWitness{
		Rule: ProofMemoryRange, Function: qualifiedFunctionIR(helperIR),
		Subject: "helper input range", Reason: "range established by the IR proof pass",
	}
	module := &ModuleIR{
		Entry:           entryIR,
		Functions:       []*FunctionIR{entryIR, helperIR},
		CallEdges:       entryIR.Calls,
		EscapeSummaries: map[*FunctionIR]EscapeSummary{helperIR: escapes},
		Proofs:          []ProofWitness{moduleProof},
	}

	plan, err := PlanModuleResources(module, ebpf.XDP, nil, nil, nil)
	if err != nil {
		t.Fatal(err)
	}
	helperPlan, ok := plan.FunctionPlans[helperIR]
	if !ok {
		t.Fatal("resource plan omitted helper FunctionPlan")
	}
	if helperPlan.Function != helperIR || !helperPlan.Effects.MayPanic {
		t.Errorf("FunctionPlan lost its IR or effect summary: %+v", helperPlan)
	}
	entryPlan := plan.FunctionPlans[entryIR]
	if !entryPlan.Entry || helperPlan.Entry {
		t.Errorf("FunctionPlan entry classifications = entry %t/helper %t, want true/false", entryPlan.Entry, helperPlan.Entry)
	}
	if len(entryPlan.CallSites) != 1 || entryPlan.CallSites[0].CallSiteIR == nil || entryPlan.CallSites[0].CalleeIR != helperIR || entryPlan.CallSites[0].Layout.Kind != helperPlan.ABI.Kind {
		t.Errorf("entry FunctionPlan callsite = %+v, want planned helper ABI", entryPlan.CallSites)
	}
	if _, ok := helperPlan.Effects.ReadParameters[0]; !ok {
		t.Error("FunctionPlan lost the helper parameter read effect")
	}
	if !helperPlan.Escapes.Unknown {
		t.Error("FunctionPlan lost its conservative escape summary")
	}
	if !helperPlan.HasABI || helperPlan.ABI.Kind != RegABI {
		t.Errorf("helper FunctionPlan ABI = %+v, HasABI=%t; want planned RegABI", helperPlan.ABI, helperPlan.HasABI)
	}
	if helperPlan.Budget.CallDepth != 1 || entryPlan.Budget.CallDepth != 2 {
		t.Errorf("per-function call depths = entry %d/helper %d, want 2/1", entryPlan.Budget.CallDepth, helperPlan.Budget.CallDepth)
	}
	if !containsProof(helperPlan.Proofs, moduleProof) {
		t.Errorf("FunctionPlan omitted IR proof %+v from %+v", moduleProof, helperPlan.Proofs)
	}
	foundABIProof := false
	for _, proof := range helperPlan.Proofs {
		if proof.Rule == ProofSubprogramABI && proof.Function == qualifiedFunctionIR(helperIR) {
			foundABIProof = true
			break
		}
	}
	if !foundABIProof {
		t.Errorf("FunctionPlan omitted its ABI proof: %+v", helperPlan.Proofs)
	}

	helperEffects.MayPanic = false
	delete(helperEffects.ReadParameters, 0)
	escapes.Unknown = false
	delete(escapes.Parameters, 1)
	if !helperPlan.Effects.MayPanic || !helperPlan.Escapes.Unknown {
		t.Error("FunctionPlan summaries alias mutable analysis state")
	}
	if _, ok := helperPlan.Effects.ReadParameters[0]; !ok {
		t.Error("FunctionPlan effect summary aliases the source effect map")
	}
	if _, ok := helperPlan.Escapes.Parameters[1]; !ok {
		t.Error("FunctionPlan escape summary aliases the module summary map")
	}
	if err := plan.RecordFunctionUsage(entryIR, 32, 8); err != nil {
		t.Fatal(err)
	}
	if err := plan.RecordFunctionUsage(helperIR, 48, 9); err != nil {
		t.Fatal(err)
	}
	if err := plan.VerifyEmitted(17); err != nil {
		t.Fatal(err)
	}
	helperPlan = plan.FunctionPlans[helperIR]
	if !helperPlan.Budget.Measured || helperPlan.Budget.MeasuredStackBytes != 48 || helperPlan.Budget.MeasuredInstructionCount != 9 {
		t.Errorf("FunctionPlan measured budget = %+v", helperPlan.Budget)
	}
}

func TestResourcePlanCombinesMapAndLocalChannelStackReservations(t *testing.T) {
	entryIR := testFunctionIR("Entry", testFunctionSignature(nil), nil)
	module := &ModuleIR{Entry: entryIR, Functions: []*FunctionIR{entryIR}}
	goMaps := bpf.NewGoMapCompilationWithStackBytes(map[*FunctionIR]uint64{entryIR: 96})
	makeChannel := &InstructionIR{Operation: IROpMakeChan}
	channels := &channelCompilation{ByLocalIR: map[*InstructionIR]*localChannelResource{
		makeChannel: {IrFunction: entryIR, IrMake: makeChannel, Capacity: 2, ElementSize: 8},
	}}

	plan, err := PlanModuleResources(module, ebpf.XDP, channels, nil, nil, goMaps)
	if err != nil {
		t.Fatal(err)
	}
	functionPlan := plan.FunctionPlans[entryIR]
	wantCommitted := 96 + localChannelSlotsOffset + 2*8
	if functionPlan.Budget.CommittedStackBytes != wantCommitted {
		t.Fatalf("committed stack bytes = %d, want %d", functionPlan.Budget.CommittedStackBytes, wantCommitted)
	}
	if err := plan.RecordFunctionUsage(entryIR, wantCommitted-1, 10); err == nil {
		t.Fatal("resource plan accepted emitted stack below its static reservation")
	}
	if err := plan.RecordFunctionUsage(entryIR, wantCommitted, 10); err != nil {
		t.Fatalf("RecordFunctionUsage() at committed stack size: %v", err)
	}
	if err := plan.VerifyEmitted(10); err != nil {
		t.Fatal(err)
	}

	goMaps.StackBytesIR()[entryIR] = uint64(maxStackBytes - localChannelSlotsOffset - 2*8 + 1)
	if _, err := PlanModuleResources(module, ebpf.XDP, channels, nil, nil, goMaps); err == nil {
		t.Fatal("resource plan accepted combined map and channel reservations above the stack limit")
	}
}

func testFunctionSignature(parameters []*types.Var) *types.Signature {
	params := make([]*types.Var, len(parameters))
	copy(params, parameters)
	for index, parameter := range params {
		if parameter == nil {
			params[index] = types.NewVar(token.NoPos, nil, fmt.Sprintf("arg%d", index), types.Typ[types.Int])
		}
	}
	return types.NewSignatureType(nil, nil, nil, types.NewTuple(params...), types.NewTuple(), false)
}

func resourceTestSource(sizes types.Sizes) *sourcePackage {
	return &sourcePackage{Package: &packages.Package{TypesSizes: sizes}}
}

func testFunctionIR(name string, signature *types.Signature, source *sourcePackage) *FunctionIR {
	return &FunctionIR{Name: name, Signature: signature, Source: source.MIRSource()}
}

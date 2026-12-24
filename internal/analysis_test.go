// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package internal

import (
	"bytes"
	"fmt"
	"go/token"
	"go/types"
	"math/big"
	"strings"
	"testing"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/asm"

	"ruraq.dev/internal/bpf"
)

func TestCompileGenericInstantiation(t *testing.T) {
	for _, entry := range []string{
		"GenericMethod",
		"GenericMethodDistinctTypeArgs",
		"GenericFunctionAssignment",
		"GenericAlias",
	} {
		t.Run(entry, func(t *testing.T) {
			const source = "testdata/generics.go"
			program, err := testCompileFile(source, entry, ebpf.XDP)
			if err != nil {
				t.Fatalf("compile %s: %v", entry, err)
			}
			if program == nil || program.Type != ebpf.XDP || len(program.Instructions) == 0 {
				t.Fatalf("program = %#v, want nonempty XDP program", program)
			}

			object, err := testCompileObject(source, entry, ebpf.XDP, &Options{License: "GPL", EnableBTF: true})
			if err != nil {
				t.Fatalf("compile %s to ELF: %v", entry, err)
			}
			collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
			if err != nil {
				t.Fatalf("parse %s ELF: %v", entry, err)
			}
			program = collection.Programs[entry]
			if program == nil || len(program.Instructions) == 0 {
				t.Fatalf("object program = %#v, want nonempty %s entry", program, entry)
			}
			if _, err := collection.Types.AnyTypeByName("ruraq_func_0"); err != nil {
				t.Fatalf("object has no BTF entry function: %v", err)
			}
		})
	}
}

type genericBoxReference[T ~uint32] struct {
	value T
}

func (box genericBoxReference[T]) Add[U ~uint32](value U) U {
	return value + U(box.value)
}

type genericNamedUint32Reference uint32

func genericIdentityReference[T any](value T) T {
	return value
}

type genericSliceAliasReference[T any] = []T

func TestGenericMethodsHostReference(t *testing.T) {
	box := genericBoxReference[uint32]{value: 7}
	if got, want := box.Add(uint32(5)), uint32(12); got != want {
		t.Errorf("generic method result = %d, want %d", got, want)
	}
	named := box.Add(genericNamedUint32Reference(6))
	if got, want := box.Add(uint32(5))+uint32(named), uint32(25); got != want {
		t.Errorf("sum across generic method instantiations = %d, want %d", got, want)
	}
}

func TestGenericFunctionAssignmentHostReference(t *testing.T) {
	var identity func(uint32) uint32 = genericIdentityReference
	if got, want := identity(0x12345678), uint32(0x12345678); got != want {
		t.Errorf("generic function assignment result = %#x, want %#x", got, want)
	}
}

func TestGenericAliasHostReference(t *testing.T) {
	var values genericSliceAliasReference[uint32] = []uint32{77}
	if got, want := values[0], uint32(77); got != want {
		t.Fatalf("generic alias host reference = %d, want %d", got, want)
	}
}

func TestIntegerRangeConversionsAndOverflow(t *testing.T) {
	uint8 := types.Typ[types.Uint8]
	uint32 := types.Typ[types.Uint32]
	full := convertRange(fullRange(uint32), uint8)
	if !equalRange(full, fullRange(uint8)) {
		t.Fatalf("uint32 to uint8 range = %s, want full uint8 range", rangeString(full))
	}

	bounded := integerRange{Min: big.NewInt(2), Max: big.NewInt(7)}
	converted := convertRange(bounded, uint8)
	if !equalRange(converted, bounded) {
		t.Fatalf("nonwrapping conversion = %s, want %s", rangeString(converted), rangeString(bounded))
	}

	wrapped := addRanges(exactRange(big.NewInt(255)), exactRange(big.NewInt(1)), uint8)
	if !equalRange(wrapped, fullRange(uint8)) {
		t.Fatalf("overflowing addition range = %s, want full uint8 range", rangeString(wrapped))
	}
}

func TestIntegerRangeJoinAndWiden(t *testing.T) {
	uint32 := types.Typ[types.Uint32]
	left := integerRange{Min: big.NewInt(0), Max: big.NewInt(2)}
	right := integerRange{Min: big.NewInt(1), Max: big.NewInt(5)}
	joined := joinRange(left, right, uint32, false)
	wantJoin := integerRange{Min: big.NewInt(0), Max: big.NewInt(5)}
	if !equalRange(joined, wantJoin) {
		t.Fatalf("joined range = %s, want %s", rangeString(joined), rangeString(wantJoin))
	}

	widened := joinRange(left, right, uint32, true)
	wantWidened := integerRange{Min: big.NewInt(0), Max: fullRange(uint32).Max}
	if !equalRange(widened, wantWidened) {
		t.Fatalf("widened range = %s, want %s", rangeString(widened), rangeString(wantWidened))
	}
}

func TestComparisonRangeRefinement(t *testing.T) {
	int32 := types.Typ[types.Int32]
	refined, _ := refineIntervals(fullRange(int32), exactRange(big.NewInt(0)), token.GEQ)
	want := integerRange{Min: big.NewInt(0), Max: fullRange(int32).Max}
	if !equalRange(refined, want) {
		t.Fatalf("nonnegative refinement = %s, want %s", rangeString(refined), rangeString(want))
	}

	index := integerRange{Min: big.NewInt(0), Max: big.NewInt(10)}
	refined, _ = refineIntervals(index, exactRange(big.NewInt(4)), token.LSS)
	want = integerRange{Min: big.NewInt(0), Max: big.NewInt(3)}
	if !equalRange(refined, want) {
		t.Fatalf("less-than refinement = %s, want %s", rangeString(refined), rangeString(want))
	}
}

func TestIRMapWritesInvalidateOnlyAliasingFacts(t *testing.T) {
	mapGlobal := &GlobalIR{Name: "Flows"}
	callee := &FunctionIR{Effects: EffectSummary{WriteRegions: map[MemoryRegion]struct{}{
		{Kind: RegionMapValue, GlobalIR: mapGlobal}: {},
	}}}
	location := memoryLocationIR{Allocation: 2, Offset: 0, Size: 4, Typ: types.Typ[types.Uint32]}
	state := flowStateIR{
		Function: &FunctionIR{},
		Pointers: map[ValueID]pointerFactIR{
			1: {Kind: pointerMapValue, MapGlobal: mapGlobal, Origin: 1},
		},
		NonNil:        map[ValueID]bool{1: true},
		Memory:        map[memoryLocationIR]integerRange{location: exactRange(big.NewInt(7))},
		InvalidMemory: make(map[ValueID]bool),
	}

	invalidateMapPointersForCallIR(&state, &CallCommonIR{StaticCallee: callee}, "", nil)
	if state.NonNil[1] || !state.Pointers[1].Invalidated {
		t.Fatal("map write preserved a nonnull fact for an aliased map value")
	}
	if got := state.Memory[location]; !equalRange(got, exactRange(big.NewInt(7))) {
		t.Fatalf("map write changed unrelated stack fact to %s", rangeString(got))
	}
}

func TestIRStackMemoryInvalidationPreservesPointerProvenance(t *testing.T) {
	fact := pointerFactIR{
		Kind: pointerStack, Allocation: 1, AllocationExtent: 16,
		Offset: exactRange(big.NewInt(0)), Extent: 4, Alignment: 4,
	}
	location := memoryLocationIR{Allocation: 1, Offset: 0, Size: 4, Typ: types.Typ[types.Uint32]}
	state := flowStateIR{
		Function:      &FunctionIR{},
		Pointers:      map[ValueID]pointerFactIR{1: fact, 2: fact},
		Ranges:        map[ValueID]integerRange{3: exactRange(big.NewInt(7))},
		Memory:        map[memoryLocationIR]integerRange{location: exactRange(big.NewInt(7))},
		InvalidMemory: make(map[ValueID]bool),
	}

	invalidatePointerMemoryIR(&state, fact)

	if got, ok := state.Pointers[2]; !ok || got.Kind != pointerStack || got.Allocation != 1 {
		t.Fatalf("stack pointer provenance = (%+v, %t), want allocation-backed stack pointer", got, ok)
	}
	if !state.InvalidMemory[1] {
		t.Fatal("stack memory invalidation did not mark the allocation unknown")
	}
	if len(state.Memory) != 0 || len(state.Ranges) != 1 {
		t.Fatalf("stack memory invalidation changed unrelated facts: memory=%v ranges=%v", state.Memory, state.Ranges)
	}
}

func TestMemoryRegionResolverTracksBuiltinNewAsStackStorage(t *testing.T) {
	module := buildIRFixtureFrom(t, "testdata/builtins.go", "NewExpressionSnapshot")
	function := module.Entry
	var allocation ValueID
	for _, block := range function.Blocks {
		for _, instruction := range block.Instructions {
			if instruction.Operation != IROpAlloc {
				continue
			}
			pointer, ok := types.Unalias(instruction.Type).Underlying().(*types.Pointer)
			if ok && types.Identical(types.Unalias(pointer.Elem()), types.Typ[types.Uint32]) {
				allocation = instruction.ID
				break
			}
		}
		if allocation != NoValue {
			break
		}
	}
	if allocation == NoValue {
		t.Fatal("IR entry has no new(uint32) allocation")
	}
	resolver := memoryRegionResolver{Module: module, Sizes: function.Source.TypesSizes}
	ref := resolver.Reference(function, allocation)
	if ref.Unknown || len(ref.Regions) != 1 || ref.Regions[0].Kind != RegionStack ||
		ref.Regions[0].FunctionIR != function || ref.Regions[0].OwnerID != allocation {
		t.Fatalf("new(expr) memory region = %+v, want its own stack region", ref)
	}
	if ref.PointerClass != VerifierStackPointer {
		t.Errorf("new(expr) pointer class = %v, want verifier stack pointer", ref.PointerClass)
	}
	if ref.Alignment != 4 || ref.Lifetime.Kind != LifetimeFunction || ref.Lifetime.FunctionIR != function ||
		ref.Lifetime.OwnerID != allocation || !ref.Mutable || ref.Nullable {
		t.Errorf("new(expr) storage metadata = alignment %d, lifetime %+v, mutable %t, nullable %t; want aligned, function-local, mutable, non-nil storage", ref.Alignment, ref.Lifetime, ref.Mutable, ref.Nullable)
	}
}

func TestRepeatedDeferPlanProvesBoundAndArgumentStorage(t *testing.T) {
	for _, test := range []struct {
		function string
		maxCalls int
		total    int64
	}{
		{function: "DeferInLoop", maxCalls: 2, total: 24},
		{function: "DeferEightCalls", maxCalls: 8, total: 72},
	} {
		module := buildIRFixtureFrom(t, "testdata/unwind.go", test.function)
		functionIR := module.Entry
		if functionIR == nil || functionIR.Name != test.function {
			t.Fatalf("module IR has no %s entry", test.function)
		}
		source := functionIR.Source
		plans := bpf.PlanRepeatedDeferArgsIR(functionIR, source.TypesInfo, functionIR.Blocks, source.TypesSizes, module.SourcePackagePath)
		if len(plans) != 1 {
			t.Fatalf("%s repeated defer plans = %d, want one", test.function, len(plans))
		}
		for _, plan := range plans {
			if plan.MaxCalls != test.maxCalls {
				t.Errorf("%s maximum repeated calls = %d, want %d", test.function, plan.MaxCalls, test.maxCalls)
			}
			if len(plan.Arguments) != 1 || plan.ArgumentTypes != 1 || plan.RecordSize != 8 || plan.TotalSize != test.total {
				t.Errorf("%s defer record layout = args %d, types %d, record %d, total %d; want one changing scalar argument, 8-byte records, %d total bytes", test.function, len(plan.Arguments), plan.ArgumentTypes, plan.RecordSize, plan.TotalSize, test.total)
			}
		}
	}
}

func TestNonEscapingAllocationMayCrossAliasedFrameArguments(t *testing.T) {
	module := buildIRFixtureFrom(t, "testdata/abi.go", "ABIFramePointerAlias")
	var allocationIR *InstructionIR
	for _, block := range module.Entry.Blocks {
		for _, instruction := range block.Instructions {
			if instruction.Operation == IROpAlloc {
				allocationIR = instruction
			}
		}
	}
	if allocationIR == nil {
		t.Fatal("pointer alias fixture has no heap-marked IR allocation")
	}
	if !canKeepNonEscapingAllocationOnStackIR(allocationIR, nil) {
		t.Fatalf("allocation %d does not have a complete non-escape proof across both aliased parameters", allocationIR.ID)
	}
}

func TestIRTracksInterproceduralPointerWritesAndClosureCaptures(t *testing.T) {
	buildIR := func(entryName string) (*ModuleIR, map[*FunctionIR]EffectSummary) {
		module := buildIRFixtureFrom(t, "testdata/memory.go", entryName)
		effects, err := ComputeEffectSummaries(module)
		if err != nil {
			t.Fatalf("compute %s fixture effects: %v", entryName, err)
		}
		return module, effects
	}

	module, effects := buildIR("IRRegionEntry")

	var writerIR, forwarderIR *FunctionIR
	for _, function := range module.Functions {
		switch function.Name {
		case "irWritePointer":
			writerIR = function
		case "irForwardPointer":
			forwarderIR = function
		}
	}
	for name, function := range map[string]*FunctionIR{"writer": writerIR, "forwarder": forwarderIR} {
		if function == nil {
			t.Fatalf("reachable IR does not include the %s function", name)
		}
		if _, writes := effects[function].WriteParameters[0]; !writes {
			t.Errorf("%s effect summary does not report a write through parameter 0", name)
		}
	}
	parameterRef := (memoryRegionResolver{Module: module, Sizes: module.Entry.Source.TypesSizes}).Reference(writerIR, writerIR.Params[0])
	if parameterRef.Lifetime.Kind != LifetimeBorrowed || !parameterRef.Mutable || !parameterRef.Nullable || parameterRef.Alignment != 4 {
		t.Errorf("pointer parameter metadata = %+v, want borrowed, mutable, nullable, 4-byte aligned storage", parameterRef)
	}

	closureModule, closureEffects := buildIR("IRClosureEntry")
	var closureIR *FunctionIR
	for _, function := range closureModule.Functions {
		if len(function.FreeVars) == 0 || function == closureModule.Entry {
			continue
		}
		if len(function.FreeVars) == 1 {
			closureIR = function
			break
		}
	}
	if closureIR == nil {
		var functions []string
		for _, function := range closureModule.Functions {
			functions = append(functions, fmt.Sprintf("%s(freevars=%d)", function.Name, len(function.FreeVars)))
		}
		t.Fatalf("reachable IR does not include the captured closure: %s", strings.Join(functions, ", "))
	}
	if _, writes := closureEffects[closureIR].WriteCaptures[0]; !writes {
		t.Fatal("closure effect summary does not report a write through capture 0")
	}

	sliceModule, sliceEffects := buildIR("IRSliceMutationEntry")
	var clearerIR, clearForwarderIR *FunctionIR
	for _, function := range sliceModule.Functions {
		switch function.Name {
		case "irClearTail":
			clearerIR = function
		case "irForwardClear":
			clearForwarderIR = function
		}
	}
	for name, function := range map[string]*FunctionIR{"slice clearer": clearerIR, "slice forwarder": clearForwarderIR} {
		if function == nil {
			t.Fatalf("reachable IR does not include the %s", name)
		}
		found := false
		for access := range sliceEffects[function].WriteAccesses {
			if access.Region.Kind == RegionBorrowed && access.Region.ParameterIndex == 0 &&
				access.Range.OffsetKnown && access.Range.Offset == 4 && access.Range.ToEnd {
				found = true
			}
		}
		if !found {
			t.Errorf("%s effects do not retain the write interval [4, end): %+v", name, sliceEffects[function].WriteAccesses)
		}
	}

	entryIR := sliceModule.Entry
	var launch *CallEdgeIR
	for _, edge := range entryIR.Calls {
		if edge.Callee == clearForwarderIR {
			launch = edge
			break
		}
	}
	if launch == nil || len(launch.Arguments) != 1 {
		t.Fatalf("entry IR lacks the forwarded slice call: %v", launch)
	}
	resolver := memoryRegionResolver{Module: sliceModule, Sizes: entryIR.Source.TypesSizes}
	argumentRef := resolver.Reference(entryIR, launch.Arguments[0])
	var backing ValueID
	for _, region := range argumentRef.Regions {
		if region.Kind == RegionStack && region.FunctionIR == entryIR {
			backing = region.OwnerID
			break
		}
	}
	backingValue := entryIR.Value(backing)
	if backingValue == nil {
		t.Fatalf("forwarded slice argument has no fixed array backing: %+v", argumentRef)
	}
	pointer, ok := types.Unalias(backingValue.Type).Underlying().(*types.Pointer)
	if !ok {
		t.Fatalf("forwarded slice backing type = %v, want pointer to [3]uint32", backingValue.Type)
	}
	array, ok := types.Unalias(pointer.Elem()).Underlying().(*types.Array)
	if !ok || array.Len() != 3 || !types.Identical(types.Unalias(array.Elem()), types.Typ[types.Uint32]) {
		t.Fatalf("forwarded slice backing type = %v, want pointer to [3]uint32", backingValue.Type)
	}
	foundStackRange := false
	for access := range sliceEffects[entryIR].WriteAccesses {
		if access.Region.Kind == RegionStack && access.Region.FunctionIR == entryIR && access.Region.OwnerID == backing && access.Range.OffsetKnown &&
			access.Range.Offset == 4 && access.Range.SizeKnown && access.Range.Size == 8 && !access.Range.ToEnd {
			foundStackRange = true
		}
	}
	if !foundStackRange {
		t.Fatalf("caller effects do not map the callee interval to backing bytes [4, 12): %+v", sliceEffects[entryIR].WriteAccesses)
	}
	foundRangeWitness := false
	for _, proof := range sliceModule.Proofs {
		if proof.Rule == ProofMemoryRange && proof.HasMemoryAccess && proof.Function == qualifiedFunctionIR(entryIR) && proof.Origin != nil &&
			proof.MemoryAccess.Region.FunctionIR == entryIR && proof.MemoryAccess.Region.OwnerID == backing &&
			proof.MemoryAccess.Range.Offset == 4 && proof.MemoryAccess.Range.Size == 8 &&
			proof.Target == "BPF verifier memory model" {
			foundRangeWitness = true
		}
	}
	if !foundRangeWitness {
		t.Fatal("IR does not retain a source-linked witness for the caller's [4, 12) write interval")
	}
	withoutRangeWitness := *sliceModule
	withoutRangeWitness.Proofs = make([]ProofWitness, 0, len(sliceModule.Proofs)-1)
	removed := false
	for _, proof := range sliceModule.Proofs {
		if !removed && proof.Rule == ProofMemoryRange && proof.HasMemoryAccess && proof.Function == qualifiedFunctionIR(entryIR) &&
			proof.Position == entryIR.Pos && proof.MemoryAccess.Region.FunctionIR == entryIR &&
			proof.MemoryAccess.Region.OwnerID == backing && proof.MemoryAccess.Range.Offset == 4 && proof.MemoryAccess.Range.Size == 8 {
			removed = true
			continue
		}
		withoutRangeWitness.Proofs = append(withoutRangeWitness.Proofs, proof)
	}
	if !removed {
		t.Fatal("test did not find the memory range witness it intended to remove")
	}
	if err := VerifyModuleIR(&withoutRangeWitness); err == nil || !strings.Contains(err.Error(), "witness") {
		t.Fatalf("IR verification without a memory range witness = %v, want a missing-witness error", err)
	}

	if len(launch.Arguments) != 1 {
		t.Fatalf("forwarded slice call has %d IR arguments, want one", len(launch.Arguments))
	}
	argument := entryIR.Value(launch.Arguments[0])
	layout, ok := staticSliceLayoutOfIR(entryIR, argument, make(map[ValueID]bool))
	if !ok {
		t.Fatalf("forwarded slice argument has no fixed IR backing: value=%v", argument)
	}
	if layout.Backing != backing {
		t.Fatalf("forwarded slice IR backing = %d, want caller allocation %d", layout.Backing, backing)
	}
	var hasCallerTailWrite bool
	for access := range sliceEffects[entryIR].WriteAccesses {
		if access.Region.Kind != RegionStack || access.Region.FunctionIR != entryIR || access.Region.OwnerID != backing {
			continue
		}
		if access.Range.OffsetKnown && access.Range.Offset == 4 && access.Range.SizeKnown && access.Range.Size == 8 && !access.Range.ToEnd {
			hasCallerTailWrite = true
		}
	}
	if !hasCallerTailWrite {
		t.Fatalf("caller effects do not retain the exact tail interval [4, 12) for IR backing %d", backing)
	}
}

func TestCompileRangeForms(t *testing.T) {
	for _, entry := range []string{
		"RangeArray",
		"RangeArrayValueCopies",
		"RangeArrayIndexOnlyExpressionEvaluatedOnce",
		"RangeArrayIndexOnlyConstantLengthSkipsExpression",
		"RangeArrayExpressionEvaluatedOnce",
		"RangePointerArray",
		"RangeIntegerMax",
		"RangeIntegerTooLarge",
		"RangeIntegerDynamic",
		"DynamicIntegerRange",
	} {
		t.Run(entry, func(t *testing.T) {
			program, err := compileTestProgram(t, "testdata/control_flow.go", entry, ebpf.XDP)
			if err != nil {
				t.Fatalf("CompileFile(%s) error = %v", entry, err)
			}
			if program == nil || len(program.Instructions) == 0 {
				t.Fatalf("CompileFile(%s) = %#v, want nonempty program", entry, program)
			}
		})
	}

	program, err := testCompileFile("testdata/control_flow.go", "RangeNilPointerArrayValues", ebpf.XDP)
	if err == nil || program != nil || !strings.Contains(err.Error(), "stack pointer dereference has no valid allocation and bounds proof (cannot be proven safe)") {
		t.Fatalf("CompileFile(RangeNilPointerArrayValues) = (%v, %v), want unproved pointer rejection", program, err)
	}
}

func TestCompileArrayAndStructValues(t *testing.T) {
	for _, test := range []struct {
		file  string
		entry string
	}{
		{file: "testdata/structs.go", entry: "StructCopy"},
		{file: "testdata/structs.go", entry: "StructArgument"},
		{file: "testdata/structs.go", entry: "StructResult"},
		{file: "testdata/arrays.go", entry: "ArrayCopy"},
		{file: "testdata/arrays.go", entry: "ArrayArgument"},
		{file: "testdata/arrays.go", entry: "ArrayResult"},
		{file: "testdata/arrays.go", entry: "ArrayStructValueIndex"},
	} {
		t.Run(test.entry, func(t *testing.T) {
			program, err := compileTestProgram(t, test.file, test.entry, ebpf.XDP)
			if err != nil {
				t.Fatalf("CompileFile(%s) error = %v", test.entry, err)
			}
			if program == nil || len(program.Instructions) == 0 {
				t.Fatalf("CompileFile(%s) = %#v, want nonempty program", test.entry, program)
			}
		})
	}
}

func TestCompileConcreteMethods(t *testing.T) {
	for _, entry := range []string{"MethodValue", "StructMethodValue", "PointerMethod", "PointerStructMethod"} {
		t.Run(entry, func(t *testing.T) {
			program, err := compileTestProgram(t, "testdata/calls.go", entry, ebpf.XDP)
			if err != nil {
				t.Fatalf("CompileFile(%s) error = %v", entry, err)
			}
			if program == nil || len(program.Instructions) == 0 {
				t.Fatalf("CompileFile(%s) = %#v, want nonempty program", entry, program)
			}
		})
	}

	program, err := testCompileFile("testdata/calls.go", "PointerMethodNil", ebpf.XDP)
	if err == nil || program != nil || !strings.Contains(err.Error(), "pointer receiver must reference proven non-nil local stack storage") {
		t.Fatalf("CompileFile(PointerMethodNil) = (%v, %v), want unproved nil receiver rejection", program, err)
	}
}

func TestCompileGenericInstances(t *testing.T) {
	for _, entry := range []string{"GenericMaxSigned", "GenericMaxUnsigned"} {
		t.Run(entry, func(t *testing.T) {
			program, err := compileTestProgram(t, "testdata/generics.go", entry, ebpf.XDP)
			if err != nil {
				t.Fatalf("CompileFile(%s) error = %v", entry, err)
			}
			if program == nil || len(program.Instructions) == 0 {
				t.Fatalf("CompileFile(%s) = %#v, want nonempty program", entry, program)
			}
		})
	}
}

func TestGenericInstancesUseConcreteSignedness(t *testing.T) {
	for _, test := range []struct {
		entry string
		want  asm.JumpOp
	}{
		{entry: "GenericMaxSigned", want: asm.JSGT},
		{entry: "GenericMaxUnsigned", want: asm.JGT},
	} {
		t.Run(test.entry, func(t *testing.T) {
			program, err := compileTestProgram(t, "testdata/generics.go", test.entry, ebpf.XDP)
			if err != nil {
				t.Fatalf("CompileFile() error = %v", err)
			}
			foundExpected := false
			for _, instruction := range program.Instructions {
				if instruction.OpCode.Class() != asm.JumpClass && instruction.OpCode.Class() != asm.Jump32Class {
					continue
				}
				if instruction.OpCode.JumpOp() == test.want {
					foundExpected = true
				}
			}
			if !foundExpected {
				t.Fatalf("comparison jumps do not include %s", test.want)
			}
		})
	}
}

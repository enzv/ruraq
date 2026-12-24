// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package internal

import (
	"bytes"
	"encoding/binary"
	"fmt"
	"go/token"
	"reflect"
	"strings"
	"testing"
	"unsafe"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/asm"

	"ruraq.dev/internal/bpf"
	"ruraq.dev/internal/mir"
)

func TestPacketContextLayouts(t *testing.T) {
	tests := []struct {
		name     string
		contract programContract
		want     bpf.PacketContextLayout
	}{
		{name: "xdp", contract: programContract{contextClass: contextXDP, kind: ebpf.XDP}, want: bpf.PacketContextLayout{DataOffset: 0, DataEndOffset: 4, DataSize: asm.Word, HasDirectData: true}},
		{name: "skb", contract: programContract{contextClass: contextSKB, kind: ebpf.SkSKB}, want: bpf.PacketContextLayout{DataOffset: 76, DataEndOffset: 80, LengthOffset: 0, DataSize: asm.Word, HasDirectData: true}},
		{name: "socket filter", contract: programContract{contextClass: contextSKB, kind: ebpf.SocketFilter}, want: bpf.PacketContextLayout{DataOffset: 76, DataEndOffset: 80, LengthOffset: 0, DataSize: asm.Word}},
		{name: "reuseport", contract: programContract{contextClass: contextReusePort, kind: ebpf.SkReuseport}, want: bpf.PacketContextLayout{DataOffset: 0, DataEndOffset: 8, LengthOffset: 16, DataSize: asm.DWord, HasDirectData: true}},
		{name: "sk msg", contract: programContract{contextClass: contextSkMsg, kind: ebpf.SkMsg}, want: bpf.PacketContextLayout{DataOffset: 0, DataEndOffset: 8, LengthOffset: 68, DataSize: asm.DWord, HasDirectData: true}},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			if got := bpf.PacketLayoutForContract(toContractView(test.contract)); got != test.want {
				t.Fatalf("packetLayout() = %+v, want %+v", got, test.want)
			}
		})
	}
}

func TestAllocateAlignedEnforcesVerifierStackBoundary(t *testing.T) {
	for _, test := range []struct {
		size    int
		wantErr bool
	}{
		{size: 511},
		{size: 512},
		{size: 513, wantErr: true},
	} {
		t.Run(fmt.Sprintf("%d_bytes", test.size), func(t *testing.T) {
			offset, frameBytes, err := bpf.AllocateAlignedForTest(FunctionPlan{}, test.size, 1)
			if test.wantErr {
				if err == nil {
					t.Fatalf("allocateAligned(%d, 1) succeeded with offset %d; want stack-limit rejection", test.size, offset)
				}
				if !strings.Contains(err.Error(), "FunctionPlan limit is 512") {
					t.Fatalf("allocateAligned(%d, 1) error = %v, want the exact verifier stack bound", test.size, err)
				}
				return
			}
			if err != nil {
				t.Fatalf("allocateAligned(%d, 1): %v", test.size, err)
			}
			if want := int16(-test.size); offset != want || frameBytes != test.size {
				t.Fatalf("allocated offset/stack size = %d/%d, want %d/%d", offset, frameBytes, want, test.size)
			}
		})
	}
}

func TestAllocateAlignedUsesFunctionPlanStackBudget(t *testing.T) {
	plan := FunctionPlan{
		Function: &FunctionIR{Name: "budgeted", RelName: "budgeted"},
		Budget:   FunctionBudget{StackLimit: 24},
	}
	if _, _, err := bpf.AllocateAlignedForTest(plan, 24, 8); err != nil {
		t.Fatalf("allocateAligned() within planned budget: %v", err)
	}
	if _, _, err := bpf.AllocateAlignedForTest(plan, 25, 1); err == nil || !strings.Contains(err.Error(), "budgeted stack frame requires 25 bytes; FunctionPlan limit is 24") {
		t.Fatalf("allocateAligned() beyond FunctionPlan budget error = %v", err)
	}
}

func TestPacketGuardPlanningReadsMIR(t *testing.T) {
	compiled, err := compileSource("testdata/xdp.go", "XDPFilterMarker", ebpf.XDP, false)
	if err != nil {
		t.Fatalf("compile XDPFilterMarker: %v", err)
	}
	if compiled.moduleIR == nil || compiled.moduleIR.Entry == nil {
		t.Fatal("compile result has no entry FunctionIR")
	}
	function := compiled.moduleIR.Entry
	var packet *ValueIR
	for _, block := range function.Blocks {
		for _, instruction := range block.Instructions {
			if instruction.Operation != IROpCall || instruction.Call == nil || !packetDataCallIR(instruction.Call, compiled.moduleIR.SourcePackagePath) {
				continue
			}
			packet = function.Value(instruction.ID)
			break
		}
		if packet != nil {
			break
		}
	}
	if packet == nil {
		t.Fatal("FunctionIR has no translated packet Bytes call")
	}
	views := map[ValueID]mir.PacketView{
		packet.ID: {Root: packet.ID, Region: regionPacketRW, End: -1},
	}
	for _, block := range function.Blocks {
		for _, instruction := range block.Instructions {
			if instruction.Operation != IROpIf {
				continue
			}
			guard, ok := packetGuardForFunctionIR(instruction, function, views)
			if !ok {
				continue
			}
			if guard.Root != packet.ID || guard.Size != 18 || guard.Success != 1 {
				t.Fatalf("MIR packet guard = %+v, want 18-byte true-branch proof for Bytes()", guard)
			}
			return
		}
	}
	t.Fatal("FunctionIR has no length guard for packet Bytes()")
}

func TestMemoryCopyUsesScratchDistinctFromSourceAndDestination(t *testing.T) {
	for source := asm.R0; source <= asm.R10; source++ {
		for destination := asm.R0; destination <= asm.R10; destination++ {
			if source == destination {
				continue
			}
			value, ok := memoryCopyValueRegister(source, destination)
			if !ok {
				t.Fatalf("memoryCopyValueRegister(%s, %s) found no scratch register", source, destination)
			}
			if value == source || value == destination {
				t.Errorf("memoryCopyValueRegister(%s, %s) reused an input register %s", source, destination, value)
			}
		}
	}
}

func TestCompileFileAcceptsProvenDynamicArrayIndexes(t *testing.T) {
	for _, entry := range []string{
		"DynamicArrayIndex",
		"GuardedSignedIndex",
		"GuardedOrIndex",
		"GuardedUnsignedIndex",
		"JoinedIndex",
		"BoundedLoopIndex",
		"GuardedStructArrayIndex",
	} {
		t.Run(entry, func(t *testing.T) {
			spec, err := testCompileFile("testdata/arrays.go", entry, ebpf.XDP)
			if err != nil {
				t.Fatalf("CompileFile() error = %v", err)
			}
			if spec == nil || len(spec.Instructions) == 0 {
				t.Fatalf("CompileFile() = %#v, want nonempty program", spec)
			}
		})
	}
}

func TestCompiledFunctionPlanRetainsAnalysisProofsAndMeasurements(t *testing.T) {
	compiled, err := compileSource("testdata/arrays.go", "DynamicArrayIndex", ebpf.XDP, true)
	if err != nil {
		t.Fatalf("compile DynamicArrayIndex: %v", err)
	}
	functionPlan, ok := compiled.resourcePlan.FunctionPlans[compiled.moduleIR.Entry]
	if !ok {
		t.Fatal("resource plan omitted entry FunctionPlan")
	}
	if functionPlan.Function != compiled.moduleIR.Entry {
		t.Error("entry FunctionPlan does not retain its semantic IR function")
	}
	if !functionPlan.Budget.Measured || functionPlan.Budget.MeasuredStackBytes <= 0 || functionPlan.Budget.MeasuredInstructionCount <= 0 {
		t.Errorf("entry FunctionPlan has no emitted resource measurements: %+v", functionPlan.Budget)
	}
	foundIndexProof := false
	for _, proof := range functionPlan.Proofs {
		if proof.Rule == ProofMemoryRange && proof.Subject == "indexed memory access" {
			foundIndexProof = true
			if proof.Function == "" || proof.Reason == "" || proof.Position == token.NoPos {
				t.Errorf("indexed memory proof lacks source provenance: %+v", proof)
			}
		}
	}
	if !foundIndexProof {
		t.Errorf("entry FunctionPlan has no index range proof: %+v", functionPlan.Proofs)
	}
}

func TestCompileFileRejectsUnprovenDynamicArrayIndexes(t *testing.T) {
	tests := []struct {
		entry string
		want  string
	}{
		{entry: "UnsafeDynamicIndex", want: "dynamic array or slice index range unknown"},
		{entry: "UnsafeSignedIndex", want: "dynamic array or slice index range unknown"},
		{entry: "UnsafeEqualLengthIndex", want: "dynamic array or slice index range [0, 2]"},
		{entry: "UnsafeJoinIndex", want: "dynamic array or slice index range [0, 2]"},
		{entry: "UnsafeWrappingConversion", want: "dynamic array or slice index range unknown"},
	}
	for _, test := range tests {
		t.Run(test.entry, func(t *testing.T) {
			spec, err := testCompileFile("testdata/arrays.go", test.entry, ebpf.TracePoint)
			if err == nil || spec != nil || !strings.Contains(err.Error(), test.want) || !strings.Contains(err.Error(), "add an explicit bounds check") || !strings.Contains(err.Error(), "arrays.go:") {
				t.Fatalf("CompileFile() = (%v, %v), want located proof error containing %q", spec, err, test.want)
			}
		})
	}
}

func TestCompileCollectionRejectsMapPointerAfterTransitiveWrite(t *testing.T) {
	spec, err := testCompileCollection("testdata/memory.go", "UnsafeStaleMapValue", ebpf.TracePoint)
	if err == nil || spec != nil || !strings.Contains(err.Error(), "map lookup result is not checked against nil") {
		t.Fatalf("CompileCollection() = (%v, %v), want stale map value proof error", spec, err)
	}
}

func TestCompileCollectionKeepsMapPointerProofAcrossUnrelatedWrite(t *testing.T) {
	spec, err := testCompileCollection("testdata/memory.go", "SafeMapValueAfterUnrelatedWrite", ebpf.XDP)
	if err != nil {
		t.Fatalf("CompileCollection() error = %v", err)
	}
	if spec == nil || len(spec.Maps) != 2 {
		t.Fatalf("CompileCollection() = %#v, want both referenced maps", spec)
	}
}

func TestCompileFixedBackedSlices(t *testing.T) {
	for _, entry := range []string{"StaticSlice", "SliceLiteralAlias", "SliceRange", "SliceReslice", "SliceLengthCapacity", "SliceAppendNoGrowth", "SliceAppendOverlap", "SliceAppendFromOtherBacking", "SliceDescriptorSubprogramCall", "SliceDescriptorDynamicSubprogramCall", "SliceDescriptorAggregateResultCall", "SliceIndexSubprogramCall"} {
		t.Run(entry, func(t *testing.T) {
			program, err := compileTestProgram(t, "testdata/slices.go", entry, ebpf.XDP)
			if err != nil {
				t.Fatalf("CompileFile() error = %v", err)
			}
			if program == nil || len(program.Instructions) == 0 {
				t.Fatalf("CompileFile() = %#v, want a nonempty program", program)
			}
		})
	}
	program, err := compileTestProgram(t, "testdata/slices.go", "BoundedDynamicByteSlice", ebpf.XDP)
	if err != nil {
		t.Fatalf("CompileFile() for bounded dynamic make: %v", err)
	}
	if program == nil || len(program.Instructions) == 0 {
		t.Fatalf("bounded dynamic slice program = %#v, want nonempty instructions", program)
	}
	program, err = compileTestProgram(t, "testdata/slices.go", "BoundedDynamicMakeSlice", ebpf.XDP)
	if err != nil {
		t.Fatalf("CompileFile() for bounded dynamic make([]T, n): %v", err)
	}
	if program == nil || len(program.Instructions) == 0 {
		t.Fatalf("bounded dynamic make program = %#v, want nonempty instructions", program)
	}
	program, err = compileTestProgram(t, "testdata/slices.go", "DynamicMakeSliceReslice", ebpf.XDP)
	if err != nil {
		t.Fatalf("CompileFile() for dynamic reslice of bounded make: %v", err)
	}
	if program == nil || len(program.Instructions) == 0 {
		t.Fatalf("dynamic make reslice program = %#v, want nonempty instructions", program)
	}
	program, err = compileTestProgram(t, "testdata/slices.go", "DynamicMakeSliceResliceFromOne", ebpf.XDP)
	if err != nil {
		t.Fatalf("CompileFile() for dynamic reslice with a constant nonzero low offset: %v", err)
	}
	if program == nil || len(program.Instructions) == 0 {
		t.Fatalf("dynamic make reslice with constant low offset = %#v, want nonempty instructions", program)
	}
	program, err = compileTestProgram(t, "testdata/slices.go", "DynamicAppendNoGrowth", ebpf.XDP)
	if err != nil {
		t.Fatalf("CompileFile() for bounded no-growth append: %v", err)
	}
	if program == nil || len(program.Instructions) == 0 {
		t.Fatalf("dynamic append program = %#v, want nonempty instructions", program)
	}
	program, err = compileTestProgram(t, "testdata/slices.go", "SliceDescriptorPhi", ebpf.XDP)
	if err != nil {
		t.Fatalf("CompileFile() for same-backing slice Phi: %v", err)
	}
	if program == nil || len(program.Instructions) == 0 {
		t.Fatalf("slice Phi program = %#v, want nonempty instructions", program)
	}
	program, err = compileTestProgram(t, "testdata/slices.go", "DynamicMakeSliceRange", ebpf.XDP)
	if err != nil {
		t.Fatalf("CompileFile() for range over bounded dynamic slice: %v", err)
	}
	if program == nil || len(program.Instructions) == 0 {
		t.Fatalf("dynamic slice range program = %#v, want nonempty instructions", program)
	}
	for _, test := range []struct {
		entry string
		want  string
	}{
		{entry: "DynamicSliceMake", want: "proven capacity within the eBPF stack budget"},
		{entry: "DynamicSliceIndexWithoutLengthProof", want: "not proven below its runtime length"},
		{entry: "DynamicSliceMakePossiblyNegative", want: "nonnegative length"},
		{entry: "DynamicSliceMakeLengthExceedsCapacity", want: "slice bounds and fixed backing storage"},
		{entry: "DynamicResliceLowOffset", want: "dynamic slice low offset cannot address local stack backing"},
		{entry: "DynamicAppendMayGrow", want: "built-in append requires fixed backing storage with a statically proven no-growth result"},
		{entry: "SliceDescriptorDifferentBackingPhi", want: "slice phi requires one fixed backing across all incoming edges"},
	} {
		t.Run(test.entry+"Rejected", func(t *testing.T) {
			program, err := compileTestProgram(t, "testdata/slices.go", test.entry, ebpf.XDP)
			if err == nil || program != nil || !strings.Contains(err.Error(), test.want) {
				t.Fatalf("CompileFile() = (%v, %v), want error containing %q", program, err, test.want)
			}
		})
	}
}

func TestCompileBuiltinCopyAndClear(t *testing.T) {
	for _, entry := range []string{
		"CopyOverlappingRight",
		"CopyOverlappingLeft",
		"CopyOverlapAllRanges",
		"CopyBoundedDynamicLength",
		"CopyAggregateElements",
		"CopyZeroSizedElements",
		"CopyNilSource",
		"CopyNilDestination",
		"CopyBothNil",
		"ClearNilMapNoop",
		"ClearOnlySliceLength",
		"ClearBoundedDynamicLength",
		"ClearAggregateElements",
	} {
		t.Run(entry, func(t *testing.T) {
			program, err := testCompileFile("testdata/builtins.go", entry, ebpf.XDP)
			if err != nil {
				t.Fatalf("compile builtin entry: %v", err)
			}
			if program == nil || program.Type != ebpf.XDP || len(program.Instructions) == 0 {
				t.Fatalf("program = %#v, want nonempty XDP program", program)
			}
		})
	}
}

func TestBuiltinCopyHostReferences(t *testing.T) {
	right := []uint32{1, 2, 3, 4}
	rightCount := copy(right[1:], right[:3])
	left := []uint32{1, 2, 3, 4}
	leftCount := copy(left[:3], left[1:])
	var nilSource []uint32
	nilSourceDestination := [2]uint32{7, 11}
	nilSourceCount := copy(nilSourceDestination[:], nilSource)
	var nilDestination []uint32
	nilDestinationSource := [2]uint32{7, 11}
	nilDestinationCount := copy(nilDestination, nilDestinationSource[:])
	var nilBothDestination, nilBothSource []uint32
	nilBothCount := copy(nilBothDestination, nilBothSource)
	type record struct {
		value uint32
		kind  uint16
	}
	aggregateSource := [2]record{{value: 0x12345678, kind: 0x3456}, {value: 0xabcdef01, kind: 0x2345}}
	var aggregateDestination [2]record
	aggregateCount := copy(aggregateDestination[:], aggregateSource[:])
	var zeroSizedSource [2]struct{}
	var zeroSizedDestination [3]struct{}
	zeroSizedCount := copy(zeroSizedDestination[:], zeroSizedSource[:])
	shortDestination := make([]uint32, 2)
	shortSource := []uint32{11, 22, 33}
	boundedCopyCount := copy(shortDestination, shortSource)

	tests := []struct {
		name string
		got  []uint32
		want []uint32
	}{
		{name: "overlap toward higher indexes", got: []uint32{uint32(rightCount), right[0], right[1], right[2], right[3]}, want: []uint32{3, 1, 1, 2, 3}},
		{name: "overlap toward lower indexes", got: []uint32{uint32(leftCount), left[0], left[1], left[2], left[3]}, want: []uint32{3, 2, 3, 4, 4}},
		{name: "nil source leaves destination unchanged", got: []uint32{uint32(nilSourceCount), nilSourceDestination[0], nilSourceDestination[1]}, want: []uint32{0, 7, 11}},
		{name: "nil destination copies zero elements", got: []uint32{uint32(nilDestinationCount)}, want: []uint32{0}},
		{name: "both nil copies zero elements", got: []uint32{uint32(nilBothCount)}, want: []uint32{0}},
		{name: "count is the smaller length", got: []uint32{uint32(boundedCopyCount), shortDestination[0], shortDestination[1]}, want: []uint32{2, 11, 22}},
		{name: "aggregate elements copy by value", got: []uint32{uint32(aggregateCount), aggregateDestination[0].value, uint32(aggregateDestination[0].kind), aggregateDestination[1].value, uint32(aggregateDestination[1].kind)}, want: []uint32{2, 0x12345678, 0x3456, 0xabcdef01, 0x2345}},
		{name: "zero-sized elements still return the count", got: []uint32{uint32(zeroSizedCount)}, want: []uint32{2}},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			if !reflect.DeepEqual(test.got, test.want) {
				t.Fatalf("native Go copy reference = %#v, want %#v", test.got, test.want)
			}
		})
	}
	for _, length := range []uint32{0, 1, 3} {
		t.Run(fmt.Sprintf("bounded dynamic length %d", length), func(t *testing.T) {
			destination := make([]uint32, int(length), 3)
			source := []uint32{11, 22, 33}
			count := copy(destination, source)
			var first, second uint32
			if len(destination) > 0 {
				first = destination[0]
			}
			if len(destination) > 1 {
				second = destination[1]
			}
			want := []uint32{length, 0, 0}
			if length > 0 {
				want[1] = 11
			}
			if length > 1 {
				want[2] = 22
			}
			got := []uint32{uint32(count), first, second}
			if !reflect.DeepEqual(got, want) {
				t.Fatalf("native Go bounded copy reference = %#v, want %#v", got, want)
			}
		})
	}
}

func TestBuiltinCopyOverlapLengthsHostReference(t *testing.T) {
	for length := 0; length <= 8; length++ {
		for _, direction := range []struct {
			name        string
			destination int
			source      int
		}{
			{name: "toward higher indexes", destination: 1, source: 0},
			{name: "toward lower indexes", destination: 0, source: 1},
		} {
			t.Run(fmt.Sprintf("%s/length=%d", direction.name, length), func(t *testing.T) {
				var got, want [10]uint32
				for index := range got {
					got[index] = uint32(index*13 + 7)
				}
				want = got
				snapshot := append([]uint32(nil), want[direction.source:direction.source+length]...)
				for index, value := range snapshot {
					want[direction.destination+index] = value
				}
				count := copy(
					got[direction.destination:direction.destination+length],
					got[direction.source:direction.source+length],
				)
				if count != length || !reflect.DeepEqual(got, want) {
					t.Fatalf("native overlapping copy = (count %d, values %v), want (count %d, values %v)", count, got, length, want)
				}
			})
		}
	}
}

func TestBuiltinCopyOverlapAllRangesHostReference(t *testing.T) {
	for arrayLength := 0; arrayLength <= 8; arrayLength++ {
		for destinationStart := 0; destinationStart <= arrayLength; destinationStart++ {
			for destinationEnd := destinationStart; destinationEnd <= arrayLength; destinationEnd++ {
				for sourceStart := 0; sourceStart <= arrayLength; sourceStart++ {
					for sourceEnd := sourceStart; sourceEnd <= arrayLength; sourceEnd++ {
						var got, want [8]uint32
						for index := range got {
							got[index] = uint32(index*17 + 3)
						}
						want = got

						source := want[sourceStart:sourceEnd]
						snapshot := append([]uint32(nil), source...)
						wantCount := min(destinationEnd-destinationStart, sourceEnd-sourceStart)
						copy(want[destinationStart:destinationEnd], snapshot)

						gotCount := copy(
							got[destinationStart:destinationEnd],
							got[sourceStart:sourceEnd],
						)
						if gotCount != wantCount || got != want {
							t.Fatalf(
								"copy(array len %d, dst [%d:%d], src [%d:%d]) = (count %d, %v), want (count %d, %v)",
								arrayLength,
								destinationStart,
								destinationEnd,
								sourceStart,
								sourceEnd,
								gotCount,
								got,
								wantCount,
								want,
							)
						}
					}
				}
			}
		}
	}
}

func TestCompileBuiltinMinMax(t *testing.T) {
	for _, entry := range []string{
		"MinSignedValues",
		"MaxSignedValues",
		"MinUnsignedValues",
		"MaxUnsignedValues",
		"MinNamedSignedValue",
		"MaxSingleValue",
		"MinArgumentsEvaluatedOnceInOrder",
		"StaticMinMixedConstants",
		"StaticMaxIotaConstants",
	} {
		t.Run(entry, func(t *testing.T) {
			program, err := testCompileFile("testdata/builtins.go", entry, ebpf.XDP)
			if err != nil {
				t.Fatalf("compile min/max entry: %v", err)
			}
			if program == nil || program.Type != ebpf.XDP || len(program.Instructions) == 0 {
				t.Fatalf("program = %#v, want nonempty XDP program", program)
			}
		})
	}
}

func TestCompileBuiltinNew(t *testing.T) {
	for _, entry := range []string{
		"NewScalarZero",
		"NewScalarAliasMutation",
		"NewAggregateZero",
		"NewArrayIndex",
		"NewLoopAllocationReset",
	} {
		t.Run(entry, func(t *testing.T) {
			program, err := testCompileFile("testdata/builtins.go", entry, ebpf.XDP)
			if err != nil {
				t.Fatalf("compile new(T) entry: %v", err)
			}
			if program == nil || program.Type != ebpf.XDP || len(program.Instructions) == 0 {
				t.Fatalf("program = %#v, want nonempty XDP program", program)
			}
		})
	}
}

func TestCompileBuiltinNewExpression(t *testing.T) {
	for _, entry := range []string{
		"NewExpressionSnapshot",
		"NewAggregateExpressionSnapshot",
		"NewExpressionEvaluatedOnce",
	} {
		t.Run(entry, func(t *testing.T) {
			program, err := testCompileFile("testdata/builtins.go", entry, ebpf.XDP)
			if err != nil {
				t.Fatalf("compile new(expr) entry: %v", err)
			}
			if program == nil || program.Type != ebpf.XDP || len(program.Instructions) == 0 {
				t.Fatalf("program = %#v, want nonempty XDP program", program)
			}
		})
	}
}

func TestBuiltinNewHostReference(t *testing.T) {
	tests := []struct {
		name string
		got  uint32
		want uint32
	}{
		{name: "scalar zero", got: *new(uint32), want: 0}, //nolint:gocritic // intentionally tests new(T) zero value
		{name: "alias mutation", got: func() uint32 {
			original := new(uint32)
			alias := original
			*alias = 0x12345678
			return *original + *alias
		}(), want: 0x2468acf0},
		{name: "aggregate zero", got: func() uint32 {
			type record struct {
				Count  uint32
				Detail struct {
					Kind  uint8
					Flags [2]uint16
				}
			}
			value := new(record)
			return value.Count + uint32(value.Detail.Kind) + uint32(value.Detail.Flags[0]) + uint32(value.Detail.Flags[1])
		}(), want: 0},
		{name: "array index", got: func() uint32 {
			values := new([3]uint32)
			values[2] = 0x89abcdef
			return values[0] + values[1] + values[2]
		}(), want: 0x89abcdef},
		{name: "allocation reset", got: func() uint32 {
			var sum uint32
			for index := range 3 {
				value := new(uint32)
				*value = uint32(index) + 1
				sum += *value
			}
			return sum
		}(), want: 6},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			if test.got != test.want {
				t.Fatalf("Go new(T) result = %#x, want %#x", test.got, test.want)
			}
		})
	}
}

func TestNewExpressionHostReference(t *testing.T) {
	var seed uint32 = 10
	scalar := new(seed + 1)
	seed = 0
	*scalar += 5
	if *scalar != 16 {
		t.Fatalf("new(expr) scalar snapshot = %d, want 16", *scalar)
	}

	type record struct {
		Count  uint32
		Detail struct {
			Kind  uint8
			Flags [2]uint16
		}
	}
	seed = 4
	aggregate := new(record{
		Count: seed,
		Detail: struct {
			Kind  uint8
			Flags [2]uint16
		}{Kind: uint8(seed), Flags: [2]uint16{uint16(seed + 1), uint16(seed + 2)}},
	})
	seed = 0
	aggregate.Detail.Flags[1]++
	aggregateResult := aggregate.Count + uint32(aggregate.Detail.Kind) + uint32(aggregate.Detail.Flags[0]) + uint32(aggregate.Detail.Flags[1])
	if aggregateResult != 20 {
		t.Fatalf("new(expr) aggregate snapshot = %d, want 20", aggregateResult)
	}

	seed = 10
	var evaluations uint32
	initializer := func() uint32 {
		evaluations++
		return seed + evaluations
	}
	value := new(initializer())
	seed = 0
	*value += 5
	result := *value + evaluations*100
	if result != 116 || evaluations != 1 {
		t.Fatalf("new(expr) evaluated result/count = %d/%d, want 116/1", result, evaluations)
	}
}

func TestCompileBuiltinNewRejectsPointerReturnAcrossSubprogram(t *testing.T) {
	program, err := testCompileFile("testdata/builtins.go", "NewEscapingPointerUnsupported", ebpf.XDP)
	want := "called functions may return one supported scalar, fixed aggregate, bounded string, or statically resolved channel"
	if err == nil || program != nil || !strings.Contains(err.Error(), want) || !strings.Contains(err.Error(), "builtins.go:") {
		t.Fatalf("CompileFile() = (%v, %v), want source-located pointer-result rejection containing %q", program, err, want)
	}
}

func TestCompileRejectsUnprovenPointerArgument(t *testing.T) {
	program, err := testCompileFile("testdata/builtins.go", "NewPointerArgumentNilUnsupported", ebpf.XDP)
	want := "pointer argument must reference proven non-nil local stack storage"
	if err == nil || program != nil || !strings.Contains(err.Error(), want) || !strings.Contains(err.Error(), "builtins.go:") {
		t.Fatalf("CompileFile() = (%v, %v), want source-located pointer proof rejection containing %q", program, err, want)
	}
}

func TestCompileUnsafeAlignof(t *testing.T) {
	for _, entry := range []string{
		"StaticAlignofScalar",
		"StaticAlignofArray",
		"StaticAlignofStruct",
		"StaticAlignofNamedAlias",
		"StaticAlignofGenericInstance",
		"StaticAlignofOperandNotEvaluated",
	} {
		t.Run(entry, func(t *testing.T) {
			program, err := testCompileFile("testdata/unsafe.go", entry, ebpf.XDP)
			if err != nil {
				t.Fatalf("compile unsafe.Alignof entry: %v", err)
			}
			if program == nil || program.Type != ebpf.XDP || len(program.Instructions) == 0 {
				t.Fatalf("program = %#v, want nonempty XDP program", program)
			}
		})
	}
}

func TestCompilePromotedFieldSelectors(t *testing.T) {
	for _, entry := range []string{
		"PromotedSelectorNestedValue",
		"PromotedSelectorShallowShadow",
	} {
		t.Run(entry, func(t *testing.T) {
			program, err := testCompileFile("testdata/structs.go", entry, ebpf.XDP)
			if err != nil {
				t.Fatalf("compile promoted field selector entry: %v", err)
			}
			if program == nil || program.Type != ebpf.XDP || len(program.Instructions) == 0 {
				t.Fatalf("program = %#v, want nonempty XDP program", program)
			}
		})
	}
}

func TestPromotedSelectorHostReference(t *testing.T) {
	type leaf struct{ Value uint32 }
	type middle struct {
		leaf
		Version uint32
	}
	type root struct {
		middle
		Extra uint32
	}
	var nested root
	nested.middle.leaf.Value = 5
	nested.middle.Version = 7
	nested.Extra = 11
	if got, want := nested.Value*10000+nested.Version*100+nested.Extra, uint32(50711); got != want {
		t.Fatalf("nested promoted selectors = %d, want %d", got, want)
	}

	type shadowRoot struct {
		leaf
		Value uint32
	}
	var shadow shadowRoot
	shadow.leaf.Value = 11
	shadow.Value = 29
	if got, want := shadow.leaf.Value+shadow.Value, uint32(40); got != want {
		t.Fatalf("explicit and shallow shadow selectors = %d, want %d", got, want)
	}
}

func TestCompilePromotedFieldKeys(t *testing.T) {
	for _, entry := range []string{"PromotedFieldKey", "PromotedFieldKeyNested"} {
		t.Run(entry, func(t *testing.T) {
			const source = "testdata/structs.go"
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

func TestLargeLocalUsesCompilerScratchpad(t *testing.T) {
	object, metrics, err := newCompiler().CompileObjectWithMetrics(
		"testdata/memory.go", "LargeLocalScratchpad", ebpf.XDP,
		&Options{License: "GPL", EnableBTF: true},
	)
	if err != nil {
		t.Fatalf("compile large local: %v", err)
	}
	if len(metrics) < 2 {
		t.Fatalf("backend metrics = %#v, want entry and large-local helper measurements", metrics)
	}
	for _, metric := range metrics {
		if metric.StackBytes > maxStackBytes {
			t.Fatalf("function %s uses %d stack bytes, want at most %d", metric.Function, metric.StackBytes, maxStackBytes)
		}
	}
	collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("parse large-local object: %v", err)
	}
	var scratchName string
	for name, spec := range collection.Maps {
		if strings.HasPrefix(name, "ruraq_s_") {
			if scratchName != "" {
				t.Fatalf("scratchpad maps = %q and %q, want one map", scratchName, name)
			}
			scratchName = name
			if spec.Type != ebpf.PerCPUArray || spec.KeySize != 4 || spec.MaxEntries != 1 || spec.ValueSize < 1024 {
				t.Fatalf("scratchpad map %q = %#v, want a one-entry per-CPU array large enough for the local", name, spec)
			}
		}
	}
	if scratchName == "" {
		t.Fatal("object has no compiler-managed per-CPU scratchpad map")
	}
	program := collection.Programs["LargeLocalScratchpad"]
	if program == nil {
		t.Fatalf("object programs = %v, want LargeLocalScratchpad", collection.Programs)
	}
	foundLookup := false
	for _, instruction := range program.Instructions {
		if instruction.IsLoadFromMap() && instruction.Reference() == scratchName {
			foundLookup = true
			break
		}
	}
	if !foundLookup {
		t.Fatalf("program has no map relocation for scratchpad %q", scratchName)
	}
}

func TestLargeLocalScratchpadRejectsEscapes(t *testing.T) {
	for _, test := range []struct {
		entry string
		want  string
	}{
		{entry: "LargeLocalScratchpadGlobalEscape", want: "pointer retention would require unsupported heap allocation"},
		{entry: "LargeLocalScratchpadReturnEscape", want: "called functions may return one supported scalar"},
	} {
		test := test
		t.Run(test.entry, func(t *testing.T) {
			program, err := testCompileFile("testdata/memory.go", test.entry, ebpf.XDP)
			if err == nil || program != nil || !strings.Contains(err.Error(), test.want) {
				t.Fatalf("CompileFile() = (%#v, %v), want scratchpad escape rejection", program, err)
			}
		})
	}
}

func TestCombinedLocalsPromoteToScratchpadAtFrameBudget(t *testing.T) {
	object, metrics, err := newCompiler().CompileObjectWithMetrics(
		"testdata/memory.go", "CombinedLocalScratchpad", ebpf.XDP,
		&Options{License: "GPL", EnableBTF: true},
	)
	if err != nil {
		t.Fatalf("compile combined locals: %v", err)
	}
	if len(metrics) != 1 || metrics[0].StackBytes > scratchFrameBudget {
		t.Fatalf("backend metrics = %#v, want a frame no larger than %d bytes", metrics, scratchFrameBudget)
	}
	collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("parse combined-local object: %v", err)
	}
	var found bool
	for name, spec := range collection.Maps {
		if strings.HasPrefix(name, "ruraq_s_") {
			found = true
			if spec.Type != ebpf.PerCPUArray || spec.ValueSize < 300 {
				t.Fatalf("scratchpad map %q = %#v, want a per-CPU array containing a promoted local", name, spec)
			}
		}
	}
	if !found {
		t.Fatal("combined locals did not produce a compiler-managed scratchpad")
	}
}

func TestPromotedFieldKeysHostReference(t *testing.T) {
	type leaf struct{ Value uint32 }
	type outer struct{ leaf }
	type middle struct{ leaf }
	type root struct{ middle }

	const want uint32 = 99
	if got := (outer{Value: 99}).Value; got != want {
		t.Errorf("promoted field key = %d, want %d", got, want)
	}
	if got := (root{Value: 99}).Value; got != want {
		t.Errorf("nested promoted field key = %d, want %d", got, want)
	}
}

func TestUnsafeAlignofHostReference(t *testing.T) {
	type alignedWord uint64
	type alignedWordAlias = alignedWord
	type alignedCell[T any] struct{ Value T }
	type padded struct {
		Byte  uint8
		Value uint32
	}

	cases := []struct {
		name string
		got  uintptr
		want uintptr
	}{
		{name: "scalar", got: unsafe.Alignof(uint64(0)), want: 8},
		{name: "array", got: unsafe.Alignof([3]uint16{}), want: 2},
		{name: "struct", got: unsafe.Alignof(padded{}), want: unsafe.Alignof(uint32(0))},
		{name: "named alias", got: unsafe.Alignof(alignedWordAlias(0)), want: 8},
		{name: "generic instance", got: unsafe.Alignof(alignedCell[uint64]{}), want: 8},
	}
	var calls uint32
	observe := func() uint32 { //nolint:staticcheck // intentionally passed unevaluated to unsafe.Alignof
		calls++
		return 0
	}
	cases = append(cases, struct {
		name string
		got  uintptr
		want uintptr
	}{name: "operand not evaluated", got: unsafe.Alignof(observe()) + uintptr(calls), want: 4})

	for _, test := range cases {
		t.Run(test.name, func(t *testing.T) {
			if test.got != test.want {
				t.Fatalf("unsafe.Alignof result = %d, want %d", test.got, test.want)
			}
		})
	}
	if calls != 0 {
		t.Fatalf("unsafe.Alignof evaluated its operand %d times, want 0", calls)
	}
}

func TestCompileUnsafeSliceData(t *testing.T) {
	for _, entry := range []string{
		"UnsafeSliceDataOffset",
		"UnsafeSliceDataZeroLengthWithCapacity",
		"UnsafeSliceDataMakeZeroLengthWithCapacity",
		"UnsafeSliceDataNil",
		"UnsafeAddPositiveOffset",
		"UnsafeAddNegativeOffset",
		"UnsafeSliceLocalPrefix",
		"UnsafeSliceNilZero",
		"UnsafeSliceZeroLengthNonNil",
	} {
		t.Run(entry, func(t *testing.T) {
			program, err := compileTestProgram(t, "testdata/unsafe.go", entry, ebpf.XDP)
			if err != nil {
				t.Fatalf("compile %s: %v", entry, err)
			}
			if program == nil || len(program.Instructions) == 0 {
				t.Fatalf("compiled program = %#v, want nonempty XDP program", program)
			}
		})
	}
}

func TestUnsafeSliceDataHostReferenceSemantics(t *testing.T) {
	t.Run("nonzero slice offset", func(t *testing.T) {
		backing := [4]uint32{3, 5, 7, 11}
		*unsafe.SliceData(backing[1:3]) += 9
		if backing[1] != 14 || backing[0] != 3 || backing[2] != 7 {
			t.Fatalf("backing after first-element mutation = %v", backing)
		}
	})
	t.Run("zero length but positive capacity", func(t *testing.T) {
		backing := [2]uint32{17, 29}
		*unsafe.SliceData(backing[:0]) += 3
		if backing != [2]uint32{20, 29} {
			t.Fatalf("backing after mutation = %v, want [20 29]", backing)
		}
	})
	t.Run("nil slice", func(t *testing.T) {
		var empty []uint32
		if unsafe.SliceData(empty) != nil {
			t.Fatal("unsafe.SliceData(nil) is non-nil")
		}
	})
}

func TestUnsafeAddHostReferenceSemantics(t *testing.T) {
	t.Run("positive offset", func(t *testing.T) {
		backing := [3]uint32{3, 5, 7}
		second := (*uint32)(unsafe.Add(unsafe.Pointer(unsafe.SliceData(backing[:])), unsafe.Sizeof(backing[0])))
		*second += 9
		if backing != [3]uint32{3, 14, 7} {
			t.Fatalf("backing after mutation = %v, want [3 14 7]", backing)
		}
	})
	t.Run("negative offset", func(t *testing.T) {
		backing := [3]uint32{3, 5, 7}
		first := (*uint32)(unsafe.Add(unsafe.Pointer(&backing[1]), -4))
		*first += 9
		if backing != [3]uint32{12, 5, 7} {
			t.Fatalf("backing after mutation = %v, want [12 5 7]", backing)
		}
	})
}

func TestUnsafeSliceHostReferenceSemantics(t *testing.T) {
	t.Run("local backing and exact descriptor", func(t *testing.T) {
		backing := [4]uint32{2, 3, 5, 7}
		values := unsafe.Slice(&backing[1], 2)
		values[1] += 9
		if values[0] != 3 || values[1] != 14 || len(values) != 2 || cap(values) != 2 {
			t.Fatalf("values/backing = %v/%v, want [3 14]/[2 3 14 7]", values, backing)
		}
	})
	t.Run("nil pointer and zero length", func(t *testing.T) {
		values := unsafe.Slice((*uint32)(nil), 0)
		if values != nil || len(values) != 0 || cap(values) != 0 {
			t.Fatalf("unsafe.Slice(nil, 0) = %#v, len=%d cap=%d", values, len(values), cap(values))
		}
	})
	t.Run("non-nil pointer and zero length", func(t *testing.T) {
		backing := [1]uint32{11}
		values := unsafe.Slice(&backing[0], 0)
		if values == nil || len(values) != 0 || cap(values) != 0 {
			t.Fatalf("unsafe.Slice(non-nil, 0) = %#v, len=%d cap=%d", values, len(values), cap(values))
		}
	})
}

func TestCompileUnsafeSliceDataRejectsUnspecifiedCapacityAndOtherUnsafeCalls(t *testing.T) {
	for _, test := range []struct {
		entry string
		want  string
	}{
		{entry: "UnsafeSliceDataCapZeroRejected", want: "unsafe.SliceData requires a proven positive slice capacity"},
		{entry: "UnsafeAddDynamicOffsetRejected", want: "unsafe.Add offset must be a representable integer constant"},
		{entry: "UnsafeAddOutsideAllocationRejected", want: "unsafe.Add result must remain within a live local allocation"},
		{entry: "UnsafeSliceDynamicLengthRejected", want: "unsafe.Slice length must be a representable integer constant"},
		{entry: "UnsafeSlicePastAllocationRejected", want: "unsafe.Slice requires a live local pointer and a length within its allocation"},
		{entry: "UnsafeSliceNilPositiveRejected", want: "unsafe.Slice requires a live local pointer and a length within its allocation"},
	} {
		t.Run(test.entry, func(t *testing.T) {
			_, err := compileTestProgram(t, "testdata/unsafe.go", test.entry, ebpf.XDP)
			if err == nil || !strings.Contains(err.Error(), test.want) {
				t.Fatalf("compile error = %v, want substring %q", err, test.want)
			}
		})
	}
}

func TestKernel_Memory_MapPointerLifetime(t *testing.T) {
	subject(t, subjectMemory)
	t.Parallel()
	requireKernelTests(t)
	collection, err := kernelTestCollection(t, "internal/testdata/memory.go", "SafeMapValueAfterUnrelatedWrite", ebpf.XDP)
	if permissionUnavailable(err) {
		t.Fatalf("kernel XDP collection loading is unavailable in the enabled integration job: %v", err)
	}
	if err != nil {
		t.Fatalf("load map-pointer program: %v", err)
	}
	if err := collection.Maps["DynamicIndexMap"].Update(uint32(7), uint32(0xfedcba98), ebpf.UpdateAny); err != nil {
		t.Fatalf("seed looked-up map value: %v", err)
	}
	program := collection.Programs["SafeMapValueAfterUnrelatedWrite"]
	for _, test := range []struct {
		name       string
		key        uint32
		wantAction uint32
		wantValue  uint32
		wantWrite  uint32
	}{
		{name: "hit survives an update to another map", key: 7, wantAction: testXDPPass, wantValue: 0xfedcba98, wantWrite: 1},
		{name: "miss does not publish or update", key: 9, wantAction: testXDPDrop},
	} {
		t.Run(test.name, func(t *testing.T) {
			if err := collection.Maps["OtherIdxMap"].Update(uint32(0), uint32(0), ebpf.UpdateAny); err != nil {
				t.Fatalf("reset unrelated map: %v", err)
			}
			packet := xdpPacketWords(0, test.key)
			output := make([]byte, len(packet))
			gotAction, err := kernelProgramRun(t, program, &ebpf.RunOptions{Data: packet, DataOut: output})
			if err != nil {
				t.Fatalf("run map-pointer program: %v", err)
			}
			wantOutput := bytes.Clone(packet)
			binary.LittleEndian.PutUint32(wantOutput, test.wantValue)
			if gotAction != test.wantAction || !bytes.Equal(output, wantOutput) {
				t.Fatalf("XDP result/output = %d/%x, want %d/%x", gotAction, output, test.wantAction, wantOutput)
			}
			var gotWrite uint32
			if err := collection.Maps["OtherIdxMap"].Lookup(uint32(0), &gotWrite); err != nil {
				t.Fatalf("read unrelated map entry: %v", err)
			}
			if gotWrite != test.wantWrite {
				t.Fatalf("unrelated map value = %d, want %d", gotWrite, test.wantWrite)
			}
		})
	}
}

func TestCompileCopySliceStartOffsetUsesElementUnits(t *testing.T) {
	object, err := testCompileObject("testdata/memory.go", "CopyThenClearAliasedSlice", ebpf.XDP, &Options{License: "GPL"})
	if err != nil {
		t.Fatal(err)
	}
	spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatal(err)
	}
	program := spec.Programs["CopyThenClearAliasedSlice"]
	if program == nil {
		t.Fatal("compiled object is missing CopyThenClearAliasedSlice")
	}
	inCopyTail := false
	sawElementOffset := false
	for _, ins := range program.Instructions {
		if sym := ins.Symbol(); sym != "" {
			inCopyTail = strings.Contains(sym, "effectsCopyTail")
		}
		if !inCopyTail {
			continue
		}
		if ins.OpCode == asm.Add.Op(asm.ImmSource) && ins.Dst == asm.R1 {
			if ins.Constant == 16 {
				t.Fatalf("effectsCopyTail double-scaled []uint32 startOffset by elementSize: %v", ins)
			}
			if ins.Constant == 4 {
				sawElementOffset = true
			}
		}
	}
	if !sawElementOffset {
		t.Fatal("expected effectsCopyTail to offset destination pointer by 4 bytes for destination[1:]")
	}
}

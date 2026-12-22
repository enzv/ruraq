// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package internal

import (
	"go/types"
	"reflect"
	"strings"
	"testing"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/asm"
)

func TestNormalizeElidesOnlyCurrentCanonicalRegisterValues(t *testing.T) {
	var backend backend
	backend.collectMetrics = true
	backend.allowCanonicalElision = true
	backend.symbolAliases = make(map[string]string)
	type_ := types.Typ[types.Uint8]

	backend.rememberCanonical(asm.R0, type_)
	backend.normalize(asm.R0, type_)
	if len(backend.code) != 0 {
		t.Fatalf("canonical value emitted %d instructions, want none", len(backend.code))
	}
	if backend.metrics.normalizationRequests != 1 || backend.metrics.normalizationElided != 2 {
		t.Fatalf("metrics after elision = %+v, want one request and two elided instructions", backend.metrics)
	}

	backend.emit(asm.Mov.Imm(asm.R0, 0x100))
	backend.normalize(asm.R0, type_)
	if got, want := len(backend.code), 3; got != want {
		t.Fatalf("instructions after register write = %d, want %d", got, want)
	}
	if backend.metrics.normalizations != 1 || backend.metrics.normalizationInstructions != 2 {
		t.Fatalf("metrics after register write = %+v, want one normalization of two instructions", backend.metrics)
	}

	backend.rememberCanonical(asm.R0, type_)
	backend.mark("join")
	backend.normalize(asm.R0, type_)
	if got, want := len(backend.code), 5; got != want {
		t.Fatalf("instructions after control-flow join = %d, want %d", got, want)
	}
}

func TestHasControlFlowCycle(t *testing.T) {
	newFunction := func(blockCount int) (*FunctionIR, []*BlockIR) {
		function := &FunctionIR{}
		blocks := make([]*BlockIR, blockCount)
		for index := range blocks {
			blocks[index] = &BlockIR{Function: function, Index: index}
		}
		function.Blocks = blocks
		return function, blocks
	}

	_, acyclic := newFunction(2)
	acyclic[0].Successors = []*BlockIR{acyclic[1]}

	_, selfLoop := newFunction(1)
	selfLoop[0].Successors = []*BlockIR{selfLoop[0]}

	_, multiBlockLoop := newFunction(3)
	multiBlockLoop[0].Successors = []*BlockIR{multiBlockLoop[1]}
	multiBlockLoop[1].Successors = []*BlockIR{multiBlockLoop[2]}
	multiBlockLoop[2].Successors = []*BlockIR{multiBlockLoop[1]}

	unreachableFunction, unreachable := newFunction(3)
	unreachable[0].Successors = []*BlockIR{unreachable[1]}
	// The cycle is present in the function but unreachable from its entry block.
	unreachableLoop := unreachable[2]
	unreachableLoop.Successors = []*BlockIR{unreachableLoop}

	tests := []struct {
		name   string
		blocks []*BlockIR
		want   bool
	}{
		{
			name:   "acyclic",
			blocks: acyclic,
			want:   false,
		},
		{
			name:   "self loop",
			blocks: selfLoop,
			want:   true,
		},
		{
			name:   "multi block loop",
			blocks: multiBlockLoop,
			want:   true,
		},
		{
			name:   "unreachable loop",
			blocks: unreachableFunction.Blocks,
			want:   false,
		},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			if got := hasControlFlowCycleIR(test.blocks); got != test.want {
				t.Fatalf("hasControlFlowCycleIR() = %t, want %t", got, test.want)
			}
		})
	}
}

func TestLoweringEmitsOnlyReferencedPhiEdgeStubs(t *testing.T) {
	function := &FunctionIR{}
	from := &BlockIR{Function: function, Index: 0}
	selected := &BlockIR{Function: function, Index: 1}
	unselected := &BlockIR{Function: function, Index: 2}
	function.Blocks = []*BlockIR{from, selected, unselected}
	selected.Predecessors = []*BlockIR{from}
	unselected.Predecessors = []*BlockIR{from}
	selected.Instructions = []*InstructionIR{{
		Operation: IROpPhi,
		PhiEdges:  []PhiEdgeIR{{Pred: from, Value: 1}},
	}}
	unselected.Instructions = []*InstructionIR{{
		Operation: IROpPhi,
		PhiEdges:  []PhiEdgeIR{{Pred: from, Value: 1}},
	}}

	backend := &backend{edgeLabels: make(map[string]string)}
	used := backend.edgeLabelIR(from, selected)
	if used == "" {
		t.Fatal("selected phi edge has no stub label")
	}
	if got := backend.emittedEdgeLabelIR(from, selected); got != used {
		t.Fatalf("selected edge label = %q, want %q", got, used)
	}
	if got := backend.emittedEdgeLabelIR(from, unselected); got != "" {
		t.Fatalf("unselected edge unexpectedly has an emitted stub label %q", got)
	}
}

func TestTupleResultsHaveSameBlockExtractsIR(t *testing.T) {
	function := &FunctionIR{Values: []*ValueIR{nil}}
	block := &BlockIR{Function: function}
	function.Blocks = []*BlockIR{block}
	call := &InstructionIR{ID: 1, Operation: IROpCall, Block: block}
	first := &InstructionIR{ID: 2, Operation: IROpExtract, Block: block}
	second := &InstructionIR{ID: 3, Operation: IROpExtract, Block: block}
	function.Values = append(function.Values,
		&ValueIR{ID: 1, Users: []*InstructionIR{first, second}},
		&ValueIR{ID: 2}, &ValueIR{ID: 3})
	block.Instructions = []*InstructionIR{call, first, second}
	if !tupleResultsHaveSameBlockExtractsIR(function, call) {
		t.Fatal("consecutive tuple extracts were not marked reusable")
	}
	intervening := &InstructionIR{ID: 4, Operation: IROpCall, Block: block}
	block.Instructions = []*InstructionIR{call, intervening, first, second}
	if tupleResultsHaveSameBlockExtractsIR(function, call) {
		t.Fatal("tuple storage was marked reusable across an intervening call")
	}
}

func TestCompileXDPParallelPhi(t *testing.T) {
	first, err := compileTestProgram(t, "testdata/control_flow.go", "ParallelAssignmentCycle", ebpf.XDP)
	if err != nil {
		t.Fatal(err)
	}
	second, err := compileTestProgram(t, "testdata/control_flow.go", "ParallelAssignmentCycle", ebpf.XDP)
	if err != nil {
		t.Fatal(err)
	}
	if first.Type != ebpf.XDP || !reflect.DeepEqual(first.Instructions, second.Instructions) {
		t.Fatal("parallel-Phi program has wrong type or nondeterministic instructions")
	}
	var conditionalBranches, stackEdgeWrites int
	for _, instruction := range first.Instructions {
		if instruction.OpCode.Class() == asm.Jump32Class || instruction.OpCode.Class() == asm.JumpClass {
			if instruction.OpCode.JumpOp() != asm.Call && instruction.OpCode.JumpOp() != asm.Exit && instruction.OpCode.JumpOp() != asm.Ja {
				conditionalBranches++
			}
		}
		if instruction.OpCode == asm.StoreMemOp(asm.DWord) && instruction.Dst == asm.R10 {
			stackEdgeWrites++
		}
	}
	if conditionalBranches < 3 || stackEdgeWrites < 3 {
		t.Fatalf("parallel-Phi lowering lacks edge control or stack values: branches=%d stores=%d", conditionalBranches, stackEdgeWrites)
	}
}

func TestNormalizeIntegerConstant(t *testing.T) {
	tests := []struct {
		name  string
		value int64
		type_ types.Type
		want  int64
	}{
		{name: "signed 8-bit sign extension", value: 0xff, type_: types.Typ[types.Int8], want: -1},
		{name: "unsigned 8-bit truncation", value: 0x1ff, type_: types.Typ[types.Uint8], want: 0xff},
		{name: "signed 16-bit sign extension", value: 0x8000, type_: types.Typ[types.Int16], want: -0x8000},
		{name: "unsigned 16-bit truncation", value: 0x1ffff, type_: types.Typ[types.Uint16], want: 0xffff},
		{name: "signed 32-bit sign extension", value: 0x80000000, type_: types.Typ[types.Int32], want: -0x80000000},
		{name: "unsigned 32-bit preservation", value: 0xffffffff, type_: types.Typ[types.Uint32], want: 0xffffffff},
		{name: "64-bit preservation", value: -1, type_: types.Typ[types.Int64], want: -1},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			if got := normalizeIntegerConstant(test.value, test.type_); got != test.want {
				t.Fatalf("normalizeIntegerConstant(%#x, %s) = %#x, want %#x", test.value, test.type_, got, test.want)
			}
		})
	}
}

func TestCompileStaticStringAndUnsafeConstants(t *testing.T) {
	for _, test := range []struct {
		source string
		entry  string
	}{
		{source: "testdata/strings.go", entry: "StaticStringLength"},
		{source: "testdata/strings.go", entry: "StaticStringComparison"},
		{source: "testdata/unsafe.go", entry: "StaticUnsafeLayout"},
	} {
		t.Run(test.entry, func(t *testing.T) {
			program, err := testCompileFile(test.source, test.entry, ebpf.XDP)
			if err != nil {
				t.Fatalf("CompileFile() error = %v", err)
			}
			if program == nil || len(program.Instructions) == 0 {
				t.Fatalf("CompileFile() = %#v, want a nonempty program", program)
			}
		})
	}
}

func TestCompileDivisionWithNonZeroProof(t *testing.T) {
	for _, entry := range []string{"DivideUnsigned", "RemainderUnsigned", "DivideSigned", "RemainderSigned"} {
		t.Run(entry, func(t *testing.T) {
			program, err := compileTestProgram(t, "testdata/integers.go", entry, ebpf.XDP)
			if err != nil {
				t.Fatalf("CompileFile() error = %v", err)
			}
			if program == nil || len(program.Instructions) == 0 {
				t.Fatalf("CompileFile() = %#v, want nonempty program", program)
			}
		})
	}
	program, err := testCompileFile("testdata/integers.go", "DivideWithoutProof", ebpf.XDP)
	if err == nil || program != nil || !strings.Contains(err.Error(), "division or remainder by zero is not proven unreachable") || !strings.Contains(err.Error(), "integers.go:") {
		t.Fatalf("CompileFile() = (%v, %v), want an unproven division rejection", program, err)
	}
}

func TestCompileUnaryAndBitClearOperators(t *testing.T) {
	for _, entry := range []string{"UnaryIntegerOperators", "BitClear32", "BitClear64"} {
		t.Run(entry, func(t *testing.T) {
			program, err := compileTestProgram(t, "testdata/integers.go", entry, ebpf.XDP)
			if err != nil {
				t.Fatalf("CompileFile() error = %v", err)
			}
			if program == nil || len(program.Instructions) == 0 {
				t.Fatalf("CompileFile() = %#v, want nonempty program", program)
			}
		})
	}
}

func TestCompileXDPScalarBoundaries(t *testing.T) {
	first, err := compileTestProgram(t, "testdata/integers.go", "ScalarBoundaries", ebpf.XDP)
	if err != nil {
		t.Fatal(err)
	}
	second, err := compileTestProgram(t, "testdata/integers.go", "ScalarBoundaries", ebpf.XDP)
	if err != nil {
		t.Fatal(err)
	}
	if !reflect.DeepEqual(first.Instructions, second.Instructions) {
		t.Fatal("repeated scalar-boundary compilation returned different instructions")
	}
	if len(first.Instructions) == 0 {
		t.Fatal("scalar-boundary program has no instructions")
	}
}

func TestCompilePacketIntegerSemantics(t *testing.T) {
	tests := []struct {
		file  string
		entry string
	}{
		{file: "testdata/integers.go", entry: "ScalarBoundaries"},
		{file: "testdata/integers.go", entry: "IntegerBitwiseMask"},
		{file: "testdata/integers.go", entry: "ShortCircuitAnd"},
		{file: "testdata/integers.go", entry: "ShortCircuitOr"},
		{file: "testdata/integers.go", entry: "ShiftVariable"},
		{file: "testdata/integers.go", entry: "SignedShift"},
		{file: "testdata/control_flow.go", entry: "ParallelAssignmentCycle"},
	}
	for _, test := range tests {
		t.Run(test.entry, func(t *testing.T) {
			spec, err := testCompileFile(test.file, test.entry, ebpf.XDP)
			if err != nil {
				t.Fatalf("CompileFile() error = %v", err)
			}
			if spec == nil || spec.Type != ebpf.XDP || spec.Name != test.entry || len(spec.Instructions) == 0 {
				t.Fatalf("CompileFile() = %#v, want nonempty XDP program %q", spec, test.entry)
			}
		})
	}
}

func TestCompileFileRejectsSignedRuntimeShiftCount(t *testing.T) {
	spec, err := testCompileFile("testdata/integers.go", "SignedShiftCount", ebpf.TracePoint)
	if err == nil || spec != nil || !strings.Contains(err.Error(), "runtime shift counts must be unsigned") || !strings.Contains(err.Error(), "integers.go:") {
		t.Fatalf("CompileFile() = (%v, %v), want signed-shift-count error", spec, err)
	}
}

func TestVerifyEmittedInstructionsK2SafetyRules(t *testing.T) {
	valid := asm.Instructions{
		asm.StoreImm(asm.R10, -8, 42, asm.DWord),
		asm.LoadMem(asm.R0, asm.R10, -8, asm.DWord),
		asm.Return(),
	}
	attrs, err := analyzeAndVerifyInstructions(valid, 8, true)
	if err != nil {
		t.Fatalf("valid program rejected: %v", err)
	}
	if len(attrs) != len(valid) {
		t.Fatalf("len(attrs) = %d, want %d", len(attrs), len(valid))
	}
	if attrs[0].regs[asm.R1].class != VerifierContextPointer || attrs[0].regs[asm.R10].class != VerifierStackPointer {
		t.Fatalf("entry attrs = R1:%v R10:%v, want Context/Stack", attrs[0].regs[asm.R1].class, attrs[0].regs[asm.R10].class)
	}
	if attrs[1].liveOutRegs&regMaskBit(asm.R0) == 0 {
		t.Fatalf("expected R0 live-out before Return, got mask %#x", attrs[1].liveOutRegs)
	}

	negatives := []struct {
		name  string
		insns asm.Instructions
		want  string
	}{
		{
			name: "StoreImm to Ctx pointer",
			insns: asm.Instructions{
				asm.StoreImm(asm.R1, 0, 1, asm.Word),
				asm.Mov.Imm(asm.R0, 0),
				asm.Return(),
			},
			want: "StoreImm on context pointer",
		},
		{
			name: "misaligned stack store",
			insns: asm.Instructions{
				asm.StoreImm(asm.R10, -12, 0, asm.DWord),
				asm.Mov.Imm(asm.R0, 0),
				asm.Return(),
			},
			want: "misaligned stack store",
		},
		{
			name: "ALU32 on pointer",
			insns: asm.Instructions{
				asm.Mov.Reg32(asm.R0, asm.R1),
				asm.Return(),
			},
			want: "32-bit ALU on pointer",
		},
		{
			name: "post-call R1 read",
			insns: asm.Instructions{
				asm.FnGetCurrentPidTgid.Call(),
				asm.Mov.Reg(asm.R0, asm.R1),
				asm.Return(),
			},
			want: "uninitialized register",
		},
		{
			name: "write to R10",
			insns: asm.Instructions{
				asm.Mov.Imm(asm.R10, 0),
				asm.Mov.Imm(asm.R0, 0),
				asm.Return(),
			},
			want: "read-only frame pointer R10",
		},
		{
			name: "uninitialized stack read",
			insns: asm.Instructions{
				asm.LoadMem(asm.R0, asm.R10, -8, asm.DWord),
				asm.Return(),
			},
			want: "uninitialized stack byte",
		},
		{
			name: "unreachable instruction",
			insns: asm.Instructions{
				asm.Mov.Imm(asm.R0, 0),
				asm.Return(),
				asm.Mov.Imm(asm.R0, 1),
			},
			want: "unreachable insn",
		},
	}
	for _, tc := range negatives {
		t.Run(tc.name, func(t *testing.T) {
			err := verifyEmittedInstructions(tc.insns, 64)
			if err == nil || !strings.Contains(err.Error(), tc.want) {
				t.Fatalf("verifyEmittedInstructions(%s) = %v, want %q", tc.name, err, tc.want)
			}
		})
	}
}

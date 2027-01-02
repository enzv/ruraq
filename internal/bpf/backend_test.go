// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package bpf

import (
	"bytes"
	"go/constant"
	"go/token"
	"go/types"
	"testing"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/asm"
	"github.com/cilium/ebpf/btf"

	"ruraq.dev/internal/isa"
	"ruraq.dev/internal/mir"
)

func TestNormalizeElidesOnlyCurrentCanonicalRegisterValues(t *testing.T) {
	var b backend
	b.collectMetrics = true
	b.allowCanonicalElision = true
	b.symbolAliases = make(map[string]string)
	type_ := types.Typ[types.Uint8]

	b.rememberCanonical(asm.R0, type_)
	b.normalize(asm.R0, type_)
	if len(b.code) != 0 {
		t.Fatalf("canonical value emitted %d instructions, want none", len(b.code))
	}
	if b.metrics.normalizationRequests != 1 || b.metrics.normalizationElided != 1 {
		t.Fatalf("metrics after elision = %+v, want one request and one elided instruction", b.metrics)
	}

	b.emit(asm.Mov.Imm(asm.R0, 0x100))
	b.normalize(asm.R0, type_)
	if got, want := len(b.code), 2; got != want {
		t.Fatalf("instructions after register write = %d, want %d", got, want)
	}
	if b.metrics.normalizations != 1 || b.metrics.normalizationInstructions != 1 {
		t.Fatalf("metrics after register write = %+v, want one normalization of one instruction", b.metrics)
	}

	b.rememberCanonical(asm.R0, type_)
	b.mark("join")
	b.normalize(asm.R0, type_)
	if got, want := len(b.code), 3; got != want {
		t.Fatalf("instructions after control-flow join = %d, want %d", got, want)
	}
}

func TestEmitScalarLoadAndNormalizeCanonicalWidths(t *testing.T) {
	// Unsigned narrow loads (uint8/uint16/uint32) already zero-extend and must
	// not emit redundant normalization instructions; bool and signed types must.
	loadCases := []struct {
		name      string
		typ       types.Type
		wantInsns int
		storeVal  uint64
		wantR0    uint64
	}{
		{"uint8", types.Typ[types.Uint8], 1, 0xff, 0xff},
		{"uint16", types.Typ[types.Uint16], 1, 0xbeef, 0xbeef},
		{"uint32", types.Typ[types.Uint32], 1, 0xdeadbeef, 0xdeadbeef},
		{"uint64", types.Typ[types.Uint64], 1, 0x123456789abcdef0, 0x123456789abcdef0},
		{"bool_noncanonical_mem", types.Typ[types.Bool], 2, 0x03, 0x01},
		{"bool_even_mem", types.Typ[types.Bool], 2, 0x02, 0x00},
		{"int8_neg", types.Typ[types.Int8], 3, 0xfe, ^uint64(1)},
		{"int16_neg", types.Typ[types.Int16], 3, 0x8000, 0xffffffffffff8000},
		{"int32_neg", types.Typ[types.Int32], 3, 0x80000000, 0xffffffff80000000},
	}
	for _, tc := range loadCases {
		t.Run("load_"+tc.name, func(t *testing.T) {
			var b backend
			b.sizes = types.SizesFor("gc", "amd64")
			b.allowCanonicalElision = true
			b.symbolAliases = make(map[string]string)
			b.emitScalarLoad(asm.R0, asm.R10, -8, tc.typ)
			if len(b.code) != tc.wantInsns {
				t.Fatalf("emitScalarLoad(%s) emitted %d insns (%v), want %d", tc.name, len(b.code), b.code, tc.wantInsns)
			}
			// A subsequent normalize of the same type must elide (canonical recorded).
			before := len(b.code)
			b.normalize(asm.R0, tc.typ)
			if len(b.code) != before {
				t.Fatalf("subsequent normalize(%s) emitted %d extra insns, want 0", tc.name, len(b.code)-before)
			}
			prog := append(asm.Instructions(nil), b.code...)
			prog = append(prog, asm.Return())
			var st isa.VMState
			st.Regs[asm.R10] = isa.MaxStackBytes
			for i := range 8 {
				st.Stack[isa.MaxStackBytes-8+i] = byte(tc.storeVal >> (8 * i))
			}
			if err := isa.Interpret(prog, &st, 32); err != nil {
				t.Fatalf("interpret(%s): %v", tc.name, err)
			}
			if st.Regs[asm.R0] != tc.wantR0 {
				t.Fatalf("load(%s): R0 = %#x, want %#x", tc.name, st.Regs[asm.R0], tc.wantR0)
			}
		})
	}

	// Verify normalize() without leading Mov.Reg32 produces exact 64-bit results
	// even when input has dirty high bits (bits 32..63 set).
	normCases := []struct {
		name      string
		typ       types.Type
		wantInsns int
		in        uint64
		want      uint64
	}{
		{"bool_dirty_hi", types.Typ[types.Bool], 1, 0xffffffff000000ff, 1},
		{"uint8_dirty_hi", types.Typ[types.Uint8], 1, 0xffffffff123456ab, 0xab},
		{"uint16_dirty_hi", types.Typ[types.Uint16], 1, 0xffffffff1234abcd, 0xabcd},
		{"uint32_dirty_hi", types.Typ[types.Uint32], 1, 0xffffffff87654321, 0x87654321},
		{"int8_dirty_hi_neg", types.Typ[types.Int8], 2, 0x1234567800000080, 0xffffffffffffff80},
		{"int8_dirty_hi_pos", types.Typ[types.Int8], 2, 0xffffffffffffff7f, 0x7f},
		{"int16_dirty_hi_neg", types.Typ[types.Int16], 2, 0x1234567800008001, 0xffffffffffff8001},
		{"int32_dirty_hi_neg", types.Typ[types.Int32], 2, 0x0000000080000001, 0xffffffff80000001},
		{"int32_dirty_hi_pos", types.Typ[types.Int32], 2, 0xffffffff7fffffff, 0x7fffffff},
	}
	for _, tc := range normCases {
		t.Run("norm_"+tc.name, func(t *testing.T) {
			var b backend
			b.symbolAliases = make(map[string]string)
			b.normalize(asm.R0, tc.typ)
			if len(b.code) != tc.wantInsns {
				t.Fatalf("normalize(%s) emitted %d insns (%v), want %d", tc.name, len(b.code), b.code, tc.wantInsns)
			}
			prog := append(asm.Instructions(nil), b.code...)
			prog = append(prog, asm.Return())
			var st isa.VMState
			st.Regs[asm.R0] = tc.in
			if err := isa.Interpret(prog, &st, 32); err != nil {
				t.Fatalf("interpret(%s): %v", tc.name, err)
			}
			if st.Regs[asm.R0] != tc.want {
				t.Fatalf("normalize(%s, %#x) = %#x, want %#x", tc.name, tc.in, st.Regs[asm.R0], tc.want)
			}
		})
	}
}

func TestFrameAccountingReconcilesPaddingAndClasses(t *testing.T) {
	var f stackFrame
	f.track = true
	if _, err := f.allocClass(FrameClassLocal, 5, 1); err != nil {
		t.Fatal(err)
	}
	if _, err := f.allocClass(FrameClassSpill, 8, 8); err != nil {
		t.Fatal(err)
	}
	if _, err := f.allocClass(FrameClassCallSave, 32, 8); err != nil {
		t.Fatal(err)
	}
	acc := f.accounting()
	if err := acc.Reconcile(); err != nil {
		t.Fatalf("Reconcile() failed: %v", err)
	}
	if acc.FinalBytes != 48 || acc.PayloadBytes != 45 || acc.PaddingBytes != 3 {
		t.Fatalf("accounting = (final=%d payload=%d pad=%d), want (48, 45, 3)", acc.FinalBytes, acc.PayloadBytes, acc.PaddingBytes)
	}
	if acc.ByClass[FrameClassLocal] != 5 || acc.ByClass[FrameClassSpill] != 8 || acc.ByClass[FrameClassCallSave] != 32 {
		t.Fatalf("unexpected ByClass: %+v", acc.ByClass)
	}
	// Verify tampering with FinalBytes causes Reconcile() to fail with zero residual tolerance.
	bad := acc
	bad.FinalBytes++
	if err := bad.Reconcile(); err == nil {
		t.Fatalf("Reconcile() accepted unexplained 1-byte residual")
	}
}

func TestSubprogramCallPreservesR6ToR9WithoutManualSaveArea(t *testing.T) {
	// 1. emitSubprogramCall must emit only the BPF call instruction with zero
	// FrameClassCallSave reservation.
	var b backend
	b.frame.track = true
	b.symbolAliases = make(map[string]string)
	if err := b.emitSubprogramCall("callee_fn"); err != nil {
		t.Fatalf("emitSubprogramCall: %v", err)
	}
	if len(b.code) != 1 || b.code[0].OpCode.JumpOp() != asm.Call || b.code[0].Reference() != "callee_fn" {
		t.Fatalf("emitSubprogramCall emitted %v, want single Call.Label(callee_fn)", b.code)
	}
	if acc := b.frame.accounting(); acc.FinalBytes != 0 || acc.ByClass[FrameClassCallSave] != 0 {
		t.Fatalf("unexpected call save frame accounting: %+v", acc)
	}

	// 2. Verify isa.Verify clears packet bounds proof across subprogram call.
	initRegs := isa.InitialVerifyRegsForContract(true, ebpf.XDP)
	pktProg := asm.Instructions{
		asm.Mov.Reg(asm.R6, asm.R1),
		asm.LoadMem(asm.R2, asm.R6, 0, asm.Word),
		asm.LoadMem(asm.R3, asm.R6, 4, asm.Word),
		asm.Mov.Reg(asm.R4, asm.R2),
		asm.Add.Imm(asm.R4, 8),
		asm.JGT.Reg(asm.R4, asm.R3, "drop"),
		asm.Call.Label("sub_mut"),
		asm.LoadMem(asm.R2, asm.R6, 0, asm.Word),
		asm.LoadMem(asm.R3, asm.R6, 4, asm.Word),
		asm.Mov.Reg(asm.R4, asm.R2),
		asm.Add.Imm(asm.R4, 8),
		asm.JGT.Reg(asm.R4, asm.R3, "drop"),
		asm.Mov.Imm(asm.R0, 2),
		asm.Return(),
		asm.Mov.Imm(asm.R0, 1).WithSymbol("drop"),
		asm.Return(),
	}
	attrs, err := isa.AnalyzeAndVerifyWithOptions(pktProg, 0, initRegs, isa.VerifyOptions{})
	if err != nil {
		t.Fatalf("AnalyzeAndVerifyWithOptions(pktProg): %v", err)
	}
	if attrs[11].PacketValidatedBytes != 0 {
		t.Fatalf("post-subprogram PacketValidatedBytes = %d, want 0", attrs[11].PacketValidatedBytes)
	}
}

func TestLocalCanonicalElisionBarriersInCyclicRegions(t *testing.T) {
	u8 := types.Typ[types.Uint8]

	// 1. Direct WithSymbol attachment clears canonical facts (loop header barrier).
	t.Run("DirectSymbolClearsFacts", func(t *testing.T) {
		var b backend
		b.allowCanonicalElision = true
		b.symbolAliases = make(map[string]string)
		b.rememberCanonical(asm.R0, u8)
		b.emit(asm.Mov.Reg(asm.R1, asm.R2).WithSymbol("loop_hdr"))
		before := len(b.code)
		b.normalize(asm.R0, u8)
		if len(b.code) == before {
			t.Fatalf("WithSymbol did not clear canonical fact for R0")
		}
	})

	// 2. Conditional branch, jump, and call act as conservative straight-line barriers.
	t.Run("BranchAndCallBarriers", func(t *testing.T) {
		for _, tc := range []struct {
			name string
			ins  asm.Instruction
		}{
			{"branch", asm.JEq.Imm(asm.R2, 0, "target")},
			{"jump", asm.Ja.Label("target")},
			{"call", asm.FnGetSmpProcessorId.Call()},
		} {
			var b backend
			b.allowCanonicalElision = true
			b.symbolAliases = make(map[string]string)
			b.rememberCanonical(asm.R6, u8)
			b.emit(tc.ins)
			before := len(b.code)
			b.normalize(asm.R6, u8)
			if len(b.code) == before {
				t.Fatalf("%s did not clear canonical fact on R6", tc.name)
			}
		}
	})

	// 3. Atomic fetch/xchg writes Src (and CmpXchg writes R0) and must invalidate them.
	t.Run("AtomicFetchInvalidatesSrc", func(t *testing.T) {
		var b backend
		b.allowCanonicalElision = true
		b.symbolAliases = make(map[string]string)
		b.rememberCanonical(asm.R2, u8)
		b.emit(asm.Xchg.Mem(asm.R1, asm.R2, asm.DWord, 0))
		before := len(b.code)
		b.normalize(asm.R2, u8)
		if len(b.code) == before {
			t.Fatalf("atomic Xchg did not invalidate canonical fact on Src register R2")
		}
	})

	// 4. Loop with back-edge writing 0x100 must NOT elide header normalization,
	// while a repeated normalization inside the straight-line body IS elided.
	t.Run("LoopBackEdgeDirtyValuePreserved", func(t *testing.T) {
		var b backend
		b.sizes = types.SizesFor("gc", "amd64")
		b.allowCanonicalElision = true
		b.symbolAliases = make(map[string]string)
		b.emit(asm.Mov.Imm(asm.R6, 0x05))
		b.normalize(asm.R6, u8) // R6 canonical u8 before loop
		b.emit(asm.Mov.Imm(asm.R7, 2)) // trip counter = 2
		b.mark("loop_hdr")
		// Header must normalize R6 because back-edge sets R6 = 0x105!
		hdrBefore := len(b.code)
		b.normalize(asm.R6, u8)
		if len(b.code) == hdrBefore {
			t.Fatalf("header normalization was wrongly elided across loop_hdr label")
		}
		// Second normalization immediately inside straight-line body IS elided.
		bodyBefore := len(b.code)
		b.normalize(asm.R6, u8)
		if len(b.code) != bodyBefore {
			t.Fatalf("straight-line body repeated normalization was not elided")
		}
		b.emit(
			asm.Add.Imm(asm.R6, 0x100), // dirty upper byte on back-edge
			asm.Sub.Imm(asm.R7, 1),
			asm.JNE.Imm(asm.R7, 0, "loop_hdr"),
			asm.Mov.Reg(asm.R0, asm.R6),
			asm.Return(),
		)
		var st isa.VMState
		if err := isa.Interpret(b.code, &st, 64); err != nil {
			t.Fatalf("interpret loop: %v", err)
		}
		// Trip 1: R6 = 5 -> norm 5 -> +0x100 = 0x105; Trip 2: norm 5 -> +0x100 = 0x105.
		if st.Regs[asm.R0] != 0x105 {
			t.Fatalf("loop result R0 = %#x, want 0x105", st.Regs[asm.R0])
		}
	})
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

	b := &backend{edgeLabels: make(map[string]string)}
	used := b.edgeLabelIR(from, selected)
	if used == "" {
		t.Fatal("selected phi edge has no stub label")
	}
	if got := b.emittedEdgeLabelIR(from, selected); got != used {
		t.Fatalf("selected edge label = %q, want %q", got, used)
	}
	if got := b.emittedEdgeLabelIR(from, unselected); got != "" {
		t.Fatalf("unselected edge unexpectedly has an emitted stub label %q", got)
	}
}

func installIterNumTestHost(t *testing.T) {
	t.Helper()
}

func buildSyntheticIterNumBTF(t *testing.T) *btf.Spec {
	t.Helper()
	builder, err := btf.NewBuilder(IterNumKfuncBTFTypes(), nil)
	if err != nil {
		t.Fatalf("btf.NewBuilder(IterNumKfuncBTFTypes) = %v", err)
	}
	raw, err := builder.Marshal(nil, nil)
	if err != nil {
		t.Fatalf("builder.Marshal() = %v", err)
	}
	spec, err := btf.LoadSpecFromReader(bytes.NewReader(raw))
	if err != nil {
		t.Fatalf("btf.LoadSpecFromReader() = %v", err)
	}
	return spec
}

type testIRBuilder struct {
	fn *FunctionIR
}

func newTestIRFunc(name string, params, results []*types.Var) *testIRBuilder {
	sig := types.NewSignatureType(nil, nil, nil, types.NewTuple(params...), types.NewTuple(results...), false)
	fn := &FunctionIR{
		Name:      name,
		PkgPath:   "example.com/test",
		Signature: sig,
		Values:    []*ValueIR{nil},
	}
	for i, p := range params {
		id := ValueID(len(fn.Values))
		fn.Values = append(fn.Values, &ValueIR{
			ID:       id,
			Kind:     ValParam,
			Name:     p.Name(),
			Type:     p.Type(),
			Function: fn,
			Index:    i,
		})
		fn.Params = append(fn.Params, id)
	}
	return &testIRBuilder{fn: fn}
}

func (tb *testIRBuilder) newBlock() *BlockIR {
	b := &BlockIR{Function: tb.fn, Index: len(tb.fn.Blocks)}
	tb.fn.Blocks = append(tb.fn.Blocks, b)
	return b
}

func (tb *testIRBuilder) constInt(v int64, typ types.Type) ValueID {
	return tb.fn.NewConst(constant.MakeInt64(v), typ)
}

func (tb *testIRBuilder) addInst(b *BlockIR, op IROperation, typ types.Type, tok token.Token, args ...ValueID) *InstructionIR {
	var id ValueID
	if typ != nil {
		id = ValueID(len(tb.fn.Values))
	}
	inst := &InstructionIR{
		ID:        id,
		Operation: op,
		Type:      typ,
		Token:     tok,
		Args:      args,
		Block:     b,
	}
	if typ != nil {
		tb.fn.Values = append(tb.fn.Values, &ValueIR{
			ID:       id,
			Kind:     ValInstr,
			Type:     typ,
			Function: tb.fn,
			Def:      inst,
		})
	}
	b.Instructions = append(b.Instructions, inst)
	for _, arg := range args {
		if v := tb.fn.Value(arg); v != nil {
			v.Users = append(v.Users, inst)
		}
	}
	return inst
}

func (tb *testIRBuilder) addPhi(b *BlockIR, typ types.Type, edges ...PhiEdgeIR) *InstructionIR {
	id := ValueID(len(tb.fn.Values))
	inst := &InstructionIR{
		ID:        id,
		Operation: IROpPhi,
		Type:      typ,
		PhiEdges:  edges,
		Block:     b,
	}
	tb.fn.Values = append(tb.fn.Values, &ValueIR{
		ID:       id,
		Kind:     ValInstr,
		Type:     typ,
		Function: tb.fn,
		Def:      inst,
	})
	b.Instructions = append(b.Instructions, inst)
	return inst
}

func (tb *testIRBuilder) finishPhiUsers() {
	for _, blk := range tb.fn.Blocks {
		for _, inst := range blk.Instructions {
			if inst.Operation != IROpPhi {
				continue
			}
			for _, edge := range inst.PhiEdges {
				if v := tb.fn.Value(edge.Value); v != nil {
					v.Users = append(v.Users, inst)
				}
			}
		}
	}
}

func (tb *testIRBuilder) addJump(from, to *BlockIR) *InstructionIR {
	inst := &InstructionIR{Operation: IROpJump, Targets: []*BlockIR{to}, Block: from}
	from.Instructions = append(from.Instructions, inst)
	from.Successors = append(from.Successors, to)
	to.Predecessors = append(to.Predecessors, from)
	return inst
}

func (tb *testIRBuilder) addIf(from *BlockIR, cond ValueID, tBlk, fBlk *BlockIR) *InstructionIR {
	inst := &InstructionIR{Operation: IROpIf, Args: []ValueID{cond}, Targets: []*BlockIR{tBlk, fBlk}, Block: from}
	from.Instructions = append(from.Instructions, inst)
	if v := tb.fn.Value(cond); v != nil {
		v.Users = append(v.Users, inst)
	}
	from.Successors = append(from.Successors, tBlk, fBlk)
	tBlk.Predecessors = append(tBlk.Predecessors, from)
	fBlk.Predecessors = append(fBlk.Predecessors, from)
	return inst
}

func (tb *testIRBuilder) addReturn(b *BlockIR, vals ...ValueID) *InstructionIR {
	inst := &InstructionIR{Operation: IROpReturn, Args: vals, Block: b}
	b.Instructions = append(b.Instructions, inst)
	for _, vID := range vals {
		if v := tb.fn.Value(vID); v != nil {
			v.Users = append(v.Users, inst)
		}
	}
	return inst
}

func countKfuncCalls(insns asm.Instructions) map[string]int {
	counts := make(map[string]int)
	for _, inst := range insns {
		if inst.IsKfuncCall() {
			counts[inst.Reference()]++
		}
	}
	return counts
}

func lowerTestSubprogram(
	t *testing.T,
	fn *FunctionIR,
	analysis *functionAnalysis,
	iterLoops map[*BlockIR]*IterNumLoop,
	callSites []CallSitePlan,
	extraPlans map[*FunctionIR]FunctionPlan,
	extraSyms map[*FunctionIR]string,
) (*Backend, asm.Instructions) {
	t.Helper()
	sizes := types.SizesFor("gc", "amd64")
	abi, err := mir.PlanSubprogramABISignature(fn.Signature, nil, sizes, false, nil, nil)
	if err != nil {
		t.Fatalf("PlanSubprogramABISignature(%s) = %v", fn.Name, err)
	}
	plans := map[*FunctionIR]FunctionPlan{
		fn: {
			Function:  fn,
			Entry:     false,
			HasABI:    true,
			ABI:       abi,
			CallSites: callSites,
		},
	}
	for k, v := range extraPlans {
		plans[k] = v
	}
	syms := map[*FunctionIR]string{fn: "test_" + fn.Name}
	for k, v := range extraSyms {
		syms[k] = v
	}
	if analysis == nil {
		analysis = &functionAnalysis{IrFunction: fn}
	}
	b, err := NewBackend(BackendConfig{
		Function:      fn,
		Fset:          token.NewFileSet(),
		Sizes:         sizes,
		PackagePath:   "ruraq.dev",
		FunctionSym:   "test_" + fn.Name,
		Entry:         false,
		Contract:      programContract{Kind: ebpf.XDP, Name: "xdp"},
		CallSymbols:   syms,
		FunctionPlans: plans,
		Analysis:      analysis,
		IterNumLoops:  iterLoops,
	})
	if err != nil {
		t.Fatalf("NewBackend(%s) = %v", fn.Name, err)
	}
	insns, err := b.Lower()
	if err != nil {
		t.Fatalf("Lower(%s) = %v", fn.Name, err)
	}
	initRegs := isa.InitialVerifyRegsForContract(false, ebpf.XDP)
	if _, err := isa.AnalyzeAndVerifyWithInit(insns, int16(b.FrameBytes()), initRegs); err != nil {
		t.Fatalf("AnalyzeAndVerifyWithInit(%s) = %v\n%s", fn.Name, err, insns)
	}
	return b, insns
}

func TestIterNumBTFAndContracts(t *testing.T) {
	if err := ValidateKernelContractCatalog(); err != nil {
		t.Fatalf("ValidateKernelContractCatalog() = %v", err)
	}
	spec := buildSyntheticIterNumBTF(t)
	for _, sym := range []string{mir.BPFIterNumNewKfunc, mir.BPFIterNumNextKfunc, mir.BPFIterNumDestroyKfunc} {
		if _, err := ValidateKfuncBTFPrototype(sym, spec); err != nil {
			t.Fatalf("ValidateKfuncBTFPrototype(%s) = %v", sym, err)
		}
	}
}

func buildSimpleCountedLoop(name string, boundConst int64, dynamicBound bool) (*FunctionIR, *functionAnalysis, *mir.IterNumLoop) {
	intType := types.Typ[types.Int]
	var params []*types.Var
	if dynamicBound {
		params = []*types.Var{types.NewVar(token.NoPos, nil, "n", intType)}
	}
	tb := newTestIRFunc(name, params, []*types.Var{types.NewVar(token.NoPos, nil, "", intType)})
	pre := tb.newBlock()
	hdr := tb.newBlock()
	body := tb.newBlock()
	exit := tb.newBlock()

	zero := tb.constInt(0, intType)
	one := tb.constInt(1, intType)
	var bound ValueID
	if dynamicBound {
		bound = tb.fn.Params[0]
	} else {
		bound = tb.constInt(boundConst, intType)
	}

	tb.addJump(pre, hdr)
	iPhi := tb.addPhi(hdr, intType, PhiEdgeIR{Pred: pre, Value: zero})
	sumPhi := tb.addPhi(hdr, intType, PhiEdgeIR{Pred: pre, Value: zero})
	cond := tb.addInst(hdr, IROpBinOp, types.Typ[types.Bool], token.LSS, iPhi.ID, bound)
	hdrTerm := tb.addIf(hdr, cond.ID, body, exit)

	nextSum := tb.addInst(body, IROpBinOp, intType, token.ADD, sumPhi.ID, iPhi.ID)
	nextI := tb.addInst(body, IROpBinOp, intType, token.ADD, iPhi.ID, one)
	tb.addJump(body, hdr)

	iPhi.PhiEdges = append(iPhi.PhiEdges, PhiEdgeIR{Pred: body, Value: nextI.ID})
	sumPhi.PhiEdges = append(sumPhi.PhiEdges, PhiEdgeIR{Pred: body, Value: nextSum.ID})
	tb.finishPhiUsers()

	tb.addReturn(exit, sumPhi.ID)

	analysis := &functionAnalysis{
		IrFunction:    tb.fn,
		StateBeforeIR: make(map[*InstructionIR]flowStateIR),
	}
	if dynamicBound {
		analysis.StateBeforeIR[hdrTerm] = flowStateIR{
			Ranges: map[ValueID]integerRange{
				bound: mir.IntRange(0, 100_000),
			},
		}
	}
	loop := &mir.IterNumLoop{
		Header:     hdr,
		Preheader:  pre,
		Body:       body,
		Exit:       exit,
		Latch:      body,
		IndexValue: iPhi.ID,
		IndexType:  intType,
		Start:      zero,
		End:        bound,
		CondInst:   cond,
		StepInst:   nextI,
		BodyBlocks: map[*BlockIR]bool{hdr: true, body: true},
	}
	return tb.fn, analysis, loop
}

func TestIterNumLoweringLargeConstantAndSmallClassic(t *testing.T) {
	installIterNumTestHost(t)

	t.Run("large constant loop uses bpf_iter_num", func(t *testing.T) {
		fn, analysis, loop := buildSimpleCountedLoop("largeConst", 50_000, false)
		b, insns := lowerTestSubprogram(t, fn, analysis, map[*BlockIR]*mir.IterNumLoop{loop.Header: loop}, nil, nil, nil)
		if !b.UsesIterNum() {
			t.Fatal("expected backend.UsesIterNum() == true")
		}
		counts := countKfuncCalls(insns)
		if counts[mir.BPFIterNumNewKfunc] != 1 || counts[mir.BPFIterNumNextKfunc] != 1 || counts[mir.BPFIterNumDestroyKfunc] != 1 {
			t.Fatalf("unexpected kfunc call counts = %+v, want 1 each\n%s", counts, insns)
		}
	})

	t.Run("runtime bounded loop uses bpf_iter_num", func(t *testing.T) {
		fn, analysis, loop := buildSimpleCountedLoop("runtimeBounded", 0, true)
		b, insns := lowerTestSubprogram(t, fn, analysis, map[*BlockIR]*mir.IterNumLoop{loop.Header: loop}, nil, nil, nil)
		if !b.UsesIterNum() {
			t.Fatal("expected backend.UsesIterNum() == true")
		}
		counts := countKfuncCalls(insns)
		if counts[mir.BPFIterNumNewKfunc] != 1 || counts[mir.BPFIterNumNextKfunc] != 1 || counts[mir.BPFIterNumDestroyKfunc] != 1 {
			t.Fatalf("unexpected kfunc call counts = %+v, want 1 each\n%s", counts, insns)
		}
	})

	t.Run("small constant loop stays classic portable BPF", func(t *testing.T) {
		fn, analysis, _ := buildSimpleCountedLoop("smallConst", 16, false)
		b, insns := lowerTestSubprogram(t, fn, analysis, nil, nil, nil, nil)
		if b.UsesIterNum() {
			t.Fatal("expected backend.UsesIterNum() == false for small loop")
		}
		counts := countKfuncCalls(insns)
		if len(counts) != 0 {
			t.Fatalf("small loop emitted unexpected kfunc calls %+v\n%s", counts, insns)
		}
	})
}

func TestIterNumLoweringBreakEarlyReturnAndDefer(t *testing.T) {
	installIterNumTestHost(t)
	intType := types.Typ[types.Int]
	sizes := types.SizesFor("gc", "amd64")

	// Tiny deferred helper subprogram: func cleanup() {}
	cleanupTB := newTestIRFunc("cleanup", nil, nil)
	cleanupBlk := cleanupTB.newBlock()
	cleanupTB.addReturn(cleanupBlk)
	cleanupABI, err := mir.PlanSubprogramABISignature(cleanupTB.fn.Signature, nil, sizes, false, nil, nil)
	if err != nil {
		t.Fatalf("PlanSubprogramABISignature(cleanup) = %v", err)
	}

	tb := newTestIRFunc("loopBreakReturnDefer", nil, []*types.Var{types.NewVar(token.NoPos, nil, "", intType)})
	pre := tb.newBlock()
	hdr := tb.newBlock()
	body := tb.newBlock()
	checkRet := tb.newBlock()
	earlyRet := tb.newBlock()
	latch := tb.newBlock()
	exit := tb.newBlock()

	zero := tb.constInt(0, intType)
	one := tb.constInt(1, intType)
	seven := tb.constInt(7, intType)
	thirteen := tb.constInt(13, intType)
	bound := tb.constInt(50_000, intType)

	// Register defer cleanup() in preheader before entering loop.
	fnValID := ValueID(len(tb.fn.Values))
	tb.fn.Values = append(tb.fn.Values, &ValueIR{
		ID:       fnValID,
		Kind:     ValFunc,
		Type:     cleanupTB.fn.Signature,
		Function: tb.fn,
		Callee:   cleanupTB.fn,
	})
	deferInst := &InstructionIR{
		Operation: IROpDefer,
		Block:     pre,
		Call: &CallCommonIR{
			Value:        fnValID,
			StaticCallee: cleanupTB.fn,
		},
	}
	pre.Instructions = append(pre.Instructions, deferInst)
	tb.fn.Calls = []*CallEdgeIR{{Caller: tb.fn, Callee: cleanupTB.fn, CallSite: deferInst, Kind: mir.CallDeferred}}
	tb.addJump(pre, hdr)

	iPhi := tb.addPhi(hdr, intType, PhiEdgeIR{Pred: pre, Value: zero})
	sumPhi := tb.addPhi(hdr, intType, PhiEdgeIR{Pred: pre, Value: zero})
	cond := tb.addInst(hdr, IROpBinOp, types.Typ[types.Bool], token.LSS, iPhi.ID, bound)
	tb.addIf(hdr, cond.ID, body, exit)

	// if i == 7 { break }
	isBreak := tb.addInst(body, IROpBinOp, types.Typ[types.Bool], token.EQL, iPhi.ID, seven)
	tb.addIf(body, isBreak.ID, exit, checkRet)

	// if i == 13 { return sum }
	isRet := tb.addInst(checkRet, IROpBinOp, types.Typ[types.Bool], token.EQL, iPhi.ID, thirteen)
	tb.addIf(checkRet, isRet.ID, earlyRet, latch)

	// earlyRet: rundefers; return sumPhi
	tb.addInst(earlyRet, IROpRunDefers, nil, token.ILLEGAL)
	tb.addReturn(earlyRet, sumPhi.ID)

	// latch: sum += i; i++; goto hdr
	nextSum := tb.addInst(latch, IROpBinOp, intType, token.ADD, sumPhi.ID, iPhi.ID)
	nextI := tb.addInst(latch, IROpBinOp, intType, token.ADD, iPhi.ID, one)
	tb.addJump(latch, hdr)

	iPhi.PhiEdges = append(iPhi.PhiEdges, PhiEdgeIR{Pred: latch, Value: nextI.ID})
	sumPhi.PhiEdges = append(sumPhi.PhiEdges, PhiEdgeIR{Pred: latch, Value: nextSum.ID})
	tb.finishPhiUsers()

	// exit: rundefers; return sumPhi
	tb.addInst(exit, IROpRunDefers, nil, token.ILLEGAL)
	tb.addReturn(exit, sumPhi.ID)

	analysis := &functionAnalysis{IrFunction: tb.fn}
	fnLoops := map[*BlockIR]*mir.IterNumLoop{
		hdr: {
			Header:     hdr,
			Preheader:  pre,
			Body:       body,
			Exit:       exit,
			Latch:      latch,
			IndexValue: iPhi.ID,
			IndexType:  intType,
			Start:      zero,
			End:        bound,
			CondInst:   cond,
			StepInst:   nextI,
			BodyBlocks: map[*BlockIR]bool{hdr: true, body: true, checkRet: true, earlyRet: true, latch: true},
		},
	}
	callSites := []CallSitePlan{
		{
			Kind:       mir.CallDeferred,
			Layout:     cleanupABI,
			IR:         CallSiteIRPlan{Site: deferInst, Callee: cleanupTB.fn, Layout: cleanupABI},
			CallSiteIR: deferInst,
			CalleeIR:   cleanupTB.fn,
		},
	}
	extraPlans := map[*FunctionIR]FunctionPlan{
		cleanupTB.fn: {Function: cleanupTB.fn, Entry: false, HasABI: true, ABI: cleanupABI},
	}
	extraSyms := map[*FunctionIR]string{cleanupTB.fn: "test_cleanup"}
	_, insns := lowerTestSubprogram(t, tb.fn, analysis, fnLoops, callSites, extraPlans, extraSyms)

	counts := countKfuncCalls(insns)
	if counts[mir.BPFIterNumNewKfunc] != 1 || counts[mir.BPFIterNumNextKfunc] != 1 {
		t.Fatalf("unexpected new/next counts = %+v\n%s", counts, insns)
	}
	// Normal exit + break + early return = 3 distinct destroy edges.
	if counts[mir.BPFIterNumDestroyKfunc] != 3 {
		t.Fatalf("bpf_iter_num_destroy count = %d, want 3 (normal exit, break, early return)\n%s", counts[mir.BPFIterNumDestroyKfunc], insns)
	}
}

func TestIterNumLoweringNestedLIFOUnwind(t *testing.T) {
	installIterNumTestHost(t)
	intType := types.Typ[types.Int]

	tb := newTestIRFunc("nestedLoops", nil, []*types.Var{types.NewVar(token.NoPos, nil, "", intType)})
	pre := tb.newBlock()
	outerHdr := tb.newBlock()
	innerHdr := tb.newBlock()
	innerBody := tb.newBlock()
	earlyRet := tb.newBlock()
	innerLatch := tb.newBlock()
	outerLatch := tb.newBlock()
	outerExit := tb.newBlock()

	zero := tb.constInt(0, intType)
	one := tb.constInt(1, intType)
	bound := tb.constInt(10_000, intType)

	tb.addJump(pre, outerHdr)

	// Outer loop header.
	iPhi := tb.addPhi(outerHdr, intType, PhiEdgeIR{Pred: pre, Value: zero})
	outerSum := tb.addPhi(outerHdr, intType, PhiEdgeIR{Pred: pre, Value: zero})
	outerCond := tb.addInst(outerHdr, IROpBinOp, types.Typ[types.Bool], token.LSS, iPhi.ID, bound)
	tb.addIf(outerHdr, outerCond.ID, innerHdr, outerExit)

	// Inner loop header.
	jPhi := tb.addPhi(innerHdr, intType, PhiEdgeIR{Pred: outerHdr, Value: zero})
	innerSum := tb.addPhi(innerHdr, intType, PhiEdgeIR{Pred: outerHdr, Value: outerSum.ID})
	innerCond := tb.addInst(innerHdr, IROpBinOp, types.Typ[types.Bool], token.LSS, jPhi.ID, bound)
	tb.addIf(innerHdr, innerCond.ID, innerBody, outerLatch)

	// Inside inner body: if i == j { return innerSum } (exits BOTH inner & outer!).
	eq := tb.addInst(innerBody, IROpBinOp, types.Typ[types.Bool], token.EQL, iPhi.ID, jPhi.ID)
	tb.addIf(innerBody, eq.ID, earlyRet, innerLatch)

	tb.addReturn(earlyRet, innerSum.ID)

	nextInnerSum := tb.addInst(innerLatch, IROpBinOp, intType, token.ADD, innerSum.ID, jPhi.ID)
	nextJ := tb.addInst(innerLatch, IROpBinOp, intType, token.ADD, jPhi.ID, one)
	tb.addJump(innerLatch, innerHdr)

	nextI := tb.addInst(outerLatch, IROpBinOp, intType, token.ADD, iPhi.ID, one)
	tb.addJump(outerLatch, outerHdr)

	iPhi.PhiEdges = append(iPhi.PhiEdges, PhiEdgeIR{Pred: outerLatch, Value: nextI.ID})
	outerSum.PhiEdges = append(outerSum.PhiEdges, PhiEdgeIR{Pred: outerLatch, Value: innerSum.ID})
	jPhi.PhiEdges = append(jPhi.PhiEdges, PhiEdgeIR{Pred: innerLatch, Value: nextJ.ID})
	innerSum.PhiEdges = append(innerSum.PhiEdges, PhiEdgeIR{Pred: innerLatch, Value: nextInnerSum.ID})
	tb.finishPhiUsers()

	tb.addReturn(outerExit, outerSum.ID)

	analysis := &functionAnalysis{IrFunction: tb.fn}
	fnLoops := map[*BlockIR]*mir.IterNumLoop{
		outerHdr: {
			Header:     outerHdr,
			Preheader:  pre,
			Body:       innerHdr,
			Exit:       outerExit,
			Latch:      outerLatch,
			IndexValue: iPhi.ID,
			IndexType:  intType,
			Start:      zero,
			End:        bound,
			CondInst:   outerCond,
			StepInst:   nextI,
			BodyBlocks: map[*BlockIR]bool{
				outerHdr: true, innerHdr: true, innerBody: true,
				earlyRet: true, innerLatch: true, outerLatch: true,
			},
		},
		innerHdr: {
			Header:     innerHdr,
			Preheader:  outerHdr,
			Body:       innerBody,
			Exit:       outerLatch,
			Latch:      innerLatch,
			IndexValue: jPhi.ID,
			IndexType:  intType,
			Start:      zero,
			End:        bound,
			CondInst:   innerCond,
			StepInst:   nextJ,
			BodyBlocks: map[*BlockIR]bool{
				innerHdr: true, innerBody: true, earlyRet: true, innerLatch: true,
			},
		},
	}

	b, insns := lowerTestSubprogram(t, tb.fn, analysis, fnLoops, nil, nil, nil)
	outerSlot := b.iterNumScopes[outerHdr].slotOff
	innerSlot := b.iterNumScopes[innerHdr].slotOff
	if outerSlot == innerSlot || outerSlot%8 != 0 || innerSlot%8 != 0 {
		t.Fatalf("invalid nested slots outer=%d inner=%d", outerSlot, innerSlot)
	}

	// Verify LIFO destroy order (innerSlot destroyed immediately before outerSlot)
	// on the early-return edge stub!
	var destroyPairs [][2]int16
	var prevDestroySlot int16
	prevDestroyIdx := -100
	for idx, inst := range insns {
		if !inst.IsKfuncCall() || inst.Reference() != mir.BPFIterNumDestroyKfunc {
			continue
		}
		if idx < 1 || insns[idx-1].OpCode.ALUOp() != asm.Add || insns[idx-1].Dst != asm.R1 {
			continue
		}
		slot := int16(insns[idx-1].Constant)
		if idx-prevDestroyIdx <= 4 {
			destroyPairs = append(destroyPairs, [2]int16{prevDestroySlot, slot})
		}
		prevDestroySlot = slot
		prevDestroyIdx = idx
	}
	foundLIFO := false
	for _, pair := range destroyPairs {
		if pair[0] == innerSlot && pair[1] == outerSlot {
			foundLIFO = true
			break
		}
	}
	if !foundLIFO {
		t.Fatalf("expected consecutive LIFO destroy (%d then %d) on nested early return; got pairs %+v\n%s", innerSlot, outerSlot, destroyPairs, insns)
	}
}

func TestRegPairRet16AndValueStructABI(t *testing.T) {
	sizes := types.SizesFor("gc", "amd64")
	u64 := types.Typ[types.Uint64]
	errType := types.Universe.Lookup("error").Type()
	pair16 := types.NewStruct([]*types.Var{
		types.NewField(token.NoPos, nil, "Lo", u64, false),
		types.NewField(token.NoPos, nil, "Hi", u64, false),
	}, nil)
	target74 := &isa.Target{HasRegPairRet16: true}

	// ABI planning: 16B struct-by-value + R0:R2 return, (uint64, error), string.
	pairSig := types.NewSignatureType(nil, nil, nil,
		types.NewTuple(types.NewParam(token.NoPos, nil, "p", pair16)),
		types.NewTuple(types.NewParam(token.NoPos, nil, "", pair16)),
		false)
	pairLayout, err := mir.PlanSubprogramABISignatureForTarget(pairSig, nil, sizes, target74, false, nil, nil)
	if err != nil {
		t.Fatalf("PlanSubprogramABISignatureForTarget(pair16) = %v", err)
	}
	if pairLayout.Kind != RegABI || !pairLayout.RegPair16 {
		t.Fatalf("pair16 layout = %+v, want RegABI with RegPair16", pairLayout)
	}
	if regs := mir.SignatureArgumentRegisterCountForTarget(pairSig, sizes, true); regs != 2 {
		t.Fatalf("pair16 arg registers = %d, want 2", regs)
	}

	errSig := types.NewSignatureType(nil, nil, nil,
		types.NewTuple(types.NewParam(token.NoPos, nil, "x", u64)),
		types.NewTuple(types.NewParam(token.NoPos, nil, "", u64), types.NewParam(token.NoPos, nil, "", errType)),
		false)
	errLayout, err := mir.PlanSubprogramABISignatureForTarget(errSig, nil, sizes, target74, false, nil, nil)
	if err != nil {
		t.Fatalf("PlanSubprogramABISignatureForTarget(u64, error) = %v", err)
	}
	if errLayout.Kind != RegABI || !errLayout.RegPair16 {
		t.Fatalf("(u64, error) layout = %+v, want RegABI with RegPair16", errLayout)
	}

	strSig := types.NewSignatureType(nil, nil, nil,
		types.NewTuple(types.NewParam(token.NoPos, nil, "x", u64)),
		types.NewTuple(types.NewParam(token.NoPos, nil, "", types.Typ[types.String])),
		false)
	strLayout, err := mir.PlanSubprogramABISignatureForTarget(strSig, nil, sizes, target74, false, nil, nil)
	if err != nil {
		t.Fatalf("PlanSubprogramABISignatureForTarget(string) = %v", err)
	}
	if strLayout.Kind != RegABI || !strLayout.RegPair16 {
		t.Fatalf("string return layout = %+v, want RegABI with RegPair16", strLayout)
	}

	// Without HasRegPairRet16, string return falls back to FrameABI.
	strLegacy, err := mir.PlanSubprogramABISignatureForTarget(strSig, nil, sizes, nil, false, nil, nil)
	if err != nil {
		t.Fatalf("PlanSubprogramABISignatureForTarget(string, legacy) = %v", err)
	}
	if strLegacy.Kind != FrameABI || strLegacy.RegPair16 {
		t.Fatalf("legacy string return layout = %+v, want FrameABI without RegPair16", strLegacy)
	}

	// End-to-end BPF lowering of func(p Pair16) Pair16 in R1:R2 -> R0:R2.
	tb := newTestIRFunc("echoPair16",
		[]*types.Var{types.NewParam(token.NoPos, nil, "p", pair16)},
		[]*types.Var{types.NewParam(token.NoPos, nil, "", pair16)})
	entry := tb.newBlock()
	entry.Instructions = append(entry.Instructions, &InstructionIR{
		Block:     entry,
		Operation: IROpReturn,
		Args:      []ValueID{tb.fn.Params[0]},
	})
	plan := FunctionPlan{
		Function: tb.fn,
		HasABI:   true,
		ABI:      pairLayout,
	}
	b, err := NewBackend(BackendConfig{
		Function:      tb.fn,
		Fset:          token.NewFileSet(),
		Sizes:         sizes,
		PackagePath:   "example.com/test",
		FunctionSym:   "echoPair16",
		Target:        target74,
		FunctionPlans: map[*FunctionIR]FunctionPlan{tb.fn: plan},
		Analysis:      &FunctionAnalysis{IrFunction: tb.fn},
	})
	if err != nil {
		t.Fatalf("NewBackend(echoPair16) = %v", err)
	}
	insns, err := b.Lower()
	if err != nil {
		t.Fatalf("Lower(echoPair16) = %v", err)
	}
	initRegs := isa.InitialVerifyRegs(false)
	attrs, err := isa.AnalyzeAndVerifyWithOptions(insns, int16(b.FrameBytes()), initRegs, isa.VerifyOptions{
		MaxStackBytes:   isa.MaxStackBytes,
		HasRegPairRet16: true,
	})
	if err != nil {
		t.Fatalf("AnalyzeAndVerifyWithOptions(echoPair16) = %v\n%s", err, insns)
	}
	if len(attrs) < 2 || attrs[len(attrs)-2].LiveOutRegs&(1<<asm.R2) == 0 {
		t.Fatalf("echoPair16 Exit did not keep R2 live; pre-exit attr=%+v\n%s", attrs[len(attrs)-2], insns)
	}

	// End-to-end BPF lowering of func(x uint64) (uint64, error) returning in R0:R2.
	tbErr := newTestIRFunc("retErrPair",
		[]*types.Var{types.NewParam(token.NoPos, nil, "x", u64)},
		[]*types.Var{
			types.NewParam(token.NoPos, nil, "", u64),
			types.NewParam(token.NoPos, nil, "", errType),
		})
	nilErr := tbErr.constInt(0, errType)
	errEntry := tbErr.newBlock()
	errEntry.Instructions = append(errEntry.Instructions, &InstructionIR{
		Block:     errEntry,
		Operation: IROpReturn,
		Args:      []ValueID{tbErr.fn.Params[0], nilErr},
	})
	errPlan := FunctionPlan{
		Function: tbErr.fn,
		HasABI:   true,
		ABI:      errLayout,
	}
	bErr, err := NewBackend(BackendConfig{
		Function:      tbErr.fn,
		Fset:          token.NewFileSet(),
		Sizes:         sizes,
		PackagePath:   "example.com/test",
		FunctionSym:   "retErrPair",
		Target:        target74,
		FunctionPlans: map[*FunctionIR]FunctionPlan{tbErr.fn: errPlan},
		Analysis:      &FunctionAnalysis{IrFunction: tbErr.fn},
	})
	if err != nil {
		t.Fatalf("NewBackend(retErrPair) = %v", err)
	}
	errInsns, err := bErr.Lower()
	if err != nil {
		t.Fatalf("Lower(retErrPair) = %v", err)
	}
	verifyOpts := isa.VerifyOptions{
		MaxStackBytes:   isa.MaxStackBytes,
		HasRegPairRet16: true,
	}
	if _, err := isa.AnalyzeAndVerifyWithOptions(errInsns, int16(bErr.FrameBytes()), initRegs, verifyOpts); err != nil {
		t.Fatalf("AnalyzeAndVerifyWithOptions(retErrPair) = %v\n%s", err, errInsns)
	}
}

func TestBeforePktPacketGuardCoalescing(t *testing.T) {
	fn := &FunctionIR{}
	blk := &BlockIR{Function: fn, Index: 0}
	okBlk := &BlockIR{Function: fn, Index: 1}
	failBlk := &BlockIR{Function: fn, Index: 2}
	blk.Successors = []*BlockIR{okBlk, failBlk}
	branch := &InstructionIR{
		Block:     blk,
		Index:     2,
		Operation: IROpIf,
	}
	b := &backend{
		irFunction: fn,
		labelsIR:   map[*BlockIR]string{okBlk: "pkt_ok", failBlk: "pkt_fail"},
		edgeLabels: make(map[string]string),
		functionPlan: FunctionPlan{
			Facts: &mir.Facts{
				BeforePkt: []int32{0, 0, 34},
			},
		},
	}
	b.functionSym = "pkt_test"
	b.symbolAliases = make(map[string]string)
	b.lowerPacketGuardIR(branch, packetGuardIR{root: 1, size: 14, success: 0})
	if len(b.code) != 1 || b.code[0].OpCode.JumpOp() != asm.Ja || b.code[0].Reference() != "pkt_ok" {
		t.Fatalf("dominated guard emitted %v, want single Ja pkt_ok", b.code)
	}
	if b.packetGuardElidableIR(branch, packetGuardIR{root: 1, size: 40, success: 0}) {
		t.Fatal("guard with size 40 > BeforePkt[2]=34 must not be elided")
	}
}

func TestArenaFetchAtomics74(t *testing.T) {
	t6x := isa.Current
	t74 := isa.Current
	t74.HasArenaTags = true

	b6x := &backend{target: &t6x}
	if err := b6x.emitArenaFetchAtomic(asm.FetchAnd, asm.R1, asm.R2, asm.DWord, 0); err == nil {
		t.Fatal("emitArenaFetchAtomic(6.x without HasArenaTags) = nil, want error")
	}

	b74 := &backend{target: &t74}
	for _, op := range []asm.AtomicOp{asm.FetchAnd, asm.FetchOr, asm.FetchXor} {
		b74.code = nil
		if err := b74.emitArenaFetchAtomic(op, asm.R1, asm.R2, asm.DWord, 0); err != nil {
			t.Fatalf("emitArenaFetchAtomic(%v) = %v", op, err)
		}
		if len(b74.code) != 2 {
			t.Fatalf("emitArenaFetchAtomic(%v) emitted %d insns, want 2", op, len(b74.code))
		}
		if !isArenaAddressSpaceCast(b74.code[0]) {
			t.Fatalf("emitArenaFetchAtomic(%v)[0] = %v, want arenaAddressSpaceCast", op, b74.code[0])
		}
		if b74.code[1] != op.Mem(asm.R1, asm.R2, asm.DWord, 0) {
			t.Fatalf("emitArenaFetchAtomic(%v)[1] = %v, want %v", op, b74.code[1], op.Mem(asm.R1, asm.R2, asm.DWord, 0))
		}
	}

	if err := b74.emitArenaFetchAtomic(asm.FetchAdd, asm.R1, asm.R2, asm.DWord, 0); err == nil {
		t.Fatal("emitArenaFetchAtomic(FetchAdd) = nil, want error for unsupported op")
	}
}

func TestActiveUnwindAndHasUnwindInsns74(t *testing.T) {
	actions := []mir.UnwindAction{
		{Kind: mir.UnwindRelease},
		{Kind: mir.UnwindUnlock},
	}

	// Portable < 7.4 path: releases in LIFO order (unlock then drop) without bpf_prog_unwind.
	t6x := isa.Current
	b6x := &backend{target: &t6x}
	if err := b6x.emitActiveUnwind(actions, true); err != nil {
		t.Fatalf("emitActiveUnwind(6.x) = %v", err)
	}
	if len(b6x.code) != 3 {
		t.Fatalf("emitActiveUnwind(6.x) emitted %d insns (%v), want 3 (spin_unlock + mov 0 + bpf_obj_drop_impl)", len(b6x.code), b6x.code)
	}
	if b6x.code[0] != kernelHelperInstruction(asm.FnSpinUnlock) {
		t.Fatalf("emitActiveUnwind(6.x)[0] = %v, want FnSpinUnlock (LIFO)", b6x.code[0])
	}
	if b6x.code[2].Reference() != "bpf_obj_drop_impl" {
		t.Fatalf("emitActiveUnwind(6.x)[2] ref = %q, want bpf_obj_drop_impl", b6x.code[2].Reference())
	}

	// Linux 7.4+ path: releases in LIFO order and emits bpf_prog_unwind when kernelUnwind=true.
	t74 := isa.Current
	t74.HasUnwindInsns = true
	b74 := &backend{target: &t74}
	if err := b74.emitActiveUnwind(actions, true); err != nil {
		t.Fatalf("emitActiveUnwind(7.4) = %v", err)
	}
	if len(b74.code) != 4 || b74.code[3].Reference() != "bpf_prog_unwind" {
		t.Fatalf("emitActiveUnwind(7.4) = %v, want trailing bpf_prog_unwind", b74.code)
	}
}

func TestLowerPhiParallelCopiesCyclesAndMix(t *testing.T) {
	u64 := types.Typ[types.Uint64]

	makeBackend := func(regs map[ValueID]asm.Register, slots map[ValueID]int16, maxID ValueID) *backend {
		fn := &FunctionIR{Values: make([]*ValueIR, maxID+1)}
		for id := ValueID(1); id <= maxID; id++ {
			fn.Values[id] = &ValueIR{ID: id, Kind: ValInstr, Type: u64, Function: fn}
		}
		return &backend{
			irFunction:  fn,
			registersIR: regs,
			slotsIR:     slots,
		}
	}

	runCode := func(t *testing.T, insns asm.Instructions, init func(*isa.VMState)) isa.VMState {
		t.Helper()
		prog := append(append(asm.Instructions(nil), insns...), asm.Mov.Imm(asm.R0, 0), asm.Return())
		var st isa.VMState
		st.Regs[asm.R10] = isa.MaxStackBytes
		init(&st)
		if err := isa.Interpret(prog, &st, 128); err != nil {
			t.Fatalf("isa.Interpret failed: %v\n%s", err, prog)
		}
		return st
	}

	writeSlot := func(st *isa.VMState, off int16, val uint64) {
		addr := isa.MaxStackBytes + int(off)
		for i := range 8 {
			st.Stack[addr+i] = byte(val >> (8 * i))
		}
	}
	readSlot := func(st *isa.VMState, off int16) uint64 {
		addr := isa.MaxStackBytes + int(off)
		var v uint64
		for i := range 8 {
			v |= uint64(st.Stack[addr+i]) << (8 * i)
		}
		return v
	}

	t.Run("TwoCycleRegSwap", func(t *testing.T) {
		b := makeBackend(map[ValueID]asm.Register{1: asm.R6, 2: asm.R7}, nil, 2)
		if err := b.emitPhiParallelCopies([]phiEdgeCopy{{destination: 1, source: 2}, {destination: 2, source: 1}}); err != nil {
			t.Fatal(err)
		}
		st := runCode(t, b.code, func(s *isa.VMState) {
			s.Regs[asm.R6] = 0x1111
			s.Regs[asm.R7] = 0x2222
		})
		if st.Regs[asm.R6] != 0x2222 || st.Regs[asm.R7] != 0x1111 {
			t.Fatalf("2-cycle swap got R6=%#x R7=%#x, want 0x2222, 0x1111\n%s", st.Regs[asm.R6], st.Regs[asm.R7], b.code)
		}
	})

	t.Run("ThreeCycleRegRotation", func(t *testing.T) {
		b := makeBackend(map[ValueID]asm.Register{1: asm.R6, 2: asm.R7, 3: asm.R8}, nil, 3)
		if err := b.emitPhiParallelCopies([]phiEdgeCopy{
			{destination: 1, source: 2},
			{destination: 2, source: 3},
			{destination: 3, source: 1},
		}); err != nil {
			t.Fatal(err)
		}
		st := runCode(t, b.code, func(s *isa.VMState) {
			s.Regs[asm.R6] = 10
			s.Regs[asm.R7] = 20
			s.Regs[asm.R8] = 30
		})
		if st.Regs[asm.R6] != 20 || st.Regs[asm.R7] != 30 || st.Regs[asm.R8] != 10 {
			t.Fatalf("3-cycle rotation got (%d,%d,%d), want (20,30,10)\n%s", st.Regs[asm.R6], st.Regs[asm.R7], st.Regs[asm.R8], b.code)
		}
	})

	t.Run("TwoDisjointCyclesRegAndSlot", func(t *testing.T) {
		b := makeBackend(
			map[ValueID]asm.Register{1: asm.R6, 2: asm.R7},
			map[ValueID]int16{3: -8, 4: -16},
			4,
		)
		if err := b.emitPhiParallelCopies([]phiEdgeCopy{
			{destination: 1, source: 2},
			{destination: 2, source: 1},
			{destination: 3, source: 4},
			{destination: 4, source: 3},
		}); err != nil {
			t.Fatal(err)
		}
		st := runCode(t, b.code, func(s *isa.VMState) {
			s.Regs[asm.R6] = 1
			s.Regs[asm.R7] = 2
			writeSlot(s, -8, 300)
			writeSlot(s, -16, 400)
		})
		if st.Regs[asm.R6] != 2 || st.Regs[asm.R7] != 1 || readSlot(&st, -8) != 400 || readSlot(&st, -16) != 300 {
			t.Fatalf("disjoint cycles failed: R6=%d R7=%d s-8=%d s-16=%d\n%s", st.Regs[asm.R6], st.Regs[asm.R7], readSlot(&st, -8), readSlot(&st, -16), b.code)
		}
	})

	t.Run("FanOutFromCycleAndTail", func(t *testing.T) {
		// R6 <-> R7 cycle plus R8 <- R6 fan-out and R9 <- R8 tail.
		b := makeBackend(map[ValueID]asm.Register{1: asm.R6, 2: asm.R7, 3: asm.R8, 4: asm.R9}, nil, 4)
		if err := b.emitPhiParallelCopies([]phiEdgeCopy{
			{destination: 1, source: 2},
			{destination: 2, source: 1},
			{destination: 3, source: 1},
			{destination: 4, source: 3},
		}); err != nil {
			t.Fatal(err)
		}
		st := runCode(t, b.code, func(s *isa.VMState) {
			s.Regs[asm.R6] = 10
			s.Regs[asm.R7] = 20
			s.Regs[asm.R8] = 30
			s.Regs[asm.R9] = 40
		})
		if st.Regs[asm.R6] != 20 || st.Regs[asm.R7] != 10 || st.Regs[asm.R8] != 10 || st.Regs[asm.R9] != 30 {
			t.Fatalf("fan-out+cycle got (%d,%d,%d,%d), want (20,10,10,30)\n%s", st.Regs[asm.R6], st.Regs[asm.R7], st.Regs[asm.R8], st.Regs[asm.R9], b.code)
		}
	})

	t.Run("MixedRegAndSlotCycleWithDistinctValueIDs", func(t *testing.T) {
		// Value 1 (R6) <- Value 4 (slot -8), Value 3 (slot -8) <- Value 2 (R6).
		// Distinct ValueIDs aliasing the same physical locations MUST still detect the cycle!
		b := makeBackend(
			map[ValueID]asm.Register{1: asm.R6, 2: asm.R6},
			map[ValueID]int16{3: -8, 4: -8},
			4,
		)
		if err := b.emitPhiParallelCopies([]phiEdgeCopy{
			{destination: 1, source: 4},
			{destination: 3, source: 2},
		}); err != nil {
			t.Fatal(err)
		}
		st := runCode(t, b.code, func(s *isa.VMState) {
			s.Regs[asm.R6] = 0xaaaa
			writeSlot(s, -8, 0xbbbb)
		})
		if st.Regs[asm.R6] != 0xbbbb || readSlot(&st, -8) != 0xaaaa {
			t.Fatalf("mixed reg/slot aliased cycle failed: R6=%#x slot=%#x\n%s", st.Regs[asm.R6], readSlot(&st, -8), b.code)
		}
	})
}

func TestEmitErrnoFromSignedR0CheckedRangeAndEntryConversion(t *testing.T) {
	cases := []struct {
		name      string
		inR0      int64
		wantTag   uint64
		wantEntry int32
	}{
		{"EPERM", -1, bpfErrorTagErrno | 1, -1},
		{"EIO", -5, bpfErrorTagErrno | 5, -5},
		{"EINVAL", -22, bpfErrorTagErrno | 22, -22},
		{"MaxErrno4095", -4095, bpfErrorTagErrno | 4095, -4095},
		{"OutOfRangeNeg4096", -4096, bpfErrorTagErrno | uint64(linuxErrnoEIO), -int32(linuxErrnoEIO)},
		{"MinInt32", -2147483648, bpfErrorTagErrno | uint64(linuxErrnoEIO), -int32(linuxErrnoEIO)},
		{"UnexpectedZeroOnFailPath", 0, bpfErrorTagErrno | uint64(linuxErrnoEIO), -int32(linuxErrnoEIO)},
		{"UnexpectedPositive", 17, bpfErrorTagErrno | uint64(linuxErrnoEIO), -int32(linuxErrnoEIO)},
		{"UnexpectedPositive4096", 4096, bpfErrorTagErrno | uint64(linuxErrnoEIO), -int32(linuxErrnoEIO)},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			b := &backend{emitter: emitter{symbolAliases: make(map[string]string)}}
			b.emitErrnoFromSignedR0(asm.R1, "test")
			b.emit(asm.Mov.Reg(asm.R0, asm.R1), asm.Return())
			var st isa.VMState
			st.Regs[asm.R0] = uint64(tc.inR0)
			if err := isa.Interpret(b.code, &st, 64); err != nil {
				t.Fatalf("Interpret failed: %v\n%s", err, b.code)
			}
			if st.Regs[asm.R0] != tc.wantTag {
				t.Fatalf("tagged errno = %#x, want %#x", st.Regs[asm.R0], tc.wantTag)
			}

			// Verify entry conversion (both syscall Mov32+Neg and LSM And 0xfff+Sub)
			// produces the exact signed negative status.
			sysProg := append(append(asm.Instructions(nil), b.code[:len(b.code)-1]...),
				asm.Mov.Reg32(asm.R0, asm.R0),
				asm.Neg.Imm(asm.R0, 0),
				asm.Return(),
			)
			var stSys isa.VMState
			stSys.Regs[asm.R0] = uint64(tc.inR0)
			if err := isa.Interpret(sysProg, &stSys, 64); err != nil {
				t.Fatalf("syscall entry Interpret failed: %v", err)
			}
			if int32(stSys.Regs[asm.R0]) != tc.wantEntry {
				t.Fatalf("syscall entry status = %d, want %d", int32(stSys.Regs[asm.R0]), tc.wantEntry)
			}

			lsmProg := append(append(asm.Instructions(nil), b.code[:len(b.code)-1]...),
				asm.Mov.Reg(asm.R1, asm.R0),
				asm.And.Imm(asm.R1, 0xfff),
				asm.Mov.Imm(asm.R0, 0),
				asm.Sub.Reg(asm.R0, asm.R1),
				asm.Return(),
			)
			var stLSM isa.VMState
			stLSM.Regs[asm.R0] = uint64(tc.inR0)
			if err := isa.Interpret(lsmProg, &stLSM, 64); err != nil {
				t.Fatalf("LSM entry Interpret failed: %v", err)
			}
			if int32(stLSM.Regs[asm.R0]) != tc.wantEntry {
				t.Fatalf("LSM entry status = %d, want %d", int32(stLSM.Regs[asm.R0]), tc.wantEntry)
			}
		})
	}

	// Verify storeHelperErrorIR keeps success 0 as nil (0) while converting
	// negative/out-of-range failures to bounded tagged errnos.
	t.Run("StoreHelperErrorSuccessZeroStaysNil", func(t *testing.T) {
		errType := types.Universe.Lookup("error").Type()
		fn := &FunctionIR{Values: []*ValueIR{nil, {ID: 1, Kind: ValInstr, Type: errType}}}
		call := &InstructionIR{ID: 1, Operation: IROpCall, Type: errType}
		b := &backend{
			emitter:     emitter{symbolAliases: make(map[string]string)},
			irFunction:  fn,
			registersIR: map[ValueID]asm.Register{1: asm.R6},
		}
		if err := b.storeHelperErrorIR(call); err != nil {
			t.Fatal(err)
		}
		b.emit(asm.Mov.Reg(asm.R0, asm.R6), asm.Return())
		if err := b.resolveSymbolAliases(); err != nil {
			t.Fatal(err)
		}
		for _, tc := range []struct {
			in   int64
			want uint64
		}{
			{0, 0},
			{-14, bpfErrorTagErrno | 14},
			{-4096, bpfErrorTagErrno | uint64(linuxErrnoEIO)},
			{-2147483648, bpfErrorTagErrno | uint64(linuxErrnoEIO)},
		} {
			var st isa.VMState
			st.Regs[asm.R0] = uint64(tc.in)
			if err := isa.Interpret(b.code, &st, 64); err != nil {
				t.Fatalf("storeHelperErrorIR(%#x) failed: %v", tc.in, err)
			}
			if st.Regs[asm.R0] != tc.want {
				t.Fatalf("storeHelperErrorIR(%#x) = %#x, want %#x", tc.in, st.Regs[asm.R0], tc.want)
			}
		}
	})

	// Boxed syscall.Errno(0) compares unequal to nil (0) internally yet converts
	// to status 0 at the entry boundary.
	t.Run("BoxedZeroPreservesNonNilComparisonAndZeroBoundary", func(t *testing.T) {
		prog := asm.Instructions{
			asm.LoadImm(asm.R6, int64(bpfErrorTagErrno), asm.DWord),
			asm.JEq.Imm(asm.R6, 0, "was_nil"),
			asm.Mov.Reg32(asm.R0, asm.R6),
			asm.Neg.Imm(asm.R0, 0),
			asm.Return(),
			asm.Mov.Imm(asm.R0, -99).WithSymbol("was_nil"),
			asm.Return(),
		}
		var st isa.VMState
		if err := isa.Interpret(prog, &st, 32); err != nil {
			t.Fatal(err)
		}
		if int32(st.Regs[asm.R0]) != 0 {
			t.Fatalf("boxed Errno(0) entry status = %d, want 0 (and non-nil branch taken)", int32(st.Regs[asm.R0]))
		}
	})
}

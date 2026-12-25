// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package bpf

import (
	"bytes"
	"go/constant"
	"go/token"
	"go/types"
	"math/big"
	"testing"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/asm"
	"github.com/cilium/ebpf/btf"

	"ruraq.dev/internal/check"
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
	if b.metrics.normalizationRequests != 1 || b.metrics.normalizationElided != 2 {
		t.Fatalf("metrics after elision = %+v, want one request and two elided instructions", b.metrics)
	}

	b.emit(asm.Mov.Imm(asm.R0, 0x100))
	b.normalize(asm.R0, type_)
	if got, want := len(b.code), 3; got != want {
		t.Fatalf("instructions after register write = %d, want %d", got, want)
	}
	if b.metrics.normalizations != 1 || b.metrics.normalizationInstructions != 2 {
		t.Fatalf("metrics after register write = %+v, want one normalization of two instructions", b.metrics)
	}

	b.rememberCanonical(asm.R0, type_)
	b.mark("join")
	b.normalize(asm.R0, type_)
	if got, want := len(b.code), 5; got != want {
		t.Fatalf("instructions after control-flow join = %d, want %d", got, want)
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
	prev := host
	t.Cleanup(func() { host = prev })
	RegisterHost(Host{
		ProvesNonZeroIR:               check.ProvesNonZeroIR,
		ExactRange:                    check.ExactRange,
		CopyRange:                     check.CopyRange,
		AddExactRanges:                check.AddExactRanges,
		AddExactOffset:                check.AddExactOffset,
		MultiplyRange:                 check.MultiplyRange,
		IntersectRange:                check.IntersectRange,
		MinBig:                        check.MinBig,
		MaxBig:                        check.MaxBig,
		GCD:                           check.GCD,
		ReverseComparison:             check.ReverseComparison,
		InverseComparison:             check.InverseComparison,
		IsAddressablePointerKind:      check.IsAddressablePointerKind,
		JoinPointerFactsIR:            check.JoinPointerFactsIR,
		SliceProofForValueIR:          check.SliceProofForValueIR,
		RangeIndexInductionRangeIR:    check.RangeIndexInductionRangeIR,
		FeasibleEdgeIR:                check.FeasibleEdgeIR,
		ConstantBoolIR:                check.ConstantBoolIR,
		TypeAssertExtractsIR:          check.TypeAssertExtractsIR,
		StaticInterfaceAlternativesIR: check.StaticInterfaceAlternativesIR,
		StaticInterfacePhiNeedsTagIR:  check.StaticInterfacePhiNeedsTagIR,
		PlanStaticTypeAssertIR:        check.PlanStaticTypeAssertIR,
		CallbackClosureAllocationCanStayOnStackIR: check.CallbackClosureAllocationCanStayOnStackIR,
		AppendUniqueFunctionIR:                    check.AppendUniqueFunctionIR,
		SourceError:                               check.SourceError,
		WrapSourceError:                           check.WrapSourceError,
		SemanticError:                             check.SemanticError,
		SyncMutexOperationIR:                      check.SyncMutexOperationIR,
		IsSyncMutexType:                           check.IsSyncMutexType,
		HasSemanticReferrersIR:                    check.HasSemanticReferrersIR,
		IsContextAllocationIR:                     check.IsContextAllocationIR,
		IsSupportedClosureFreeVarIR:               check.IsSupportedClosureFreeVarIR,
		IsEmptyRangeLoopIR:                        check.IsEmptyRangeLoopIR,
		IsSentinelErrorPanicIR:                    check.IsSentinelErrorPanicIR,
		IsSentinelErrorPanicArgValueIR:            check.IsSentinelErrorPanicArgValueIR,
		IsUnreachablePanicArgumentIR:              check.IsUnreachablePanicArgumentIR,
		PanicIsStaticallyUnreachableIR:            check.PanicIsStaticallyUnreachableIR,
		SemanticUnsafePointerConversionIR:         check.SemanticUnsafePointerConversionIR,
		SupportedStaticInterfaceValueIR:           check.SupportedStaticInterfaceValueIR,
		PlanSourceLoop:                            check.PlanSourceLoop,
		ConstantInteger:                           check.ConstantInteger,
		RangeFuncProtocolPanicProvenIR:            check.RangeFuncProtocolPanicProvenIR,
		IsRangeFuncProtocolPanicArgumentIR:        check.IsRangeFuncProtocolPanicArgumentIR,
		RefineFunctionIR:                          func(*FunctionIR, *functionAnalysis) int { return 0 },
		MatchEndianWriteCalleeIR:                  check.MatchEndianWriteCalleeIR,
		PersistentHandlesIR:                       check.PersistentHandlesIR,
		PersistentGlobalForInstructionIR:          check.PersistentGlobalForInstructionIR,
		PersistentGlobalForValueIR:                check.PersistentGlobalForValueIR,
		ResolveMapOperationIR:                     check.ResolveMapOperationIR,
		MapOperationFunctionIR:                    check.MapOperationFunctionIR,
		MapResourceType:                           check.MapResourceType,
		MapResourceTypeForGlobal:                  check.MapResourceTypeForGlobal,
		NativeResourceType:                        check.NativeResourceType,
		IsMapDescriptorIR:                         check.IsMapDescriptorIR,
		IsProgramArrayType:                        check.IsProgramArrayType,
		IsNetInterfaceType:                        check.IsNetInterfaceType,
		IsNetConnType:                             check.IsNetConnType,
		MapParameterType:                          check.MapParameterType,
		IsNilableValueIR:                          check.IsNilableValueIR,
		ResourceGlobalFromValueIR:                 check.ResourceGlobalFromValueIR,
		ProgramArrayElementIR:                     check.ProgramArrayElementIR,
		ProgramArrayInvocationIR:                  check.ProgramArrayInvocationIR,
		ProgramArrayNonNilGuardIR:                 check.ProgramArrayNonNilGuardIR,
		ValidMapRedirectFallbackIR:                check.ValidMapRedirectFallbackIR,
		IsDynamicObjectIntrinsicIR:                check.IsDynamicObjectIntrinsicIR,
		IsObjectReaderAt:                          check.IsObjectReaderAt,
		ValidKernelBTFPath:                        check.ValidKernelBTFPath,
		ChannelResolveIR:                          check.ChannelResolveIR,
		IsChannelType:                             check.IsChannelType,
		ChannelResolutionCapacity:                 check.ChannelResolutionCapacity,
		ChannelResolutionElement:                  check.ChannelResolutionElement,
		SelectionHasBufferedChannel:               check.SelectionHasBufferedChannel,
		SelectionHasPersistentChannel:             check.SelectionHasPersistentChannel,
		IsReadOnlyStringMapGlobalType:             func(types.Type) bool { return false },
		RodataStringMapModifiedIR:                 func([]*FunctionIR, *GlobalIR) bool { return false },
		IsRURAQType:                               func(types.Type, string, string) bool { return false },
		XDPFragmentReaderIR:                       func(*FunctionIR) bool { return false },
		XDPFragmentReaderExternal:                 func(*ExternalFunc) bool { return false },
	})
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

func newTestIRFunc(name string, params []*types.Var, results []*types.Var) *testIRBuilder {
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
	if !check.HasIterNumBTF(spec, ebpf.XDP) {
		t.Fatal("HasIterNumBTF(valid, XDP) = false, want true")
	}
	if !check.HasIterNumBTF(spec, ebpf.TracePoint) {
		t.Fatal("HasIterNumBTF(valid, TracePoint) = false, want true")
	}
	if check.HasIterNumBTF(nil, ebpf.XDP) {
		t.Fatal("HasIterNumBTF(nil, XDP) = true, want false")
	}
	if check.HasIterNumBTF(spec, ebpf.RawTracepoint) {
		t.Fatal("HasIterNumBTF(valid, RawTracepoint) = true, want false")
	}
	for _, sym := range []string{mir.BPFIterNumNewKfunc, mir.BPFIterNumNextKfunc, mir.BPFIterNumDestroyKfunc} {
		if _, err := ValidateKfuncBTFPrototype(sym, spec); err != nil {
			t.Fatalf("ValidateKfuncBTFPrototype(%s) = %v", sym, err)
		}
	}
}

func buildSimpleCountedLoop(name string, boundConst int64, dynamicBound bool) (*FunctionIR, *functionAnalysis) {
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
				bound: {Min: big.NewInt(0), Max: big.NewInt(100_000)},
			},
		}
	}
	return tb.fn, analysis
}

func TestIterNumLoweringLargeConstantAndSmallClassic(t *testing.T) {
	installIterNumTestHost(t)
	spec := buildSyntheticIterNumBTF(t)

	t.Run("large constant loop uses bpf_iter_num", func(t *testing.T) {
		fn, analysis := buildSimpleCountedLoop("largeConst", 50_000, false)
		mod := &ModuleIR{Entry: fn, Functions: []*FunctionIR{fn}}
		if err := check.PlanIterNumLoopsIR(mod, map[*FunctionIR]*functionAnalysis{fn: analysis}, spec, ebpf.XDP); err != nil {
			t.Fatalf("PlanIterNumLoopsIR() = %v", err)
		}
		if !mod.UsesIterNum {
			t.Fatal("expected mod.UsesIterNum == true for 50_000-iteration loop")
		}
		b, insns := lowerTestSubprogram(t, fn, analysis, mod.FunctionIterNumLoops(fn), nil, nil, nil)
		if !b.UsesIterNum() {
			t.Fatal("expected backend.UsesIterNum() == true")
		}
		counts := countKfuncCalls(insns)
		if counts[mir.BPFIterNumNewKfunc] != 1 || counts[mir.BPFIterNumNextKfunc] != 1 || counts[mir.BPFIterNumDestroyKfunc] != 1 {
			t.Fatalf("unexpected kfunc call counts = %+v, want 1 each\n%s", counts, insns)
		}
	})

	t.Run("runtime bounded loop uses bpf_iter_num", func(t *testing.T) {
		fn, analysis := buildSimpleCountedLoop("runtimeBounded", 0, true)
		mod := &ModuleIR{Entry: fn, Functions: []*FunctionIR{fn}}
		if err := check.PlanIterNumLoopsIR(mod, map[*FunctionIR]*functionAnalysis{fn: analysis}, spec, ebpf.XDP); err != nil {
			t.Fatalf("PlanIterNumLoopsIR() = %v", err)
		}
		if !mod.UsesIterNum {
			t.Fatal("expected mod.UsesIterNum == true for runtime-bounded loop")
		}
		b, insns := lowerTestSubprogram(t, fn, analysis, mod.FunctionIterNumLoops(fn), nil, nil, nil)
		if !b.UsesIterNum() {
			t.Fatal("expected backend.UsesIterNum() == true")
		}
		counts := countKfuncCalls(insns)
		if counts[mir.BPFIterNumNewKfunc] != 1 || counts[mir.BPFIterNumNextKfunc] != 1 || counts[mir.BPFIterNumDestroyKfunc] != 1 {
			t.Fatalf("unexpected kfunc call counts = %+v, want 1 each\n%s", counts, insns)
		}
	})

	t.Run("small constant loop stays classic portable BPF", func(t *testing.T) {
		fn, analysis := buildSimpleCountedLoop("smallConst", 16, false)
		mod := &ModuleIR{Entry: fn, Functions: []*FunctionIR{fn}}
		if err := check.PlanIterNumLoopsIR(mod, map[*FunctionIR]*functionAnalysis{fn: analysis}, spec, ebpf.XDP); err != nil {
			t.Fatalf("PlanIterNumLoopsIR() = %v", err)
		}
		if mod.UsesIterNum || len(mod.IterNumLoops) != 0 {
			t.Fatalf("expected small loop to stay classic; UsesIterNum=%v loops=%d", mod.UsesIterNum, len(mod.IterNumLoops))
		}
		b, insns := lowerTestSubprogram(t, fn, analysis, mod.FunctionIterNumLoops(fn), nil, nil, nil)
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
	spec := buildSyntheticIterNumBTF(t)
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
	mod := &ModuleIR{Entry: tb.fn, Functions: []*FunctionIR{tb.fn, cleanupTB.fn}}
	if err := check.PlanIterNumLoopsIR(mod, map[*FunctionIR]*functionAnalysis{tb.fn: analysis}, spec, ebpf.XDP); err != nil {
		t.Fatalf("PlanIterNumLoopsIR() = %v", err)
	}
	if !mod.UsesIterNum {
		t.Fatal("expected mod.UsesIterNum == true")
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
	_, insns := lowerTestSubprogram(t, tb.fn, analysis, mod.FunctionIterNumLoops(tb.fn), callSites, extraPlans, extraSyms)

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
	spec := buildSyntheticIterNumBTF(t)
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
	mod := &ModuleIR{Entry: tb.fn, Functions: []*FunctionIR{tb.fn}}
	if err := check.PlanIterNumLoopsIR(mod, map[*FunctionIR]*functionAnalysis{tb.fn: analysis}, spec, ebpf.XDP); err != nil {
		t.Fatalf("PlanIterNumLoopsIR() = %v", err)
	}
	fnLoops := mod.FunctionIterNumLoops(tb.fn)
	if len(fnLoops) != 2 {
		t.Fatalf("planned nested loops = %d, want 2", len(fnLoops))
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
	var prevDestroyIdx = -100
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

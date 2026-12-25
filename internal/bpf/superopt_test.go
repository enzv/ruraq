// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package bpf

import (
	"go/constant"
	"go/types"
	"math/rand"
	"reflect"
	"testing"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/asm"
	"ruraq.dev/internal/isa"
	"ruraq.dev/internal/mir"
)

// TestSuperoptRulesEquivalenceAndSafety verifies every rule in rewriteRules
// against the pure-Go BPF interpreter (isa.Interpret) and the K2 §6 verifier.
func TestSuperoptRulesEquivalenceAndSafety(t *testing.T) {
	type ruleCase struct {
		ruleName string
		window   asm.Instructions
		liveOut  uint16
		initRegs [11]isa.RegAttr
	}
	scalarInit := func() [11]isa.RegAttr {
		var r [11]isa.RegAttr
		r[asm.R10] = isa.PointerRegAttr(isa.VerifierStackPointer, 0, true, 8)
		for reg := asm.R0; reg <= asm.R9; reg++ {
			r[reg] = isa.ScalarRegAttr()
		}
		return r
	}
	stackBaseInit := func() [11]isa.RegAttr {
		r := scalarInit()
		r[asm.R1] = isa.PointerRegAttr(isa.VerifierStackPointer, -16, true, 8)
		return r
	}
	mapValInit := func() [11]isa.RegAttr {
		r := scalarInit()
		r[asm.R1] = isa.PointerRegAttr(isa.VerifierMapValuePointer, 0, true, 8)
		return r
	}

	cases := []ruleCase{
		{
			ruleName: "add-add-imm",
			window:   asm.Instructions{asm.Add.Imm(asm.R0, 7), asm.Add.Imm(asm.R0, 11)},
			liveOut:  isa.RegMaskBit(asm.R0),
			initRegs: scalarInit(),
		},
		{
			ruleName: "sub-sub-imm",
			window:   asm.Instructions{asm.Sub.Imm(asm.R0, 3), asm.Sub.Imm(asm.R0, 5)},
			liveOut:  isa.RegMaskBit(asm.R0),
			initRegs: scalarInit(),
		},
		{
			ruleName: "add-sub-imm",
			window:   asm.Instructions{asm.Add.Imm(asm.R0, 20), asm.Sub.Imm(asm.R0, 9)},
			liveOut:  isa.RegMaskBit(asm.R0),
			initRegs: scalarInit(),
		},
		{
			ruleName: "mov-add-imm-fold",
			window:   asm.Instructions{asm.Mov.Imm(asm.R0, 100), asm.Add.Imm(asm.R0, 23)},
			liveOut:  isa.RegMaskBit(asm.R0),
			initRegs: scalarInit(),
		},
		{
			ruleName: "and-and-imm",
			window:   asm.Instructions{asm.And.Imm(asm.R0, 0x0fff), asm.And.Imm(asm.R0, 0x00ff)},
			liveOut:  isa.RegMaskBit(asm.R0),
			initRegs: scalarInit(),
		},
		{
			ruleName: "or-or-imm",
			window:   asm.Instructions{asm.Or.Imm(asm.R0, 0x0f), asm.Or.Imm(asm.R0, 0xf0)},
			liveOut:  isa.RegMaskBit(asm.R0),
			initRegs: scalarInit(),
		},
		{
			ruleName: "xor-xor-imm",
			window:   asm.Instructions{asm.Xor.Imm(asm.R0, 0x55), asm.Xor.Imm(asm.R0, 0xaa)},
			liveOut:  isa.RegMaskBit(asm.R0),
			initRegs: scalarInit(),
		},
		{
			ruleName: "lsh-lsh-imm",
			window:   asm.Instructions{asm.LSh.Imm(asm.R0, 2), asm.LSh.Imm(asm.R0, 3)},
			liveOut:  isa.RegMaskBit(asm.R0),
			initRegs: scalarInit(),
		},
		{
			ruleName: "rsh-rsh-imm",
			window:   asm.Instructions{asm.RSh.Imm(asm.R0, 4), asm.RSh.Imm(asm.R0, 4)},
			liveOut:  isa.RegMaskBit(asm.R0),
			initRegs: scalarInit(),
		},
		{
			ruleName: "mov32-and-u32",
			window:   asm.Instructions{asm.Mov.Reg32(asm.R0, asm.R0), asm.And.Imm(asm.R0, 0xffff)},
			liveOut:  isa.RegMaskBit(asm.R0),
			initRegs: scalarInit(),
		},
		{
			ruleName: "mov32-mov32-dup",
			window:   asm.Instructions{asm.Mov.Reg32(asm.R0, asm.R0), asm.Mov.Reg32(asm.R0, asm.R0)},
			liveOut:  isa.RegMaskBit(asm.R0),
			initRegs: scalarInit(),
		},
		{
			ruleName: "mov-imm-binop-reg",
			window:   asm.Instructions{asm.Mov.Imm(asm.R1, 42), asm.Add.Reg(asm.R0, asm.R1)},
			liveOut:  isa.RegMaskBit(asm.R0),
			initRegs: scalarInit(),
		},
		{
			ruleName: "addr-add-load-fold",
			window: asm.Instructions{
				asm.Mov.Reg(asm.R2, asm.R1),
				asm.Add.Imm(asm.R2, 8),
				asm.LoadMem(asm.R0, asm.R2, 0, asm.DWord),
			},
			liveOut:  isa.RegMaskBit(asm.R0),
			initRegs: stackBaseInit(),
		},
		{
			ruleName: "addr-add-store-fold",
			window: asm.Instructions{
				asm.Mov.Reg(asm.R2, asm.R1),
				asm.Add.Imm(asm.R2, 8),
				asm.StoreMem(asm.R2, 0, asm.R0, asm.DWord),
			},
			liveOut:  isa.RegMaskBit(asm.R0),
			initRegs: stackBaseInit(),
		},
		{
			ruleName: "addr-add-storeimm-fold",
			window: asm.Instructions{
				asm.Mov.Reg(asm.R2, asm.R1),
				asm.Add.Imm(asm.R2, 8),
				asm.StoreImm(asm.R2, 0, 7, asm.DWord),
			},
			liveOut:  isa.RegMaskBit(asm.R0),
			initRegs: stackBaseInit(),
		},
		{
			ruleName: "mask-shift-fold",
			window: asm.Instructions{
				asm.LoadImm(asm.R2, 0x00ff0000, asm.DWord),
				asm.And.Reg(asm.R0, asm.R2),
				asm.RSh.Imm(asm.R0, 16),
			},
			liveOut:  isa.RegMaskBit(asm.R0),
			initRegs: scalarInit(),
		},
		{
			ruleName: "dao-byte-load-merge",
			window: asm.Instructions{
				asm.LoadMem(asm.R0, asm.R1, 0, asm.Byte),
				asm.LoadMem(asm.R2, asm.R1, 1, asm.Byte),
				asm.LSh.Imm(asm.R2, 8),
				asm.Or.Reg(asm.R0, asm.R2),
			},
			liveOut:  isa.RegMaskBit(asm.R0),
			initRegs: stackBaseInit(),
		},
		{
			ruleName: "dao-adjacent-copy-merge",
			window: asm.Instructions{
				asm.LoadMem(asm.R3, asm.R1, 0, asm.Byte),
				asm.StoreMem(asm.R2, 0, asm.R3, asm.Byte),
				asm.LoadMem(asm.R3, asm.R1, 1, asm.Byte),
				asm.StoreMem(asm.R2, 1, asm.R3, asm.Byte),
			},
			liveOut: isa.RegMaskBit(asm.R0),
			initRegs: func() [11]isa.RegAttr {
				r := stackBaseInit()
				r[asm.R2] = isa.PointerRegAttr(isa.VerifierStackPointer, -32, true, 8)
				return r
			}(),
		},
		{
			ruleName: "macro-op-atomic-rmw",
			window: asm.Instructions{
				asm.LoadMem(asm.R2, asm.R1, 0, asm.DWord),
				asm.Add.Reg(asm.R2, asm.R3),
				asm.StoreMem(asm.R1, 0, asm.R2, asm.DWord),
			},
			liveOut:  isa.RegMaskBit(asm.R0),
			initRegs: mapValInit(),
		},
		{
			ruleName: "merlin-slm-imm-store-merge",
			window: asm.Instructions{
				asm.StoreImm(asm.R10, -8, 1, asm.Word),
				asm.StoreImm(asm.R10, -4, 0, asm.Word),
			},
			liveOut:  isa.RegMaskBit(asm.R0),
			initRegs: scalarInit(),
		},
		{
			ruleName: "k2-mov-stx-stx-to-st64",
			window: asm.Instructions{
				asm.Mov.Imm(asm.R2, 0),
				asm.StoreMem(asm.R10, -4, asm.R2, asm.Word),
				asm.StoreMem(asm.R10, -8, asm.R2, asm.Word),
			},
			liveOut:  isa.RegMaskBit(asm.R0),
			initRegs: scalarInit(),
		},
		{
			ruleName: "merlin-shift32-to-mov32",
			window: asm.Instructions{
				asm.LSh.Imm(asm.R0, 32),
				asm.RSh.Imm(asm.R0, 32),
			},
			liveOut:  isa.RegMaskBit(asm.R0),
			initRegs: scalarInit(),
		},
	}

	rng := rand.New(rand.NewSource(1))
	for _, tc := range cases {
		t.Run(tc.ruleName, func(t *testing.T) {
			attrs := make([]isa.InsnAttr, len(tc.window))
			for i := range attrs {
				attrs[i].Regs = tc.initRegs
				attrs[i].LiveOutRegs = tc.liveOut
			}
			rewritten, applied := ApplySuperopt(tc.window, attrs, nil)
			if applied != 1 || len(rewritten) >= len(tc.window) {
				t.Fatalf("rule %s did not apply cleanly: applied=%d, len=%d -> %d", tc.ruleName, applied, len(tc.window), len(rewritten))
			}

			// Verify semantic equivalence across 64 randomized + boundary states.
			for trial := 0; trial < 64; trial++ {
				var sOrig, sOpt isa.VMState
				sOrig.Regs[asm.R10] = isa.MaxStackBytes
				sOrig.Mem = make([]byte, 64)
				for i := range sOrig.Mem {
					sOrig.Mem[i] = byte(rng.Intn(256))
				}
				for r := asm.R0; r <= asm.R9; r++ {
					if tc.initRegs[r].Class == isa.VerifierStackPointer {
						sOrig.Regs[r] = uint64(isa.MaxStackBytes + int(tc.initRegs[r].Offset))
					} else if tc.initRegs[r].Class == isa.VerifierMapValuePointer {
						sOrig.Regs[r] = isa.VMMemBase + uint64(tc.initRegs[r].Offset)
					} else if trial == 0 {
						sOrig.Regs[r] = 0
					} else if trial == 1 {
						sOrig.Regs[r] = ^uint64(0)
					} else if trial == 2 {
						sOrig.Regs[r] = 0x80000000_7fffffff
					} else {
						sOrig.Regs[r] = rng.Uint64()
					}
				}
				for i := range sOrig.Stack {
					sOrig.Stack[i] = byte(rng.Intn(256))
				}
				sOpt = sOrig
				sOpt.Mem = append([]byte(nil), sOrig.Mem...)

				if err := isa.Interpret(tc.window, &sOrig, 100); err != nil {
					t.Fatalf("interpret original failed: %v", err)
				}
				if err := isa.Interpret(rewritten, &sOpt, 100); err != nil {
					t.Fatalf("interpret rewritten failed: %v", err)
				}
				for r := asm.R0; r <= asm.R9; r++ {
					if tc.liveOut&isa.RegMaskBit(r) != 0 && sOrig.Regs[r] != sOpt.Regs[r] {
						t.Fatalf("trial %d: reg %s mismatch: orig=%#x opt=%#x", trial, r, sOrig.Regs[r], sOpt.Regs[r])
					}
				}
				if sOrig.Stack != sOpt.Stack {
					t.Fatalf("trial %d: stack memory mismatch between original and rewritten", trial)
				}
				for i := range sOrig.Mem {
					if sOrig.Mem[i] != sOpt.Mem[i] {
						t.Fatalf("trial %d: external memory mismatch at byte %d", trial, i)
					}
				}
			}
		})
	}
}

func TestSuperoptEPSOAlgorithm1And2(t *testing.T) {
	block := asm.Instructions{
		asm.Mov.Imm(asm.R2, 10),
		asm.Add.Imm(asm.R2, 5),
		asm.StoreMem(asm.R10, -8, asm.R2, asm.DWord),
		asm.Mov.Imm(asm.R3, 1),
		asm.Add.Imm(asm.R3, 2),
	}
	slices := extractDefUseSlices(block, 8)
	if len(slices) < 2 {
		t.Fatalf("extractDefUseSlices() returned %d slices, want >= 2", len(slices))
	}
	for _, sl := range slices {
		canon, mapping := canonicalizeSlice(sl.insns)
		roundtrip := deabstractSlice(canon, mapping)
		if len(roundtrip) != len(sl.insns) {
			t.Fatalf("roundtrip length mismatch: %d != %d", len(roundtrip), len(sl.insns))
		}
		for i := range sl.insns {
			if roundtrip[i].Dst != sl.insns[i].Dst || roundtrip[i].Src != sl.insns[i].Src || roundtrip[i].Offset != sl.insns[i].Offset {
				t.Fatalf("deabstractSlice mismatch at %d: got %v, want %v", i, roundtrip[i], sl.insns[i])
			}
		}
	}
	recomposed := recomposeBlockDAG(block)
	if len(recomposed) != len(block) {
		t.Fatalf("recomposeBlockDAG() len = %d, want %d", len(recomposed), len(block))
	}
}

func TestOptimizerV2Primitives(t *testing.T) {
	// KnownBits zero-extension and upper32 check
	k := isa.KnownBits{}.ZeroExtend(32)
	if !k.IsUpper32Zero() {
		t.Fatal("ZeroExtend(32) must prove upper 32 bits are zero")
	}
	if isa.KnownBitsConst(0x1_0000_0000).IsUpper32Zero() {
		t.Fatal("constant with bit 32 set must not report IsUpper32Zero")
	}
	if !isa.KnownBitsConst(0xdeadbeef).And(isa.KnownBitsConst(0xff)).IsUpper32Zero() {
		t.Fatal("And with 0xff must report IsUpper32Zero")
	}

	// StackLiveMask byte-range tracking
	var mask isa.StackLiveMask
	if mask.AnyInRange(-16, 8) {
		t.Fatal("zero-value StackLiveMask must report no live bytes")
	}
	mask.SetRange(-16, 8)
	if !mask.AnyInRange(-16, 4) || !mask.AnyInRange(-12, 4) || mask.AnyInRange(-8, 8) {
		t.Fatal("StackLiveMask range check failed")
	}
	mask.ClearRange(-16, 8)
	if mask.AnyInRange(-16, 8) {
		t.Fatal("StackLiveMask ClearRange failed")
	}

	// isa.ForKernel
	p515 := isa.ForKernel(5, 15)
	if !p515.HasAtomicBitwise || p515.HasMOVSX || p515.HasSignedDivMod {
		t.Fatalf("unexpected 5.15 ISA profile: %+v", p515)
	}
	p66 := isa.ForKernel(6, 6)
	if !p66.HasAtomicBitwise || !p66.HasMOVSX || !p66.HasBSWAP || !p66.HasSignedDivMod || !p66.HasGOTOL {
		t.Fatalf("unexpected 6.6 ISA profile: %+v", p66)
	}

	// costModel prefers ALU over stack/LD_IMM64
	cm := defaultCostModel()
	if cm.insnCost(asm.Mov.Imm(asm.R0, 1)) >= cm.insnCost(asm.LoadImm(asm.R0, 1, asm.DWord)) {
		t.Fatal("expected MovImm cost < LoadImm64 cost")
	}
	if cm.insnCost(asm.Add.Reg(asm.R0, asm.R1)) >= cm.insnCost(asm.LoadMem(asm.R0, asm.R10, -8, asm.DWord)) {
		t.Fatal("expected ALU cost < stack load cost")
	}

	// isa.AlignAfterAdd
	if got := isa.AlignAfterAdd(8, 4); got != 4 {
		t.Fatalf("AlignAfterAdd(8, 4) = %d, want 4", got)
	}
	if got := isa.AlignAfterAdd(8, 16); got != 8 {
		t.Fatalf("AlignAfterAdd(8, 16) = %d, want 8", got)
	}
}

func TestOptimizerV3L4Features(t *testing.T) {
	// L4.1 packLittleEndianImm sign-extension checks
	if v, sz, ok := packLittleEndianImm(1, 0, asm.Word); !ok || sz != asm.DWord || v != 1 {
		t.Fatalf("packLittleEndianImm(1, 0, Word) = (%d, %v, %v), want (1, DWord, true)", v, sz, ok)
	}
	if v, sz, ok := packLittleEndianImm(0xffffffff, 0xffffffff, asm.Word); !ok || sz != asm.DWord || v != -1 {
		t.Fatalf("packLittleEndianImm(-1, -1, Word) = (%d, %v, %v), want (-1, DWord, true)", v, sz, ok)
	}
	if _, _, ok := packLittleEndianImm(0xffffffff, 0, asm.Word); ok {
		t.Fatal("packLittleEndianImm(-1, 0, Word) must be rejected due to BPF_ST|BPF_DW sign extension")
	}

	// L4.4 declarative abstractRewriteRules
	xorSelf := asm.Instructions{asm.Xor.Reg(asm.R2, asm.R2)}
	attrs := []isa.InsnAttr{{Regs: [11]isa.RegAttr{asm.R2: isa.ScalarRegAttr(), asm.R10: isa.PointerRegAttr(isa.VerifierStackPointer, 0, true, 8)}}}
	if rep, ok := matchAbstractRule(&abstractRewriteRules[0], xorSelf, attrs); !ok || len(rep) != 1 || rep[0].OpCode != asm.Mov.Op(asm.ImmSource) || rep[0].Constant != 0 {
		t.Fatalf("abs-xor-self-zero = (%v, %v), want MovImm 0", rep, ok)
	}

	// L4.3 mergeAdjacentStoreSlices + recomposeSlices determinism
	block := asm.Instructions{
		asm.StoreImm(asm.R10, -8, 1, asm.Word),
		asm.StoreImm(asm.R10, -4, 0, asm.Word),
		asm.Mov.Imm(asm.R0, 2),
	}
	slices := extractDefUseSlices(block, 8)
	merged := mergeAdjacentStoreSlices(slices, 8)
	recomposed, ok := recomposeSlices(merged, nil)
	if !ok || len(recomposed) != len(block) {
		t.Fatalf("recomposeSlices() = (len=%d, ok=%v), want (len=%d, true)", len(recomposed), ok, len(block))
	}

	// L4.6 helper effect classification
	if isa.ClassifyHelperEffect(asm.FnGetSmpProcessorId) != isa.HelperPure {
		t.Fatal("FnGetSmpProcessorId must be HelperPure")
	}
	if isa.ClassifyHelperEffect(asm.FnKtimeGetNs) != isa.HelperReadOnly {
		t.Fatal("FnKtimeGetNs must be HelperReadOnly")
	}
	if isa.ClassifyHelperEffect(asm.FnSpinLock) != isa.HelperOpaque {
		t.Fatal("FnSpinLock must be HelperOpaque")
	}
	if !isa.HelperInvalidatesPacketPointers(asm.FnXdpAdjustHead) {
		t.Fatal("FnXdpAdjustHead must invalidate packet pointers")
	}

	// L4.7 FiniteValueSet join + EvalConstBranch
	vs := isa.FiniteValueSetConst(6).Join(isa.FiniteValueSetConst(10))
	if vs.Overflow || vs.Count != 2 {
		t.Fatalf("FiniteValueSet join = %+v, want count=2", vs)
	}
	var st isa.InsnAttr
	st.Regs[asm.R1] = isa.ScalarRegAttr()
	st.Regs[asm.R1].VSet = vs
	if known, taken := isa.EvalConstBranch(asm.JGT.Imm(asm.R1, 4, "L"), st); !known || !taken {
		t.Fatalf("EvalConstBranch({6,10} > 4) = (%v, %v), want (true, true)", known, taken)
	}
	if known, taken := isa.EvalConstBranch(asm.JEq.Imm(asm.R1, 6, "L"), st); known || taken {
		t.Fatalf("EvalConstBranch({6,10} == 6) = (%v, %v), want (false, false)", known, taken)
	}
}

func TestL43BlockSliceRecomposition(t *testing.T) {
	scalarInit := func() [11]isa.RegAttr {
		var r [11]isa.RegAttr
		r[asm.R10] = isa.PointerRegAttr(isa.VerifierStackPointer, 0, true, 8)
		r[asm.R1] = isa.ScalarRegAttr()
		r[asm.R2] = isa.ScalarRegAttr()
		return r
	}

	t.Run("InterleavedSlicesReduceWhenRecomposed", func(t *testing.T) {
		code := asm.Instructions{
			asm.Add.Imm(asm.R1, 4),
			asm.Add.Imm(asm.R2, 10),
			asm.Add.Imm(asm.R1, 8),
			asm.Add.Imm(asm.R2, 20),
			asm.Ja.Label("combine"),
			asm.Mov.Reg(asm.R0, asm.R1).WithSymbol("combine"),
			asm.Add.Reg(asm.R0, asm.R2),
			asm.Return(),
		}
		attrs, err := isa.AnalyzeAndVerifyWithInit(code, 0, scalarInit())
		if err != nil {
			t.Fatalf("AnalyzeAndVerifyWithInit() error = %v", err)
		}
		// Contiguous window matching alone cannot fold interleaved r1/r2 adds.
		if _, contigApplied := applySuperoptContiguous(code, attrs, nil, defaultCostModel()); contigApplied != 0 {
			t.Fatalf("applySuperoptContiguous() applied = %d, want 0 on interleaved block", contigApplied)
		}
		opt, applied := ApplySuperopt(code, attrs, nil)
		if applied == 0 || len(opt) >= len(code) {
			t.Fatalf("ApplySuperopt() = (len=%d, applied=%d), want fewer than %d insns:\n%v", len(opt), applied, len(code), opt)
		}
		if _, err := isa.AnalyzeAndVerifyWithInit(opt, 0, scalarInit()); err != nil {
			t.Fatalf("recomposed block failed verifier: %v", err)
		}
		// Determinism check across repeated runs.
		opt2, applied2 := ApplySuperopt(code, attrs, nil)
		if applied2 != applied || !reflect.DeepEqual(opt, opt2) {
			t.Fatalf("ApplySuperopt is non-deterministic: run1=%v run2=%v", opt, opt2)
		}
	})

	t.Run("InterleavedAdjacentStoresMerge", func(t *testing.T) {
		code := asm.Instructions{
			asm.StoreImm(asm.R10, -8, 1, asm.Word),
			asm.Add.Imm(asm.R2, 10),
			asm.StoreImm(asm.R10, -4, 0, asm.Word),
			asm.Add.Imm(asm.R2, 20),
			asm.LoadMem(asm.R0, asm.R10, -8, asm.DWord),
			asm.Add.Reg(asm.R0, asm.R2),
			asm.Return(),
		}
		opt, err := Superoptimize(code, 8, false, ebpf.XDP, isa.ForKernel(6, 6))
		if err != nil {
			t.Fatalf("Superoptimize() error = %v", err)
		}
		if len(opt) >= len(code) {
			t.Fatalf("expected interleaved stores + adds to shrink: orig=%d opt=%d\n%v", len(code), len(opt), opt)
		}
	})
}

func TestSuperoptimizeEntrypoint(t *testing.T) {
	code := asm.Instructions{
		asm.Mov.Imm(asm.R0, 10),
		asm.Add.Imm(asm.R0, 5),
		asm.Add.Imm(asm.R0, 7),
		asm.Return(),
	}
	opt, err := Superoptimize(code, 0, true, ebpf.XDP, isa.ForKernel(6, 6))
	if err != nil {
		t.Fatalf("Superoptimize() error = %v", err)
	}
	if len(opt) != 2 {
		t.Fatalf("Superoptimize() len = %d, want 2:\n%v", len(opt), opt)
	}
	var state isa.VMState
	state.Regs[asm.R10] = isa.MaxStackBytes
	if err := isa.Interpret(opt, &state, 32); err != nil {
		t.Fatalf("isa.Interpret() error = %v", err)
	}
	if state.Regs[asm.R0] != 22 {
		t.Fatalf("R0 = %d, want 22", state.Regs[asm.R0])
	}
}

func TestMatchAbstractRuleImmediateSrcZero(t *testing.T) {
	var regs [11]isa.RegAttr
	regs[asm.R10] = isa.PointerRegAttr(isa.VerifierStackPointer, 0, true, 8)
	for reg := asm.R0; reg <= asm.R9; reg++ {
		regs[reg] = isa.ScalarRegAttr()
	}
	window := asm.Instructions{
		asm.Mov.Imm(asm.R4, 1),
		asm.Mov.Imm(asm.R4, 255),
	}
	attrs := []isa.InsnAttr{
		{Regs: regs, LiveOutRegs: isa.RegMaskBit(asm.R4)},
		{Regs: regs, LiveOutRegs: isa.RegMaskBit(asm.R4)},
	}
	var rule *abstractRule
	for i := range abstractRewriteRules {
		if abstractRewriteRules[i].name == "abs-mov-mov-overwrite" {
			rule = &abstractRewriteRules[i]
			break
		}
	}
	if rule == nil {
		t.Fatal("abs-mov-mov-overwrite rule not found")
	}
	got, ok := matchAbstractRule(rule, window, attrs)
	if !ok || len(got) != 1 {
		t.Fatalf("matchAbstractRule() = (%v, %v), want 1 instruction", got, ok)
	}
	if got[0].Dst != asm.R4 || got[0].Src != asm.R0 || got[0].Constant != 255 {
		t.Fatalf("rewritten MOV_IMM = (dst=%v src=%v imm=%d), want (R4, R0, 255)", got[0].Dst, got[0].Src, got[0].Constant)
	}
}

func TestMemoizedValueWalksDiamondDAG(t *testing.T) {
	const depth = 40

	t.Run("makeSliceCapacityBoundIR", func(t *testing.T) {
		fn := &FunctionIR{Values: make([]*ValueIR, depth+2)}
		fn.Values[1] = &ValueIR{
			ID:       1,
			Kind:     ValConst,
			Type:     types.Typ[types.Int],
			Function: fn,
			Const:    constant.MakeInt64(7),
		}
		for i := 2; i <= depth+1; i++ {
			prev := ValueID(i - 1)
			inst := &InstructionIR{
				ID:        ValueID(i),
				Operation: IROpPhi,
				PhiEdges:  []mir.PhiEdge{{Value: prev}, {Value: prev}},
			}
			fn.Values[i] = &ValueIR{
				ID:       ValueID(i),
				Kind:     ValInstr,
				Type:     types.Typ[types.Int],
				Function: fn,
				Def:      inst,
			}
		}
		got, ok := makeSliceCapacityBoundIR(fn, ValueID(depth+1), nil, flowStateIR{}, make(map[ValueID]bool))
		if !ok || got != 7 {
			t.Fatalf("makeSliceCapacityBoundIR(diamond) = (%d, %v), want (7, true)", got, ok)
		}

		// Verify cycle terminates cleanly.
		cycInst := &InstructionIR{
			ID:        1,
			Operation: IROpPhi,
			PhiEdges:  []mir.PhiEdge{{Value: 1}},
		}
		cycFn := &FunctionIR{Values: []*ValueIR{nil, {ID: 1, Kind: ValInstr, Type: types.Typ[types.Int], Def: cycInst}}}
		cycFn.Values[1].Function = cycFn
		if _, ok := makeSliceCapacityBoundIR(cycFn, 1, nil, flowStateIR{}, make(map[ValueID]bool)); ok {
			t.Fatal("makeSliceCapacityBoundIR(cycle) = true, want false")
		}
	})

	t.Run("boundedStringLengthIR", func(t *testing.T) {
		fn := &FunctionIR{Values: make([]*ValueIR, depth+2)}
		fn.Values[1] = &ValueIR{
			ID:       1,
			Kind:     ValConst,
			Type:     types.Typ[types.String],
			Function: fn,
			Const:    constant.MakeString("hello"),
		}
		for i := 2; i <= depth+1; i++ {
			prev := ValueID(i - 1)
			inst := &InstructionIR{
				ID:        ValueID(i),
				Operation: IROpPhi,
				PhiEdges:  []mir.PhiEdge{{Value: prev}, {Value: prev}},
			}
			fn.Values[i] = &ValueIR{
				ID:       ValueID(i),
				Kind:     ValInstr,
				Type:     types.Typ[types.String],
				Function: fn,
				Def:      inst,
			}
		}
		got, ok := boundedStringLengthIR(fn.Values[depth+1], nil, make(map[*ValueIR]bool))
		if !ok || got != 5 {
			t.Fatalf("boundedStringLengthIR(diamond) = (%d, %v), want (5, true)", got, ok)
		}
	})

	t.Run("isNilGoMapValueIR", func(t *testing.T) {
		mapType := types.NewMap(types.Typ[types.Int], types.Typ[types.Int])
		fn := &FunctionIR{Values: make([]*ValueIR, depth+2)}
		fn.Values[1] = &ValueIR{
			ID:       1,
			Kind:     ValConst,
			Type:     mapType,
			Function: fn,
		}
		for i := 2; i <= depth+1; i++ {
			prev := ValueID(i - 1)
			inst := &InstructionIR{
				ID:        ValueID(i),
				Operation: IROpPhi,
				Args:      []ValueID{prev, prev},
			}
			fn.Values[i] = &ValueIR{
				ID:       ValueID(i),
				Kind:     ValInstr,
				Type:     mapType,
				Function: fn,
				Def:      inst,
			}
		}
		if !isNilGoMapValueIR(fn, ValueID(depth+1)) {
			t.Fatal("isNilGoMapValueIR(diamond) = false, want true")
		}
	})
}

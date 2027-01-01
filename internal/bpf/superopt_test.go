// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package bpf

import (
	"go/constant"
	"go/types"
	"math/rand"
	"reflect"
	"sort"
	"testing"
	"time"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/asm"

	"ruraq.dev/internal/isa"
	"ruraq.dev/internal/mir"
)

// TestSuperoptRulesEquivalenceAndSafety verifies every rule in abstractRewriteRules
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

func bruteForceRecomposeBlockDAG(block asm.Instructions) asm.Instructions {
	n := len(block)
	if n <= 1 {
		return block
	}
	inDeg := make([]int, n)
	adj := make([][]int, n)
	addEdge := func(u, v int) {
		if u >= v {
			return
		}
		for _, existing := range adj[u] {
			if existing == v {
				return
			}
		}
		adj[u] = append(adj[u], v)
		inDeg[v]++
	}
	var lastWrite, lastRead [11]int
	for i := range lastWrite {
		lastWrite[i] = -1
		lastRead[i] = -1
	}
	lastMem := -1
	for i, inst := range block {
		eff := isa.Current.Instructions.Effect(inst)
		rm := isa.InsnReadMask(inst)
		wm := isa.InsnWriteMask(inst)
		for r := asm.R0; r <= asm.R10; r++ {
			if rm&isa.RegMaskBit(r) != 0 && lastWrite[r] >= 0 {
				addEdge(lastWrite[r], i)
			}
			if wm&isa.RegMaskBit(r) != 0 {
				if lastWrite[r] >= 0 {
					addEdge(lastWrite[r], i)
				}
				if lastRead[r] >= 0 {
					addEdge(lastRead[r], i)
				}
			}
		}
		if eff.IsMemoryLoad || eff.IsMemoryStore || eff.IsAtomic || eff.IsCall || eff.IsBranch || eff.IsJump || eff.IsExit {
			if lastMem >= 0 {
				addEdge(lastMem, i)
			}
			lastMem = i
		}
		for r := asm.R0; r <= asm.R10; r++ {
			if rm&isa.RegMaskBit(r) != 0 {
				lastRead[r] = i
			}
			if wm&isa.RegMaskBit(r) != 0 {
				lastWrite[r] = i
			}
		}
	}
	emitted := make([]bool, n)
	out := make(asm.Instructions, 0, n)
	for len(out) < n {
		next := -1
		for i := range n {
			if !emitted[i] && inDeg[i] == 0 {
				next = i
				break
			}
		}
		if next < 0 {
			return block
		}
		emitted[next] = true
		out = append(out, block[next])
		for _, v := range adj[next] {
			inDeg[v]--
		}
	}
	return out
}

func bruteForceRecomposeSlices(slices []superoptSlice, coreSymbols map[string]bool) (asm.Instructions, bool) {
	if len(slices) == 0 {
		return nil, true
	}
	var nodes []dagNode
	byOrigPos := make(map[int]int)
	for sid, sl := range slices {
		for k, inst := range sl.insns {
			pos := k
			if k < len(sl.indices) {
				pos = sl.indices[k]
			}
			if existing, ok := byOrigPos[pos]; ok && nodes[existing].inst.OpCode == inst.OpCode &&
				nodes[existing].inst.Dst == inst.Dst && nodes[existing].inst.Src == inst.Src &&
				nodes[existing].inst.Offset == inst.Offset && nodes[existing].inst.Constant == inst.Constant {
				continue
			}
			nid := len(nodes)
			nodes = append(nodes, dagNode{inst: inst, sliceID: sid, origPos: pos})
			byOrigPos[pos] = nid
		}
	}
	n := len(nodes)
	if n <= 1 {
		if n == 1 {
			return asm.Instructions{nodes[0].inst}, true
		}
		return nil, true
	}
	sort.Slice(nodes, func(i, j int) bool {
		if nodes[i].origPos != nodes[j].origPos {
			return nodes[i].origPos < nodes[j].origPos
		}
		return nodes[i].sliceID < nodes[j].sliceID
	})
	addEdge := func(u, v int) {
		if u == v || u < 0 || v < 0 || u >= n || v >= n {
			return
		}
		for _, e := range nodes[u].outEdges {
			if e == v {
				return
			}
		}
		nodes[u].outEdges = append(nodes[u].outEdges, v)
		nodes[v].inDegree++
	}
	var lastWrite, lastRead [11]int
	for r := range 11 {
		lastWrite[r] = -1
		lastRead[r] = -1
	}
	lastMem := -1
	for i := range n {
		inst := nodes[i].inst
		eff := isa.Current.Instructions.Effect(inst)
		rm := isa.InsnReadMask(inst)
		wm := isa.InsnWriteMask(inst)
		for r := asm.R0; r <= asm.R10; r++ {
			if rm&isa.RegMaskBit(r) != 0 && lastWrite[r] >= 0 {
				addEdge(lastWrite[r], i)
			}
			if wm&isa.RegMaskBit(r) != 0 {
				if lastWrite[r] >= 0 {
					addEdge(lastWrite[r], i)
				}
				if lastRead[r] >= 0 {
					addEdge(lastRead[r], i)
				}
			}
		}
		sym := inst.Symbol()
		isBarrier := eff.IsMemoryLoad || eff.IsMemoryStore || eff.IsAtomic || eff.IsCall ||
			eff.IsBranch || eff.IsJump || eff.IsExit || (sym != "" && coreSymbols[sym])
		if isBarrier {
			if lastMem >= 0 {
				addEdge(lastMem, i)
			}
			lastMem = i
		}
		for r := asm.R0; r <= asm.R10; r++ {
			if rm&isa.RegMaskBit(r) != 0 {
				lastRead[r] = i
			}
			if wm&isa.RegMaskBit(r) != 0 {
				lastWrite[r] = i
			}
		}
	}
	emitted := make([]bool, n)
	out := make(asm.Instructions, 0, n)
	for len(out) < n {
		best := -1
		for i := range n {
			if !emitted[i] && nodes[i].inDegree == 0 {
				if best < 0 || nodes[i].origPos < nodes[best].origPos {
					best = i
				}
			}
		}
		if best < 0 {
			return nil, false
		}
		emitted[best] = true
		out = append(out, nodes[best].inst)
		for _, v := range nodes[best].outEdges {
			nodes[v].inDegree--
		}
	}
	return out, true
}

func TestSuperoptMinHeapTopologicalEquivalence(t *testing.T) {
	t.Run("BlockDAGShapes", func(t *testing.T) {
		cases := []struct {
			name  string
			block asm.Instructions
		}{
			{
				name: "ChainRAW_WAR_WAW",
				block: asm.Instructions{
					asm.Mov.Imm(asm.R1, 10),
					asm.Add.Reg(asm.R2, asm.R1),
					asm.Mov.Imm(asm.R1, 20),
					asm.Add.Imm(asm.R1, 5),
					asm.Add.Reg(asm.R0, asm.R1),
					asm.Add.Reg(asm.R0, asm.R2),
				},
			},
			{
				name: "DiamondWithMemoryBarrier",
				block: asm.Instructions{
					asm.Mov.Imm(asm.R1, 1),
					asm.Mov.Imm(asm.R2, 2),
					asm.Add.Reg(asm.R3, asm.R1),
					asm.Add.Reg(asm.R4, asm.R2),
					asm.StoreMem(asm.R10, -8, asm.R3, asm.DWord),
					asm.LoadMem(asm.R5, asm.R10, -8, asm.DWord),
					asm.Add.Reg(asm.R0, asm.R4),
					asm.Add.Reg(asm.R0, asm.R5),
				},
			},
			{
				name: "HighFanoutRead",
				block: asm.Instructions{
					asm.Mov.Imm(asm.R1, 7),
					asm.Add.Reg(asm.R2, asm.R1),
					asm.Add.Reg(asm.R3, asm.R1),
					asm.Add.Reg(asm.R4, asm.R1),
					asm.Add.Reg(asm.R5, asm.R1),
					asm.Add.Reg(asm.R6, asm.R1),
					asm.Mov.Imm(asm.R1, 9),
					asm.Add.Reg(asm.R0, asm.R1),
				},
			},
		}
		for _, tc := range cases {
			t.Run(tc.name, func(t *testing.T) {
				got := recomposeBlockDAG(tc.block)
				want := bruteForceRecomposeBlockDAG(tc.block)
				if !reflect.DeepEqual(got, want) {
					t.Fatalf("recomposeBlockDAG(%s) mismatch:\ngot:  %v\nwant: %v", tc.name, got, want)
				}
			})
		}
	})

	t.Run("SliceTiesAndShapes", func(t *testing.T) {
		coreSyms := map[string]bool{"core_pin": true}
		cases := []struct {
			name   string
			slices []superoptSlice
		}{
			{
				name: "DiamondSlices",
				slices: []superoptSlice{
					{
						destID:  1,
						indices: []int{0, 2, 4},
						insns: asm.Instructions{
							asm.Mov.Imm(asm.R1, 1),
							asm.Add.Imm(asm.R1, 2),
							asm.Add.Reg(asm.R0, asm.R1),
						},
					},
					{
						destID:  2,
						indices: []int{1, 3, 5},
						insns: asm.Instructions{
							asm.Mov.Imm(asm.R2, 3),
							asm.Add.Imm(asm.R2, 4),
							asm.Add.Reg(asm.R0, asm.R2),
						},
					},
				},
			},
			{
				name: "OrigPosAndSliceIDTies",
				slices: []superoptSlice{
					{
						destID:  1,
						indices: []int{2, 2, 5},
						insns: asm.Instructions{
							asm.Mov.Imm(asm.R1, 11),
							asm.Add.Imm(asm.R3, 13),
							asm.Add.Reg(asm.R0, asm.R1),
						},
					},
					{
						destID:  2,
						indices: []int{2, 4},
						insns: asm.Instructions{
							asm.Mov.Imm(asm.R2, 22),
							asm.Add.Imm(asm.R2, 33).WithSymbol("core_pin"),
						},
					},
					{
						destID:  3,
						indices: []int{0, 2},
						insns: asm.Instructions{
							asm.Mov.Imm(asm.R4, 44),
							asm.Add.Imm(asm.R5, 55),
						},
					},
				},
			},
		}
		for _, tc := range cases {
			t.Run(tc.name, func(t *testing.T) {
				got, gotOK := recomposeSlices(tc.slices, coreSyms)
				want, wantOK := bruteForceRecomposeSlices(tc.slices, coreSyms)
				if gotOK != wantOK || !reflect.DeepEqual(got, want) {
					t.Fatalf("recomposeSlices(%s) mismatch: ok=(%v,%v)\ngot:  %v\nwant: %v",
						tc.name, gotOK, wantOK, got, want)
				}
			})
		}
	})

	t.Run("RandomizedBlocks", func(t *testing.T) {
		rng := rand.New(rand.NewSource(42))
		regs := []asm.Register{asm.R0, asm.R1, asm.R2, asm.R3, asm.R4, asm.R5}
		for trial := range 25 {
			block := make(asm.Instructions, 32)
			for i := range block {
				dst := regs[rng.Intn(len(regs))]
				src := regs[rng.Intn(len(regs))]
				switch rng.Intn(4) {
				case 0:
					block[i] = asm.Mov.Imm(dst, int32(rng.Intn(100)))
				case 1:
					block[i] = asm.Add.Imm(dst, int32(rng.Intn(50)))
				case 2:
					block[i] = asm.Add.Reg(dst, src)
				case 3:
					block[i] = asm.StoreMem(asm.R10, int16(-8*(1+rng.Intn(4))), src, asm.DWord)
				}
			}
			gotDAG := recomposeBlockDAG(block)
			wantDAG := bruteForceRecomposeBlockDAG(block)
			if !reflect.DeepEqual(gotDAG, wantDAG) {
				t.Fatalf("trial %d: recomposeBlockDAG mismatch", trial)
			}

			slices := []superoptSlice{
				{destID: 1, indices: make([]int, 0, 16), insns: make(asm.Instructions, 0, 16)},
				{destID: 2, indices: make([]int, 0, 16), insns: make(asm.Instructions, 0, 16)},
			}
			for i, inst := range block {
				sid := i % 2
				slices[sid].indices = append(slices[sid].indices, i)
				slices[sid].insns = append(slices[sid].insns, inst)
			}
			gotSlices, gotOK := recomposeSlices(slices, nil)
			wantSlices, wantOK := bruteForceRecomposeSlices(slices, nil)
			if gotOK != wantOK || !reflect.DeepEqual(gotSlices, wantSlices) {
				t.Fatalf("trial %d: recomposeSlices mismatch: ok=(%v,%v)", trial, gotOK, wantOK)
			}
		}
	})
}

func TestSuperopt2000InstructionBasicBlockStress(t *testing.T) {
	const numBody = 2000

	// Build a 2,000-instruction straight-line basic block with interleaved
	// register chains and periodic stack operations, followed by Return().
	regs := []asm.Register{asm.R1, asm.R2, asm.R3, asm.R4, asm.R5, asm.R6}
	body := make(asm.Instructions, 0, numBody)
	for _, r := range regs {
		body = append(body, asm.Mov.Imm(r, int32(r)+1))
	}
	for len(body) < numBody-len(regs) {
		r := regs[len(body)%len(regs)]
		switch len(body) % 10 {
		case 0:
			body = append(body, asm.StoreMem(asm.R10, -8, r, asm.DWord))
		case 5:
			body = append(body, asm.LoadMem(asm.R7, asm.R10, -8, asm.DWord))
		default:
			body = append(body, asm.Add.Imm(r, 3))
		}
	}
	body = append(body, asm.Mov.Reg(asm.R0, asm.R1))
	for _, r := range regs[1:] {
		body = append(body, asm.Add.Reg(asm.R0, r))
	}

	prog := make(asm.Instructions, 0, numBody+1)
	prog = append(prog, body...)
	prog = append(prog, asm.Return())

	var wantState isa.VMState
	wantState.Regs[asm.R10] = isa.MaxStackBytes
	if err := isa.Interpret(prog, &wantState, numBody+64); err != nil {
		t.Fatalf("isa.Interpret(orig) error = %v", err)
	}

	// RecomposeBlockDAG on 2,000-instruction block.
	startDAG := time.Now()
	recomposedDAG := recomposeBlockDAG(body)
	dagElapsed := time.Since(startDAG)
	t.Logf("recomposeBlockDAG(%d insns) elapsed = %v", len(body), dagElapsed)
	if dagElapsed >= time.Second {
		t.Fatalf("recomposeBlockDAG(%d insns) took %v, want < 1s", len(body), dagElapsed)
	}
	if len(recomposedDAG) != len(body) {
		t.Fatalf("recomposeBlockDAG len = %d, want %d", len(recomposedDAG), len(body))
	}
	var dagState isa.VMState
	dagState.Regs[asm.R10] = isa.MaxStackBytes
	if err := isa.Interpret(append(recomposedDAG, asm.Return()), &dagState, numBody+64); err != nil {
		t.Fatalf("isa.Interpret(recomposedDAG) error = %v", err)
	}
	if dagState.Regs[asm.R0] != wantState.Regs[asm.R0] {
		t.Fatalf("recomposeBlockDAG R0 = %d, want %d", dagState.Regs[asm.R0], wantState.Regs[asm.R0])
	}

	// RecomposeSlices on 2,000 instructions partitioned across 6 slices.
	slices := make([]superoptSlice, len(regs))
	for i := range slices {
		slices[i].destID = uint32(i)
	}
	for i, inst := range body {
		sid := i % len(slices)
		slices[sid].indices = append(slices[sid].indices, i)
		slices[sid].insns = append(slices[sid].insns, inst)
	}
	startSlices := time.Now()
	recomposedSlices, ok := recomposeSlices(slices, nil)
	slicesElapsed := time.Since(startSlices)
	t.Logf("recomposeSlices(%d insns) elapsed = %v", len(body), slicesElapsed)
	if slicesElapsed >= time.Second {
		t.Fatalf("recomposeSlices(%d insns) took %v, want < 1s", len(body), slicesElapsed)
	}
	if !ok || len(recomposedSlices) != len(body) {
		t.Fatalf("recomposeSlices = (len=%d, ok=%v), want (len=%d, true)", len(recomposedSlices), ok, len(body))
	}
	var sliceState isa.VMState
	sliceState.Regs[asm.R10] = isa.MaxStackBytes
	if err := isa.Interpret(append(recomposedSlices, asm.Return()), &sliceState, numBody+64); err != nil {
		t.Fatalf("isa.Interpret(recomposedSlices) error = %v", err)
	}
	if sliceState.Regs[asm.R0] != wantState.Regs[asm.R0] {
		t.Fatalf("recomposeSlices R0 = %d, want %d", sliceState.Regs[asm.R0], wantState.Regs[asm.R0])
	}

	// Full Superoptimize pass on the 2,000-instruction basic block.
	startOpt := time.Now()
	opt, err := Superoptimize(prog, 16, false, ebpf.XDP, isa.ForKernel(6, 6))
	optElapsed := time.Since(startOpt)
	t.Logf("Superoptimize(%d insns) elapsed = %v (len %d -> %d)", len(prog), optElapsed, len(prog), len(opt))
	if err != nil {
		t.Fatalf("Superoptimize(%d insns) error = %v", len(prog), err)
	}
	if optElapsed >= time.Second {
		t.Fatalf("Superoptimize(%d insns) took %v, want < 1s", len(prog), optElapsed)
	}
	if len(opt) == 0 || len(opt) > len(prog) {
		t.Fatalf("Superoptimize len = %d, want in [1, %d]", len(opt), len(prog))
	}
	var optState isa.VMState
	optState.Regs[asm.R10] = isa.MaxStackBytes
	if err := isa.Interpret(opt, &optState, numBody+64); err != nil {
		t.Fatalf("isa.Interpret(Superoptimize) error = %v", err)
	}
	if optState.Regs[asm.R0] != wantState.Regs[asm.R0] {
		t.Fatalf("Superoptimize R0 = %d, want %d", optState.Regs[asm.R0], wantState.Regs[asm.R0])
	}
}

func TestRelaxLongJumpsAndFuseMemSX(t *testing.T) {
	t.Parallel()

	// fuseMemSX fuses LoadMem(B/H/W) + MovSX(8/16/32) into a single LoadMemSX.
	seq := asm.Instructions{
		asm.LoadMem(asm.R0, asm.R10, -4, asm.Half).WithSymbol("load_signed"),
		asm.MovSX16.Reg(asm.R0, asm.R0),
		asm.Return(),
	}
	fused := fuseMemSX(seq, nil)
	if len(fused) != 2 {
		t.Fatalf("fuseMemSX len = %d, want 2", len(fused))
	}
	if fused[0].OpCode != asm.LoadMemSXOp(asm.Half) || fused[0].Symbol() != "load_signed" {
		t.Fatalf("fuseMemSX[0] = %v (sym=%q), want LoadMemSX(Half) with sym load_signed", fused[0], fused[0].Symbol())
	}

	// RelaxLongJumps rewrites >32767-slot Ja into Jump32Class | Ja (GOTOL).
	const pad = 33000
	longProg := make(asm.Instructions, 0, pad+3)
	longProg = append(longProg, asm.Ja.Label("far_target"))
	for range pad {
		longProg = append(longProg, asm.Mov.Imm(asm.R0, 0))
	}
	longProg = append(longProg, asm.Mov.Imm(asm.R0, 42).WithSymbol("far_target"), asm.Return())

	tgt := isa.Current
	tgt.HasGOTOL = true
	relaxed := RelaxLongJumps(longProg, &tgt)
	if relaxed[0].OpCode.Class() != asm.Jump32Class || relaxed[0].OpCode.JumpOp() != asm.Ja || relaxed[0].Constant != pad {
		t.Fatalf("RelaxLongJumps[0] = %v (const=%d), want Jump32Class|Ja const=%d", relaxed[0], relaxed[0].Constant, pad)
	}
	var st isa.VMState
	st.Regs[asm.R10] = isa.MaxStackBytes
	if err := isa.Interpret(relaxed, &st, 16); err != nil {
		t.Fatalf("isa.Interpret(relaxed) error = %v", err)
	}
	if st.Regs[asm.R0] != 42 {
		t.Fatalf("isa.Interpret(relaxed) R0 = %d, want 42", st.Regs[asm.R0])
	}
}

func TestRefineBytecodeVerifiedRollbackAndDiagnostics(t *testing.T) {
	// Round 0: add-add-imm folds (1+2 -> 3), then mov-add-imm-fold in round 1 (10+3 -> 13).
	prog := asm.Instructions{
		asm.Mov.Imm(asm.R0, 10),
		asm.Add.Imm(asm.R0, 1),
		asm.Add.Imm(asm.R0, 2),
		asm.Return(),
	}
	initRegs := isa.InitialVerifyRegsForContract(true, ebpf.XDP)
	opts := isa.VerifyOptions{}

	// 1. Diagnostics ON vs OFF must yield byte-identical instructions.
	noDiagCode, _, noDiagRules, err := refineBytecodeWithOptionsDiag(prog, 0, initRegs, opts, nil, nil, true, SuperoptOrderDefault, nil)
	if err != nil {
		t.Fatalf("refine without diag: %v", err)
	}
	var diag RefineDiagnostics
	withDiagCode, _, withDiagRules, err := refineBytecodeWithOptionsDiag(prog, 0, initRegs, opts, nil, nil, true, SuperoptOrderDefault, &diag)
	if err != nil {
		t.Fatalf("refine with diag: %v", err)
	}
	if !insnsEqualExact(noDiagCode, withDiagCode) || noDiagRules != withDiagRules {
		t.Fatalf("diagnostics altered codegen: rules %d vs %d", noDiagRules, withDiagRules)
	}
	if diag.ExitReason != RefineExitStable || diag.InputSlots != 4 || diag.OutputSlots != insnSlotCount(withDiagCode) {
		t.Fatalf("unexpected diagnostics: %+v", diag)
	}
	if diag.SuperoptCommitted == 0 {
		t.Fatalf("expected committed superopt rules, got %+v", diag)
	}

	// 2. Forced failure in round 1 must preserve round 0 improvements and record rollback.
	defer func() { testInjectRefineFailure = nil }()
	testInjectRefineFailure = func(round int, phase string, _ asm.Instructions) bool {
		return round >= 1 && (phase == "superopt" || phase == "fallback" || phase == "contiguous" || phase == "epso")
	}
	var rbDiag RefineDiagnostics
	rbCode, rbAttrs, _, err := refineBytecodeWithOptionsDiag(prog, 0, initRegs, opts, nil, nil, true, SuperoptOrderDefault, &rbDiag)
	if err != nil {
		t.Fatalf("refine with injected round-1 failure: %v", err)
	}
	if len(rbAttrs) != len(rbCode) {
		t.Fatalf("attrs len %d != code len %d after rollback", len(rbAttrs), len(rbCode))
	}
	if rbDiag.SuperoptCommitted == 0 || rbDiag.SuperoptRolledBack == 0 {
		t.Fatalf("expected round-0 commit and round-1 rollback, got %+v", rbDiag)
	}
	if rbDiag.FallbackRolledBack == 0 {
		t.Fatalf("expected round-1 fallback rejection to be recorded, got %+v", rbDiag)
	}
	// Semantics must still return 13.
	var st isa.VMState
	st.Regs[asm.R10] = isa.MaxStackBytes
	if err := isa.Interpret(rbCode, &st, 32); err != nil {
		t.Fatalf("interpret rolled-back code: %v", err)
	}
	if st.Regs[asm.R0] != 13 {
		t.Fatalf("rolled-back R0 = %d, want 13", st.Regs[asm.R0])
	}
}

func TestMapLookupCacheStabilityContract(t *testing.T) {
	// Two consecutive lookups on the same map & key in a single basic block.
	mkProg := func(mapName string) asm.Instructions {
		return asm.Instructions{
			asm.StoreImm(asm.R10, -4, 0, asm.Word),
			asm.LoadMapPtr(asm.R1, 0).WithReference(mapName),
			asm.Mov.Reg(asm.R2, asm.R10),
			asm.Add.Imm(asm.R2, -4),
			asm.FnMapLookupElem.Call(),
			asm.Mov.Reg(asm.R6, asm.R0),
			asm.LoadMapPtr(asm.R1, 0).WithReference(mapName),
			asm.Mov.Reg(asm.R2, asm.R10),
			asm.Add.Imm(asm.R2, -4),
			asm.FnMapLookupElem.Call(),
			asm.Mov.Imm(asm.R0, 0),
			asm.Return(),
		}
	}
	countLookups := func(insns asm.Instructions) int {
		n := 0
		for _, inst := range insns {
			if inst.IsBuiltinCall() && asm.BuiltinFunc(inst.Constant) == asm.FnMapLookupElem {
				n++
			}
		}
		return n
	}

	initRegs := isa.InitialVerifyRegsForContract(true, ebpf.XDP)
	opts := isa.VerifyOptions{}

	// 1. Dynamic/unknown map (e.g. Hash where external actor may delete/replace entry):
	//    both lookups MUST be preserved.
	hashProg := mkProg("dynamic_hash")
	hashAttrs, err := isa.AnalyzeAndVerifyWithOptions(hashProg, 8, initRegs, opts)
	if err != nil {
		t.Fatalf("analyze hashProg: %v", err)
	}
	hashOut, _ := refineBytecodePass(hashProg, hashAttrs, nil, nil, true)
	if got := countLookups(hashOut); got != 2 {
		t.Fatalf("dynamic map lookup count = %d, want 2 (must not cache unstable map)", got)
	}

	// 2. Fixed-slot Array map: second lookup may safely reuse R6.
	arrProg := mkProg("fixed_array")
	arrAttrs, err := isa.AnalyzeAndVerifyWithOptions(arrProg, 8, initRegs, opts)
	if err != nil {
		t.Fatalf("analyze arrProg: %v", err)
	}
	arrOut, changed := refineBytecodePass(arrProg, arrAttrs, nil, map[string]bool{"fixed_array": true}, true)
	if !changed || countLookups(arrOut) != 1 {
		t.Fatalf("fixed array lookup count = %d (changed=%v), want 1", countLookups(arrOut), changed)
	}
}

func TestMacroOpAtomicRMWConcurrencyAudit(t *testing.T) {
	// Verify ruleMacroOpAtomicRMW rejects unaligned offsets, live temporaries,
	// and non-map-value pointers.
	mkAttrs := func(baseClass isa.VerifierPointerClass, baseOff int32, liveOut uint16) []isa.InsnAttr {
		var r [11]isa.RegAttr
		r[asm.R10] = isa.PointerRegAttr(isa.VerifierStackPointer, 0, true, 8)
		for reg := asm.R0; reg <= asm.R9; reg++ {
			r[reg] = isa.ScalarRegAttr()
		}
		r[asm.R1] = isa.PointerRegAttr(baseClass, baseOff, true, 8)
		attrs := make([]isa.InsnAttr, 3)
		for i := range attrs {
			attrs[i].Regs = r
			attrs[i].LiveOutRegs = liveOut
		}
		return attrs
	}
	seq := asm.Instructions{
		asm.LoadMem(asm.R2, asm.R1, 0, asm.DWord),
		asm.Add.Reg(asm.R2, asm.R3),
		asm.StoreMem(asm.R1, 0, asm.R2, asm.DWord),
	}
	// Must reject stack pointer (not a map value).
	if _, applied := ApplySuperopt(seq, mkAttrs(isa.VerifierStackPointer, -16, isa.RegMaskBit(asm.R0)), nil); applied != 0 {
		t.Fatalf("macro-op-atomic-rmw wrongly matched stack pointer")
	}
	// Must reject when loaded temp R2 is still live out.
	if _, applied := ApplySuperopt(seq, mkAttrs(isa.VerifierMapValuePointer, 0, isa.RegMaskBit(asm.R2)), nil); applied != 0 {
		t.Fatalf("macro-op-atomic-rmw wrongly matched when R2 is live-out")
	}
	// Must reject unaligned offset.
	if _, applied := ApplySuperopt(seq, mkAttrs(isa.VerifierMapValuePointer, 4, isa.RegMaskBit(asm.R0)), nil); applied != 0 {
		t.Fatalf("macro-op-atomic-rmw wrongly matched unaligned offset")
	}
}

func TestKnownZeroAND32Elision(t *testing.T) {
	initRegs := isa.InitialVerifyRegsForContract(true, ebpf.XDP)
	opts := isa.VerifyOptions{}

	checkSameSemantics := func(t *testing.T, orig, opt asm.Instructions, inputs []uint64) {
		t.Helper()
		for _, in := range inputs {
			var sOrig, sOpt isa.VMState
			sOrig.Regs[asm.R10] = isa.MaxStackBytes
			sOrig.Regs[asm.R1] = in
			sOrig.Stack[isa.MaxStackBytes-8] = byte(in)
			sOrig.Stack[isa.MaxStackBytes-7] = byte(in >> 8)
			sOpt = sOrig
			if err := isa.Interpret(orig, &sOrig, 64); err != nil {
				t.Fatalf("interpret orig(in=%#x): %v", in, err)
			}
			if err := isa.Interpret(opt, &sOpt, 64); err != nil {
				t.Fatalf("interpret opt(in=%#x): %v", in, err)
			}
			if sOrig.Regs[asm.R0] != sOpt.Regs[asm.R0] {
				t.Fatalf("in=%#x: orig R0=%#x != opt R0=%#x", in, sOrig.Regs[asm.R0], sOpt.Regs[asm.R0])
			}
		}
	}

	// Positive cases: redundant AND32 must be eliminated.
	t.Run("LDXB_followed_by_AND32_255", func(t *testing.T) {
		prog := asm.Instructions{
			asm.StoreImm(asm.R10, -8, 0xab, asm.Byte),
			asm.LoadMem(asm.R0, asm.R10, -8, asm.Byte),
			asm.And.Imm32(asm.R0, 0xff),
			asm.Return(),
		}
		attrs, err := isa.AnalyzeAndVerifyWithOptions(prog, 8, initRegs, opts)
		if err != nil {
			t.Fatal(err)
		}
		opt, changed := refineBytecodePass(prog, attrs, nil, nil, true)
		if !changed || len(opt) >= len(prog) {
			t.Fatalf("expected LDXB+AND32 255 elision, len %d -> %d (changed=%v)", len(prog), len(opt), changed)
		}
		checkSameSemantics(t, prog, opt, []uint64{0, 1, 0xff, 0xffffffff000000ab})
	})

	t.Run("Repeated_AND32_with_intervening_insn", func(t *testing.T) {
		masks := []int32{0, 1, 0x7f, 0x80, 0xff, 0xffff, 0x7fffffff, -0x80000000, -1}
		for _, m := range masks {
			scRegs := initRegs
			scRegs[asm.R3] = isa.ScalarRegAttr()
			prog := asm.Instructions{
				asm.Mov.Reg(asm.R0, asm.R3),
				asm.Mov.Imm(asm.R2, 7),
				asm.And.Imm32(asm.R0, m),
				asm.Add.Imm(asm.R2, 1),
				asm.And.Imm32(asm.R0, m),
				asm.Return(),
			}
			attrs, err := isa.AnalyzeAndVerifyWithOptions(prog, 0, scRegs, opts)
			if err != nil {
				t.Fatalf("mask=%#x analyze: %v", uint32(m), err)
			}
			opt, changed := refineBytecodePass(prog, attrs, nil, nil, true)
			if !changed {
				t.Fatalf("mask=%#x: expected second AND32 to be elided", uint32(m))
			}
			andCount := 0
			for _, ins := range opt {
				if ins.OpCode == asm.And.Op32(asm.ImmSource) {
					andCount++
				}
			}
			if m != 0 && andCount != 1 {
				t.Fatalf("mask=%#x: got %d AND32 insns, want 1", uint32(m), andCount)
			}
		}
	})

	// Negative cases: MUST NOT elide AND32!
	t.Run("UnknownHighBits_AND32_0xffffffff_preserved", func(t *testing.T) {
		scRegs := initRegs
		scRegs[asm.R3] = isa.ScalarRegAttr()
		prog := asm.Instructions{
			asm.Mov.Reg(asm.R0, asm.R3),
			asm.And.Imm32(asm.R0, -1), // 0xffffffff: zeroes bits 32..63!
			asm.Return(),
		}
		attrs, err := isa.AnalyzeAndVerifyWithOptions(prog, 0, scRegs, opts)
		if err != nil {
			t.Fatal(err)
		}
		opt, _ := refineBytecodePass(prog, attrs, nil, nil, true)
		hasAnd32 := false
		for _, ins := range opt {
			if ins.OpCode == asm.And.Op32(asm.ImmSource) {
				hasAnd32 = true
			}
		}
		if !hasAnd32 {
			t.Fatalf("AND32 0xffffffff on unknown 64-bit scalar was wrongly elided!")
		}
		// Counterexample x = 0xFFFFFFFF00000001 must produce 1, not x.
		var s isa.VMState
		s.Regs[asm.R3] = 0xFFFFFFFF00000001
		if err := isa.Interpret(opt, &s, 16); err != nil {
			t.Fatal(err)
		}
		if s.Regs[asm.R0] != 1 {
			t.Fatalf("R0 = %#x, want 1", s.Regs[asm.R0])
		}
	})

	t.Run("HoleMask_Range0to5_AND32_5_preserved", func(t *testing.T) {
		scRegs := initRegs
		scRegs[asm.R3] = isa.ScalarRegAttr()
		// Join of 2 and 4 gives range [2, 4] <= 5, but 2 & 5 == 0 != 2!
		prog := asm.Instructions{
			asm.JEq.Imm(asm.R3, 0, "branch_four"),
			asm.Mov.Imm(asm.R0, 2),
			asm.Ja.Label("join"),
			asm.Mov.Imm(asm.R0, 4).WithSymbol("branch_four"),
			asm.And.Imm32(asm.R0, 5).WithSymbol("join"),
			asm.Return(),
		}
		attrs, err := isa.AnalyzeAndVerifyWithOptions(prog, 0, scRegs, opts)
		if err != nil {
			t.Fatal(err)
		}
		opt, _ := refineBytecodePass(prog, attrs, nil, nil, true)
		var s isa.VMState
		s.Regs[asm.R3] = 1 // takes R0=2 branch; 2 & 5 must be 0
		if err := isa.Interpret(opt, &s, 16); err != nil {
			t.Fatal(err)
		}
		if s.Regs[asm.R0] != 0 {
			t.Fatalf("hole mask AND32 5 on 2 produced %d, want 0", s.Regs[asm.R0])
		}
	})

	t.Run("Join_1_and_257_AND32_255_preserved", func(t *testing.T) {
		scRegs := initRegs
		scRegs[asm.R3] = isa.ScalarRegAttr()
		prog := asm.Instructions{
			asm.JEq.Imm(asm.R3, 0, "branch_257"),
			asm.Mov.Imm(asm.R0, 1),
			asm.Ja.Label("join"),
			asm.Mov.Imm(asm.R0, 257).WithSymbol("branch_257"),
			asm.And.Imm32(asm.R0, 255).WithSymbol("join"),
			asm.Return(),
		}
		attrs, err := isa.AnalyzeAndVerifyWithOptions(prog, 0, scRegs, opts)
		if err != nil {
			t.Fatal(err)
		}
		opt, _ := refineBytecodePass(prog, attrs, nil, nil, true)
		var s isa.VMState
		s.Regs[asm.R3] = 0 // takes 257; 257 & 255 must be 1
		if err := isa.Interpret(opt, &s, 16); err != nil {
			t.Fatal(err)
		}
		if s.Regs[asm.R0] != 1 {
			t.Fatalf("AND32 255 on 257 produced %d, want 1", s.Regs[asm.R0])
		}
	})
}

func TestSuperoptALU32MaskRulesEquivalenceAndSafety(t *testing.T) {
	boundaryMasks := []int32{0, 1, 0x7f, 0x80, 0xff, 0xffff, 0x7fffffff, -0x80000000, -1}
	inputs := []uint64{0, 1, 0x7f, 0x80, 0xff, 0x100, 0x7fffffff, 0x80000000, 0xffffffff, 0xdeadbeef12345678, ^uint64(0)}

	mkScalarAttrs := func(n int) []isa.InsnAttr {
		attrs := make([]isa.InsnAttr, n)
		for i := range attrs {
			attrs[i].Regs[asm.R0] = isa.ScalarRegAttr()
			attrs[i].LiveOutRegs = isa.RegMaskBit(asm.R0)
		}
		return attrs
	}

	// abs-mov32-and32-imm across all 32-bit boundary masks (including sign-bit masks).
	for _, m := range boundaryMasks {
		seq := asm.Instructions{
			asm.Mov.Reg32(asm.R0, asm.R0),
			asm.And.Imm32(asm.R0, m),
		}
		out, applied := ApplySuperopt(seq, mkScalarAttrs(len(seq)), nil)
		if applied != 1 || len(out) != 1 || out[0].OpCode != asm.And.Op32(asm.ImmSource) {
			t.Fatalf("abs-mov32-and32-imm mask=%#x: applied=%d out=%v", uint32(m), applied, out)
		}
		origProg := append(append(asm.Instructions(nil), seq...), asm.Return())
		optProg := append(append(asm.Instructions(nil), out...), asm.Return())
		for _, in := range inputs {
			var s1, s2 isa.VMState
			s1.Regs[asm.R0], s2.Regs[asm.R0] = in, in
			if err := isa.Interpret(origProg, &s1, 16); err != nil {
				t.Fatal(err)
			}
			if err := isa.Interpret(optProg, &s2, 16); err != nil {
				t.Fatal(err)
			}
			if s1.Regs[asm.R0] != s2.Regs[asm.R0] {
				t.Fatalf("abs-mov32-and32-imm mask=%#x in=%#x: orig=%#x != opt=%#x", uint32(m), in, s1.Regs[asm.R0], s2.Regs[asm.R0])
			}
		}
	}

	// and32-and32-imm across all pairs of boundary masks (including narrowing order 0xffff -> 0xff).
	for _, m1 := range boundaryMasks {
		for _, m2 := range boundaryMasks {
			seq := asm.Instructions{
				asm.And.Imm32(asm.R0, m1),
				asm.And.Imm32(asm.R0, m2),
			}
			out, applied := ApplySuperopt(seq, mkScalarAttrs(len(seq)), nil)
			if applied != 1 || len(out) != 1 || out[0].OpCode != asm.And.Op32(asm.ImmSource) {
				t.Fatalf("and32-and32-imm m1=%#x m2=%#x: applied=%d out=%v", uint32(m1), uint32(m2), applied, out)
			}
			origProg := append(append(asm.Instructions(nil), seq...), asm.Return())
			optProg := append(append(asm.Instructions(nil), out...), asm.Return())
			for _, in := range inputs {
				var s1, s2 isa.VMState
				s1.Regs[asm.R0], s2.Regs[asm.R0] = in, in
				if err := isa.Interpret(origProg, &s1, 16); err != nil {
					t.Fatal(err)
				}
				if err := isa.Interpret(optProg, &s2, 16); err != nil {
					t.Fatal(err)
				}
				if s1.Regs[asm.R0] != s2.Regs[asm.R0] {
					t.Fatalf("and32-and32-imm m1=%#x m2=%#x in=%#x: orig=%#x != opt=%#x", uint32(m1), uint32(m2), in, s1.Regs[asm.R0], s2.Regs[asm.R0])
				}
			}
		}
	}

	// Must reject pointer operands.
	ptrAttrs := make([]isa.InsnAttr, 2)
	for i := range ptrAttrs {
		ptrAttrs[i].Regs[asm.R0] = isa.RegAttr{Initialized: true, Class: isa.VerifierMapValuePointer}
	}
	if _, applied := ApplySuperopt(asm.Instructions{asm.And.Imm32(asm.R0, 0xff), asm.And.Imm32(asm.R0, 0xf)}, ptrAttrs, nil); applied != 0 {
		t.Fatalf("and32-and32-imm matched pointer register")
	}
	if _, applied := ApplySuperopt(asm.Instructions{asm.Mov.Reg32(asm.R0, asm.R0), asm.And.Imm32(asm.R0, 0xff)}, ptrAttrs, nil); applied != 0 {
		t.Fatalf("abs-mov32-and32-imm matched pointer register")
	}
}

func TestSuperoptOrderDistinguishesVariants(t *testing.T) {
	initRegs := isa.InitialVerifyRegsForContract(true, ebpf.XDP)
	initRegs[asm.R2] = isa.ScalarRegAttr()
	initRegs[asm.R3] = isa.ScalarRegAttr()
	opts := isa.VerifyOptions{}

	// Program combining:
	// 1. A large straight-line block with non-contiguous interleaved slices
	//    (R2 += 1; R3 += 10; R2 += 2; R3 += 20) that only EPSO rewrites.
	// 2. A short 2-instruction block (< 4 insns) with a contiguous rewrite
	//    (R0 += 3; R0 += 4) skipped by EPSO's n>=4 threshold.
	// 3. A CO-RE protected symbol that must remain intact.
	prog := asm.Instructions{
		// Large EPSO block (interleaved independent chains on R2 and R3,
		// kept disjoint until after the branch so EPSO extracts two exclusive slices).
		asm.Add.Imm(asm.R2, 1),
		asm.Add.Imm(asm.R3, 10),
		asm.Add.Imm(asm.R2, 2),
		asm.Add.Imm(asm.R3, 20),
		asm.JEq.Imm(asm.R2, 0, "short_blk"),
		// CO-RE protected pair (must not be merged across core_keep).
		asm.Mov.Reg(asm.R0, asm.R2),
		asm.Add.Reg(asm.R0, asm.R3),
		asm.Add.Imm(asm.R0, 5),
		asm.Add.Imm(asm.R0, 6).WithSymbol("core_keep"),
		asm.Return(),
		// Short 2-insn contiguous block (< 4 insns).
		asm.Add.Imm(asm.R3, 3).WithSymbol("short_blk"),
		asm.Add.Imm(asm.R3, 4),
		asm.Mov.Reg(asm.R0, asm.R3),
		asm.Return(),
	}
	coreSymbols := map[string]bool{"core_keep": true}

	orders := []struct {
		name  string
		order SuperoptOrder
	}{
		{"A_Default", SuperoptOrderDefault},
		{"B_ContiguousOnly", SuperoptOrderContiguousOnly},
		{"C_ContiguousThenEPSO", SuperoptOrderContiguousThenEPSO},
		{"D_EPSOThenContiguous", SuperoptOrderEPSOThenContiguous},
	}

	results := make(map[string]RefineDiagnostics, len(orders))
	for _, tc := range orders {
		var diag RefineDiagnostics
		out, attrs, _, err := refineBytecodeWithOptionsDiag(prog, 0, initRegs, opts, coreSymbols, nil, true, tc.order, &diag)
		if err != nil {
			t.Fatalf("%s refine failed: %v", tc.name, err)
		}
		if len(attrs) != len(out) {
			t.Fatalf("%s attrs len %d != code len %d", tc.name, len(attrs), len(out))
		}
		// Protected CO-RE symbol must still exist.
		foundCore := false
		for _, ins := range out {
			if ins.Symbol() == "core_keep" {
				foundCore = true
			}
		}
		if !foundCore {
			t.Fatalf("%s dropped CO-RE symbol core_keep", tc.name)
		}
		// Verify exact VM semantic equivalence on both branch paths.
		for _, r2 := range []uint64{0, 5, ^uint64(2)} {
			var sOrig, sOpt isa.VMState
			sOrig.Regs[asm.R2], sOrig.Regs[asm.R3] = r2, 100
			sOpt = sOrig
			if err := isa.Interpret(prog, &sOrig, 64); err != nil {
				t.Fatal(err)
			}
			if err := isa.Interpret(out, &sOpt, 64); err != nil {
				t.Fatal(err)
			}
			if sOrig.Regs[asm.R0] != sOpt.Regs[asm.R0] {
				t.Fatalf("%s r2=%d: orig R0=%d != opt R0=%d", tc.name, r2, sOrig.Regs[asm.R0], sOpt.Regs[asm.R0])
			}
		}
		results[tc.name] = diag
		t.Logf("%s: in=%d out=%d rounds=%d analyze=%d committed=%d exit=%d",
			tc.name, diag.InputSlots, diag.OutputSlots, diag.Rounds, diag.AnalyzeCalls, diag.SuperoptCommitted, diag.ExitReason)
	}

	// B (ContiguousOnly) cannot fold the interleaved EPSO chains, so C and D must
	// produce strictly fewer slots than B (and no worse than A).
	if results["C_ContiguousThenEPSO"].OutputSlots >= results["B_ContiguousOnly"].OutputSlots {
		t.Fatalf("expected C (%d) < B (%d) on interleaved EPSO block", results["C_ContiguousThenEPSO"].OutputSlots, results["B_ContiguousOnly"].OutputSlots)
	}
	if results["D_EPSOThenContiguous"].OutputSlots != results["C_ContiguousThenEPSO"].OutputSlots {
		t.Fatalf("expected D (%d) == C (%d)", results["D_EPSOThenContiguous"].OutputSlots, results["C_ContiguousThenEPSO"].OutputSlots)
	}
	// Verify fallback on rejected EPSO step in C and D preserves semantics.
	prevHook := testInjectRefineFailure
	testInjectRefineFailure = func(round int, phase string, _ asm.Instructions) bool {
		return round == 0 && phase == "epso"
	}
	defer func() { testInjectRefineFailure = prevHook }()
	var fbDiag RefineDiagnostics
	fbOut, fbAttrs, _, err := refineBytecodeWithOptionsDiag(prog, 0, initRegs, opts, coreSymbols, nil, true, SuperoptOrderEPSOThenContiguous, &fbDiag)
	if err != nil {
		t.Fatalf("fallback refine failed: %v", err)
	}
	if len(fbAttrs) != len(fbOut) || fbDiag.SuperoptRolledBack == 0 {
		t.Fatalf("expected rolled-back epso step with coherent attrs: diag=%+v", fbDiag)
	}
}

func TestStackDSEDerivedFrameBase(t *testing.T) {
	initRegs := isa.InitialVerifyRegsForContract(true, ebpf.XDP)
	initRegs[asm.R3] = isa.ScalarRegAttr()
	opts := isa.VerifyOptions{}

	// 1. Dead store via derived stack pointer (R2 = R10 - 16) must be elided.
	t.Run("DerivedStackDeadStoreElided", func(t *testing.T) {
		prog := asm.Instructions{
			asm.Mov.Reg(asm.R2, asm.R10),
			asm.Add.Imm(asm.R2, -16),
			asm.StoreImm(asm.R2, 0, 0x11, asm.DWord), // overwritten below
			asm.StoreImm(asm.R2, 0, 0x22, asm.DWord),
			asm.LoadMem(asm.R0, asm.R10, -16, asm.DWord),
			asm.Return(),
		}
		attrs, err := isa.AnalyzeAndVerifyWithOptions(prog, 16, initRegs, opts)
		if err != nil {
			t.Fatal(err)
		}
		opt, changed := refineBytecodePass(prog, attrs, nil, nil, true)
		if !changed {
			t.Fatalf("expected dead derived-stack store to be elided")
		}
		var sOrig, sOpt isa.VMState
		sOrig.Regs[asm.R10], sOpt.Regs[asm.R10] = isa.MaxStackBytes, isa.MaxStackBytes
		if err := isa.Interpret(prog, &sOrig, 32); err != nil {
			t.Fatal(err)
		}
		if err := isa.Interpret(opt, &sOpt, 32); err != nil {
			t.Fatal(err)
		}
		if sOrig.Regs[asm.R0] != 0x22 || sOpt.Regs[asm.R0] != 0x22 {
			t.Fatalf("R0 mismatch: orig=%#x opt=%#x", sOrig.Regs[asm.R0], sOpt.Regs[asm.R0])
		}
		stores := 0
		for _, ins := range opt {
			if ins.OpCode.Class() == asm.StClass {
				stores++
			}
		}
		if stores != 1 {
			t.Fatalf("got %d stores after DSE, want 1", stores)
		}
	})

	// 2. Partial overlap: 8-byte store followed by 4-byte overwrite leaves upper
	// 4 bytes live and MUST NOT be elided.
	t.Run("PartialOverlapPreserved", func(t *testing.T) {
		prog := asm.Instructions{
			asm.Mov.Reg(asm.R2, asm.R10),
			asm.Add.Imm(asm.R2, -16),
			asm.StoreImm(asm.R2, 0, -1, asm.DWord),
			asm.StoreImm(asm.R2, 0, 0x1234, asm.Word),
			asm.LoadMem(asm.R0, asm.R10, -12, asm.Word),
			asm.Return(),
		}
		attrs, err := isa.AnalyzeAndVerifyWithOptions(prog, 16, initRegs, opts)
		if err != nil {
			t.Fatal(err)
		}
		opt, _ := refineBytecodePass(prog, attrs, nil, nil, true)
		var sOrig, sOpt isa.VMState
		sOrig.Regs[asm.R10], sOpt.Regs[asm.R10] = isa.MaxStackBytes, isa.MaxStackBytes
		if err := isa.Interpret(prog, &sOrig, 32); err != nil {
			t.Fatal(err)
		}
		if err := isa.Interpret(opt, &sOpt, 32); err != nil {
			t.Fatal(err)
		}
		if sOrig.Regs[asm.R0] != sOpt.Regs[asm.R0] || sOpt.Regs[asm.R0] != 0xffffffff {
			t.Fatalf("partial overlap corrupted: orig=%#x opt=%#x", sOrig.Regs[asm.R0], sOpt.Regs[asm.R0])
		}
	})

	// 3. Derived stack store read in one branch successor must be preserved.
	t.Run("LiveInSuccessorPreserved", func(t *testing.T) {
		prog := asm.Instructions{
			asm.Mov.Reg(asm.R2, asm.R10),
			asm.Add.Imm(asm.R2, -16),
			asm.StoreImm(asm.R2, 0, 0x77, asm.DWord),
			asm.JEq.Imm(asm.R3, 0, "use_slot"),
			asm.Mov.Imm(asm.R0, 1),
			asm.Return(),
			asm.LoadMem(asm.R0, asm.R10, -16, asm.DWord).WithSymbol("use_slot"),
			asm.Return(),
		}
		attrs, err := isa.AnalyzeAndVerifyWithOptions(prog, 16, initRegs, opts)
		if err != nil {
			t.Fatal(err)
		}
		opt, _ := refineBytecodePass(prog, attrs, nil, nil, true)
		var sOpt isa.VMState
		sOpt.Regs[asm.R10] = isa.MaxStackBytes
		sOpt.Regs[asm.R3] = 0
		if err := isa.Interpret(opt, &sOpt, 32); err != nil {
			t.Fatal(err)
		}
		if sOpt.Regs[asm.R0] != 0x77 {
			t.Fatalf("live successor store dropped: R0=%#x, want 0x77", sOpt.Regs[asm.R0])
		}
	})

	// 4. Derived stack store whose pointer escapes into a helper call must be preserved.
	t.Run("EscapedToHelperPreserved", func(t *testing.T) {
		prog := asm.Instructions{
			asm.Mov.Reg(asm.R2, asm.R10),
			asm.Add.Imm(asm.R2, -16),
			asm.StoreImm(asm.R2, 0, 0x55, asm.DWord),
			asm.Mov.Reg(asm.R1, asm.R2),
			asm.Mov.Imm(asm.R2, 8),
			asm.FnTracePrintk.Call(),
			asm.Mov.Imm(asm.R0, 0),
			asm.Return(),
		}
		attrs, err := isa.AnalyzeAndVerifyWithOptions(prog, 16, initRegs, opts)
		if err != nil {
			t.Fatal(err)
		}
		opt, _ := refineBytecodePass(prog, attrs, nil, nil, true)
		hasStore := false
		for _, ins := range opt {
			if ins.OpCode.Class() == asm.StClass {
				hasStore = true
			}
		}
		if !hasStore {
			t.Fatalf("stack store escaping into helper call was wrongly dropped")
		}
	})
}

func TestRefineBytecodeStackLoadToLoadReuse(t *testing.T) {
	initRegs := isa.InitialVerifyRegsForContract(true, ebpf.XDP)
	initRegs[asm.R3] = isa.ScalarRegAttr()
	opts := isa.VerifyOptions{}

	countStackLoads := func(insns asm.Instructions) int {
		c := 0
		for _, ins := range insns {
			if ins.OpCode.Class() == asm.LdXClass && ins.OpCode.Mode() == asm.MemMode && ins.Src == asm.R10 {
				c++
			}
		}
		return c
	}

	// Prefix helper: initialize [r10-16] before a join label so store-to-load
	// forwarding cannot fire across the label and only load-to-load reuse applies.
	prefixInit := func(val int64) asm.Instructions {
		return asm.Instructions{
			asm.StoreImm(asm.R10, -16, val, asm.DWord),
			asm.Ja.Label("after_init"),
		}
	}

	t.Run("RepeatedScalarDWordForwardedToMov", func(t *testing.T) {
		prog := append(prefixInit(0x123456),
			asm.LoadMem(asm.R6, asm.R10, -16, asm.DWord).WithSymbol("after_init"),
			asm.Mov.Reg(asm.R0, asm.R6),
			asm.LoadMem(asm.R7, asm.R10, -16, asm.DWord),
			asm.Add.Reg(asm.R0, asm.R7),
			asm.Return(),
		)
		attrs, err := isa.AnalyzeAndVerifyWithOptions(prog, 16, initRegs, opts)
		if err != nil {
			t.Fatal(err)
		}
		opt, changed := refineBytecodePass(prog, attrs, nil, nil, true)
		if !changed || countStackLoads(opt) != 1 {
			t.Fatalf("expected second scalar stack load rewritten to mov, changed=%v loads=%d:\n%s", changed, countStackLoads(opt), opt)
		}
		var sOrig, sOpt isa.VMState
		sOrig.Regs[asm.R10], sOpt.Regs[asm.R10] = isa.MaxStackBytes, isa.MaxStackBytes
		if err := isa.Interpret(prog, &sOrig, 64); err != nil {
			t.Fatal(err)
		}
		if err := isa.Interpret(opt, &sOpt, 64); err != nil {
			t.Fatal(err)
		}
		if sOrig.Regs[asm.R0] != sOpt.Regs[asm.R0] || sOpt.Regs[asm.R0] != 2*0x123456 {
			t.Fatalf("VM mismatch: orig=%#x opt=%#x", sOrig.Regs[asm.R0], sOpt.Regs[asm.R0])
		}
	})

	t.Run("SameRegReloadDropped", func(t *testing.T) {
		prog := append(prefixInit(42),
			asm.LoadMem(asm.R6, asm.R10, -16, asm.DWord).WithSymbol("after_init"),
			asm.Mov.Reg(asm.R0, asm.R6),
			asm.LoadMem(asm.R6, asm.R10, -16, asm.DWord),
			asm.Add.Reg(asm.R0, asm.R6),
			asm.Return(),
		)
		attrs, err := isa.AnalyzeAndVerifyWithOptions(prog, 16, initRegs, opts)
		if err != nil {
			t.Fatal(err)
		}
		opt, changed := refineBytecodePass(prog, attrs, nil, nil, true)
		if !changed || countStackLoads(opt) != 1 {
			t.Fatalf("expected same-register reload dropped, changed=%v loads=%d:\n%s", changed, countStackLoads(opt), opt)
		}
		var sOrig, sOpt isa.VMState
		sOrig.Regs[asm.R10], sOpt.Regs[asm.R10] = isa.MaxStackBytes, isa.MaxStackBytes
		if err := isa.Interpret(prog, &sOrig, 64); err != nil {
			t.Fatal(err)
		}
		if err := isa.Interpret(opt, &sOpt, 64); err != nil {
			t.Fatal(err)
		}
		if sOrig.Regs[asm.R0] != sOpt.Regs[asm.R0] || sOpt.Regs[asm.R0] != 84 {
			t.Fatalf("VM mismatch: orig=%#x opt=%#x", sOrig.Regs[asm.R0], sOpt.Regs[asm.R0])
		}
	})

	t.Run("DifferentWidthsNotForwarded", func(t *testing.T) {
		prog := append(prefixInit(0x01020304),
			asm.LoadMem(asm.R6, asm.R10, -16, asm.Byte).WithSymbol("after_init"),
			asm.LoadMem(asm.R7, asm.R10, -16, asm.Word),
			asm.Mov.Reg(asm.R0, asm.R6),
			asm.Add.Reg(asm.R0, asm.R7),
			asm.Return(),
		)
		attrs, err := isa.AnalyzeAndVerifyWithOptions(prog, 16, initRegs, opts)
		if err != nil {
			t.Fatal(err)
		}
		opt, _ := refineBytecodePass(prog, attrs, nil, nil, true)
		if countStackLoads(opt) != 2 {
			t.Fatalf("different-width loads must both remain, got %d:\n%s", countStackLoads(opt), opt)
		}
		var sOrig, sOpt isa.VMState
		sOrig.Regs[asm.R10], sOpt.Regs[asm.R10] = isa.MaxStackBytes, isa.MaxStackBytes
		if err := isa.Interpret(prog, &sOrig, 64); err != nil {
			t.Fatal(err)
		}
		if err := isa.Interpret(opt, &sOpt, 64); err != nil {
			t.Fatal(err)
		}
		if sOrig.Regs[asm.R0] != sOpt.Regs[asm.R0] {
			t.Fatalf("VM mismatch: orig=%#x opt=%#x", sOrig.Regs[asm.R0], sOpt.Regs[asm.R0])
		}
	})

	t.Run("PartialByteOverwriteInvalidatesDWord", func(t *testing.T) {
		prog := append(prefixInit(0x11223344),
			asm.LoadMem(asm.R6, asm.R10, -16, asm.DWord).WithSymbol("after_init"),
			asm.StoreImm(asm.R10, -12, 0x99, asm.Byte),
			asm.LoadMem(asm.R7, asm.R10, -16, asm.DWord),
			asm.Mov.Reg(asm.R0, asm.R6),
			asm.Xor.Reg(asm.R0, asm.R7),
			asm.Return(),
		)
		attrs, err := isa.AnalyzeAndVerifyWithOptions(prog, 16, initRegs, opts)
		if err != nil {
			t.Fatal(err)
		}
		opt, _ := refineBytecodePass(prog, attrs, nil, nil, true)
		if countStackLoads(opt) != 2 {
			t.Fatalf("partial overwrite must invalidate cached DWord load, got %d loads:\n%s", countStackLoads(opt), opt)
		}
		var sOrig, sOpt isa.VMState
		sOrig.Regs[asm.R10], sOpt.Regs[asm.R10] = isa.MaxStackBytes, isa.MaxStackBytes
		if err := isa.Interpret(prog, &sOrig, 64); err != nil {
			t.Fatal(err)
		}
		if err := isa.Interpret(opt, &sOpt, 64); err != nil {
			t.Fatal(err)
		}
		if sOrig.Regs[asm.R0] != sOpt.Regs[asm.R0] || sOpt.Regs[asm.R0] == 0 {
			t.Fatalf("partial overwrite corrupted: orig=%#x opt=%#x", sOrig.Regs[asm.R0], sOpt.Regs[asm.R0])
		}
	})

	t.Run("HolderClobberInvalidatesLoad", func(t *testing.T) {
		prog := append(prefixInit(10),
			asm.LoadMem(asm.R6, asm.R10, -16, asm.DWord).WithSymbol("after_init"),
			asm.Add.Imm(asm.R6, 5),
			asm.LoadMem(asm.R7, asm.R10, -16, asm.DWord),
			asm.Mov.Reg(asm.R0, asm.R6),
			asm.Add.Reg(asm.R0, asm.R7),
			asm.Return(),
		)
		attrs, err := isa.AnalyzeAndVerifyWithOptions(prog, 16, initRegs, opts)
		if err != nil {
			t.Fatal(err)
		}
		opt, _ := refineBytecodePass(prog, attrs, nil, nil, true)
		if countStackLoads(opt) != 2 {
			t.Fatalf("holder clobber must invalidate cached load, got %d loads:\n%s", countStackLoads(opt), opt)
		}
		var sOrig, sOpt isa.VMState
		sOrig.Regs[asm.R10], sOpt.Regs[asm.R10] = isa.MaxStackBytes, isa.MaxStackBytes
		if err := isa.Interpret(prog, &sOrig, 64); err != nil {
			t.Fatal(err)
		}
		if err := isa.Interpret(opt, &sOpt, 64); err != nil {
			t.Fatal(err)
		}
		if sOrig.Regs[asm.R0] != sOpt.Regs[asm.R0] || sOpt.Regs[asm.R0] != 25 {
			t.Fatalf("VM mismatch: orig=%#x opt=%#x", sOrig.Regs[asm.R0], sOpt.Regs[asm.R0])
		}
	})

	t.Run("IndirectAliasStoreInvalidatesLoad", func(t *testing.T) {
		prog := append(prefixInit(10),
			asm.LoadMem(asm.R6, asm.R10, -16, asm.DWord).WithSymbol("after_init"),
			asm.Mov.Reg(asm.R2, asm.R10),
			asm.Add.Imm(asm.R2, -16),
			asm.StoreImm(asm.R2, 0, 99, asm.DWord),
			asm.LoadMem(asm.R7, asm.R10, -16, asm.DWord),
			asm.Mov.Reg(asm.R0, asm.R6),
			asm.Add.Reg(asm.R0, asm.R7),
			asm.Return(),
		)
		attrs, err := isa.AnalyzeAndVerifyWithOptions(prog, 16, initRegs, opts)
		if err != nil {
			t.Fatal(err)
		}
		opt, _ := refineBytecodePass(prog, attrs, nil, nil, true)
		if countStackLoads(opt) != 2 {
			t.Fatalf("indirect store must invalidate cached load, got %d loads:\n%s", countStackLoads(opt), opt)
		}
		var sOrig, sOpt isa.VMState
		sOrig.Regs[asm.R10], sOpt.Regs[asm.R10] = isa.MaxStackBytes, isa.MaxStackBytes
		if err := isa.Interpret(prog, &sOrig, 64); err != nil {
			t.Fatal(err)
		}
		if err := isa.Interpret(opt, &sOpt, 64); err != nil {
			t.Fatal(err)
		}
		if sOrig.Regs[asm.R0] != sOpt.Regs[asm.R0] || sOpt.Regs[asm.R0] != 109 {
			t.Fatalf("VM mismatch: orig=%#x opt=%#x", sOrig.Regs[asm.R0], sOpt.Regs[asm.R0])
		}
	})

	t.Run("LabelBarrierInvalidatesLoad", func(t *testing.T) {
		prog := append(prefixInit(7),
			asm.LoadMem(asm.R6, asm.R10, -16, asm.DWord).WithSymbol("after_init"),
			asm.JEq.Imm(asm.R3, 1, "join"),
			asm.StoreImm(asm.R10, -16, 9, asm.DWord),
			asm.LoadMem(asm.R7, asm.R10, -16, asm.DWord).WithSymbol("join"),
			asm.Mov.Reg(asm.R0, asm.R6),
			asm.Add.Reg(asm.R0, asm.R7),
			asm.Return(),
		)
		attrs, err := isa.AnalyzeAndVerifyWithOptions(prog, 16, initRegs, opts)
		if err != nil {
			t.Fatal(err)
		}
		opt, _ := refineBytecodePass(prog, attrs, nil, nil, true)
		if countStackLoads(opt) != 2 {
			t.Fatalf("label barrier must invalidate cached load, got %d loads:\n%s", countStackLoads(opt), opt)
		}
	})

	t.Run("PointerSlotLoadExcluded", func(t *testing.T) {
		prog := asm.Instructions{
			asm.StoreMem(asm.R10, -16, asm.R1, asm.DWord),
			asm.Ja.Label("after_ptr"),
			asm.LoadMem(asm.R6, asm.R10, -16, asm.DWord).WithSymbol("after_ptr"),
			asm.LoadMem(asm.R7, asm.R10, -16, asm.DWord),
			asm.LoadMem(asm.R0, asm.R6, 0, asm.Word),
			asm.LoadMem(asm.R2, asm.R7, 0, asm.Word),
			asm.Add.Reg(asm.R0, asm.R2),
			asm.Return(),
		}
		attrs, err := isa.AnalyzeAndVerifyWithOptions(prog, 16, initRegs, opts)
		if err != nil {
			t.Fatal(err)
		}
		opt, _ := refineBytecodePass(prog, attrs, nil, nil, true)
		if countStackLoads(opt) != 2 {
			t.Fatalf("pointer slot load must NOT be forwarded by scalar load-to-load reuse, got %d loads:\n%s", countStackLoads(opt), opt)
		}
	})

	t.Run("HelperCallInvalidatesLoad", func(t *testing.T) {
		prog := append(prefixInit(11),
			asm.LoadMem(asm.R6, asm.R10, -16, asm.DWord).WithSymbol("after_init"),
			asm.Mov.Reg(asm.R1, asm.R10),
			asm.Add.Imm(asm.R1, -16),
			asm.Mov.Imm(asm.R2, 8),
			asm.FnTracePrintk.Call(),
			asm.LoadMem(asm.R7, asm.R10, -16, asm.DWord),
			asm.Mov.Reg(asm.R0, asm.R6),
			asm.Add.Reg(asm.R0, asm.R7),
			asm.Return(),
		)
		attrs, err := isa.AnalyzeAndVerifyWithOptions(prog, 16, initRegs, opts)
		if err != nil {
			t.Fatal(err)
		}
		opt, _ := refineBytecodePass(prog, attrs, nil, nil, true)
		if countStackLoads(opt) != 2 {
			t.Fatalf("helper call must invalidate cached load, got %d loads:\n%s", countStackLoads(opt), opt)
		}
	})
}

func TestRefineBytecodeLocalScalarCopyPropagation(t *testing.T) {
	initRegs := isa.InitialVerifyRegsForContract(true, ebpf.XDP)
	initRegs[asm.R3] = isa.ScalarRegAttr()
	initRegs[asm.R6] = isa.ScalarRegAttr()
	opts := isa.VerifyOptions{}

	runTwoRounds := func(t *testing.T, prog asm.Instructions, stack int16) asm.Instructions {
		t.Helper()
		cur := prog
		for range 2 {
			attrs, err := isa.AnalyzeAndVerifyWithOptions(cur, stack, initRegs, opts)
			if err != nil {
				t.Fatalf("verify failed: %v\n%s", err, cur)
			}
			next, changed := refineBytecodePass(cur, attrs, nil, nil, true)
			cur = next
			if !changed {
				break
			}
		}
		return cur
	}

	t.Run("CopyPropagatedAndDeadMoveEliminated", func(t *testing.T) {
		prog := asm.Instructions{
			asm.Mov.Reg(asm.R2, asm.R6),
			asm.Mov.Imm(asm.R0, 10),
			asm.Add.Reg(asm.R0, asm.R2),
			asm.Return(),
		}
		opt := runTwoRounds(t, prog, 0)
		for _, ins := range opt {
			if ins.OpCode == asm.Mov.Op(asm.RegSource) && ins.Dst == asm.R2 {
				t.Fatalf("dead scalar copy mov r2, r6 should have been dropped:\n%s", opt)
			}
		}
		var sOrig, sOpt isa.VMState
		sOrig.Regs[asm.R6], sOpt.Regs[asm.R6] = 33, 33
		if err := isa.Interpret(prog, &sOrig, 32); err != nil {
			t.Fatal(err)
		}
		if err := isa.Interpret(opt, &sOpt, 32); err != nil {
			t.Fatal(err)
		}
		if sOrig.Regs[asm.R0] != sOpt.Regs[asm.R0] || sOpt.Regs[asm.R0] != 43 {
			t.Fatalf("VM mismatch: orig=%d opt=%d", sOrig.Regs[asm.R0], sOpt.Regs[asm.R0])
		}
	})

	t.Run("R0CopyTrackedProperly", func(t *testing.T) {
		prog := asm.Instructions{
			asm.Mov.Imm(asm.R0, 19),
			asm.Mov.Reg(asm.R2, asm.R0),
			asm.Add.Reg(asm.R6, asm.R2),
			asm.Mov.Reg(asm.R0, asm.R6),
			asm.Return(),
		}
		opt := runTwoRounds(t, prog, 0)
		for _, ins := range opt {
			if ins.OpCode == asm.Mov.Op(asm.RegSource) && ins.Dst == asm.R2 {
				t.Fatalf("dead copy from R0 should be eliminated:\n%s", opt)
			}
		}
		var sOrig, sOpt isa.VMState
		sOrig.Regs[asm.R6], sOpt.Regs[asm.R6] = 5, 5
		if err := isa.Interpret(prog, &sOrig, 32); err != nil {
			t.Fatal(err)
		}
		if err := isa.Interpret(opt, &sOpt, 32); err != nil {
			t.Fatal(err)
		}
		if sOrig.Regs[asm.R0] != sOpt.Regs[asm.R0] || sOpt.Regs[asm.R0] != 24 {
			t.Fatalf("VM mismatch: orig=%d opt=%d", sOrig.Regs[asm.R0], sOpt.Regs[asm.R0])
		}
	})

	t.Run("SourceClobberBlocksPropagation", func(t *testing.T) {
		prog := asm.Instructions{
			asm.Mov.Reg(asm.R2, asm.R6),
			asm.Add.Imm(asm.R6, 100),
			asm.Mov.Reg(asm.R0, asm.R6),
			asm.Add.Reg(asm.R0, asm.R2),
			asm.Return(),
		}
		opt := runTwoRounds(t, prog, 0)
		var sOrig, sOpt isa.VMState
		sOrig.Regs[asm.R6], sOpt.Regs[asm.R6] = 7, 7
		if err := isa.Interpret(prog, &sOrig, 32); err != nil {
			t.Fatal(err)
		}
		if err := isa.Interpret(opt, &sOpt, 32); err != nil {
			t.Fatal(err)
		}
		if sOrig.Regs[asm.R0] != sOpt.Regs[asm.R0] || sOpt.Regs[asm.R0] != 114 {
			t.Fatalf("source clobber corrupted result: orig=%d opt=%d\n%s", sOrig.Regs[asm.R0], sOpt.Regs[asm.R0], opt)
		}
	})

	t.Run("Mov32NotPropagatedAs64BitCopy", func(t *testing.T) {
		prog := asm.Instructions{
			asm.Mov.Reg32(asm.R2, asm.R6),
			asm.Mov.Imm(asm.R0, 0),
			asm.Add.Reg(asm.R0, asm.R2),
			asm.Return(),
		}
		opt := runTwoRounds(t, prog, 0)
		var sOrig, sOpt isa.VMState
		sOrig.Regs[asm.R6], sOpt.Regs[asm.R6] = (1 << 40) | 9, (1 << 40) | 9
		if err := isa.Interpret(prog, &sOrig, 32); err != nil {
			t.Fatal(err)
		}
		if err := isa.Interpret(opt, &sOpt, 32); err != nil {
			t.Fatal(err)
		}
		if sOrig.Regs[asm.R0] != sOpt.Regs[asm.R0] || sOpt.Regs[asm.R0] != 9 {
			t.Fatalf("32-bit move wrongly propagated as 64-bit: orig=%#x opt=%#x\n%s", sOrig.Regs[asm.R0], sOpt.Regs[asm.R0], opt)
		}
	})

	t.Run("PointerCopyExcluded", func(t *testing.T) {
		prog := asm.Instructions{
			asm.Mov.Reg(asm.R2, asm.R1),
			asm.LoadMem(asm.R0, asm.R2, 0, asm.Word),
			asm.Return(),
		}
		attrs, err := isa.AnalyzeAndVerifyWithOptions(prog, 0, initRegs, opts)
		if err != nil {
			t.Fatal(err)
		}
		opt, _ := refineBytecodePass(prog, attrs, nil, nil, true)
		if len(opt) != len(prog) || opt[1].Src != asm.R2 {
			t.Fatalf("pointer copy should NOT be propagated:\n%s", opt)
		}
	})

	t.Run("AddrSpaceCastOffsetNonZeroExcluded", func(t *testing.T) {
		cast := asm.Mov.Reg(asm.R2, asm.R6)
		cast.Offset = 1
		prog := asm.Instructions{
			cast,
			asm.Mov.Imm(asm.R0, 1),
			asm.Add.Reg(asm.R0, asm.R2),
			asm.Return(),
		}
		attrs, err := isa.AnalyzeAndVerifyWithOptions(prog, 0, initRegs, opts)
		if err != nil {
			t.Fatal(err)
		}
		opt, _ := refineBytecodePass(prog, attrs, nil, nil, true)
		if opt[2].Src != asm.R2 {
			t.Fatalf("BPF_ADDR_SPACE_CAST (Offset!=0) must not be propagated:\n%s", opt)
		}
	})

	t.Run("StoreValuePropagated", func(t *testing.T) {
		prog := asm.Instructions{
			asm.Mov.Reg(asm.R2, asm.R6),
			asm.StoreMem(asm.R10, -8, asm.R2, asm.DWord),
			asm.Ja.Label("read_back"),
			asm.LoadMem(asm.R0, asm.R10, -8, asm.DWord).WithSymbol("read_back"),
			asm.Return(),
		}
		opt := runTwoRounds(t, prog, 8)
		for _, ins := range opt {
			if ins.OpCode == asm.Mov.Op(asm.RegSource) && ins.Dst == asm.R2 {
				t.Fatalf("dead copy feeding stack store should be dropped:\n%s", opt)
			}
		}
		var sOrig, sOpt isa.VMState
		sOrig.Regs[asm.R10], sOpt.Regs[asm.R10] = isa.MaxStackBytes, isa.MaxStackBytes
		sOrig.Regs[asm.R6], sOpt.Regs[asm.R6] = 0x55aa, 0x55aa
		if err := isa.Interpret(prog, &sOrig, 32); err != nil {
			t.Fatal(err)
		}
		if err := isa.Interpret(opt, &sOpt, 32); err != nil {
			t.Fatal(err)
		}
		if sOrig.Regs[asm.R0] != sOpt.Regs[asm.R0] || sOpt.Regs[asm.R0] != 0x55aa {
			t.Fatalf("VM mismatch: orig=%#x opt=%#x", sOrig.Regs[asm.R0], sOpt.Regs[asm.R0])
		}
	})

	t.Run("LiveOutBranchOperandPreserved", func(t *testing.T) {
		prog := asm.Instructions{
			asm.Mov.Reg(asm.R2, asm.R6),
			asm.JGT.Imm(asm.R2, 10, "hi"),
			asm.Mov.Reg(asm.R0, asm.R2),
			asm.Return(),
			asm.Mov.Imm(asm.R0, 0).WithSymbol("hi"),
			asm.Return(),
		}
		attrs, err := isa.AnalyzeAndVerifyWithOptions(prog, 0, initRegs, opts)
		if err != nil {
			t.Fatal(err)
		}
		opt, _ := refineBytecodePass(prog, attrs, nil, nil, true)
		if opt[1].Dst != asm.R2 {
			t.Fatalf("live-out branch operand r2 must NOT be rewritten to r6:\n%s", opt)
		}
	})
}

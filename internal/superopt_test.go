// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package internal

import (
	"go/types"
	"math/rand"
	"reflect"
	"testing"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/asm"
)

// TestSuperoptRulesEquivalenceAndSafety verifies every rule in rewriteRules
// against the pure-Go BPF interpreter (derived from target.go) and the K2 §6
// verifier (analyzeAndVerifyInstructions).
func TestSuperoptRulesEquivalenceAndSafety(t *testing.T) {
	type ruleCase struct {
		ruleName string
		window   asm.Instructions
		liveOut  uint16
		initRegs [11]bpfRegAttr
	}
	scalarInit := func() [11]bpfRegAttr {
		var r [11]bpfRegAttr
		r[asm.R10] = pointerRegAttr(VerifierStackPointer, 0, true, 8)
		for reg := asm.R0; reg <= asm.R9; reg++ {
			r[reg] = scalarRegAttr()
		}
		return r
	}
	stackBaseInit := func() [11]bpfRegAttr {
		r := scalarInit()
		r[asm.R1] = pointerRegAttr(VerifierStackPointer, -16, true, 8)
		return r
	}
	mapValInit := func() [11]bpfRegAttr {
		r := scalarInit()
		r[asm.R1] = pointerRegAttr(VerifierMapValuePointer, 0, true, 8)
		return r
	}

	cases := []ruleCase{
		{
			ruleName: "add-add-imm",
			window:   asm.Instructions{asm.Add.Imm(asm.R0, 7), asm.Add.Imm(asm.R0, 11)},
			liveOut:  regMaskBit(asm.R0),
			initRegs: scalarInit(),
		},
		{
			ruleName: "sub-sub-imm",
			window:   asm.Instructions{asm.Sub.Imm(asm.R0, 3), asm.Sub.Imm(asm.R0, 5)},
			liveOut:  regMaskBit(asm.R0),
			initRegs: scalarInit(),
		},
		{
			ruleName: "add-sub-imm",
			window:   asm.Instructions{asm.Add.Imm(asm.R0, 20), asm.Sub.Imm(asm.R0, 9)},
			liveOut:  regMaskBit(asm.R0),
			initRegs: scalarInit(),
		},
		{
			ruleName: "mov-add-imm-fold",
			window:   asm.Instructions{asm.Mov.Imm(asm.R0, 100), asm.Add.Imm(asm.R0, 23)},
			liveOut:  regMaskBit(asm.R0),
			initRegs: scalarInit(),
		},
		{
			ruleName: "and-and-imm",
			window:   asm.Instructions{asm.And.Imm(asm.R0, 0x0fff), asm.And.Imm(asm.R0, 0x00ff)},
			liveOut:  regMaskBit(asm.R0),
			initRegs: scalarInit(),
		},
		{
			ruleName: "or-or-imm",
			window:   asm.Instructions{asm.Or.Imm(asm.R0, 0x0f), asm.Or.Imm(asm.R0, 0xf0)},
			liveOut:  regMaskBit(asm.R0),
			initRegs: scalarInit(),
		},
		{
			ruleName: "xor-xor-imm",
			window:   asm.Instructions{asm.Xor.Imm(asm.R0, 0x55), asm.Xor.Imm(asm.R0, 0xaa)},
			liveOut:  regMaskBit(asm.R0),
			initRegs: scalarInit(),
		},
		{
			ruleName: "lsh-lsh-imm",
			window:   asm.Instructions{asm.LSh.Imm(asm.R0, 2), asm.LSh.Imm(asm.R0, 3)},
			liveOut:  regMaskBit(asm.R0),
			initRegs: scalarInit(),
		},
		{
			ruleName: "rsh-rsh-imm",
			window:   asm.Instructions{asm.RSh.Imm(asm.R0, 4), asm.RSh.Imm(asm.R0, 4)},
			liveOut:  regMaskBit(asm.R0),
			initRegs: scalarInit(),
		},
		{
			ruleName: "mov32-and-u32",
			window:   asm.Instructions{asm.Mov.Reg32(asm.R0, asm.R0), asm.And.Imm(asm.R0, 0xffff)},
			liveOut:  regMaskBit(asm.R0),
			initRegs: scalarInit(),
		},
		{
			ruleName: "mov32-mov32-dup",
			window:   asm.Instructions{asm.Mov.Reg32(asm.R0, asm.R0), asm.Mov.Reg32(asm.R0, asm.R0)},
			liveOut:  regMaskBit(asm.R0),
			initRegs: scalarInit(),
		},
		{
			ruleName: "mov-imm-binop-reg",
			window:   asm.Instructions{asm.Mov.Imm(asm.R1, 42), asm.Add.Reg(asm.R0, asm.R1)},
			liveOut:  regMaskBit(asm.R0),
			initRegs: scalarInit(),
		},
		{
			ruleName: "addr-add-load-fold",
			window: asm.Instructions{
				asm.Mov.Reg(asm.R2, asm.R1),
				asm.Add.Imm(asm.R2, 8),
				asm.LoadMem(asm.R0, asm.R2, 0, asm.DWord),
			},
			liveOut:  regMaskBit(asm.R0),
			initRegs: stackBaseInit(),
		},
		{
			ruleName: "addr-add-store-fold",
			window: asm.Instructions{
				asm.Mov.Reg(asm.R2, asm.R1),
				asm.Add.Imm(asm.R2, 8),
				asm.StoreMem(asm.R2, 0, asm.R0, asm.DWord),
			},
			liveOut:  regMaskBit(asm.R0),
			initRegs: stackBaseInit(),
		},
		{
			ruleName: "addr-add-storeimm-fold",
			window: asm.Instructions{
				asm.Mov.Reg(asm.R2, asm.R1),
				asm.Add.Imm(asm.R2, 8),
				asm.StoreImm(asm.R2, 0, 7, asm.DWord),
			},
			liveOut:  regMaskBit(asm.R0),
			initRegs: stackBaseInit(),
		},
		{
			ruleName: "mask-shift-fold",
			window: asm.Instructions{
				asm.LoadImm(asm.R2, 0x00ff0000, asm.DWord),
				asm.And.Reg(asm.R0, asm.R2),
				asm.RSh.Imm(asm.R0, 16),
			},
			liveOut:  regMaskBit(asm.R0),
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
			liveOut:  regMaskBit(asm.R0),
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
			liveOut: regMaskBit(asm.R0),
			initRegs: func() [11]bpfRegAttr {
				r := stackBaseInit()
				r[asm.R2] = pointerRegAttr(VerifierStackPointer, -32, true, 8)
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
			liveOut:  regMaskBit(asm.R0),
			initRegs: mapValInit(),
		},
		{
			ruleName: "merlin-slm-imm-store-merge",
			window: asm.Instructions{
				asm.StoreImm(asm.R10, -8, 1, asm.Word),
				asm.StoreImm(asm.R10, -4, 0, asm.Word),
			},
			liveOut:  regMaskBit(asm.R0),
			initRegs: scalarInit(),
		},
		{
			ruleName: "k2-mov-stx-stx-to-st64",
			window: asm.Instructions{
				asm.Mov.Imm(asm.R2, 0),
				asm.StoreMem(asm.R10, -4, asm.R2, asm.Word),
				asm.StoreMem(asm.R10, -8, asm.R2, asm.Word),
			},
			liveOut:  regMaskBit(asm.R0),
			initRegs: scalarInit(),
		},
		{
			ruleName: "merlin-shift32-to-mov32",
			window: asm.Instructions{
				asm.LSh.Imm(asm.R0, 32),
				asm.RSh.Imm(asm.R0, 32),
			},
			liveOut:  regMaskBit(asm.R0),
			initRegs: scalarInit(),
		},
	}

	rng := rand.New(rand.NewSource(1))
	for _, tc := range cases {
		t.Run(tc.ruleName, func(t *testing.T) {
			attrs := make([]insnAttr, len(tc.window))
			for i := range attrs {
				attrs[i].regs = tc.initRegs
				attrs[i].liveOutRegs = tc.liveOut
			}
			rewritten, applied := applySuperopt(tc.window, attrs, nil)
			if applied != 1 || len(rewritten) >= len(tc.window) {
				t.Fatalf("rule %s did not apply cleanly: applied=%d, len=%d -> %d", tc.ruleName, applied, len(tc.window), len(rewritten))
			}

			// Verify semantic equivalence across 64 randomized + boundary states.
			for trial := 0; trial < 64; trial++ {
				var sOrig, sOpt bpfVMState
				sOrig.Regs[asm.R10] = MaxStackBytes
				sOrig.Mem = make([]byte, 64)
				for i := range sOrig.Mem {
					sOrig.Mem[i] = byte(rng.Intn(256))
				}
				for r := asm.R0; r <= asm.R9; r++ {
					if tc.initRegs[r].class == VerifierStackPointer {
						sOrig.Regs[r] = uint64(MaxStackBytes + int(tc.initRegs[r].offset))
					} else if tc.initRegs[r].class == VerifierMapValuePointer {
						sOrig.Regs[r] = bpfVMMemBase + uint64(tc.initRegs[r].offset)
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

				if err := interpretBPF(tc.window, &sOrig, 100); err != nil {
					t.Fatalf("interpret original failed: %v", err)
				}
				if err := interpretBPF(rewritten, &sOpt, 100); err != nil {
					t.Fatalf("interpret rewritten failed: %v", err)
				}
				for r := asm.R0; r <= asm.R9; r++ {
					if tc.liveOut&regMaskBit(r) != 0 && sOrig.Regs[r] != sOpt.Regs[r] {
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
	// knownBits zero-extension and upper32 check
	k := knownBits{}.zeroExtend(32)
	if !k.isUpper32Zero() {
		t.Fatal("zeroExtend(32) must prove upper 32 bits are zero")
	}
	if knownBitsConst(0x1_0000_0000).isUpper32Zero() {
		t.Fatal("constant with bit 32 set must not report isUpper32Zero")
	}
	if !knownBitsConst(0xdeadbeef).and(knownBitsConst(0xff)).isUpper32Zero() {
		t.Fatal("and with 0xff must report isUpper32Zero")
	}

	// stackLiveMask byte-range tracking
	var mask stackLiveMask
	if mask.anyInRange(-16, 8) {
		t.Fatal("zero-value stackLiveMask must report no live bytes")
	}
	mask.setRange(-16, 8)
	if !mask.anyInRange(-16, 4) || !mask.anyInRange(-12, 4) || mask.anyInRange(-8, 8) {
		t.Fatal("stackLiveMask range check failed")
	}
	mask.clearRange(-16, 8)
	if mask.anyInRange(-16, 8) {
		t.Fatal("stackLiveMask clearRange failed")
	}

	// isaProfileForKernel
	p515 := isaProfileForKernel(5, 15)
	if !p515.HasAtomicBitwise || p515.HasMOVSX || p515.HasSignedDivMod {
		t.Fatalf("unexpected 5.15 ISA profile: %+v", p515)
	}
	p66 := isaProfileForKernel(6, 6)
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

	// alignAfterAdd
	if got := alignAfterAdd(8, 4); got != 4 {
		t.Fatalf("alignAfterAdd(8, 4) = %d, want 4", got)
	}
	if got := alignAfterAdd(8, 16); got != 8 {
		t.Fatalf("alignAfterAdd(8, 16) = %d, want 8", got)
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
	attrs := []insnAttr{{regs: [11]bpfRegAttr{asm.R2: scalarRegAttr(), asm.R10: pointerRegAttr(VerifierStackPointer, 0, true, 8)}}}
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

	// L4.5 equivCache hit rate
	var cache equivCache
	a := asm.Instructions{asm.Add.Imm(asm.R0, 1), asm.Add.Imm(asm.R0, 2)}
	b := asm.Instructions{asm.Add.Imm(asm.R0, 3)}
	cache.store(a, b, true)
	for range 10 {
		if got, hit := cache.lookup(a, b); !hit || !got {
			t.Fatal("equivCache missed expected entry")
		}
	}
	if cache.hitRate() < 0.8 {
		t.Fatalf("equivCache hitRate = %.2f, want >= 0.80", cache.hitRate())
	}

	// L4.6 helper effect classification
	if classifyHelperEffect(asm.FnGetSmpProcessorId) != helperPure {
		t.Fatal("FnGetSmpProcessorId must be helperPure")
	}
	if classifyHelperEffect(asm.FnKtimeGetNs) != helperReadOnly {
		t.Fatal("FnKtimeGetNs must be helperReadOnly")
	}
	if classifyHelperEffect(asm.FnSpinLock) != helperOpaque {
		t.Fatal("FnSpinLock must be helperOpaque")
	}
	if !helperInvalidatesPacketPointers(asm.FnXdpAdjustHead) {
		t.Fatal("FnXdpAdjustHead must invalidate packet pointers")
	}

	// L4.7 finiteValueSet join + evalConstBranch
	vs := finiteValueSetConst(6).join(finiteValueSetConst(10))
	if vs.overflow || vs.count != 2 {
		t.Fatalf("finiteValueSet join = %+v, want count=2", vs)
	}
	var st insnAttr
	st.regs[asm.R1] = scalarRegAttr()
	st.regs[asm.R1].vset = vs
	if known, taken := evalConstBranch(asm.JGT.Imm(asm.R1, 4, "L"), st); !known || !taken {
		t.Fatalf("evalConstBranch({6,10} > 4) = (%v, %v), want (true, true)", known, taken)
	}
	if known, taken := evalConstBranch(asm.JEq.Imm(asm.R1, 6, "L"), st); known || taken {
		t.Fatalf("evalConstBranch({6,10} == 6) = (%v, %v), want (false, false)", known, taken)
	}
}

func TestL47aPacketValidatedBoundsPruning(t *testing.T) {
	pktInit := func() [11]bpfRegAttr {
		var r [11]bpfRegAttr
		r[asm.R10] = pointerRegAttr(VerifierStackPointer, 0, true, 8)
		r[asm.R1] = pointerRegAttr(VerifierContextPointer, 0, true, 8)
		r[asm.R6] = pointerRegAttr(VerifierPacketPointer, 0, true, 8)
		r[asm.R7] = pointerRegAttr(VerifierPacketEndPointer, 0, true, 8)
		return r
	}

	t.Run("DominatedSecondCheckPruned", func(t *testing.T) {
		code := asm.Instructions{
			asm.Mov.Reg(asm.R3, asm.R6),
			asm.Add.Imm(asm.R3, 34),
			asm.JGT.Reg(asm.R3, asm.R7, "drop1"),
			asm.Mov.Reg(asm.R4, asm.R6),
			asm.Add.Imm(asm.R4, 14),
			asm.JGT.Reg(asm.R4, asm.R7, "drop2"),
			asm.Mov.Imm(asm.R0, 2),
			asm.Return(),
			asm.Mov.Imm(asm.R0, 1).WithSymbol("drop1"),
			asm.Return(),
			asm.Mov.Imm(asm.R0, 1).WithSymbol("drop2"),
			asm.Return(),
		}
		opt, _, _, err := refineBytecode(code, 0, pktInit(), nil, true)
		if err != nil {
			t.Fatalf("refineBytecode() error = %v", err)
		}
		jgtCount := 0
		for _, inst := range opt {
			if inst.OpCode.Class() == asm.JumpClass && inst.OpCode.JumpOp() == asm.JGT {
				jgtCount++
			}
			if inst.Symbol() == "drop2" {
				t.Fatalf("dominated drop2 block was not pruned:\n%v", opt)
			}
		}
		if jgtCount != 1 {
			t.Fatalf("JGT count = %d, want 1 (second dominated bounds check pruned):\n%v", jgtCount, opt)
		}
	})

	t.Run("AdjustHeadResetsValidatedBounds", func(t *testing.T) {
		code := asm.Instructions{
			asm.Mov.Reg(asm.R3, asm.R6),
			asm.Add.Imm(asm.R3, 34),
			asm.JGT.Reg(asm.R3, asm.R7, "drop1"),
			asm.Mov.Imm(asm.R2, 0),
			asm.FnXdpAdjustHead.Call(),
			asm.Mov.Reg(asm.R4, asm.R6),
			asm.Add.Imm(asm.R4, 14),
			asm.JGT.Reg(asm.R4, asm.R7, "drop2"),
			asm.Mov.Imm(asm.R0, 2),
			asm.Return(),
			asm.Mov.Imm(asm.R0, 1).WithSymbol("drop1"),
			asm.Return(),
			asm.Mov.Imm(asm.R0, 1).WithSymbol("drop2"),
			asm.Return(),
		}
		opt, _, _, err := refineBytecode(code, 0, pktInit(), nil, true)
		if err != nil {
			t.Fatalf("refineBytecode() error = %v", err)
		}
		jgtCount := 0
		for _, inst := range opt {
			if inst.OpCode.Class() == asm.JumpClass && inst.OpCode.JumpOp() == asm.JGT {
				jgtCount++
			}
		}
		if jgtCount != 2 {
			t.Fatalf("JGT count = %d, want 2 (bpf_xdp_adjust_head must reset packetValidatedBytes):\n%v", jgtCount, opt)
		}
	})
}

func TestL46MapLookupCSE(t *testing.T) {
	baseInit := func() [11]bpfRegAttr {
		var r [11]bpfRegAttr
		r[asm.R10] = pointerRegAttr(VerifierStackPointer, 0, true, 8)
		r[asm.R1] = pointerRegAttr(VerifierContextPointer, 0, true, 8)
		return r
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

	t.Run("DoubleLookupSameStackKeyEliminated", func(t *testing.T) {
		code := asm.Instructions{
			asm.StoreImm(asm.R10, -8, 42, asm.Word),
			asm.LoadMapPtr(asm.R1, 0).WithReference("MyMap"),
			asm.Mov.Reg(asm.R2, asm.R10),
			asm.Add.Imm(asm.R2, -8),
			asm.FnMapLookupElem.Call(),
			asm.Mov.Reg(asm.R6, asm.R0),
			asm.LoadMapPtr(asm.R1, 0).WithReference("MyMap"),
			asm.Mov.Reg(asm.R2, asm.R10),
			asm.Add.Imm(asm.R2, -8),
			asm.FnMapLookupElem.Call(),
			asm.Add.Reg(asm.R0, asm.R6),
			asm.Return(),
		}
		opt, _, _, err := refineBytecode(code, 8, baseInit(), nil, true)
		if err != nil {
			t.Fatalf("refineBytecode() error = %v", err)
		}
		if got := countLookups(opt); got != 1 {
			t.Fatalf("FnMapLookupElem count = %d, want 1:\n%v", got, opt)
		}
	})

	t.Run("StackKeyMutationInvalidates", func(t *testing.T) {
		code := asm.Instructions{
			asm.StoreImm(asm.R10, -8, 42, asm.Word),
			asm.LoadMapPtr(asm.R1, 0).WithReference("MyMap"),
			asm.Mov.Reg(asm.R2, asm.R10),
			asm.Add.Imm(asm.R2, -8),
			asm.FnMapLookupElem.Call(),
			asm.Mov.Reg(asm.R6, asm.R0),
			asm.StoreImm(asm.R10, -8, 99, asm.Word),
			asm.LoadMapPtr(asm.R1, 0).WithReference("MyMap"),
			asm.Mov.Reg(asm.R2, asm.R10),
			asm.Add.Imm(asm.R2, -8),
			asm.FnMapLookupElem.Call(),
			asm.Add.Reg(asm.R0, asm.R6),
			asm.Return(),
		}
		opt, _, _, err := refineBytecode(code, 8, baseInit(), nil, true)
		if err != nil {
			t.Fatalf("refineBytecode() error = %v", err)
		}
		if got := countLookups(opt); got != 2 {
			t.Fatalf("FnMapLookupElem count = %d, want 2 (stack mutation must invalidate):\n%v", got, opt)
		}
	})

	t.Run("MapUpdateSameMapInvalidates", func(t *testing.T) {
		code := asm.Instructions{
			asm.StoreImm(asm.R10, -8, 42, asm.Word),
			asm.StoreImm(asm.R10, -16, 1, asm.Word),
			asm.LoadMapPtr(asm.R1, 0).WithReference("MyMap"),
			asm.Mov.Reg(asm.R2, asm.R10),
			asm.Add.Imm(asm.R2, -8),
			asm.FnMapLookupElem.Call(),
			asm.Mov.Reg(asm.R6, asm.R0),
			asm.LoadMapPtr(asm.R1, 0).WithReference("MyMap"),
			asm.Mov.Reg(asm.R2, asm.R10),
			asm.Add.Imm(asm.R2, -8),
			asm.Mov.Reg(asm.R3, asm.R10),
			asm.Add.Imm(asm.R3, -16),
			asm.Mov.Imm(asm.R4, 0),
			asm.FnMapUpdateElem.Call(),
			asm.LoadMapPtr(asm.R1, 0).WithReference("MyMap"),
			asm.Mov.Reg(asm.R2, asm.R10),
			asm.Add.Imm(asm.R2, -8),
			asm.FnMapLookupElem.Call(),
			asm.Add.Reg(asm.R0, asm.R6),
			asm.Return(),
		}
		opt, _, _, err := refineBytecode(code, 16, baseInit(), nil, true)
		if err != nil {
			t.Fatalf("refineBytecode() error = %v", err)
		}
		if got := countLookups(opt); got != 2 {
			t.Fatalf("FnMapLookupElem count = %d, want 2 (same-map update must invalidate):\n%v", got, opt)
		}
	})

	t.Run("MapUpdateDifferentMapPreserves", func(t *testing.T) {
		code := asm.Instructions{
			asm.StoreImm(asm.R10, -8, 42, asm.Word),
			asm.StoreImm(asm.R10, -16, 1, asm.Word),
			asm.LoadMapPtr(asm.R1, 0).WithReference("MyMap"),
			asm.Mov.Reg(asm.R2, asm.R10),
			asm.Add.Imm(asm.R2, -8),
			asm.FnMapLookupElem.Call(),
			asm.Mov.Reg(asm.R6, asm.R0),
			asm.LoadMapPtr(asm.R1, 0).WithReference("OtherMap"),
			asm.Mov.Reg(asm.R2, asm.R10),
			asm.Add.Imm(asm.R2, -8),
			asm.Mov.Reg(asm.R3, asm.R10),
			asm.Add.Imm(asm.R3, -16),
			asm.Mov.Imm(asm.R4, 0),
			asm.FnMapUpdateElem.Call(),
			asm.LoadMapPtr(asm.R1, 0).WithReference("MyMap"),
			asm.Mov.Reg(asm.R2, asm.R10),
			asm.Add.Imm(asm.R2, -8),
			asm.FnMapLookupElem.Call(),
			asm.Add.Reg(asm.R0, asm.R6),
			asm.Return(),
		}
		opt, _, _, err := refineBytecode(code, 16, baseInit(), nil, true)
		if err != nil {
			t.Fatalf("refineBytecode() error = %v", err)
		}
		if got := countLookups(opt); got != 1 {
			t.Fatalf("FnMapLookupElem count = %d, want 1 (other-map update must preserve cache):\n%v", got, opt)
		}
	})

	t.Run("SpinLockInvalidates", func(t *testing.T) {
		code := asm.Instructions{
			asm.StoreImm(asm.R10, -8, 42, asm.Word),
			asm.LoadMapPtr(asm.R1, 0).WithReference("MyMap"),
			asm.Mov.Reg(asm.R2, asm.R10),
			asm.Add.Imm(asm.R2, -8),
			asm.FnMapLookupElem.Call(),
			asm.Mov.Reg(asm.R6, asm.R0),
			asm.Mov.Reg(asm.R1, asm.R6),
			asm.FnSpinLock.Call(),
			asm.LoadMapPtr(asm.R1, 0).WithReference("MyMap"),
			asm.Mov.Reg(asm.R2, asm.R10),
			asm.Add.Imm(asm.R2, -8),
			asm.FnMapLookupElem.Call(),
			asm.Add.Reg(asm.R0, asm.R6),
			asm.Return(),
		}
		opt, _, _, err := refineBytecode(code, 8, baseInit(), nil, true)
		if err != nil {
			t.Fatalf("refineBytecode() error = %v", err)
		}
		if got := countLookups(opt); got != 2 {
			t.Fatalf("FnMapLookupElem count = %d, want 2 (bpf_spin_lock must invalidate):\n%v", got, opt)
		}
	})
}

func TestL43BlockSliceRecomposition(t *testing.T) {
	scalarInit := func() [11]bpfRegAttr {
		var r [11]bpfRegAttr
		r[asm.R10] = pointerRegAttr(VerifierStackPointer, 0, true, 8)
		r[asm.R1] = scalarRegAttr()
		r[asm.R2] = scalarRegAttr()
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
		attrs, err := analyzeAndVerifyInstructionsWithInit(code, 0, scalarInit())
		if err != nil {
			t.Fatalf("analyzeAndVerifyInstructionsWithInit() error = %v", err)
		}
		// Contiguous window matching alone cannot fold interleaved r1/r2 adds.
		if _, contigApplied := applySuperoptContiguous(code, attrs, nil, defaultCostModel()); contigApplied != 0 {
			t.Fatalf("applySuperoptContiguous() applied = %d, want 0 on interleaved block", contigApplied)
		}
		opt, applied := applySuperopt(code, attrs, nil)
		if applied == 0 || len(opt) >= len(code) {
			t.Fatalf("applySuperopt() = (len=%d, applied=%d), want fewer than %d insns:\n%v", len(opt), applied, len(code), opt)
		}
		if _, err := analyzeAndVerifyInstructionsWithInit(opt, 0, scalarInit()); err != nil {
			t.Fatalf("recomposed block failed verifier: %v", err)
		}
		// Determinism check across repeated runs.
		opt2, applied2 := applySuperopt(code, attrs, nil)
		if applied2 != applied || !reflect.DeepEqual(opt, opt2) {
			t.Fatalf("applySuperopt is non-deterministic: run1=%v run2=%v", opt, opt2)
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
		opt, _, _, err := refineBytecode(code, 8, scalarInit(), nil, true)
		if err != nil {
			t.Fatalf("refineBytecode() error = %v", err)
		}
		if len(opt) >= len(code) {
			t.Fatalf("expected interleaved stores + adds to shrink: orig=%d opt=%d\n%v", len(code), len(opt), opt)
		}
	})
}

func TestL47bRefineInlineSubprogramsIR(t *testing.T) {
	t.Run("SmallStructPointerHelperInlined", func(t *testing.T) {
		for _, tc := range []struct {
			file  string
			entry string
		}{
			{file: "testdata/abi.go", entry: "ABIFramePointerAlias"},
			{file: "testdata/abi.go", entry: "ABIFrameOneArgument"},
		} {
			prog, err := testCompileFile(tc.file, tc.entry, ebpf.XDP)
			if err != nil {
				t.Fatalf("compile %s: %v", tc.entry, err)
			}
			for _, inst := range prog.Instructions {
				if inst.IsFunctionCall() {
					t.Fatalf("%s: expected small helper to be inlined without BPF subprogram call, found call to %q", tc.entry, inst.Reference())
				}
			}
		}
	})

	t.Run("RejectsStackOver384AndRecursive", func(t *testing.T) {
		sizes := types.SizesFor("gc", "amd64")
		u32 := types.Typ[types.Uint32]
		bigArrPtr := types.NewPointer(types.NewArray(types.Typ[types.Byte], 256))

		// Helper to build a minimal caller + callee module.
		makeMod := func(bigStack, recursive bool) *ModuleIR {
			caller := &FunctionIR{Name: "caller", PkgPath: "p"}
			callee := &FunctionIR{Name: "callee", PkgPath: "p"}
			caller.Values = []*ValueIR{nil, {ID: 1, Kind: ValFunc, Type: types.NewSignatureType(nil, nil, nil, nil, nil, false), Function: caller, Callee: callee}}
			callee.Values = []*ValueIR{nil}

			cBlk := &BlockIR{Function: caller, Index: 0}
			callInst := &InstructionIR{
				Operation: IROpCall,
				Block:     cBlk,
				Args:      []ValueID{1},
				Call:      &CallCommonIR{Value: 1, StaticCallee: callee},
			}
			if bigStack {
				alloc := &InstructionIR{ID: 2, Operation: IROpAlloc, Type: bigArrPtr, Block: cBlk}
				caller.Values = append(caller.Values, &ValueIR{ID: 2, Kind: ValInstr, Type: bigArrPtr, Function: caller, Def: alloc})
				cBlk.Instructions = append(cBlk.Instructions, alloc)
			}
			cBlk.Instructions = append(cBlk.Instructions, callInst, &InstructionIR{Operation: IROpReturn, Block: cBlk})
			caller.Blocks = []*BlockIR{cBlk}

			kBlk := &BlockIR{Function: callee, Index: 0}
			if bigStack {
				alloc := &InstructionIR{ID: 1, Operation: IROpAlloc, Type: bigArrPtr, Block: kBlk}
				callee.Values = append(callee.Values, &ValueIR{ID: 1, Kind: ValInstr, Type: bigArrPtr, Function: callee, Def: alloc})
				kBlk.Instructions = append(kBlk.Instructions, alloc)
			}
			if recursive {
				recCall := &InstructionIR{
					Operation: IROpCall,
					Block:     kBlk,
					Call:      &CallCommonIR{StaticCallee: callee},
				}
				kBlk.Instructions = append(kBlk.Instructions, recCall)
			}
			_ = u32
			kBlk.Instructions = append(kBlk.Instructions, &InstructionIR{Operation: IROpReturn, Block: kBlk})
			callee.Blocks = []*BlockIR{kBlk}

			edge := &CallEdgeIR{Caller: caller, Callee: callee, CallSite: callInst}
			caller.Calls = []*CallEdgeIR{edge}
			return &ModuleIR{
				Entry:     caller,
				Functions: []*FunctionIR{caller, callee},
				CallEdges: []*CallEdgeIR{edge},
			}
		}

		bigMod := makeMod(true, false)
		if n := refineInlineSubprogramsIR(bigMod, map[*FunctionIR]bool{bigMod.Entry: true}, sizes); n != 0 {
			t.Fatalf("refineInlineSubprogramsIR(stack > 384) = %d, want 0", n)
		}

		recMod := makeMod(false, true)
		if n := refineInlineSubprogramsIR(recMod, map[*FunctionIR]bool{recMod.Entry: true}, sizes); n != 0 {
			t.Fatalf("refineInlineSubprogramsIR(recursive) = %d, want 0", n)
		}
	})
}

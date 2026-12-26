// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package mir

import (
	"go/types"
	"testing"

	"ruraq.dev/internal/isa"
)

func TestRegionResolverStackScratchpadAndAliasing(t *testing.T) {
	sizes := &types.StdSizes{WordSize: 8, MaxAlign: 8}
	fn := &Func{
		Name:    "AllocTest",
		PkgPath: "example.com/pkg",
		Source:  &SourcePackage{TypesSizes: sizes},
		Values:  []*Value{nil},
	}
	blk := &Block{Function: fn, Index: 0}
	blk.SetDomInterval(1, 2)
	fn.Blocks = []*Block{blk}

	// Small stack allocation -> RegionStack, VerifierStackPointer.
	smallPtr := types.NewPointer(types.Typ[types.Uint64])
	allocSmall := &Inst{ID: 1, Operation: OpAlloc, Type: smallPtr, Block: blk}
	valSmall := &Value{ID: 1, Kind: ValInstr, Name: "small", Type: smallPtr, Function: fn, Def: allocSmall}

	// Second distinct small stack allocation -> must not alias valSmall.
	allocSmall2 := &Inst{ID: 2, Operation: OpAlloc, Type: smallPtr, Block: blk}
	valSmall2 := &Value{ID: 2, Kind: ValInstr, Name: "small2", Type: smallPtr, Function: fn, Def: allocSmall2}

	// Large local allocation (> LargeLocalStackThreshold) -> RegionScratchpad, VerifierMapValuePointer.
	largeArr := types.NewArray(types.Typ[types.Uint8], LargeLocalStackThreshold+64)
	largePtr := types.NewPointer(largeArr)
	allocLarge := &Inst{ID: 3, Operation: OpAlloc, Type: largePtr, Block: blk}
	valLarge := &Value{ID: 3, Kind: ValInstr, Name: "large", Type: largePtr, Function: fn, Def: allocLarge}

	// Store to small -> populates Writes and ProofWitnesses.
	valConst := &Value{ID: 4, Kind: ValConst, Type: types.Typ[types.Uint64], Function: fn}
	storeInst := &Inst{Operation: OpStore, Args: []ValueID{1, 4}, Block: blk}

	fn.Values = append(fn.Values, valSmall, valSmall2, valLarge, valConst)
	blk.Instructions = []*Inst{allocSmall, allocSmall2, allocLarge, storeInst}

	mod := &Module{Entry: fn, Functions: []*Func{fn}}
	resolver := RegionResolver{Module: mod, Sizes: sizes}

	refSmall := resolver.Reference(fn, 1)
	if refSmall.Unknown || len(refSmall.Regions) != 1 || refSmall.Regions[0].Kind != RegionStack {
		t.Fatalf("small alloc ref = %+v, want RegionStack", refSmall)
	}
	if refSmall.PointerClass != isa.VerifierStackPointer || refSmall.Lifetime.Kind != LifetimeFunction || !refSmall.Mutable || refSmall.Nullable {
		t.Fatalf("unexpected small alloc metadata: class=%v lifetime=%+v mutable=%v nullable=%v", refSmall.PointerClass, refSmall.Lifetime, refSmall.Mutable, refSmall.Nullable)
	}

	refSmall2 := resolver.Reference(fn, 2)
	if MemoryRefsMayAlias(refSmall, refSmall2) {
		t.Fatal("distinct stack allocations should not alias")
	}
	if !MemoryRefsMayAlias(refSmall, refSmall) {
		t.Fatal("identical stack allocation must alias itself")
	}

	refLarge := resolver.Reference(fn, 3)
	if refLarge.Unknown || len(refLarge.Regions) != 1 || refLarge.Regions[0].Kind != RegionScratchpad {
		t.Fatalf("large alloc ref = %+v, want RegionScratchpad", refLarge)
	}
	if refLarge.PointerClass != isa.VerifierMapValuePointer {
		t.Fatalf("large alloc pointer class = %v, want VerifierMapValuePointer", refLarge.PointerClass)
	}

	PopulateMemoryRefs(mod, fn)
	if len(storeInst.Writes) != 1 || storeInst.Writes[0].Regions[0].Kind != RegionStack {
		t.Fatalf("PopulateMemoryRefs did not annotate store write: %+v", storeInst.Writes)
	}
	if len(mod.Proofs) == 0 {
		t.Fatal("PopulateMemoryRefs did not record proof witnesses")
	}

	facts := NewFacts(fn)
	plan := &FunctionPlan{Function: fn, Facts: facts}
	if plan.Function != fn || plan.Facts == nil || len(plan.Facts.Values) != 5 || len(plan.Facts.BeforePkt) != 4 {
		t.Fatalf("NewFacts sizes = values:%d beforePkt:%d, want 5 and 4", len(facts.Values), len(facts.BeforePkt))
	}
}

func TestValFlowStateCOWAndJoin(t *testing.T) {
	var a ValFlowState
	a.PktValidated = 32
	a.ActiveRes = 1
	a.HeldLocks = 1
	a.Set(1, isa.ValConst(10))
	a.Set(65, isa.ValConst(20)) // page 1

	b := a.Clone()
	if a.Pages[0] != b.Pages[0] || a.Pages[1] != b.Pages[1] {
		t.Fatal("Clone should share ValuePages via COW")
	}
	if a.SharedMask&0b11 != 0b11 || b.SharedMask&0b11 != 0b11 {
		t.Fatalf("SharedMask = %b / %b, want bits 0 and 1 set", a.SharedMask, b.SharedMask)
	}

	// Mutating b on page 0 must copy page 0 without affecting a or unsharing page 1.
	b.Set(1, isa.ValConst(30))
	if a.Pages[0] == b.Pages[0] {
		t.Fatal("Set on shared page 0 did not copy on write")
	}
	if a.Pages[1] != b.Pages[1] {
		t.Fatal("Set on page 0 unnecessarily copied page 1")
	}
	if c, ok := a.Get(1).IsConst(); !ok || c != 10 {
		t.Fatalf("a.Get(1) = (%d, %v), want (10, true)", c, ok)
	}
	if c, ok := b.Get(1).IsConst(); !ok || c != 30 {
		t.Fatalf("b.Get(1) = (%d, %v), want (30, true)", c, ok)
	}

	// Join b into a: page 1 is identical (fast skip), page 0 merges {10, 30}, PktValidated takes min.
	b.PktValidated = 16
	b.ActiveRes = 2
	b.HeldLocks = 4
	if !a.Join(&b, false) {
		t.Fatal("expected Join to report change")
	}
	if a.Get(1).UMin != 10 || a.Get(1).UMax != 30 || a.Get(1).VCount != 2 {
		t.Fatalf("joined a.Get(1) = %+v, want {10, 30}", a.Get(1))
	}
	if a.PktValidated != 16 || a.ActiveRes != 3 || a.HeldLocks != 5 {
		t.Fatalf("joined metadata = pkt:%d res:%b locks:%b, want 16, 11, 101", a.PktValidated, a.ActiveRes, a.HeldLocks)
	}
	// Second identical join must be a no-op.
	if a.Join(&b, false) {
		t.Fatal("idempotent Join reported change")
	}

	// Widening join.
	b.Set(1, isa.ValConst(40))
	if !a.Join(&b, true) {
		t.Fatal("expected widening Join to report change")
	}
	if a.Get(1).SMax != 1<<63-1 || a.Get(1).UMax < 1<<63-1 {
		t.Fatalf("widened a.Get(1) = %+v, want widened upper bound", a.Get(1))
	}
}

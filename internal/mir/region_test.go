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
}

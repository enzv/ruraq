// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package internal

import (
	"go/types"
	"testing"
)

func TestMemoryRegionResolverPreservesPhiBackingAndRanges(t *testing.T) {
	t.Run("distinct backing objects remain distinct alternatives", func(t *testing.T) {
		module := buildIRFixtureFrom(t, "testdata/memory.go", "RegionDistinctPhiEntry")
		phi := firstPhiOfUnderlying(t, module.Entry, func(underlying types.Type) bool {
			_, ok := underlying.(*types.Pointer)
			return ok
		})
		ref := fixtureMemoryResolver(module).referenceIR(module.Entry, phi)
		if ref.Unknown || len(ref.Regions) != 2 {
			t.Fatalf("pointer Phi regions = %+v, unknown=%t; want two closed stack regions", ref.Regions, ref.Unknown)
		}
		for _, region := range ref.Regions {
			if region.Kind != RegionStack || region.Owner == nil {
				t.Errorf("pointer Phi region = %+v, want a stable stack allocation", region)
			}
		}
		left := MemoryRef{Regions: []MemoryRegion{ref.Regions[0]}}
		right := MemoryRef{Regions: []MemoryRegion{ref.Regions[1]}}
		if memoryRefsMayAlias(left, right) {
			t.Fatal("two distinct stack allocations in one Phi were treated as aliases")
		}
		if !memoryRefsMayAlias(ref, left) || !memoryRefsMayAlias(ref, right) {
			t.Fatal("a Phi reference must conservatively alias either incoming stack allocation")
		}
	})

	t.Run("shared backing retains identity but weakens a differing interval", func(t *testing.T) {
		module := buildIRFixtureFrom(t, "testdata/memory.go", "RegionSharedBackingPhiEntry")
		phi := firstPhiOfUnderlying(t, module.Entry, func(underlying types.Type) bool {
			_, ok := underlying.(*types.Slice)
			return ok
		})
		ref := fixtureMemoryResolver(module).referenceIR(module.Entry, phi)
		if ref.Unknown || len(ref.Regions) != 1 || ref.Regions[0].Kind != RegionStack {
			t.Fatalf("shared-backing slice Phi = %+v, unknown=%t; want one known stack region", ref, ref.Unknown)
		}
		if ref.PointerClass != VerifierStackPointer || ref.Lifetime.Kind != LifetimeFunction {
			t.Errorf("shared-backing Phi lost verifier/lifetime metadata: class=%v lifetime=%+v", ref.PointerClass, ref.Lifetime)
		}
		if ref.Range.OffsetKnown || ref.Range.SizeKnown || ref.Range.ToEnd {
			t.Errorf("different incoming slice intervals were incorrectly merged as %+v", ref.Range)
		}
	})
}

func TestMemoryRegionResolverPreservesNullableMapValueClass(t *testing.T) {
	module := buildIRFixtureFrom(t, "testdata/bpf_maps.go", "HashLookup")
	function := module.Entry
	var lookup *InstructionIR
	for _, block := range function.Blocks {
		for _, instruction := range block.Instructions {
			if instruction.Operation != IROpCall || instruction.Call == nil {
				continue
			}
			callee := externalFunctionForIR(instruction.Call)
			if callee == nil || callee.Name != "Lookup" {
				continue
			}
			lookup = instruction
		}
	}
	if lookup == nil {
		t.Fatal("HashLookup has no IR Lookup call")
	}
	ref := fixtureMemoryResolver(module).referenceIR(function, lookup.ID)
	if ref.Unknown || len(ref.Regions) != 1 || ref.Regions[0].Kind != RegionMapValue {
		t.Fatalf("Lookup result region = %+v, unknown=%t; want one map-value region", ref.Regions, ref.Unknown)
	}
	if ref.PointerClass != VerifierMapValuePointer || ref.Lifetime.Kind != LifetimeMapValue || !ref.Nullable || !ref.Mutable {
		t.Errorf("nullable map-value result metadata = class %v lifetime %+v nullable %t mutable %t", ref.PointerClass, ref.Lifetime, ref.Nullable, ref.Mutable)
	}
}

func TestMemoryRegionResolverClassifiesLargeLocalAsScratchpad(t *testing.T) {
	module := buildIRFixtureFrom(t, "testdata/memory.go", "LargeLocalScratchpad")
	var allocation ValueID
	for _, block := range module.Entry.Blocks {
		for _, instruction := range block.Instructions {
			if instruction.Operation != IROpAlloc {
				continue
			}
			pointer := types.Unalias(instruction.Type).Underlying().(*types.Pointer)
			if module.Entry.Source.TypesSizes.Sizeof(pointer.Elem()) > largeLocalStackThreshold {
				allocation = instruction.ID
			}
		}
	}
	if allocation == NoValue {
		t.Fatal("LargeLocalScratchpad has no large local allocation")
	}
	ref := fixtureMemoryResolver(module).referenceIR(module.Entry, allocation)
	if ref.Unknown || len(ref.Regions) != 1 || ref.Regions[0].Kind != RegionScratchpad {
		t.Fatalf("large local region = %+v, unknown=%t; want one scratchpad region", ref.Regions, ref.Unknown)
	}
	if ref.PointerClass != VerifierMapValuePointer || ref.Lifetime.Kind != LifetimeFunction || !ref.Mutable {
		t.Errorf("scratchpad region metadata = class %v lifetime %+v mutable %t", ref.PointerClass, ref.Lifetime, ref.Mutable)
	}
}

func TestMemoryRegionResolverDoesNotRecoverPointerAfterIntegerRoundTrip(t *testing.T) {
	module := buildIRFixtureFrom(t, "testdata/memory.go", "RegionUnsafeRoundTripEntry")
	var address ValueID
	for _, block := range module.Entry.Blocks {
		for _, instruction := range block.Instructions {
			if instruction.Operation != IROpStore || len(instruction.Args) < 2 {
				continue
			}
			stored := module.Entry.Value(instruction.Args[1])
			if stored != nil && types.Unalias(stored.Type).Underlying().(*types.Basic).Kind() == types.Uint32 {
				address = instruction.Args[0]
			}
		}
	}
	if address == NoValue {
		t.Fatal("unsafe pointer-roundtrip fixture has no uint32 store")
	}
	ref := fixtureMemoryResolver(module).referenceIR(module.Entry, address)
	if !ref.Unknown || len(ref.Regions) != 0 || ref.PointerClass != VerifierUnknownPointer {
		t.Fatalf("integer-roundtrip pointer provenance = %+v; want unknown without a fabricated verifier pointer", ref)
	}
}

func TestMemoryRegionResolverKeepsZeroLengthSliceBoundedToEmptyRange(t *testing.T) {
	module := buildIRFixtureFrom(t, "testdata/memory.go", "RegionZeroLengthSliceEntry")
	summary := module.Entry.Effects
	for access := range summary.WriteAccesses {
		if access.Region.Kind == RegionStack && access.Range.OffsetKnown && access.Range.Offset == 8 &&
			access.Range.SizeKnown && access.Range.Size == 0 && !access.Range.ToEnd {
			return
		}
	}
	t.Fatalf("clear of a zero-length slice did not retain its empty stack interval: %+v", summary.WriteAccesses)
}

func fixtureMemoryResolver(module *ModuleIR) memoryRegionResolver {
	sizes := types.Sizes(nil)
	if module != nil && module.Entry != nil && module.Entry.Source != nil {
		sizes = module.Entry.Source.TypesSizes
	}
	return memoryRegionResolver{module: module, sizes: sizes}
}

func firstPhiOfUnderlying(t *testing.T, function *FunctionIR, match func(types.Type) bool) ValueID {
	t.Helper()
	for _, block := range function.Blocks {
		for _, instruction := range block.Instructions {
			if instruction.Operation == IROpPhi && match(types.Unalias(instruction.Type).Underlying()) {
				return instruction.ID
			}
		}
	}
	t.Fatal("IR function has no matching Phi")
	return NoValue
}

// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package internal

import (
	"testing"
)

func TestEffectSummariesPropagatePreciseAliasRangesAcrossCalls(t *testing.T) {
	module := buildIRFixtureFrom(t, "testdata/memory.go", "EffectsClearTailEntry")
	clearer := functionByName(t, module, "effectsClearTail")
	forwarder := functionByName(t, module, "effectsForwardTail")
	entry := module.Entry

	for name, function := range map[string]*FunctionIR{"clear helper": clearer, "forwarding helper": forwarder} {
		summary := function.Effects
		if _, ok := summary.WriteParameters[0]; !ok {
			t.Errorf("%s summary does not mark parameter 0 as written", name)
		}
		found := false
		for access := range summary.WriteAccesses {
			if access.Region.Kind == RegionBorrowed && access.Region.ParameterIndex == 0 &&
				access.Range.OffsetKnown && access.Range.Offset == 4 && access.Range.ToEnd {
				found = true
			}
		}
		if !found {
			t.Errorf("%s summary lost clear(values[1:]) interval: %+v", name, summary.WriteAccesses)
		}
	}

	entrySummary := entry.Effects
	foundTail := false
	for access := range entrySummary.WriteAccesses {
		if access.Region.Kind == RegionStack && access.Range.OffsetKnown && access.Range.Offset == 4 &&
			access.Range.SizeKnown && access.Range.Size == 12 && !access.Range.ToEnd {
			foundTail = true
		}
	}
	if !foundTail {
		t.Fatalf("caller did not receive the exact stack write interval [4,16): %+v", entrySummary.WriteAccesses)
	}
}

func TestEffectSummariesSubstituteAliasedArgumentsToOneRegion(t *testing.T) {
	module := buildIRFixtureFrom(t, "testdata/memory.go", "EffectsAliasSameBackingEntry")
	entry := module.Entry
	var call *InstructionIR
	for _, block := range reachableBlocksIR(entry) {
		for _, instruction := range block.Instructions {
			if instruction.Operation == IROpCall && instruction.Call != nil &&
				instruction.Call.StaticCallee != nil && instruction.Call.StaticCallee.Name == "effectsReadWriteAliases" {
				call = instruction
			}
		}
	}
	if call == nil || len(call.Call.Args) != 2 {
		t.Fatal("alias fixture has no two-argument helper call")
	}
	resolver := fixtureMemoryResolver(module)
	leftValue := entry.Value(call.Call.Args[0])
	rightValue := entry.Value(call.Call.Args[1])
	if leftValue == nil || rightValue == nil {
		t.Fatal("alias fixture operands were not translated to IR")
	}
	left := resolver.referenceIR(entry, leftValue.ID)
	right := resolver.referenceIR(entry, rightValue.ID)
	if !memoryRefsMayAlias(left, right) {
		t.Fatalf("two slices of the same backing array were considered disjoint: left=%+v right=%+v", left, right)
	}

	summary := entry.Effects
	var stackRead, stackWrite bool
	for access := range summary.ReadAccesses {
		stackRead = stackRead || access.Region.Kind == RegionStack && access.Range.OffsetKnown && access.Range.Offset == 0
	}
	for access := range summary.WriteAccesses {
		stackWrite = stackWrite || access.Region.Kind == RegionStack && access.Range.OffsetKnown && access.Range.Offset == 0
	}
	if !stackRead || !stackWrite {
		t.Fatalf("aliased helper effects were not substituted to the caller's stack region: reads=%+v writes=%+v", summary.ReadAccesses, summary.WriteAccesses)
	}
}

func TestIntrinsicCopyAndClearExposeTheirMemoryEffects(t *testing.T) {
	module := buildIRFixtureFrom(t, "testdata/memory.go", "CopyThenClearAliasedSlice")
	resolver := fixtureMemoryResolver(module)
	found := map[string]bool{}

	for _, function := range module.Functions {
		for _, block := range function.Blocks {
			for _, instruction := range block.Instructions {
				if instruction.Operation != IROpCall || instruction.Call == nil ||
					(instruction.Call.Builtin != "copy" && instruction.Call.Builtin != "clear") {
					continue
				}
				builtin := instruction.Call.Builtin
				found[builtin] = true
				builder := effectBuilder{module: module, function: function, resolver: resolver}
				effects := newEffectSummary()
				if err := builder.addCallEffects(&effects, instruction.Call); err != nil {
					t.Fatalf("addCallEffects(%s): %v", builtin, err)
				}
				if effects.Unknown {
					t.Fatalf("addCallEffects(%s) produced unknown effects: %+v", builtin, effects)
				}
				if len(instruction.Call.Args) == 0 {
					t.Fatalf("%s call has no destination argument", builtin)
				}
				destination := resolver.referenceIR(function, instruction.Call.Args[0])
				if !effectSummaryHasAccess(effects.WriteAccesses, destination) {
					t.Fatalf("%s write effects = %+v, want argument 0's complete slice range %+v", builtin, effects.WriteAccesses, destination)
				}
				if builtin == "copy" {
					if len(instruction.Call.Args) != 2 {
						t.Fatalf("copy call has %d arguments, want 2", len(instruction.Call.Args))
					}
					source := resolver.referenceIR(function, instruction.Call.Args[1])
					if !effectSummaryHasAccess(effects.ReadAccesses, source) {
						t.Fatalf("copy read effects = %+v, want argument 1's complete slice range %+v", effects.ReadAccesses, source)
					}
				}
			}
		}
	}
	for _, builtin := range []string{"copy", "clear"} {
		if !found[builtin] {
			t.Errorf("fixture has no reachable %s builtin", builtin)
		}
	}
}

func effectSummaryHasAccess(accesses map[MemoryAccess]struct{}, ref MemoryRef) bool {
	if ref.Unknown || len(ref.Regions) == 0 {
		return false
	}
	for _, region := range ref.Regions {
		if _, ok := accesses[MemoryAccess{Region: region, Range: ref.Range}]; !ok {
			return false
		}
	}
	return true
}

func functionByName(t *testing.T, module *ModuleIR, name string) *FunctionIR {
	t.Helper()
	for _, function := range module.Functions {
		if function.Name == name {
			return function
		}
	}
	t.Fatalf("IR module has no function %q", name)
	return nil
}

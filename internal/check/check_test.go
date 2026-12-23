// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package check

import (
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"golang.org/x/tools/txtar"

	"ruraq.dev/internal/mir"
)

func TestFunctionBudgetValidate(t *testing.T) {
	tests := []struct {
		name    string
		fnName  string
		budget  FunctionBudget
		wantErr string
	}{
		{
			name:   "within_limits_unmeasured",
			fnName: "pkg.Entry",
			budget: FunctionBudget{
				StackLimit:               512,
				InstructionLimit:         1000,
				CallDepthLimit:           MaxCallDepth,
				CallDepth:                3,
				ReservedGeneralRegisters: 4,
				CommittedStackBytes:      128,
				RepeatedDeferBytes:       32,
			},
		},
		{
			name:   "within_limits_measured",
			fnName: "pkg.Entry",
			budget: FunctionBudget{
				StackLimit:               512,
				InstructionLimit:         1000,
				CallDepthLimit:           MaxCallDepth,
				CallDepth:                MaxCallDepth,
				CommittedStackBytes:      128,
				MeasuredStackBytes:       256,
				MeasuredInstructionCount: 1000,
				Measured:                 true,
			},
		},
		{
			name:   "committed_stack_overflow",
			fnName: "pkg.DeepFrame",
			budget: FunctionBudget{
				StackLimit:          512,
				CommittedStackBytes: 520,
			},
			wantErr: "committed stack use 520 exceeds planned limit 512",
		},
		{
			name:   "measured_stack_overflow",
			fnName: "pkg.BigFrame",
			budget: FunctionBudget{
				StackLimit:          512,
				CommittedStackBytes: 256,
				MeasuredStackBytes:  528,
				Measured:            true,
			},
			wantErr: "measured stack use 528 exceeds planned limit 512",
		},
		{
			name:   "measured_stack_below_committed",
			fnName: "pkg.UnderMeasured",
			budget: FunctionBudget{
				StackLimit:          512,
				CommittedStackBytes: 256,
				MeasuredStackBytes:  128,
				Measured:            true,
			},
			wantErr: "below committed reservation 256",
		},
		{
			name:   "call_depth_overflow_explicit_limit",
			fnName: "pkg.TooDeep",
			budget: FunctionBudget{
				CallDepthLimit: 4,
				CallDepth:      5,
			},
			wantErr: "call depth 5 exceeds planned limit 4",
		},
		{
			name:   "call_depth_overflow_default_limit",
			fnName: "pkg.DefaultDeep",
			budget: FunctionBudget{
				CallDepth: MaxCallDepth + 1,
			},
			wantErr: "call depth 9 exceeds planned limit 8",
		},
		{
			name:   "instruction_overflow",
			fnName: "pkg.HugeBody",
			budget: FunctionBudget{
				InstructionLimit:         4096,
				MeasuredInstructionCount: 4097,
				Measured:                 true,
			},
			wantErr: "measured instruction use 4097 exceeds planned limit 4096",
		},
		{
			name:   "negative_stack_limit",
			fnName: "",
			budget: FunctionBudget{
				StackLimit: -1,
			},
			wantErr: "<anonymous> has negative stack limit -1",
		},
	}

	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			err := tc.budget.Validate(tc.fnName)
			if tc.wantErr == "" {
				if err != nil {
					t.Fatalf("Validate(%q) unexpected error: %v", tc.fnName, err)
				}
				return
			}
			if err == nil {
				t.Fatalf("Validate(%q) succeeded, want error containing %q", tc.fnName, tc.wantErr)
			}
			if !strings.Contains(err.Error(), tc.wantErr) {
				t.Fatalf("Validate(%q) error = %q, want substring %q", tc.fnName, err.Error(), tc.wantErr)
			}
		})
	}
}

func TestSummaryMergeFixpoint(t *testing.T) {
	pktRegion := mir.MemoryRegion{Kind: mir.RegionPacket, OwnerID: 1}
	mapRegion := mir.MemoryRegion{Kind: mir.RegionMapValue, OwnerID: 2}
	stackRegion := mir.MemoryRegion{Kind: mir.RegionStack, OwnerID: 3}

	pktRead := mir.MemoryAccess{
		Region: pktRegion,
		Range:  mir.MemoryAccessRange{Offset: 0, Size: 14, OffsetKnown: true, SizeKnown: true},
	}
	mapWrite := mir.MemoryAccess{
		Region: mapRegion,
		Range:  mir.MemoryAccessRange{Offset: 0, Size: 8, OffsetKnown: true, SizeKnown: true},
	}

	// Build a 3-node cyclic call graph: fnA -> fnB -> fnC -> fnA.
	fnA := NewSummary()
	fnA.AddRead(pktRegion)
	fnA.AddReadAccess(pktRead)
	fnA.HasHelperCall = true

	fnB := NewSummary()
	fnB.AddWrite(mapRegion)
	fnB.AddWriteAccess(mapWrite)
	fnB.HasMapOp = true
	fnB.HasAtomic = true

	fnC := Summary{
		MayPanic:     true,
		HasKfuncCall: true,
		HasChannelOp: true,
		HasLockOp:    true,
	}
	fnC.AddWrite(stackRegion)

	summaries := []Summary{fnA, fnB, fnC}
	callees := [][]int{{1}, {2}, {0}}

	passes := 0
	for {
		passes++
		changed := false
		for i := range summaries {
			for _, callee := range callees[i] {
				if summaries[i].Merge(summaries[callee]) {
					changed = true
				}
			}
		}
		if !changed {
			break
		}
		if passes > 10 {
			t.Fatalf("effect summary fixpoint did not converge after %d passes", passes)
		}
	}

	// Re-merging after convergence must report no change.
	for i := range summaries {
		for _, callee := range callees[i] {
			if summaries[i].Merge(summaries[callee]) {
				t.Fatalf("Merge(%d <- %d) reported change after fixpoint convergence", i, callee)
			}
		}
	}

	wantMask := EffectMask(EffectRead | EffectWrite | EffectMayPanic | EffectAtomic |
		EffectHelperCall | EffectKfuncCall | EffectMapOp | EffectChannelOp | EffectLockOp)

	for i, s := range summaries {
		if got := s.Mask(); got != wantMask {
			t.Errorf("summary[%d].Mask() = %#x, want %#x", i, got, wantMask)
		}
		if len(s.Reads) != 1 || len(s.Writes) != 2 {
			t.Errorf("summary[%d] regions: reads=%d writes=%d, want 1 and 2", i, len(s.Reads), len(s.Writes))
		}
		if len(s.ReadAccesses) != 1 || len(s.WriteAccesses) != 1 {
			t.Errorf("summary[%d] accesses: reads=%d writes=%d, want 1 and 1", i, len(s.ReadAccesses), len(s.WriteAccesses))
		}
	}
}

func TestEffectMask(t *testing.T) {
	var m EffectMask
	if m.Has(EffectNone) {
		t.Fatalf("empty mask must not report EffectNone")
	}
	if !m.Add(EffectAtomic) {
		t.Fatalf("Add(EffectAtomic) = false, want true")
	}
	if m.Add(EffectAtomic) {
		t.Fatalf("second Add(EffectAtomic) = true, want false")
	}
	combined := m.Union(EffectMask(EffectMapOp))
	if !combined.Has(EffectAtomic) || !combined.Has(EffectMapOp) || combined.Has(EffectLockOp) {
		t.Fatalf("unexpected mask %#x", combined)
	}
}

func TestTestdataTxtarArchives(t *testing.T) {
	matches, err := filepath.Glob(filepath.Join("testdata", "*.txtar"))
	if err != nil {
		t.Fatalf("glob testdata/*.txtar: %v", err)
	}
	slices.Sort(matches)

	want := []string{
		filepath.Join("testdata", "analyzer_contracts.txtar"),
		filepath.Join("testdata", "channel_api_package.txtar"),
		filepath.Join("testdata", "channel_cross_package.txtar"),
		filepath.Join("testdata", "channel_select_resource.txtar"),
		filepath.Join("testdata", "compiler_rejections.txtar"),
		filepath.Join("testdata", "kptr_runtime.txtar"),
	}
	if !slices.Equal(matches, want) {
		t.Fatalf("testdata archives = %v, want %v", matches, want)
	}

	for _, path := range matches {
		t.Run(filepath.Base(path), func(t *testing.T) {
			ar, err := txtar.ParseFile(path)
			if err != nil {
				t.Fatalf("txtar.ParseFile(%q): %v", path, err)
			}
			if len(ar.Files) == 0 {
				t.Fatalf("txtar archive %q has no files", path)
			}
		})
	}
}

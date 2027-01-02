// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package check

import (
	"go/ast"
	"go/constant"
	"go/importer"
	"go/parser"
	"go/token"
	"go/types"
	"path/filepath"
	"slices"
	"strings"
	"testing"
	"time"

	"github.com/cilium/ebpf"
	"golang.org/x/tools/go/analysis"
	"golang.org/x/tools/txtar"

	"ruraq.dev/internal/isa"
	"ruraq.dev/internal/mir"
	"ruraq.dev/internal/obj"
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
		filepath.Join("testdata", "external_abi_layout.txtar"),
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

func TestResolveCallTargetEnvTelemetry(t *testing.T) {
	godebugPkg := types.NewPackage("internal/godebug", "godebug")
	settingTypeName := types.NewTypeName(token.NoPos, godebugPkg, "Setting", nil)
	settingType := types.NewNamed(settingTypeName, types.NewStruct(nil, nil), nil)
	settingPtr := types.NewPointer(settingType)

	otherTypeName := types.NewTypeName(token.NoPos, godebugPkg, "Other", nil)
	otherPtr := types.NewPointer(types.NewNamed(otherTypeName, types.NewStruct(nil, nil), nil))

	foreignPkg := types.NewPackage("example.com/other", "other")
	foreignSettingName := types.NewTypeName(token.NoPos, foreignPkg, "Setting", nil)
	foreignSettingPtr := types.NewPointer(types.NewNamed(foreignSettingName, types.NewStruct(nil, nil), nil))

	errType := types.Universe.Lookup("error").Type()
	byteSliceType := types.NewSlice(types.Typ[types.Byte])

	makeSig := func(recv *types.Var, results ...types.Type) *types.Signature {
		var vars []*types.Var
		for _, typ := range results {
			vars = append(vars, types.NewParam(token.NoPos, nil, "", typ))
		}
		return types.NewSignatureType(recv, nil, nil, nil, types.NewTuple(vars...), false)
	}

	telemetryPkgs := []string{
		"internal/godebug",
		"internal/race",
		"internal/asan",
		"internal/msan",
		"crypto/internal/fips140",
	}

	// Arbitrary private void and bool functions in all 5 packages resolve to
	// CallResolveMandatoryBoundary + ExactContractEnvTelemetry, even when hasBody=true.
	for _, pkgPath := range telemetryPkgs {
		if !mir.IsEnvTelemetryPackage(pkgPath) {
			t.Fatalf("IsEnvTelemetryPackage(%q) = false, want true", pkgPath)
		}
		for _, tc := range []struct {
			name string
			sig  *types.Signature
		}{
			{"privateVoidObserver", makeSig(nil)},
			{"privateBoolObserver", makeSig(nil, types.Typ[types.Bool])},
		} {
			for _, hasBody := range []bool{false, true} {
				ext := &mir.ExternalFunc{
					PkgPath:   pkgPath,
					Name:      tc.name,
					Signature: tc.sig,
				}
				res := ResolveCallTarget(ext, "ruraq.dev", hasBody, ResolveCallHooks{})
				if res.Kind != mir.CallResolveMandatoryBoundary || res.Contract != mir.ExactContractEnvTelemetry {
					t.Errorf("ResolveCallTarget(%s.%s, hasBody=%v) = %+v, want MandatoryBoundary/ExactContractEnvTelemetry",
						pkgPath, tc.name, hasBody, res)
				}
				if !res.IsNonRetainingContract() {
					t.Errorf("ExactContractEnvTelemetry must be non-retaining")
				}
			}
		}
	}

	// Internal/godebug functions and methods returning string or *godebug.Setting.
	settingRecv := types.NewParam(token.NoPos, godebugPkg, "s", settingPtr)
	for _, tc := range []struct {
		name string
		sig  *types.Signature
	}{
		{"New", makeSig(nil, settingPtr)},
		{"Value", makeSig(settingRecv, types.Typ[types.String])},
		{"IncNonDefault", makeSig(settingRecv)},
	} {
		ext := &mir.ExternalFunc{
			PkgPath:   "internal/godebug",
			Name:      tc.name,
			Signature: tc.sig,
		}
		res := ResolveCallTarget(ext, "ruraq.dev", true, ResolveCallHooks{})
		if res.Kind != mir.CallResolveMandatoryBoundary || res.Contract != mir.ExactContractEnvTelemetry {
			t.Errorf("ResolveCallTarget(internal/godebug.%s) = %+v, want MandatoryBoundary/ExactContractEnvTelemetry", tc.name, res)
		}
	}

	// Bodyless functions in the 5 packages returning data fail closed to
	// CallResolveUnavailableExternal (and never match ExactContractEnvTelemetry).
	for _, pkgPath := range telemetryPkgs {
		for _, tc := range []struct {
			name string
			sig  *types.Signature
		}{
			{"returnsInt", makeSig(nil, types.Typ[types.Int])},
			{"returnsError", makeSig(nil, errType)},
			{"returnsBytes", makeSig(nil, byteSliceType)},
			{"returnsTwoBools", makeSig(nil, types.Typ[types.Bool], types.Typ[types.Bool])},
			{"returnsOtherPtr", makeSig(nil, otherPtr)},
			{"returnsForeignSetting", makeSig(nil, foreignSettingPtr)},
		} {
			ext := &mir.ExternalFunc{
				PkgPath:   pkgPath,
				Name:      tc.name,
				Signature: tc.sig,
			}
			if mir.IsEnvTelemetrySignature(pkgPath, tc.sig) {
				t.Errorf("IsEnvTelemetrySignature(%q, %s) = true, want false", pkgPath, tc.name)
			}
			res := ResolveCallTarget(ext, "ruraq.dev", false, ResolveCallHooks{})
			if res.Kind != mir.CallResolveUnavailableExternal || res.Contract != mir.ExactContractNone {
				t.Errorf("ResolveCallTarget(%s.%s, hasBody=false) = %+v, want UnavailableExternal/ExactContractNone",
					pkgPath, tc.name, res)
			}
		}
	}

	// String-returning functions outside internal/godebug (e.g. crypto/internal/fips140.Version)
	// must NOT match ExactContractEnvTelemetry: ordinary body when hasBody=true, unavailable when false.
	fipsVersion := &mir.ExternalFunc{
		PkgPath:   "crypto/internal/fips140",
		Name:      "Version",
		Signature: makeSig(nil, types.Typ[types.String]),
	}
	if mir.IsEnvTelemetrySignature(fipsVersion.PkgPath, fipsVersion.Signature) {
		t.Fatalf("IsEnvTelemetrySignature(crypto/internal/fips140.Version) = true, want false")
	}
	if res := ResolveCallTarget(fipsVersion, "ruraq.dev", true, ResolveCallHooks{}); res.Kind != mir.CallResolveOrdinaryBody || res.Contract != mir.ExactContractNone {
		t.Fatalf("ResolveCallTarget(crypto/internal/fips140.Version, hasBody=true) = %+v, want OrdinaryBody", res)
	}
	if res := ResolveCallTarget(fipsVersion, "ruraq.dev", false, ResolveCallHooks{}); res.Kind != mir.CallResolveUnavailableExternal {
		t.Fatalf("ResolveCallTarget(crypto/internal/fips140.Version, hasBody=false) = %+v, want UnavailableExternal", res)
	}

	// Subpackages are explicitly excluded from IsEnvTelemetryPackage (no prefix matching).
	for _, subPkg := range []string{
		"crypto/internal/fips140/sha256",
		"crypto/internal/fips140/subtle",
		"internal/godebug/sub",
		"internal/race/sub",
		"internal/asan/sub",
		"internal/msan/sub",
		"crypto/fips140",
	} {
		if mir.IsEnvTelemetryPackage(subPkg) {
			t.Errorf("IsEnvTelemetryPackage(%q) = true, want false", subPkg)
		}
		ext := &mir.ExternalFunc{
			PkgPath:   subPkg,
			Name:      "noop",
			Signature: makeSig(nil),
		}
		if mir.IsEnvTelemetrySignature(subPkg, ext.Signature) {
			t.Errorf("IsEnvTelemetrySignature(%q, func()) = true, want false", subPkg)
		}
		res := ResolveCallTarget(ext, "ruraq.dev", false, ResolveCallHooks{})
		if res.Kind != mir.CallResolveUnavailableExternal || res.Contract != mir.ExactContractNone {
			t.Errorf("ResolveCallTarget(%s.noop, hasBody=false) = %+v, want UnavailableExternal/ExactContractNone", subPkg, res)
		}
	}
}

func TestEnvTelemetryEffectsPure(t *testing.T) {
	sig := types.NewSignatureType(nil, nil, nil, nil, nil, false)
	ext := &mir.ExternalFunc{
		PkgPath:   "crypto/internal/fips140",
		Name:      "RecordApproved",
		Signature: sig,
	}
	fn := &mir.Func{Name: "Caller", PkgPath: "example.com/app"}
	blk := &mir.Block{Function: fn, Index: 0}
	callInst := &mir.Inst{
		Block:     blk,
		Operation: mir.OpCall,
		Call: &mir.CallCommon{
			StaticExt: ext,
			StaticResolution: mir.CallResolution{
				Kind:     mir.CallResolveMandatoryBoundary,
				Contract: mir.ExactContractEnvTelemetry,
			},
		},
	}
	blk.Instructions = []*mir.Inst{callInst}
	fn.Blocks = []*mir.Block{blk}
	edge := &mir.CallEdge{
		Caller:     fn,
		CallSite:   callInst,
		External:   true,
		TargetName: "crypto/internal/fips140.RecordApproved",
	}
	fn.Calls = []*mir.CallEdge{edge}
	mod := &mir.Module{
		Entry:             fn,
		Functions:         []*mir.Func{fn},
		CallEdges:         []*mir.CallEdge{edge},
		SourcePackagePath: "ruraq.dev",
	}

	summaries, err := ComputeEffectSummaries(mod, EffectHooks{})
	if err != nil {
		t.Fatalf("ComputeEffectSummaries: %v", err)
	}
	summary := summaries[fn]
	if summary.Unknown || summary.EscapesValues || len(summary.WriteRegions) != 0 {
		t.Fatalf("unexpected effects for ExactContractEnvTelemetry call: %+v", summary)
	}
}

func TestPruneDeadBranchesEnvGlobalsAndCPUField(t *testing.T) {
	for _, pkgPath := range []string{"crypto/internal/fips140", "internal/race", "internal/asan", "internal/msan"} {
		pkg := types.NewPackage(pkgPath, "p")
		v := types.NewVar(token.NoPos, pkg, "Enabled", types.Typ[types.Bool])
		g := &mir.Global{Name: "Enabled", PkgPath: pkgPath, Type: types.Typ[types.Bool], Object: v}
		if !isKnownFalseBoolGlobalIR(g, nil) {
			t.Errorf("isKnownFalseBoolGlobalIR(%s.Enabled) = false, want true", pkgPath)
		}
	}

	// Verify bool field read rooted in internal/cpu folds to false and prunes the true branch.
	cpuPkg := types.NewPackage("internal/cpu", "cpu")
	hasAVX2 := types.NewField(token.NoPos, cpuPkg, "HasAVX2", types.Typ[types.Bool], false)
	x86Struct := types.NewStruct([]*types.Var{hasAVX2}, nil)
	x86Var := types.NewVar(token.NoPos, cpuPkg, "X86", x86Struct)
	x86Global := &mir.Global{Name: "X86", PkgPath: "internal/cpu", Type: x86Struct, Object: x86Var}

	fn := &mir.Func{Name: "CheckCPU", PkgPath: "example.com/app", Values: []*mir.Value{nil}}
	entryBlk := &mir.Block{Function: fn, Index: 0}
	trueBlk := &mir.Block{Function: fn, Index: 1}
	falseBlk := &mir.Block{Function: fn, Index: 2}
	entryBlk.Successors = []*mir.Block{trueBlk, falseBlk}
	trueBlk.Predecessors = []*mir.Block{entryBlk}
	falseBlk.Predecessors = []*mir.Block{entryBlk}

	globalVal := mir.ValueID(len(fn.Values))
	fn.Values = append(fn.Values, &mir.Value{
		ID:       globalVal,
		Kind:     mir.ValGlobal,
		Type:     types.NewPointer(x86Struct),
		Global:   x86Global,
		Function: fn,
	})
	fieldAddrID := mir.ValueID(len(fn.Values))
	fieldAddr := &mir.Inst{
		ID:        fieldAddrID,
		Block:     entryBlk,
		Operation: mir.OpFieldAddr,
		Type:      types.NewPointer(types.Typ[types.Bool]),
		Args:      []mir.ValueID{globalVal},
		FieldIdx:  0,
	}
	fn.Values = append(fn.Values, &mir.Value{
		ID:       fieldAddrID,
		Kind:     mir.ValInstr,
		Type:     fieldAddr.Type,
		Def:      fieldAddr,
		Function: fn,
	})
	loadBoolID := mir.ValueID(len(fn.Values))
	loadBool := &mir.Inst{
		ID:        loadBoolID,
		Block:     entryBlk,
		Operation: mir.OpUnOp,
		Token:     token.MUL,
		Type:      types.Typ[types.Bool],
		Args:      []mir.ValueID{fieldAddr.ID},
	}
	fn.Values = append(fn.Values, &mir.Value{
		ID:       loadBoolID,
		Kind:     mir.ValInstr,
		Type:     loadBool.Type,
		Def:      loadBool,
		Function: fn,
	})
	condBranch := &mir.Inst{
		Block:     entryBlk,
		Operation: mir.OpIf,
		Args:      []mir.ValueID{loadBool.ID},
		Targets:   []*mir.Block{trueBlk, falseBlk},
	}
	entryBlk.Instructions = []*mir.Inst{fieldAddr, loadBool, condBranch}
	trueBlk.Instructions = []*mir.Inst{{Block: trueBlk, Operation: mir.OpPanic}}
	falseBlk.Instructions = []*mir.Inst{{Block: falseBlk, Operation: mir.OpReturn}}
	fn.Blocks = []*mir.Block{entryBlk, trueBlk, falseBlk}
	rebuildValueUsersIR(fn)

	mod := &mir.Module{Entry: fn, Functions: []*mir.Func{fn}}
	pruned := pruneDeadBranchesIR(mod, map[*mir.Func]bool{fn: true}, nil)
	if pruned != 1 || len(fn.Blocks) != 2 {
		t.Fatalf("pruneDeadBranchesIR pruned=%d blocks=%d, want pruned=1 blocks=2", pruned, len(fn.Blocks))
	}
}

func TestPruneDeadBranchesPreservesExportedRootRodataBool(t *testing.T) {
	buildMod := func(globalPkgPath, globalName string) (*mir.Module, *mir.Func, *mir.GlobalLayout) {
		varPkg := types.NewPackage(globalPkgPath, "p")
		v := types.NewVar(token.NoPos, varPkg, globalName, types.Typ[types.Bool])
		g := &mir.Global{Name: globalName, PkgPath: globalPkgPath, Type: types.Typ[types.Bool], Object: v}

		fn := &mir.Func{Name: "Entry", PkgPath: "example.com/app", Values: []*mir.Value{nil}}
		entryBlk := &mir.Block{Function: fn, Index: 0}
		trueBlk := &mir.Block{Function: fn, Index: 1}
		falseBlk := &mir.Block{Function: fn, Index: 2}
		entryBlk.Successors = []*mir.Block{trueBlk, falseBlk}
		trueBlk.Predecessors = []*mir.Block{entryBlk}
		falseBlk.Predecessors = []*mir.Block{entryBlk}

		globalVal := mir.ValueID(len(fn.Values))
		fn.Values = append(fn.Values, &mir.Value{
			ID:       globalVal,
			Kind:     mir.ValGlobal,
			Type:     types.NewPointer(types.Typ[types.Bool]),
			Global:   g,
			Function: fn,
		})
		loadID := mir.ValueID(len(fn.Values))
		loadInst := &mir.Inst{
			ID:        loadID,
			Block:     entryBlk,
			Operation: mir.OpUnOp,
			Token:     token.MUL,
			Type:      types.Typ[types.Bool],
			Args:      []mir.ValueID{globalVal},
		}
		fn.Values = append(fn.Values, &mir.Value{
			ID:       loadID,
			Kind:     mir.ValInstr,
			Type:     types.Typ[types.Bool],
			Def:      loadInst,
			Function: fn,
		})
		condBranch := &mir.Inst{
			Block:     entryBlk,
			Operation: mir.OpIf,
			Args:      []mir.ValueID{loadID},
			Targets:   []*mir.Block{trueBlk, falseBlk},
		}
		entryBlk.Instructions = []*mir.Inst{loadInst, condBranch}
		trueBlk.Instructions = []*mir.Inst{{Block: trueBlk, Operation: mir.OpReturn}}
		falseBlk.Instructions = []*mir.Inst{{Block: falseBlk, Operation: mir.OpReturn}}
		fn.Blocks = []*mir.Block{entryBlk, trueBlk, falseBlk}
		rebuildValueUsersIR(fn)

		mod := &mir.Module{Entry: fn, Functions: []*mir.Func{fn}, Globals: []*mir.Global{g}}
		layout := mir.NewGlobalLayout()
		layout.BindModuleGlobals(mod)
		layout.SetAddress(g, mir.GlobalAddress{Section: ".rodata", Offset: 0, Size: 1, Alignment: 1})
		layout.Sections = []obj.DataSection{{Name: ".rodata", Data: []byte{0}, Size: 1, Align: 1}}
		return mod, fn, layout
	}

	t.Run("exported_root_bool_not_pruned", func(t *testing.T) {
		mod, fn, layout := buildMod("example.com/app", "EnableDebug")
		pruned := pruneDeadBranchesIR(mod, map[*mir.Func]bool{fn: true}, layout)
		if pruned != 0 || len(fn.Blocks) != 3 {
			t.Fatalf("exported root .rodata bool was pruned: pruned=%d blocks=%d, want 0 and 3", pruned, len(fn.Blocks))
		}
	})

	t.Run("unexported_root_bool_still_pruned", func(t *testing.T) {
		mod, fn, layout := buildMod("example.com/app", "debugPrivate")
		pruned := pruneDeadBranchesIR(mod, map[*mir.Func]bool{fn: true}, layout)
		if pruned != 1 || len(fn.Blocks) != 2 {
			t.Fatalf("unexported root .rodata bool: pruned=%d blocks=%d, want 1 and 2", pruned, len(fn.Blocks))
		}
	})

	t.Run("imported_exported_bool_still_pruned", func(t *testing.T) {
		mod, fn, layout := buildMod("example.com/dep", "FeatureEnabled")
		pruned := pruneDeadBranchesIR(mod, map[*mir.Func]bool{fn: true}, layout)
		if pruned != 1 || len(fn.Blocks) != 2 {
			t.Fatalf("imported exported .rodata bool: pruned=%d blocks=%d, want 1 and 2", pruned, len(fn.Blocks))
		}
	})
}

type staticPkgImporter struct {
	pkgs map[string]*types.Package
	base types.Importer
}

func (s staticPkgImporter) Import(path string) (*types.Package, error) {
	if pkg, ok := s.pkgs[path]; ok {
		return pkg, nil
	}
	return s.base.Import(path)
}

func runAnalyzerOnSnippet(t *testing.T, src string) []analysis.Diagnostic {
	t.Helper()
	fset := token.NewFileSet()
	ruraqPkg := types.NewPackage("ruraq.dev", "ruraq")
	xdpName := types.NewTypeName(token.NoPos, ruraqPkg, "XDP", nil)
	ruraqPkg.Scope().Insert(xdpName)
	types.NewNamed(xdpName, types.NewStruct(nil, nil), nil)
	cpuMapName := types.NewTypeName(token.NoPos, ruraqPkg, "CPUMap", nil)
	ruraqPkg.Scope().Insert(cpuMapName)
	types.NewNamed(cpuMapName, types.NewStruct(nil, nil), nil)
	ruraqPkg.MarkComplete()

	file, err := parser.ParseFile(fset, "p.go", src, parser.ParseComments)
	if err != nil {
		t.Fatalf("ParseFile: %v", err)
	}
	info := &types.Info{
		Types: make(map[ast.Expr]types.TypeAndValue),
		Defs:  make(map[*ast.Ident]types.Object),
		Uses:  make(map[*ast.Ident]types.Object),
	}
	sizes := types.SizesFor("gc", "amd64")
	conf := types.Config{
		Importer: staticPkgImporter{
			pkgs: map[string]*types.Package{"ruraq.dev": ruraqPkg},
			base: importer.Default(),
		},
		Sizes: sizes,
	}
	pkg, err := conf.Check("example.com/app", fset, []*ast.File{file}, info)
	if err != nil {
		t.Fatalf("typecheck: %v", err)
	}

	var diags []analysis.Diagnostic
	pass := &analysis.Pass{
		Fset:       fset,
		Files:      []*ast.File{file},
		Pkg:        pkg,
		TypesInfo:  info,
		TypesSizes: sizes,
		Report: func(d analysis.Diagnostic) {
			diags = append(diags, d)
		},
	}
	hooks := AnalyzerHooks{
		SourcePackagePath: "ruraq.dev",
		SourcePackages: func(p *analysis.Pass) map[*types.Package]*SourcePackage {
			return map[*types.Package]*SourcePackage{
				p.Pkg: {
					PkgPath:    p.Pkg.Path(),
					Types:      p.Pkg,
					TypesInfo:  p.TypesInfo,
					TypesSizes: p.TypesSizes,
					Fset:       p.Fset,
					Syntax:     p.Files,
					Root:       true,
				},
			}
		},
		ParsePackageDirectives: func(*SourcePackage, string) (map[*types.Func]Contract, error) {
			return nil, nil
		},
		EntryContext: func(*types.Func, string) string { return "" },
	}
	if _, err := RunAnalyzer(pass, hooks); err != nil {
		t.Fatalf("RunAnalyzer: %v", err)
	}
	return diags
}

func TestExternalABILayoutDiagnostics(t *testing.T) {
	ar, err := txtar.ParseFile(filepath.Join("testdata", "external_abi_layout.txtar"))
	if err != nil {
		t.Fatalf("parse testdata/external_abi_layout.txtar: %v", err)
	}
	fixtures := make(map[string]string, len(ar.Files))
	for _, f := range ar.Files {
		fixtures[f.Name] = string(f.Data)
	}
	readFixture := func(t *testing.T, name string) string {
		t.Helper()
		src, ok := fixtures[name]
		if !ok {
			t.Fatalf("missing %q in testdata/external_abi_layout.txtar", name)
		}
		return src
	}

	t.Run("runtime_descriptor_on_all_three_boundaries", func(t *testing.T) {
		diags := runAnalyzerOnSnippet(t, readFixture(t, "runtime_descriptor.go"))
		if len(diags) != 3 {
			t.Fatalf("got %d diagnostics (%v), want 3", len(diags), diags)
		}
		wants := []string{
			`exported global ExportedBad`,
			`exported function CheckPayload parameter arg`,
			`pinned map PinnedMap value`,
		}
		for i, want := range wants {
			if !strings.Contains(diags[i].Message, want) || !strings.Contains(diags[i].Message, "no direct C-ABI representation") {
				t.Errorf("diag[%d] = %q, want %q and C-ABI representation notice", i, diags[i].Message, want)
			}
		}
	})

	t.Run("flat_divergent_without_host_layout", func(t *testing.T) {
		diags := runAnalyzerOnSnippet(t, readFixture(t, "flat_divergent.go"))
		if len(diags) != 4 {
			t.Fatalf("got %d diagnostics (%v), want 4", len(diags), diags)
		}
		for i, d := range diags {
			if !strings.Contains(d.Message, "structs.HostLayout") {
				t.Errorf("diag[%d] = %q, want suggestion for structs.HostLayout", i, d.Message)
			}
		}
	})

	t.Run("same_struct_with_host_layout_clean", func(t *testing.T) {
		diags := runAnalyzerOnSnippet(t, readFixture(t, "host_layout_clean.go"))
		if len(diags) != 0 {
			t.Fatalf("got unexpected diagnostics with structs.HostLayout: %v", diags)
		}
	})

	t.Run("matching_go_and_c_layout_without_host_layout_clean", func(t *testing.T) {
		diags := runAnalyzerOnSnippet(t, readFixture(t, "matching_clean.go"))
		if len(diags) != 0 {
			t.Fatalf("got unexpected diagnostics for matching/non-boundary types: %v", diags)
		}
	})

	t.Run("pure_go_export_library_without_ruraq_import", func(t *testing.T) {
		diags := runAnalyzerOnSnippet(t, readFixture(t, "export_lib_no_import.go"))
		if len(diags) != 2 {
			t.Fatalf("got %d diagnostics (%v), want 2 for entryless library without ruraq import", len(diags), diags)
		}
		if !strings.Contains(diags[0].Message, "pinned map PinnedBad value") || !strings.Contains(diags[0].Message, "no direct C-ABI representation") {
			t.Errorf("diag[0] = %q, want pinned map C-ABI diagnostic", diags[0].Message)
		}
		if !strings.Contains(diags[1].Message, "exported function EvalMeta parameter m") || !strings.Contains(diags[1].Message, "structs.HostLayout") {
			t.Errorf("diag[1] = %q, want exported function HostLayout diagnostic", diags[1].Message)
		}
	})
}

func TestOuterMapOriginDiamondMemoAndO1Lookup(t *testing.T) {
	innerMapType := types.NewMap(types.Typ[types.Uint32], types.Typ[types.Uint64])
	outerMapType := types.NewMap(types.Typ[types.Uint32], innerMapType)
	pkg := types.NewPackage("example.com/app", "app")
	outerVar := types.NewVar(token.NoPos, pkg, "NestedHash", outerMapType)
	outerGlobal := &mir.Global{
		Name:          "NestedHash",
		PkgPath:       "example.com/app",
		Type:          outerMapType,
		Object:        outerVar,
		NativeMapKind: ebpf.HashOfMaps,
	}
	otherVar := types.NewVar(token.NoPos, pkg, "OtherHash", outerMapType)
	otherGlobal := &mir.Global{
		Name:          "OtherHash",
		PkgPath:       "example.com/app",
		Type:          outerMapType,
		Object:        otherVar,
		NativeMapKind: ebpf.HashOfMaps,
	}

	buildDiamondFn := func(conflict bool) (*mir.Func, mir.ValueID, *mir.Inst) {
		fn := &mir.Func{Name: "DiamondOuter", PkgPath: "example.com/app", Values: []*mir.Value{nil}}
		blk := &mir.Block{Function: fn, Index: 0}
		fn.Blocks = []*mir.Block{blk}

		addVal := func(v *mir.Value) mir.ValueID {
			v.ID = mir.ValueID(len(fn.Values))
			v.Function = fn
			fn.Values = append(fn.Values, v)
			return v.ID
		}
		addInst := func(inst *mir.Inst) mir.ValueID {
			inst.Block = blk
			id := addVal(&mir.Value{Kind: mir.ValInstr, Type: inst.Type, Def: inst})
			inst.ID = id
			blk.Instructions = append(blk.Instructions, inst)
			return id
		}

		outerValID := addVal(&mir.Value{
			Kind:   mir.ValGlobal,
			Type:   types.NewPointer(outerMapType),
			Global: outerGlobal,
		})
		keyID := addVal(&mir.Value{Kind: mir.ValConst, Type: types.Typ[types.Uint32]})
		nilInnerID := addVal(&mir.Value{Kind: mir.ValConst, Type: innerMapType})

		lookupID := addInst(&mir.Inst{
			Operation: mir.OpLookup,
			Type:      innerMapType,
			Args:      []mir.ValueID{outerValID, keyID},
		})
		lookupInst := fn.Value(lookupID).Def

		// Seed a phi mixing the outer lookup with a nil branch so resourceGlobalFromValueIR
		// alone returns nil and outerMapLookupOriginIR must resolve the diamond.
		cur := addInst(&mir.Inst{
			Operation: mir.OpPhi,
			Type:      innerMapType,
			Args:      []mir.ValueID{lookupID, nilInnerID},
		})

		// Build a 40-level diamond (2^40 distinct paths without memoization).
		const depth = 40
		for range depth {
			left := addInst(&mir.Inst{
				Operation: mir.OpChangeType,
				Type:      innerMapType,
				Args:      []mir.ValueID{cur},
			})
			right := addInst(&mir.Inst{
				Operation: mir.OpConvert,
				Type:      innerMapType,
				Args:      []mir.ValueID{cur},
			})
			cur = addInst(&mir.Inst{
				Operation: mir.OpPhi,
				Type:      innerMapType,
				Args:      []mir.ValueID{left, right},
			})
		}

		if conflict {
			otherValID := addVal(&mir.Value{
				Kind:   mir.ValGlobal,
				Type:   types.NewPointer(outerMapType),
				Global: otherGlobal,
			})
			otherLookupID := addInst(&mir.Inst{
				Operation: mir.OpLookup,
				Type:      innerMapType,
				Args:      []mir.ValueID{otherValID, keyID},
			})
			cur = addInst(&mir.Inst{
				Operation: mir.OpPhi,
				Type:      innerMapType,
				Args:      []mir.ValueID{cur, otherLookupID},
			})
		}
		return fn, cur, lookupInst
	}

	t.Run("reconverging_diamond_preserves_origin_and_o1_lookup", func(t *testing.T) {
		fn, tipID, wantLookup := buildDiamondFn(false)
		mod := &mir.Module{
			Entry:     fn,
			Functions: []*mir.Func{fn},
			Globals:   []*mir.Global{outerGlobal},
		}
		plan, err := PlanResourcesIR(mod, nil, "ruraq.dev")
		if err != nil {
			t.Fatalf("PlanResourcesIR: %v", err)
		}
		if !plan.HasOuterMaps {
			t.Fatalf("plan.HasOuterMaps = false, want true")
		}
		if got := PersistentGlobalForValueIR(plan, fn, tipID); got != outerGlobal {
			t.Fatalf("PersistentGlobalForValueIR(tip) = %v, want %v", got, outerGlobal)
		}

		// Verify outerMapLookupOriginIR memoizes and returns exact (global, lookup).
		planner := &persistentPlanner{
			persistentResourcePlan: plan,
			outerOrigins:           make(map[*ValueIR]outerOriginResult),
			visitingOrig:           make(map[*ValueIR]bool),
		}
		gotGlobal, gotLookup := planner.outerMapLookupOriginIR(fn, tipID)
		if gotGlobal != outerGlobal || gotLookup != wantLookup {
			t.Fatalf("outerMapLookupOriginIR(tip) = (%v, %v), want (%v, %v)", gotGlobal, gotLookup, outerGlobal, wantLookup)
		}

		// PersistentGlobalForValueIR must be O(1) with zero allocations post-planning.
		allocs := testing.AllocsPerRun(100, func() {
			if g := PersistentGlobalForValueIR(plan, fn, tipID); g != outerGlobal {
				t.Fatalf("unexpected global %v", g)
			}
		})
		if allocs != 0 {
			t.Fatalf("PersistentGlobalForValueIR allocs = %v, want 0", allocs)
		}
	})

	t.Run("conflicting_outer_origins_return_nil", func(t *testing.T) {
		fn, tipID, _ := buildDiamondFn(true)
		mod := &mir.Module{
			Entry:     fn,
			Functions: []*mir.Func{fn},
			Globals:   []*mir.Global{outerGlobal, otherGlobal},
		}
		plan, err := PlanResourcesIR(mod, nil, "ruraq.dev")
		if err != nil {
			t.Fatalf("PlanResourcesIR: %v", err)
		}
		if got := PersistentGlobalForValueIR(plan, fn, tipID); got != nil {
			t.Fatalf("PersistentGlobalForValueIR(conflict) = %v, want nil", got)
		}
	})
}

func TestMemoizedValueDAGDiamondReconvergence(t *testing.T) {
	const depth = 40

	newTestFunc := func(name string) (*mir.Func, *mir.Block, func(*mir.Value) mir.ValueID, func(*mir.Inst) mir.ValueID) {
		fn := &mir.Func{Name: name, PkgPath: "example.com/app", Values: []*mir.Value{nil}}
		blk := &mir.Block{Function: fn, Index: 0}
		fn.Blocks = []*mir.Block{blk}
		addVal := func(v *mir.Value) mir.ValueID {
			v.ID = mir.ValueID(len(fn.Values))
			v.Function = fn
			fn.Values = append(fn.Values, v)
			return v.ID
		}
		addInst := func(inst *mir.Inst) mir.ValueID {
			inst.Block = blk
			id := addVal(&mir.Value{Kind: mir.ValInstr, Type: inst.Type, Def: inst})
			inst.ID = id
			blk.Instructions = append(blk.Instructions, inst)
			return id
		}
		return fn, blk, addVal, addInst
	}

	buildPhiDiamond := func(blk *mir.Block, addInst func(*mir.Inst) mir.ValueID, root mir.ValueID, typ types.Type) mir.ValueID {
		cur := root
		for range depth {
			left := addInst(&mir.Inst{Operation: mir.OpChangeType, Type: typ, Args: []mir.ValueID{cur}})
			right := addInst(&mir.Inst{Operation: mir.OpConvert, Type: typ, Args: []mir.ValueID{cur}})
			cur = addInst(&mir.Inst{
				Operation: mir.OpPhi,
				Type:      typ,
				Args:      []mir.ValueID{left, right},
				PhiEdges: []mir.PhiEdge{
					{Pred: blk, Value: left},
					{Pred: blk, Value: right},
				},
			})
		}
		return cur
	}

	t.Run("validMapRedirectFallbackIR", func(t *testing.T) {
		fn, blk, addVal, addInst := newTestFunc("RedirectFallbackDiamond")
		passConst := addVal(&mir.Value{Kind: mir.ValConst, Type: types.Typ[types.Int64], Const: constant.MakeInt64(verdictPass)})
		tip := buildPhiDiamond(blk, addInst, passConst, types.Typ[types.Int64])
		if !validMapRedirectFallbackIR(fn, tip) {
			t.Fatalf("validMapRedirectFallbackIR(pass diamond) = false, want true")
		}
		badConst := addVal(&mir.Value{Kind: mir.ValConst, Type: types.Typ[types.Int64], Const: constant.MakeInt64(verdictRedirect)})
		badTip := addInst(&mir.Inst{
			Operation: mir.OpPhi,
			Type:      types.Typ[types.Int64],
			Args:      []mir.ValueID{tip, badConst},
		})
		if validMapRedirectFallbackIR(fn, badTip) {
			t.Fatalf("validMapRedirectFallbackIR(redirect fallback) = true, want false")
		}
	})

	t.Run("staticallyNilResourceKeyIR", func(t *testing.T) {
		ptrType := types.NewPointer(types.Typ[types.Uint64])
		fn, blk, addVal, addInst := newTestFunc("NilKeyDiamond")
		nilVal := addVal(&mir.Value{Kind: mir.ValConst, Type: ptrType})
		tip := buildPhiDiamond(blk, addInst, nilVal, ptrType)
		if !staticallyNilResourceKeyIR(fn, tip, nil) {
			t.Fatalf("staticallyNilResourceKeyIR(nil diamond) = false, want true")
		}
		alloc := addInst(&mir.Inst{Operation: mir.OpAlloc, Type: ptrType})
		mixed := addInst(&mir.Inst{Operation: mir.OpPhi, Type: ptrType, Args: []mir.ValueID{tip, alloc}})
		if staticallyNilResourceKeyIR(fn, mixed, nil) {
			t.Fatalf("staticallyNilResourceKeyIR(mixed diamond) = true, want false")
		}
	})

	t.Run("isLocalStackValuePointerIR", func(t *testing.T) {
		ptrType := types.NewPointer(types.Typ[types.Uint64])
		fn, blk, _, addInst := newTestFunc("StackPtrDiamond")
		alloc := addInst(&mir.Inst{Operation: mir.OpAlloc, Type: ptrType})
		tip := buildPhiDiamond(blk, addInst, alloc, ptrType)
		if !isLocalStackValuePointerIR(fn, tip, nil) {
			t.Fatalf("isLocalStackValuePointerIR(alloc diamond) = false, want true")
		}
	})

	t.Run("affineUpperBoundIR", func(t *testing.T) {
		fn, _, addVal, addInst := newTestFunc("AffineBoundDiamond")
		cur := addVal(&mir.Value{Kind: mir.ValConst, Type: types.Typ[types.Int], Const: constant.MakeInt64(64)})
		for range depth {
			// SUB evaluates both left and right operands while keeping the upper bound at 64.
			cur = addInst(&mir.Inst{
				Operation: mir.OpBinOp,
				Token:     token.SUB,
				Type:      types.Typ[types.Int],
				Args:      []mir.ValueID{cur, cur},
			})
		}
		got, ok := affineUpperBoundIR(fn, cur, nil)
		if !ok || got != 64 {
			t.Fatalf("affineUpperBoundIR(diamond) = (%d, %v), want (64, true)", got, ok)
		}
	})

	t.Run("constantFlowBoolIR", func(t *testing.T) {
		fn, _, addVal, addInst := newTestFunc("ConstBoolDiamond")
		cur := addVal(&mir.Value{Kind: mir.ValConst, Type: types.Typ[types.Bool], Const: constant.MakeBool(true)})
		for range depth {
			// true && true evaluates both left and right arms on every layer.
			cur = addInst(&mir.Inst{
				Operation: mir.OpBinOp,
				Token:     token.LAND,
				Type:      types.Typ[types.Bool],
				Args:      []mir.ValueID{cur, cur},
			})
		}
		got, ok := constantFlowBoolIR(fn, cur)
		if !ok || !got {
			t.Fatalf("constantFlowBoolIR(diamond) = (%v, %v), want (true, true)", got, ok)
		}
	})

	t.Run("regionResolverReference", func(t *testing.T) {
		ptrType := types.NewPointer(types.Typ[types.Uint64])
		fn, blk, _, addInst := newTestFunc("RegionDiamond")
		alloc := addInst(&mir.Inst{Operation: mir.OpAlloc, Type: ptrType})
		tip := buildPhiDiamond(blk, addInst, alloc, ptrType)
		resolver := mir.RegionResolver{Sizes: types.SizesFor("gc", "amd64")}
		ref := resolver.Reference(fn, tip)
		if ref.Unknown || len(ref.Regions) != 1 || ref.Regions[0].Kind != mir.RegionStack || ref.Regions[0].OwnerID != alloc {
			t.Fatalf("Reference(diamond) = %+v, want single RegionStack owned by %v", ref, alloc)
		}
	})

	t.Run("dynamicObjectOrigin", func(t *testing.T) {
		ptrType := types.NewPointer(types.Typ[types.Uint64])
		fn, blk, _, addInst := newTestFunc("DynObjDiamond")
		allocID := addInst(&mir.Inst{Operation: mir.OpCall, Type: ptrType})
		allocInst := fn.Value(allocID).Def
		plan := &objectOwnershipFunctionPlan{
			CallsIR: map[*mir.Inst]dynamicObjectCall{
				allocInst: {Kind: dynamicObjectAllocate},
			},
		}
		tip := buildPhiDiamond(blk, addInst, allocID, ptrType)
		if got := dynamicObjectOrigin(fn, tip, plan); got != allocInst {
			t.Fatalf("dynamicObjectOrigin(diamond) = %v, want %v", got, allocInst)
		}
	})

	t.Run("reachingVerdictsIR", func(t *testing.T) {
		fn, blk, addVal, addInst := newTestFunc("ReachingVerdictsDiamond")
		cur := addVal(&mir.Value{Kind: mir.ValConst, Type: types.Typ[types.Int64], Const: constant.MakeInt64(verdictPass)})
		for range depth {
			cur = addInst(&mir.Inst{
				Operation: mir.OpPhi,
				Type:      types.Typ[types.Int64],
				Args:      []mir.ValueID{cur, cur},
				PhiEdges: []mir.PhiEdge{
					{Pred: blk, Value: cur},
					{Pred: blk, Value: cur},
				},
			})
		}
		got, ok := reachingVerdictsIR(fn, cur, nil, "ruraq.dev", nil)
		if !ok || len(got) != 1 || !got[verdictPass] {
			t.Fatalf("reachingVerdictsIR(diamond) = (%v, %v), want ({%d: true}, true)", got, ok, verdictPass)
		}
	})
}

func TestCloneFlowStateIRPresizeAndNilMapSafety(t *testing.T) {
	fn := &mir.Func{Name: "FlowClone", PkgPath: "example.com/app", Values: []*mir.Value{nil}}
	blk := &mir.Block{Function: fn, Index: 0}
	fn.Blocks = []*mir.Block{blk}

	v1ID := mir.ValueID(len(fn.Values))
	v1 := &mir.Value{ID: v1ID, Kind: mir.ValParam, Type: types.Typ[types.Int64], Function: fn}
	fn.Values = append(fn.Values, v1)

	v2ID := mir.ValueID(len(fn.Values))
	v2 := &mir.Value{ID: v2ID, Kind: mir.ValParam, Type: types.Typ[types.Int64], Function: fn}
	fn.Values = append(fn.Values, v2)

	cmpID := mir.ValueID(len(fn.Values))
	cmpInst := &mir.Inst{
		ID:        cmpID,
		Block:     blk,
		Operation: mir.OpBinOp,
		Token:     token.LSS,
		Type:      types.Typ[types.Bool],
		Args:      []mir.ValueID{v1ID, v2ID},
	}
	fn.Values = append(fn.Values, &mir.Value{ID: cmpID, Kind: mir.ValInstr, Type: cmpInst.Type, Def: cmpInst, Function: fn})

	empty := flowStateIR{Function: fn}
	cloned := cloneFlowStateIR(empty)
	if cloned.Ranges != nil || cloned.Orders != nil || cloned.NonZero != nil || cloned.Pointers != nil ||
		cloned.NonNil != nil || cloned.Memory != nil || cloned.NonZeroMemory != nil || cloned.InvalidMemory != nil {
		t.Fatalf("cloneFlowStateIR(empty) allocated unexpected non-nil maps: %+v", cloned)
	}
	if allocs := testing.AllocsPerRun(100, func() { _ = cloneFlowStateIR(empty) }); allocs != 0 {
		t.Fatalf("cloneFlowStateIR(empty) allocs = %v, want 0", allocs)
	}

	// snapshotFlowStateIR must leave all nil maps nil and share without allocating.
	snap := snapshotFlowStateIR(&empty)
	if snap.Ranges != nil || snap.Orders != nil || snap.NonZero != nil || snap.Pointers != nil ||
		snap.NonNil != nil || snap.Memory != nil || snap.NonZeroMemory != nil || snap.InvalidMemory != nil {
		t.Fatalf("snapshotFlowStateIR(empty) allocated unexpected non-nil maps: %+v", snap)
	}
	if snap.Shared != mir.FlowShareAll || empty.Shared != mir.FlowShareAll {
		t.Fatalf("snapshotFlowStateIR(empty) shared bits = (snap:%#x, empty:%#x), want (%#x, %#x)",
			snap.Shared, empty.Shared, mir.FlowShareAll, mir.FlowShareAll)
	}
	if allocs := testing.AllocsPerRun(100, func() { _ = snapshotFlowStateIR(&empty) }); allocs != 0 {
		t.Fatalf("snapshotFlowStateIR(empty) allocs = %v, want 0", allocs)
	}

	// Mutating a cloned nil-map state via every flow mutator must lazily initialize without panicking.
	setRangeIR(&cloned, v1, mir.IntRange(1, 10))
	recordComparisonOrderIR(&cloned, fn, cmpID, true)
	refineConditionIR(&cloned, cmpID, true)
	setFlowNonZeroIR(&cloned, v1ID)
	setFlowPointerIR(&cloned, v1ID, pointerFactIR{Kind: pointerStack, Allocation: v1ID, Offset: exactRange(0), Extent: 8, AllocationExtent: 8})
	setFlowNonNilIR(&cloned, v1ID)
	loc := memoryLocationIR{Allocation: v1ID, Offset: 0, Size: 8, Typ: types.Typ[types.Int64]}
	setFlowMemoryIR(&cloned, loc, exactRange(7))
	setFlowNonZeroMemoryIR(&cloned, loc)
	invalidatePointerMemoryIR(&cloned, pointerFactIR{Kind: pointerStack, Allocation: v1ID})

	// Joining and widening an empty (all-nil) left state with a populated right state must not panic.
	joined := joinFlowStatesIR(empty, cloned, false)
	if !joined.InvalidMemory[v1ID] {
		t.Fatalf("joinFlowStatesIR(empty, populated) lost InvalidMemory fact")
	}
	widened := widenFlowStateIR(empty, cloned)
	if !widened.InvalidMemory[v1ID] {
		t.Fatalf("widenFlowStateIR(empty, populated) lost InvalidMemory fact")
	}
	if !equalFlowStateIR(cloned, cloneFlowStateIR(cloned)) {
		t.Fatalf("equalFlowStateIR(cloned, cloneFlowStateIR(cloned)) = false, want true")
	}
}

func TestFlowStateCOWSnapshotInvariance(t *testing.T) {
	fn := &mir.Func{Name: "FlowCOW", PkgPath: "example.com/app", Values: []*mir.Value{nil}}
	blk := &mir.Block{Function: fn, Index: 0}
	fn.Blocks = []*mir.Block{blk}

	addParam := func(typ types.Type) *mir.Value {
		id := mir.ValueID(len(fn.Values))
		val := &mir.Value{ID: id, Kind: mir.ValParam, Type: typ, Function: fn}
		fn.Values = append(fn.Values, val)
		return val
	}

	v1 := addParam(types.Typ[types.Int64])
	v2 := addParam(types.Typ[types.Int64])
	v3 := addParam(types.Typ[types.Int64])

	ptrFact1 := pointerFactIR{Kind: pointerStack, Allocation: v1.ID, Offset: exactRange(0), Extent: 8, AllocationExtent: 16}
	ptrFact2 := pointerFactIR{Kind: pointerStack, Allocation: v2.ID, Offset: exactRange(8), Extent: 8, AllocationExtent: 16}
	loc1 := memoryLocationIR{Allocation: v1.ID, Offset: 0, Size: 8, Typ: types.Typ[types.Int64]}
	loc2 := memoryLocationIR{Allocation: v2.ID, Offset: 8, Size: 8, Typ: types.Typ[types.Int64]}
	ord1 := valueOrderIR{Left: v1.ID, Right: v2.ID}
	ord2 := valueOrderIR{Left: v2.ID, Right: v3.ID}

	state := flowStateIR{Function: fn}
	setRangeIR(&state, v1, mir.IntRange(1, 10))
	setFlowOrderIR(&state, ord1)
	setFlowNonZeroIR(&state, v1.ID)
	setFlowPointerIR(&state, v1.ID, ptrFact1)
	setFlowNonNilIR(&state, v1.ID)
	setFlowMemoryIR(&state, loc1, exactRange(42))
	setFlowNonZeroMemoryIR(&state, loc1)
	setFlowInvalidMemoryIR(&state, v1.ID)

	// snapshotFlowStateIR on a populated state must allocate zero heap objects.
	if allocs := testing.AllocsPerRun(100, func() { _ = snapshotFlowStateIR(&state) }); allocs != 0 {
		t.Fatalf("snapshotFlowStateIR(populated) allocs = %v, want 0", allocs)
	}

	snap := snapshotFlowStateIR(&state)
	expected := cloneFlowStateIR(state)

	// Mutate (overwrite + insert) every one of the 8 maps on state after snapshot.
	setRangeIR(&state, v1, mir.IntRange(5, 20))
	setRangeIR(&state, v2, mir.IntRange(0, 3))
	setFlowOrderIR(&state, ord2)
	setFlowNonZeroIR(&state, v2.ID)
	setFlowPointerIR(&state, v1.ID, ptrFact2)
	setFlowPointerIR(&state, v2.ID, ptrFact2)
	setFlowNonNilIR(&state, v2.ID)
	setFlowMemoryIR(&state, loc1, exactRange(99))
	setFlowMemoryIR(&state, loc2, exactRange(100))
	setFlowNonZeroMemoryIR(&state, loc2)
	setFlowInvalidMemoryIR(&state, v2.ID)

	if !equalFlowStateIR(snap, expected) {
		t.Fatalf("mutating state after snapshotFlowStateIR altered snapshot")
	}

	// Take a second snapshot and delete from every one of the 8 maps on state.
	snap2 := snapshotFlowStateIR(&state)
	expected2 := cloneFlowStateIR(state)

	deleteFlowRangeIR(&state, v1.ID)
	deleteFlowOrderIR(&state, ord1)
	deleteFlowNonZeroIR(&state, v1.ID)
	deleteFlowPointerIR(&state, v1.ID)
	deleteFlowNonNilIR(&state, v1.ID)
	deleteFlowMemoryIR(&state, loc1)
	deleteFlowNonZeroMemoryIR(&state, loc1)
	deleteFlowInvalidMemoryIR(&state, v1.ID)

	if !equalFlowStateIR(snap2, expected2) {
		t.Fatalf("deleting from state after snapshotFlowStateIR altered snapshot")
	}
	if _, ok := state.Ranges[v1.ID]; ok {
		t.Fatalf("deleteFlowRangeIR did not remove v1 from live state")
	}
	if _, ok := snap2.Ranges[v1.ID]; !ok {
		t.Fatalf("deleteFlowRangeIR removed v1 from snapshot")
	}

	// RecordBeforePointerFactIR on one instruction must not alter a sibling
	// instruction whose StateBeforeIR snapshot shares the same backing maps.
	inst1 := &mir.Inst{ID: 100, Block: blk, Operation: mir.OpUnOp, Token: token.MUL}
	inst2 := &mir.Inst{ID: 101, Block: blk, Operation: mir.OpUnOp, Token: token.MUL}
	shared := cloneFlowStateIR(expected)
	analysis := &mir.FunctionAnalysis{
		IrFunction: fn,
		StateBeforeIR: map[*mir.Inst]mir.FlowStateIR{
			inst1: snapshotFlowStateIR(&shared),
			inst2: snapshotFlowStateIR(&shared),
		},
	}
	analysis.RecordBeforePointerFactIR(inst1, v3.ID, ptrFact2, true)

	if got, ok := analysis.StateBeforeIR[inst1].Pointers[v3.ID]; !ok || !equalPointerFactIR(got, ptrFact2) {
		t.Fatalf("RecordBeforePointerFactIR did not record pointer fact on target instruction")
	}
	if !analysis.StateBeforeIR[inst1].NonNil[v3.ID] {
		t.Fatalf("RecordBeforePointerFactIR did not record NonNil fact on target instruction")
	}
	if _, leaked := analysis.StateBeforeIR[inst2].Pointers[v3.ID]; leaked {
		t.Fatalf("RecordBeforePointerFactIR leaked pointer fact into sibling instruction snapshot")
	}
	if analysis.StateBeforeIR[inst2].NonNil[v3.ID] {
		t.Fatalf("RecordBeforePointerFactIR leaked NonNil fact into sibling instruction snapshot")
	}
}

func TestFlowAnalysis4000InstructionsPerformance(t *testing.T) {
	const numInsns = 4000

	fn := &mir.Func{Name: "LargeFlow4000", PkgPath: "example.com/app", Values: []*mir.Value{nil}}
	blk := &mir.Block{Function: fn, Index: 0}
	fn.Blocks = []*mir.Block{blk}

	addConstInt64 := func(v int64) mir.ValueID {
		id := mir.ValueID(len(fn.Values))
		fn.Values = append(fn.Values, &mir.Value{
			ID:       id,
			Kind:     mir.ValConst,
			Type:     types.Typ[types.Int64],
			Const:    constant.MakeInt64(v),
			Function: fn,
		})
		return id
	}

	paramID := mir.ValueID(len(fn.Values))
	fn.Values = append(fn.Values, &mir.Value{
		ID:       paramID,
		Kind:     mir.ValParam,
		Type:     types.Typ[types.Int64],
		Function: fn,
	})
	fn.Params = []mir.ValueID{paramID}

	maskConst := addConstInt64(0xff)
	oneConst := addConstInt64(1)

	// Instruction 0: stack allocation for pointer/memory facts.
	allocID := mir.ValueID(len(fn.Values))
	allocInst := &mir.Inst{
		ID:        allocID,
		Block:     blk,
		Operation: mir.OpAlloc,
		Type:      types.NewPointer(types.Typ[types.Int64]),
	}
	fn.Values = append(fn.Values, &mir.Value{ID: allocID, Kind: mir.ValInstr, Type: allocInst.Type, Def: allocInst, Function: fn})
	blk.Instructions = append(blk.Instructions, allocInst)

	// Instruction 1: bounded mask value (param & 0xff -> [0, 255]).
	maskedID := mir.ValueID(len(fn.Values))
	maskedInst := &mir.Inst{
		ID:        maskedID,
		Block:     blk,
		Operation: mir.OpBinOp,
		Token:     token.AND,
		Type:      types.Typ[types.Int64],
		Args:      []mir.ValueID{paramID, maskConst},
	}
	fn.Values = append(fn.Values, &mir.Value{ID: maskedID, Kind: mir.ValInstr, Type: maskedInst.Type, Def: maskedInst, Function: fn})
	blk.Instructions = append(blk.Instructions, maskedInst)

	// Instruction 2: store bounded value to stack allocation.
	storeInst := &mir.Inst{
		ID:        mir.NoValue,
		Block:     blk,
		Operation: mir.OpStore,
		Args:      []mir.ValueID{allocID, maskedID},
	}
	blk.Instructions = append(blk.Instructions, storeInst)

	// Remaining instructions: realistic straight-line mix of unbounded arithmetic
	// and periodic bounded/memory operations totaling 4,000 instructions.
	prevUnbounded := paramID
	lastBoundedID := maskedID
	for len(blk.Instructions) < numInsns {
		id := mir.ValueID(len(fn.Values))
		var inst *mir.Inst
		switch len(blk.Instructions) % 16 {
		case 0:
			// Dereference stack allocation: inherits stored range [0, 255].
			inst = &mir.Inst{
				ID:        id,
				Block:     blk,
				Operation: mir.OpUnOp,
				Token:     token.MUL,
				Type:      types.Typ[types.Int64],
				Args:      []mir.ValueID{allocID},
			}
			lastBoundedID = id
		default:
			// Unbounded int64 arithmetic: range stays fullRange so Ranges map is
			// not mutated and COW snapshot shares without cloning.
			inst = &mir.Inst{
				ID:        id,
				Block:     blk,
				Operation: mir.OpBinOp,
				Token:     token.ADD,
				Type:      types.Typ[types.Int64],
				Args:      []mir.ValueID{prevUnbounded, oneConst},
			}
			prevUnbounded = id
		}
		fn.Values = append(fn.Values, &mir.Value{ID: id, Kind: mir.ValInstr, Type: inst.Type, Def: inst, Function: fn})
		blk.Instructions = append(blk.Instructions, inst)
	}

	sizes := types.SizesFor("gc", "amd64")
	start := time.Now()
	analysis, err := newFunctionAnalysisIR(fn, "example.com/app", sizes, nil, nil, nil, nil, nil, nil)
	elapsed := time.Since(start)
	if err != nil {
		t.Fatalf("newFunctionAnalysisIR(4000 insns) error = %v", err)
	}
	t.Logf("newFunctionAnalysisIR(4000 insns) elapsed = %v", elapsed)
	if elapsed >= time.Second {
		t.Fatalf("newFunctionAnalysisIR(4000 insns) took %v, want < 1s", elapsed)
	}
	if len(analysis.StateBeforeIR) != numInsns {
		t.Fatalf("len(StateBeforeIR) = %d, want %d", len(analysis.StateBeforeIR), numInsns)
	}

	// Verify exact range and pointer facts at early, middle, and final instructions.
	lastInst := blk.Instructions[numInsns-1]
	maskedRange := analysis.RangeBeforeIR(lastInst, maskedID)
	if !equalRange(maskedRange, mir.IntRange(0, 255)) {
		t.Fatalf("RangeBeforeIR(last, masked) = %s, want [0, 255]", rangeString(maskedRange))
	}
	loadedRange := analysis.RangeBeforeIR(lastInst, lastBoundedID)
	if !equalRange(loadedRange, mir.IntRange(0, 255)) {
		t.Fatalf("RangeBeforeIR(last, lastLoaded) = %s, want [0, 255]", rangeString(loadedRange))
	}
	if _, ok := analysis.PointerAtIR(fn.Value(allocID), lastInst); !ok {
		t.Fatalf("PointerAtIR(alloc, last) = false, want true")
	}
	// StateBeforeIR[allocInst] must NOT contain allocID's pointer fact (allocated after).
	if _, ok := analysis.PointerAtIR(fn.Value(allocID), allocInst); ok {
		t.Fatalf("PointerAtIR(alloc, allocInst) = true, want false (COW leaked future write)")
	}
}

func TestDecomposeMIRSROAStructAndArray(t *testing.T) {
	int64T := types.Typ[types.Int64]
	boolT := types.Typ[types.Bool]
	pairT := types.NewStruct([]*types.Var{
		types.NewField(token.NoPos, nil, "a", int64T, false),
		types.NewField(token.NoPos, nil, "b", int64T, false),
	}, nil)

	// Multi-block diamond CFG with local struct OpAlloc promoted to SSA + OpPhi.
	fn := &mir.Func{Name: "sroaStruct", Values: []*mir.Value{{ID: mir.NoValue}}}
	entry := &mir.Block{Index: 0, Function: fn}
	thenBlk := &mir.Block{Index: 1, Function: fn}
	elseBlk := &mir.Block{Index: 2, Function: fn}
	joinBlk := &mir.Block{Index: 3, Function: fn}
	fn.Blocks = []*mir.Block{entry, thenBlk, elseBlk, joinBlk}
	entry.Successors = []*mir.Block{thenBlk, elseBlk}
	thenBlk.Predecessors = []*mir.Block{entry}
	thenBlk.Successors = []*mir.Block{joinBlk}
	elseBlk.Predecessors = []*mir.Block{entry}
	elseBlk.Successors = []*mir.Block{joinBlk}
	joinBlk.Predecessors = []*mir.Block{thenBlk, elseBlk}

	condID := mir.ValueID(len(fn.Values))
	fn.Values = append(fn.Values, &mir.Value{ID: condID, Kind: mir.ValParam, Type: boolT, Function: fn})
	fn.Params = []mir.ValueID{condID}

	c10 := fn.NewConst(constant.MakeInt64(10), int64T)
	c20 := fn.NewConst(constant.MakeInt64(20), int64T)
	c30 := fn.NewConst(constant.MakeInt64(30), int64T)
	c40 := fn.NewConst(constant.MakeInt64(40), int64T)

	addInst := func(blk *mir.Block, inst *mir.Inst) mir.ValueID {
		inst.Block = blk
		if inst.Type != nil {
			inst.ID = mir.ValueID(len(fn.Values))
			fn.Values = append(fn.Values, &mir.Value{ID: inst.ID, Kind: mir.ValInstr, Type: inst.Type, Function: fn, Def: inst})
		}
		blk.Instructions = append(blk.Instructions, inst)
		return inst.ID
	}

	allocID := addInst(entry, &mir.Inst{Operation: mir.OpAlloc, Type: types.NewPointer(pairT)})
	addInst(entry, &mir.Inst{Operation: mir.OpIf, Args: []mir.ValueID{condID}, Targets: []*mir.Block{thenBlk, elseBlk}})

	faThen := addInst(thenBlk, &mir.Inst{Operation: mir.OpFieldAddr, FieldIdx: 0, Args: []mir.ValueID{allocID}, Type: types.NewPointer(int64T)})
	addInst(thenBlk, &mir.Inst{Operation: mir.OpStore, Args: []mir.ValueID{faThen, c10}})
	fbThen := addInst(thenBlk, &mir.Inst{Operation: mir.OpFieldAddr, FieldIdx: 1, Args: []mir.ValueID{allocID}, Type: types.NewPointer(int64T)})
	addInst(thenBlk, &mir.Inst{Operation: mir.OpStore, Args: []mir.ValueID{fbThen, c20}})
	addInst(thenBlk, &mir.Inst{Operation: mir.OpJump, Targets: []*mir.Block{joinBlk}})

	faElse := addInst(elseBlk, &mir.Inst{Operation: mir.OpFieldAddr, FieldIdx: 0, Args: []mir.ValueID{allocID}, Type: types.NewPointer(int64T)})
	addInst(elseBlk, &mir.Inst{Operation: mir.OpStore, Args: []mir.ValueID{faElse, c30}})
	fbElse := addInst(elseBlk, &mir.Inst{Operation: mir.OpFieldAddr, FieldIdx: 1, Args: []mir.ValueID{allocID}, Type: types.NewPointer(int64T)})
	addInst(elseBlk, &mir.Inst{Operation: mir.OpStore, Args: []mir.ValueID{fbElse, c40}})
	addInst(elseBlk, &mir.Inst{Operation: mir.OpJump, Targets: []*mir.Block{joinBlk}})

	faJoin := addInst(joinBlk, &mir.Inst{Operation: mir.OpFieldAddr, FieldIdx: 0, Args: []mir.ValueID{allocID}, Type: types.NewPointer(int64T)})
	ldA := addInst(joinBlk, &mir.Inst{Operation: mir.OpUnOp, Token: token.MUL, Args: []mir.ValueID{faJoin}, Type: int64T})
	fbJoin := addInst(joinBlk, &mir.Inst{Operation: mir.OpFieldAddr, FieldIdx: 1, Args: []mir.ValueID{allocID}, Type: types.NewPointer(int64T)})
	ldB := addInst(joinBlk, &mir.Inst{Operation: mir.OpUnOp, Token: token.MUL, Args: []mir.ValueID{fbJoin}, Type: int64T})
	sumID := addInst(joinBlk, &mir.Inst{Operation: mir.OpBinOp, Token: token.ADD, Args: []mir.ValueID{ldA, ldB}, Type: int64T})
	addInst(joinBlk, &mir.Inst{Operation: mir.OpReturn, Args: []mir.ValueID{sumID}})

	if n := DecomposeMIR(fn); n == 0 {
		t.Fatalf("DecomposeMIR(sroaStruct) = 0, want > 0")
	}
	phiCount := 0
	for _, blk := range fn.Blocks {
		for _, inst := range blk.Instructions {
			switch inst.Operation {
			case mir.OpAlloc, mir.OpFieldAddr, mir.OpStore:
				t.Fatalf("unexpected remaining %v after DecomposeMIR", inst.Operation)
			case mir.OpPhi:
				phiCount++
			}
		}
	}
	if phiCount != 2 {
		t.Fatalf("phiCount = %d, want 2 (one per struct field)", phiCount)
	}

	// Small array [2]int64 with constant indices promoted, plus decomposeBuiltin len("hello") -> 5.
	arrT := types.NewArray(int64T, 2)
	fn2 := &mir.Func{Name: "sroaArray", Values: []*mir.Value{{ID: mir.NoValue}}}
	b0 := &mir.Block{Index: 0, Function: fn2}
	fn2.Blocks = []*mir.Block{b0}
	add2 := func(inst *mir.Inst) mir.ValueID {
		inst.Block = b0
		if inst.Type != nil {
			inst.ID = mir.ValueID(len(fn2.Values))
			fn2.Values = append(fn2.Values, &mir.Value{ID: inst.ID, Kind: mir.ValInstr, Type: inst.Type, Function: fn2, Def: inst})
		}
		b0.Instructions = append(b0.Instructions, inst)
		return inst.ID
	}
	i0 := fn2.NewConst(constant.MakeInt64(0), int64T)
	i1 := fn2.NewConst(constant.MakeInt64(1), int64T)
	v7 := fn2.NewConst(constant.MakeInt64(7), int64T)
	helloC := fn2.NewConst(constant.MakeString("hello"), types.Typ[types.String])

	arrAlloc := add2(&mir.Inst{Operation: mir.OpAlloc, Type: types.NewPointer(arrT)})
	idx0 := add2(&mir.Inst{Operation: mir.OpIndexAddr, Args: []mir.ValueID{arrAlloc, i0}, Type: types.NewPointer(int64T)})
	add2(&mir.Inst{Operation: mir.OpStore, Args: []mir.ValueID{idx0, v7}})
	idx1 := add2(&mir.Inst{Operation: mir.OpIndexAddr, Args: []mir.ValueID{arrAlloc, i1}, Type: types.NewPointer(int64T)})
	ld0 := add2(&mir.Inst{Operation: mir.OpUnOp, Token: token.MUL, Args: []mir.ValueID{idx0}, Type: int64T})
	ld1 := add2(&mir.Inst{Operation: mir.OpUnOp, Token: token.MUL, Args: []mir.ValueID{idx1}, Type: int64T})
	lenHello := add2(&mir.Inst{Operation: mir.OpCall, Type: int64T, Call: &mir.CallCommon{Builtin: "len", Args: []mir.ValueID{helloC}}})
	addA := add2(&mir.Inst{Operation: mir.OpBinOp, Token: token.ADD, Args: []mir.ValueID{ld0, ld1}, Type: int64T})
	addB := add2(&mir.Inst{Operation: mir.OpBinOp, Token: token.ADD, Args: []mir.ValueID{addA, lenHello}, Type: int64T})
	retInst := &mir.Inst{Operation: mir.OpReturn, Args: []mir.ValueID{addB}}
	add2(retInst)

	if n := DecomposeMIR(fn2); n == 0 {
		t.Fatalf("DecomposeMIR(sroaArray) = 0, want > 0")
	}
	for _, inst := range b0.Instructions {
		if inst.Operation == mir.OpAlloc || inst.Operation == mir.OpIndexAddr || inst.Operation == mir.OpStore || inst.Operation == mir.OpCall {
			t.Fatalf("unexpected remaining %v after DecomposeMIR(sroaArray)", inst.Operation)
		}
	}
	addBInst := fn2.Value(addB).Def
	if c, ok := constantInt64IR(fn2, addBInst.Args[1]); !ok || c != 5 {
		t.Fatalf("len(hello) folded to (%d, %v), want (5, true)", c, ok)
	}
}

func TestInlineStackBudgetRespectsTargetMaxStackBytes(t *testing.T) {
	sizes := types.SizesFor("gc", "amd64")
	arrT := types.NewArray(types.Typ[types.Byte], 240)
	makeFn := func(name string) *mir.Func {
		fn := &mir.Func{Name: name, PkgPath: "example.com/p", Values: []*mir.Value{{ID: mir.NoValue}}}
		blk := &mir.Block{Index: 0, Function: fn}
		fn.Blocks = []*mir.Block{blk}
		allocID := mir.ValueID(len(fn.Values))
		inst := &mir.Inst{ID: allocID, Block: blk, Operation: mir.OpAlloc, Type: types.NewPointer(arrT)}
		fn.Values = append(fn.Values, &mir.Value{ID: allocID, Kind: mir.ValInstr, Type: inst.Type, Function: fn, Def: inst})
		blk.Instructions = []*mir.Inst{inst, {Block: blk, Operation: mir.OpReturn}}
		return fn
	}
	caller := makeFn("caller")
	callee := makeFn("callee")
	mod := &mir.Module{Entry: caller, Functions: []*mir.Func{caller, callee}}
	call := &mir.Inst{Operation: mir.OpCall, Call: &mir.CallCommon{StaticCallee: callee}}

	// Combined stack is > 512 bytes, so default 512B target rejects inlining.
	if canInlineCalleeIR(mod, caller, callee, call, 1, false, sizes, InlineHooks{}) {
		t.Fatalf("canInlineCalleeIR(default 512B) = true, want false")
	}
	// Linux 7.4 extended 2048B stack target allows inlining.
	t74 := &isa.Target{MaxStackBytes: isa.MaxExtendedStackBytes}
	if !canInlineCalleeIR(mod, caller, callee, call, 1, false, sizes, InlineHooks{Target: t74}) {
		t.Fatalf("canInlineCalleeIR(2048B target) = false, want true")
	}
}

func TestPopulateFlowFactsBeforePktDominance(t *testing.T) {
	boolT := types.Typ[types.Bool]
	fn := &mir.Func{Name: "pktDom", Values: []*mir.Value{{ID: mir.NoValue}}}
	entry := &mir.Block{Index: 0, Function: fn}
	thenBlk := &mir.Block{Index: 1, Function: fn}
	innerBlk := &mir.Block{Index: 2, Function: fn}
	elseBlk := &mir.Block{Index: 3, Function: fn}
	joinBlk := &mir.Block{Index: 4, Function: fn}
	fn.Blocks = []*mir.Block{entry, thenBlk, innerBlk, elseBlk, joinBlk}
	entry.Successors = []*mir.Block{thenBlk, elseBlk}
	thenBlk.Predecessors = []*mir.Block{entry}
	thenBlk.Successors = []*mir.Block{innerBlk, joinBlk}
	innerBlk.Predecessors = []*mir.Block{thenBlk}
	innerBlk.Successors = []*mir.Block{joinBlk}
	elseBlk.Predecessors = []*mir.Block{entry}
	elseBlk.Successors = []*mir.Block{joinBlk}
	joinBlk.Predecessors = []*mir.Block{thenBlk, innerBlk, elseBlk}

	condID := mir.ValueID(len(fn.Values))
	fn.Values = append(fn.Values, &mir.Value{ID: condID, Kind: mir.ValParam, Type: boolT, Function: fn})
	fn.Params = []mir.ValueID{condID}

	br1 := &mir.Inst{Block: entry, Operation: mir.OpIf, Args: []mir.ValueID{condID}, Targets: []*mir.Block{thenBlk, elseBlk}}
	entry.Instructions = []*mir.Inst{br1}

	br2 := &mir.Inst{Block: thenBlk, Operation: mir.OpIf, Args: []mir.ValueID{condID}, Targets: []*mir.Block{innerBlk, joinBlk}}
	thenBlk.Instructions = []*mir.Inst{br2}

	innerJump := &mir.Inst{Block: innerBlk, Operation: mir.OpJump, Targets: []*mir.Block{joinBlk}}
	innerBlk.Instructions = []*mir.Inst{innerJump}

	elseJump := &mir.Inst{Block: elseBlk, Operation: mir.OpJump, Targets: []*mir.Block{joinBlk}}
	elseBlk.Instructions = []*mir.Inst{elseJump}

	joinRet := &mir.Inst{Block: joinBlk, Operation: mir.OpReturn}
	joinBlk.Instructions = []*mir.Inst{joinRet}

	plan := &mir.FunctionPlan{Function: fn, Facts: mir.NewFacts(fn)}
	analysis := &functionAnalysis{
		IrFunction: fn,
		PacketGuardsIR: map[*mir.Inst]PacketGuard{
			br1: {Root: condID, Size: 14, Success: 0},
			br2: {Root: condID, Size: 34, Success: 0},
		},
	}
	PopulateFlowFacts(plan, analysis, nil)

	if got := plan.Facts.BeforePkt[br1.Index]; got != 0 {
		t.Fatalf("BeforePkt[entry] = %d, want 0", got)
	}
	if got := plan.Facts.BeforePkt[br2.Index]; got != 14 {
		t.Fatalf("BeforePkt[thenBlk] = %d, want 14", got)
	}
	if got := plan.Facts.BeforePkt[innerJump.Index]; got != 34 {
		t.Fatalf("BeforePkt[innerBlk] = %d, want 34", got)
	}
	if got := plan.Facts.BeforePkt[elseJump.Index]; got != 0 {
		t.Fatalf("BeforePkt[elseBlk] = %d, want 0", got)
	}
	if got := plan.Facts.BeforePkt[joinRet.Index]; got != 0 {
		t.Fatalf("BeforePkt[joinBlk] = %d, want 0 (unvalidated else path joins)", got)
	}
}

func TestPopulateFlowFactsStringCopyElidable(t *testing.T) {
	byteT := types.Typ[types.Byte]
	byteSliceT := types.NewSlice(byteT)
	int64T := types.Typ[types.Int64]
	strT := types.Typ[types.String]

	buildCase := func(mutateBetween, mutateAfterUse bool) (*mir.Func, mir.ValueID) {
		fn := &mir.Func{Name: "strCopy", Values: []*mir.Value{{ID: mir.NoValue}}}
		blk := &mir.Block{Index: 0, Function: fn}
		fn.Blocks = []*mir.Block{blk}
		add := func(inst *mir.Inst) mir.ValueID {
			inst.Block = blk
			if inst.Type != nil {
				inst.ID = mir.ValueID(len(fn.Values))
				fn.Values = append(fn.Values, &mir.Value{ID: inst.ID, Kind: mir.ValInstr, Type: inst.Type, Function: fn, Def: inst})
			}
			blk.Instructions = append(blk.Instructions, inst)
			return inst.ID
		}
		c0 := fn.NewConst(constant.MakeInt64(0), int64T)
		c4 := fn.NewConst(constant.MakeInt64(4), int64T)
		cA := fn.NewConst(constant.MakeInt64('a'), byteT)
		cB := fn.NewConst(constant.MakeInt64('b'), byteT)

		buf := add(&mir.Inst{Operation: mir.OpMakeSlice, Args: []mir.ValueID{c4, c4}, Type: byteSliceT})
		idx0 := add(&mir.Inst{Operation: mir.OpIndexAddr, Args: []mir.ValueID{buf, c0}, Type: types.NewPointer(byteT)})
		add(&mir.Inst{Operation: mir.OpStore, Args: []mir.ValueID{idx0, cA}})
		strID := add(&mir.Inst{Operation: mir.OpConvert, Args: []mir.ValueID{buf}, Type: strT})
		if mutateBetween {
			add(&mir.Inst{Operation: mir.OpStore, Args: []mir.ValueID{idx0, cB}})
		}
		lenID := add(&mir.Inst{Operation: mir.OpCall, Type: int64T, Call: &mir.CallCommon{Builtin: "len", Args: []mir.ValueID{strID}}})
		if mutateAfterUse {
			add(&mir.Inst{Operation: mir.OpStore, Args: []mir.ValueID{idx0, cB}})
		}
		add(&mir.Inst{Operation: mir.OpReturn, Args: []mir.ValueID{lenID}})
		return fn, strID
	}

	run := func(mutateBetween, mutateAfterUse bool) bool {
		fn, strID := buildCase(mutateBetween, mutateAfterUse)
		plan := &mir.FunctionPlan{Function: fn, Facts: mir.NewFacts(fn)}
		// Mark buf (OpMakeSlice) as non-escaping local backing.
		bufID := fn.Blocks[0].Instructions[0].ID
		plan.Facts.NonEscaping[bufID] = true
		PopulateFlowFacts(plan, nil, nil)
		return plan.Facts.StringCopyElidable[strID]
	}

	if !run(false, false) {
		t.Fatalf("immutable []byte: StringCopyElidable = false, want true")
	}
	if run(true, false) {
		t.Fatalf("mutated []byte while string live: StringCopyElidable = true, want false")
	}
	if !run(false, true) {
		t.Fatalf("mutated []byte after last string use: StringCopyElidable = false, want true")
	}
}

func TestLinux74KsockSendtoAndWQTarget(t *testing.T) {
	spec, ok := mir.LookupOpByKfunc("bpf_ksock_sendto")
	if !ok {
		t.Fatalf("LookupOpByKfunc(bpf_ksock_sendto) = false, want true")
	}
	if spec.GoSym != "(*net.UDPConn).WriteToUDPAddrPort" ||
		spec.Lifecycle != mir.LifecycleBorrow ||
		spec.Resource != mir.ResKsock ||
		spec.Flags&mir.RequireSleepable == 0 ||
		spec.Flags&mir.OpAllowInWQ == 0 {
		t.Fatalf("unexpected bpf_ksock_sendto OpSpec: %+v", spec)
	}
	if _, ok := mir.LookupOpSpec("(*net.UDPConn).WriteToUDPAddrPort"); !ok {
		t.Fatalf("LookupOpSpec((*net.UDPConn).WriteToUDPAddrPort) = false, want true")
	}

	xdpContract := Contract{Kind: ebpf.XDP, Section: "xdp", Name: "xdp"}
	t6x := &isa.Target{HasKsockWQAndSendto: false}
	t74 := &isa.Target{HasKsockWQAndSendto: true}

	for _, sym := range []string{"bpf_ksock_connect", "bpf_ksock_send", "bpf_ksock_sendto"} {
		op, ok := lookupKernelOperationContract(sym)
		if !ok {
			t.Fatalf("lookupKernelOperationContract(%s) = false, want true", sym)
		}
		if err := ValidateKfuncExecutionForTarget(op, xdpContract, "entry", true, t74); err != nil {
			t.Fatalf("ValidateKfuncExecutionForTarget(%s, inWQ, 7.4) = %v, want nil", sym, err)
		}
		if err := ValidateKfuncExecutionForTarget(op, xdpContract, "entry", true, t6x); err == nil {
			t.Fatalf("ValidateKfuncExecutionForTarget(%s, inWQ, 6.x) = nil, want error", sym)
		}
		if err := ValidateKfuncExecutionForTarget(op, xdpContract, "entry", false, t74); err == nil {
			t.Fatalf("ValidateKfuncExecutionForTarget(%s, !inWQ, xdp, 7.4) = nil, want error", sym)
		}
	}
	// bpf_ksock_create is not marked OpAllowInWQ and must still be rejected in XDP wq callbacks.
	createOp, ok := lookupKernelOperationContract("bpf_ksock_create")
	if !ok {
		t.Fatalf("lookupKernelOperationContract(bpf_ksock_create) = false")
	}
	if err := ValidateKfuncExecutionForTarget(createOp, xdpContract, "entry", true, t74); err == nil {
		t.Fatalf("ValidateKfuncExecutionForTarget(bpf_ksock_create, inWQ, xdp, 7.4) = nil, want error")
	}
	// bpf_ksock_sendto must be rejected on 6.x even for sleepable syscall programs.
	syscallContract := Contract{Kind: ebpf.Syscall, Section: "syscall", Name: "syscall"}
	sendtoOp, _ := lookupKernelOperationContract("bpf_ksock_sendto")
	if err := ValidateKfuncExecutionForTarget(sendtoOp, syscallContract, "entry", false, t6x); err == nil {
		t.Fatalf("ValidateKfuncExecutionForTarget(bpf_ksock_sendto, syscall, 6.x) = nil, want error")
	}
}

func TestLinux74LSMReadOnlyCtxAndFreplaceGuards(t *testing.T) {
	for _, sec := range []string{"lsm/file_open", "lsm.s/file_open", "lsm_cgroup/socket_create"} {
		spec, ok := mir.LookupContractBySection(sec)
		if !ok {
			t.Fatalf("LookupContractBySection(%q) = false", sec)
		}
		if spec.Flags&mir.ContractReadOnlyCtx == 0 {
			t.Fatalf("contract %q missing ContractReadOnlyCtx flag", sec)
		}
	}
	if xdpSpec, ok := mir.LookupContractBySection("xdp"); !ok || xdpSpec.Flags&mir.ContractReadOnlyCtx != 0 {
		t.Fatalf("xdp contract should not have ContractReadOnlyCtx")
	}

	// Reject store through LSM context pointer.
	const pkgPath = "example.com/p"
	int64T := types.Typ[types.Int64]
	ctxPtrT := types.NewPointer(int64T)
	fn := &mir.Func{Name: "lsmEntry", PkgPath: pkgPath, Values: []*mir.Value{{ID: mir.NoValue}}}
	blk := &mir.Block{Index: 0, Function: fn}
	fn.Blocks = []*mir.Block{blk}
	ctxID := mir.ValueID(len(fn.Values))
	fn.Values = append(fn.Values, &mir.Value{ID: ctxID, Kind: mir.ValParam, Type: ctxPtrT, Function: fn})
	fn.Params = []mir.ValueID{ctxID}
	c0 := fn.NewConst(constant.MakeInt64(0), int64T)
	store := &mir.Inst{Block: blk, Operation: mir.OpStore, Args: []mir.ValueID{ctxID, c0}}
	ret := &mir.Inst{Block: blk, Operation: mir.OpReturn}
	blk.Instructions = []*mir.Inst{store, ret}
	mod := &mir.Module{Entry: fn, Functions: []*mir.Func{fn}}
	an := &functionAnalysis{
		IrFunction: fn,
		StateBeforeIR: map[*mir.Inst]mir.FlowStateIR{
			store: {Pointers: map[mir.ValueID]pointerFactIR{ctxID: {Kind: pointerContext}}},
		},
	}
	lsmContract := Contract{Kind: ebpf.LSM, Section: "lsm/file_open", Name: "lsm"}
	err := validateSemanticInstructionIR(mod, fn, store, nil, pkgPath, map[*mir.Func]struct{}{fn: {}}, token.NewFileSet(), lsmContract, false, false, an, nil, nil, nil, &FunctionPlan{Function: fn, Entry: true}, false, &isa.Target{})
	if err == nil || !strings.Contains(err.Error(), "LSM context is read-only") {
		t.Fatalf("LSM context store error = %v, want read-only LSM context error", err)
	}

	// freplace attach target guards.
	rejected := []struct {
		sec  string
		want string
	}{
		{"fentry.s/do_unlinkat", "sleepable"},
		{"lsm.s/file_open", "sleepable"},
		{"syscall", "sleepable"},
		{"raw_tp.w/sched_switch", "writable raw_tp"},
		{"iter/task", "iterator"},
		{"iter.s/task", "sleepable"},
	}
	for _, tc := range rejected {
		c := Contract{Kind: ebpf.Extension, Section: "freplace/" + tc.sec, AttachTo: tc.sec}
		if err := ValidateFreplaceTargetIR(c); err == nil || !strings.Contains(err.Error(), tc.want) {
			t.Fatalf("ValidateFreplaceTargetIR(%q) = %v, want error containing %q", tc.sec, err, tc.want)
		}
	}
	for _, sec := range []string{"xdp", "classifier", "fentry/do_unlinkat", "raw_tp/sched_switch"} {
		c := Contract{Kind: ebpf.Extension, Section: "freplace/" + sec, AttachTo: sec}
		if err := ValidateFreplaceTargetIR(c); err != nil {
			t.Fatalf("ValidateFreplaceTargetIR(%q) = %v, want nil", sec, err)
		}
	}
}

func TestLinux74MapForEachCallbackRejectsSleepable(t *testing.T) {
	const pkgPath = "example.com/p"
	intT := types.Typ[types.Int]
	cbFn := &mir.Func{Name: "mapCB", PkgPath: pkgPath, Values: []*mir.Value{{ID: mir.NoValue}}}
	cbBlk := &mir.Block{Index: 0, Function: cbFn}
	cbFn.Blocks = []*mir.Block{cbBlk}
	sleepExt := &mir.ExternalFunc{
		PkgPath:   pkgPath,
		Name:      "bpf_ksock_send",
		Signature: types.NewSignatureType(nil, nil, nil, nil, nil, false),
	}
	sleepCall := &mir.Inst{Block: cbBlk, Operation: mir.OpCall, Call: &mir.CallCommon{StaticExt: sleepExt}}
	cbBlk.Instructions = []*mir.Inst{sleepCall, {Block: cbBlk, Operation: mir.OpReturn}}

	entry := &mir.Func{Name: "entry", PkgPath: pkgPath, Values: []*mir.Value{{ID: mir.NoValue}}}
	eBlk := &mir.Block{Index: 0, Function: entry}
	entry.Blocks = []*mir.Block{eBlk}
	mapValID := mir.ValueID(len(entry.Values))
	entry.Values = append(entry.Values, &mir.Value{ID: mapValID, Kind: mir.ValParam, Type: intT, Function: entry})
	cbValID := mir.ValueID(len(entry.Values))
	entry.Values = append(entry.Values, &mir.Value{ID: cbValID, Kind: mir.ValFunc, Callee: cbFn, Function: entry})
	mapsAllExt := &mir.ExternalFunc{
		PkgPath:   "maps",
		Name:      "All[map[uint32]uint32,uint32,uint32]",
		Signature: types.NewSignatureType(nil, nil, nil, nil, nil, false),
	}
	mapsCall := &mir.Inst{
		Block:     eBlk,
		Operation: mir.OpCall,
		Call:      &mir.CallCommon{StaticExt: mapsAllExt, Args: []mir.ValueID{mapValID, cbValID}},
	}
	eBlk.Instructions = []*mir.Inst{mapsCall, {Block: eBlk, Operation: mir.OpReturn}}

	mod := &mir.Module{Entry: entry, Functions: []*mir.Func{entry, cbFn}}
	if !functionInMapForEachCallbackIR(mod, cbFn) {
		t.Fatalf("functionInMapForEachCallbackIR(cbFn) = false, want true")
	}
	if functionInMapForEachCallbackIR(mod, entry) {
		t.Fatalf("functionInMapForEachCallbackIR(entry) = true, want false")
	}
	err := validateMapCallbackNonSleepableIR(mod, cbFn, sleepCall, pkgPath, token.NewFileSet())
	if err == nil || !strings.Contains(err.Error(), "sleepable operation") {
		t.Fatalf("validateMapCallbackNonSleepableIR = %v, want sleepable callback rejection", err)
	}
}

func TestIsNetConnType(t *testing.T) {
	t.Parallel()
	netPkg := types.NewPackage("net", "net")
	makeNamed := func(name string) *types.Named {
		tn := types.NewTypeName(token.NoPos, netPkg, name, nil)
		return types.NewNamed(tn, types.NewStruct(nil, nil), nil)
	}
	conn := makeNamed("Conn")
	tcpConn := makeNamed("TCPConn")
	udpConn := makeNamed("UDPConn")
	unixConn := makeNamed("UnixConn")
	ipAddr := makeNamed("IPAddr")
	iface := makeNamed("Interface")

	for _, tc := range []struct {
		name string
		typ  types.Type
		want bool
	}{
		{"net.Conn", conn, true},
		{"*net.TCPConn", types.NewPointer(tcpConn), true},
		{"*net.UDPConn", types.NewPointer(udpConn), true},
		{"*net.UnixConn", types.NewPointer(unixConn), true},
		{"net.UnixConn_value", unixConn, false},
		{"*net.IPAddr", types.NewPointer(ipAddr), false},
		{"net.Interface", iface, false},
		{"int", types.Typ[types.Int], false},
		{"nil", nil, false},
	} {
		if got := IsNetConnType(tc.typ); got != tc.want {
			t.Errorf("IsNetConnType(%s) = %v, want %v", tc.name, got, tc.want)
		}
	}
}

func TestQueryTerminationCycleAndAcyclicReuse(t *testing.T) {
	t.Parallel()
	byteSlice := types.NewSlice(types.Typ[types.Byte])
	intT := types.Typ[types.Int]
	boolT := types.Typ[types.Bool]

	newFn := func(name string) (*mir.Func, *mir.Block) {
		fn := &mir.Func{Name: name, Values: []*mir.Value{{ID: mir.NoValue}}}
		b := &mir.Block{Index: 0, Function: fn}
		fn.Blocks = []*mir.Block{b}
		return fn, b
	}
	addConst := func(fn *mir.Func, typ types.Type, val int64) mir.ValueID {
		id := mir.ValueID(len(fn.Values))
		fn.Values = append(fn.Values, &mir.Value{
			ID: id, Kind: mir.ValConst, Type: typ, Const: constant.MakeInt64(val), Function: fn,
		})
		return id
	}
	addInst := func(fn *mir.Func, b *mir.Block, op mir.Op, typ types.Type) (*mir.Inst, mir.ValueID) {
		id := mir.ValueID(len(fn.Values))
		inst := &mir.Inst{ID: id, Block: b, Operation: op, Type: typ}
		v := &mir.Value{ID: id, Kind: mir.ValInstr, Type: typ, Def: inst, Function: fn}
		fn.Values = append(fn.Values, v)
		b.Instructions = append(b.Instructions, inst)
		return inst, id
	}

	// 1. Self-referential slice & append/slice mutual recursion must terminate conservatively.
	t.Run("SelfAndMutualSliceAppendCycles", func(t *testing.T) {
		fn, b := newFn("cycles")
		selfSlice, selfID := addInst(fn, b, mir.OpSlice, byteSlice)
		selfSlice.Args = []mir.ValueID{selfID, mir.NoValue, mir.NoValue, mir.NoValue}

		mutSlice, mutSliceID := addInst(fn, b, mir.OpSlice, byteSlice)
		mutAppend, mutAppendID := addInst(fn, b, mir.OpCall, byteSlice)
		byteZero := addConst(fn, types.Typ[types.Byte], 0)
		mutAppend.Call = &mir.CallCommon{Builtin: "append", Args: []mir.ValueID{mutSliceID, byteZero}}
		mutSlice.Args = []mir.ValueID{mutAppendID, mir.NoValue, mir.NoValue, mir.NoValue}

		if _, ok := staticSliceLayoutOfIR(fn, fn.Value(selfID), nil); ok {
			t.Fatalf("self-referential slice unexpectedly proved static layout")
		}
		if _, ok := staticConstSeqLenIR(fn, selfID); ok {
			t.Fatalf("self-referential slice unexpectedly proved constant length")
		}
		if _, ok := staticSliceLayoutOfIR(fn, fn.Value(mutSliceID), nil); ok {
			t.Fatalf("mutual slice/append cycle unexpectedly proved static layout")
		}
		if _, ok := staticAppendLayoutForLowerIR(fn, mutAppend); ok {
			t.Fatalf("mutual append/slice cycle unexpectedly proved static append layout")
		}
	})

	// 2. Mutual loop-header cycle (PlanFunctionLoopsIR <-> headerLoopMaxTripsWithQueryIR)
	// where a shrinking-sequence loop's init value is a loop-carried append phi
	// referencing the same loop header must terminate without stack overflow.
	t.Run("LoopPlanHeaderReentryCycle", func(t *testing.T) {
		fn := &mir.Func{Name: "loop_reentry", Values: []*mir.Value{{ID: mir.NoValue}}}
		entry := &mir.Block{Index: 0, Function: fn}
		hdr := &mir.Block{Index: 1, Function: fn}
		body := &mir.Block{Index: 2, Function: fn}
		exit := &mir.Block{Index: 3, Function: fn}
		fn.Blocks = []*mir.Block{entry, hdr, body, exit}
		entry.Successors = []*mir.Block{hdr}
		hdr.Predecessors = []*mir.Block{entry, body}
		hdr.Successors = []*mir.Block{body, exit}
		body.Predecessors = []*mir.Block{hdr}
		body.Successors = []*mir.Block{hdr}
		exit.Predecessors = []*mir.Block{hdr}

		zero := addConst(fn, intT, 0)
		one := addConst(fn, intT, 1)
		eight := addConst(fn, intT, 8)
		bZero := addConst(fn, types.Typ[types.Byte], 0)
		mk, mkID := addInst(fn, entry, mir.OpMakeSlice, byteSlice)
		mk.Args = []mir.ValueID{zero, eight}
		entry.Instructions = append(entry.Instructions, &mir.Inst{Block: entry, Operation: mir.OpJump, Targets: []*mir.Block{hdr}})

		// Loop-carried append phi in hdr whose back-edge appends to itself,
		// AND a shrinking-sequence phi in the same hdr initialized from that phi.
		accPhi, accID := addInst(fn, hdr, mir.OpPhi, byteSlice)
		seqPhi, seqID := addInst(fn, hdr, mir.OpPhi, byteSlice)
		lenCall, lenID := addInst(fn, hdr, mir.OpCall, intT)
		lenCall.Call = &mir.CallCommon{Builtin: "len", Args: []mir.ValueID{seqID}}
		cmp, cmpID := addInst(fn, hdr, mir.OpBinOp, boolT)
		cmp.Token = token.GTR
		cmp.Args = []mir.ValueID{lenID, zero}
		hdr.Instructions = append(hdr.Instructions, &mir.Inst{Block: hdr, Operation: mir.OpIf, Args: []mir.ValueID{cmpID}, Targets: []*mir.Block{body, exit}})

		appInst, appID := addInst(fn, body, mir.OpCall, byteSlice)
		appInst.Call = &mir.CallCommon{Builtin: "append", Args: []mir.ValueID{accID, bZero}}
		nextSeq, nextSeqID := addInst(fn, body, mir.OpSlice, byteSlice)
		nextSeq.Args = []mir.ValueID{seqID, one, mir.NoValue, mir.NoValue}
		body.Instructions = append(body.Instructions, &mir.Inst{Block: body, Operation: mir.OpJump, Targets: []*mir.Block{hdr}})
		exit.Instructions = append(exit.Instructions, &mir.Inst{Block: exit, Operation: mir.OpReturn})

		accPhi.PhiEdges = []mir.PhiEdge{{Pred: entry, Value: mkID}, {Pred: body, Value: appID}}
		seqPhi.PhiEdges = []mir.PhiEdge{{Pred: entry, Value: accID}, {Pred: body, Value: nextSeqID}}

		loops := PlanFunctionLoopsIR(fn, nil)
		if loops[hdr] == nil {
			t.Fatalf("expected natural loop at hdr")
		}
	})

	// 3. Shared acyclic dependency + long chain + exact ordinary slice + parallel isolation.
	t.Run("AcyclicExactSliceAndParallelIsolation", func(t *testing.T) {
		fn, b := newFn("acyclic")
		arrPtr := types.NewPointer(types.NewArray(types.Typ[types.Byte], 64))
		_, allocID := addInst(fn, b, mir.OpAlloc, arrPtr)
		zero := addConst(fn, intT, 0)
		one := addConst(fn, intT, 1)
		ten := addConst(fn, intT, 10)
		baseSlice, baseID := addInst(fn, b, mir.OpSlice, byteSlice)
		baseSlice.Args = []mir.ValueID{allocID, zero, ten, ten}

		// Two sibling slices sharing baseID + a 40-deep acyclic chain.
		sib1, sib1ID := addInst(fn, b, mir.OpSlice, byteSlice)
		sib1.Args = []mir.ValueID{baseID, one, ten, ten}
		sib2, sib2ID := addInst(fn, b, mir.OpSlice, byteSlice)
		sib2.Args = []mir.ValueID{baseID, zero, ten, ten}
		curID := sib2ID
		for range 40 {
			ch, nextID := addInst(fn, b, mir.OpSlice, byteSlice)
			ch.Args = []mir.ValueID{curID, zero, ten, ten}
			curID = nextID
		}

		// Run concurrently from multiple goroutines to verify zero shared mutable state.
		done := make(chan struct{}, 8)
		for range 8 {
			go func() {
				defer func() { done <- struct{}{} }()
				l1, ok1 := staticSliceLayoutOfIR(fn, fn.Value(sib1ID), nil)
				l2, ok2 := staticSliceLayoutOfIR(fn, fn.Value(curID), nil)
				n2, okN := staticConstSeqLenIR(fn, curID)
				if !ok1 || l1.Length != 9 || l1.Backing != allocID {
					t.Errorf("sib1 layout = (%+v, %v), want len=9 backing=%d", l1, ok1, allocID)
					return
				}
				if !ok2 || l2.Length != 10 || !okN || n2 != 10 {
					t.Errorf("chain layout = (%+v, %v) len=(%d, %v), want 10", l2, ok2, n2, okN)
					return
				}
			}()
		}
		for range 8 {
			<-done
		}
	})
}

func TestRefineFunctionIRSingleBlockGVN(t *testing.T) {
	u64 := types.Typ[types.Uint64]
	fn := &mir.Func{Name: "single_gvn", Values: []*mir.Value{nil}}
	blk := &mir.Block{Function: fn, Index: 0}
	fn.Blocks = []*mir.Block{blk}

	addParam := func() mir.ValueID {
		id := mir.ValueID(len(fn.Values))
		fn.Values = append(fn.Values, &mir.Value{ID: id, Kind: mir.ValParam, Type: u64, Function: fn})
		fn.Params = append(fn.Params, id)
		return id
	}
	addBin := func(tok token.Token, a, b mir.ValueID) *mir.Inst {
		id := mir.ValueID(len(fn.Values))
		inst := &mir.Inst{ID: id, Operation: mir.OpBinOp, Token: tok, Type: u64, Args: []mir.ValueID{a, b}, Block: blk}
		fn.Values = append(fn.Values, &mir.Value{ID: id, Kind: mir.ValInstr, Type: u64, Function: fn, Def: inst})
		blk.Instructions = append(blk.Instructions, inst)
		return inst
	}

	p0 := addParam()
	p1 := addParam()
	sum1 := addBin(token.ADD, p0, p1)
	sum2 := addBin(token.ADD, p1, p0) // commutative duplicate
	div1 := addBin(token.QUO, sum1.ID, p1)
	div2 := addBin(token.QUO, sum2.ID, p1) // trapping QUO must NOT be GVN-deduplicated
	out := addBin(token.ADD, div1.ID, div2.ID)
	blk.Instructions = append(blk.Instructions, &mir.Inst{Operation: mir.OpReturn, Args: []mir.ValueID{out.ID}, Block: blk})
	rebuildValueUsersIR(fn)

	changed := RefineFunctionIR(fn, nil)
	if changed == 0 {
		t.Fatalf("expected single-block GVN to eliminate duplicate commutative add")
	}
	adds, quos := 0, 0
	for _, inst := range blk.Instructions {
		if inst.Operation == mir.OpBinOp {
			switch inst.Token {
			case token.ADD:
				adds++
			case token.QUO:
				quos++
			}
		}
	}
	if adds != 2 || quos != 2 {
		t.Fatalf("expected 2 adds (sum1 + out) and 2 preserved quos, got adds=%d quos=%d", adds, quos)
	}
}

func TestValidateEntryErrnoReturnWorklist(t *testing.T) {
	errType := types.Universe.Lookup("error").Type()
	netPkg := types.NewPackage("net", "net")
	udpConn := types.NewNamed(types.NewTypeName(token.NoPos, netPkg, "UDPConn", nil), types.NewStruct(nil, nil), nil)
	udpAddr := types.NewNamed(types.NewTypeName(token.NoPos, netPkg, "UDPAddr", nil), types.NewStruct(nil, nil), nil)
	dialSig := types.NewSignatureType(nil, nil, nil,
		types.NewTuple(
			types.NewVar(token.NoPos, nil, "network", types.Typ[types.String]),
			types.NewVar(token.NoPos, nil, "laddr", types.NewPointer(udpAddr)),
			types.NewVar(token.NoPos, nil, "raddr", types.NewPointer(udpAddr)),
		),
		types.NewTuple(
			types.NewVar(token.NoPos, nil, "", types.NewPointer(udpConn)),
			types.NewVar(token.NoPos, nil, "", errType),
		),
		false,
	)
	dialExt := &mir.ExternalFunc{PkgPath: "net", Name: "DialUDP", Signature: dialSig}

	writeSig := types.NewSignatureType(
		types.NewVar(token.NoPos, nil, "c", types.NewPointer(udpConn)), nil, nil,
		types.NewTuple(types.NewVar(token.NoPos, nil, "b", types.NewSlice(types.Typ[types.Byte]))),
		types.NewTuple(
			types.NewVar(token.NoPos, nil, "", types.Typ[types.Int]),
			types.NewVar(token.NoPos, nil, "", errType),
		),
		false,
	)
	writeExt := &mir.ExternalFunc{PkgPath: "net", Name: "Write", Signature: writeSig}

	ruraqPkg := types.NewPackage("ruraq.dev", "ruraq")
	xdpType := types.NewNamed(types.NewTypeName(token.NoPos, ruraqPkg, "XDP", nil), types.NewStruct(nil, nil), nil)
	adjustSig := types.NewSignatureType(
		types.NewVar(token.NoPos, nil, "x", types.NewPointer(xdpType)), nil, nil,
		types.NewTuple(types.NewVar(token.NoPos, nil, "delta", types.Typ[types.Int32])),
		types.NewTuple(types.NewVar(token.NoPos, nil, "", errType)),
		false,
	)
	adjustExt := &mir.ExternalFunc{PkgPath: "ruraq.dev", Name: "AdjustHead", Signature: adjustSig}

	syscallPkg := types.NewPackage("syscall", "syscall")
	errnoType := types.NewNamed(types.NewTypeName(token.NoPos, syscallPkg, "Errno", nil), types.Typ[types.Uintptr], nil)

	newFn := func() (*mir.Func, *mir.Block) {
		fn := &mir.Func{Values: []*mir.Value{nil}}
		blk := &mir.Block{Index: 0, Function: fn}
		fn.Blocks = []*mir.Block{blk}
		return fn, blk
	}
	addVal := func(fn *mir.Func, kind mir.ValueKind, typ types.Type, inst *mir.Inst) mir.ValueID {
		id := mir.ValueID(len(fn.Values))
		v := &mir.Value{ID: id, Kind: kind, Type: typ, Function: fn, Def: inst}
		if inst != nil {
			inst.ID = id
			inst.Type = typ
			if inst.Block != nil {
				inst.Block.Instructions = append(inst.Block.Instructions, inst)
			}
		}
		fn.Values = append(fn.Values, v)
		return id
	}

	t.Run("SeededLoopCarryingSafeError", func(t *testing.T) {
		fn, entry := newFn()
		loop := &mir.Block{Index: 1, Function: fn}
		entry.Successors = []*mir.Block{loop}
		loop.Predecessors = []*mir.Block{entry, loop}
		loop.Successors = []*mir.Block{loop}
		fn.Blocks = append(fn.Blocks, loop)

		callID := addVal(fn, mir.ValInstr, dialSig.Results(), &mir.Inst{
			Operation: mir.OpCall, Block: entry, Call: &mir.CallCommon{StaticExt: dialExt},
		})
		extID := addVal(fn, mir.ValInstr, errType, &mir.Inst{
			Operation: mir.OpExtract, FieldIdx: 1, Args: []mir.ValueID{callID}, Block: entry,
		})
		phiInst := &mir.Inst{Operation: mir.OpPhi, Block: loop}
		phiID := addVal(fn, mir.ValInstr, errType, phiInst)
		phiInst.PhiEdges = []mir.PhiEdge{{Pred: entry, Value: extID}, {Pred: loop, Value: phiID}}
		if msg := validateEntryErrnoReturnIR(fn, phiID, "ruraq.dev", nil, nil); msg != "" {
			t.Fatalf("seeded loop rejected: %s", msg)
		}
	})

	t.Run("UnseededReachableCycleRejected", func(t *testing.T) {
		fn, entry := newFn()
		loop := &mir.Block{Index: 1, Function: fn}
		entry.Successors = []*mir.Block{loop}
		loop.Predecessors = []*mir.Block{loop}
		loop.Successors = []*mir.Block{loop}
		fn.Blocks = append(fn.Blocks, loop)

		phiInst := &mir.Inst{Operation: mir.OpPhi, Block: loop}
		phiID := addVal(fn, mir.ValInstr, errType, phiInst)
		phiInst.PhiEdges = []mir.PhiEdge{{Pred: loop, Value: phiID}}
		if msg := validateEntryErrnoReturnIR(fn, phiID, "ruraq.dev", nil, nil); !strings.Contains(msg, "unproven cycle") {
			t.Fatalf("unseeded cycle msg = %q, want unproven cycle", msg)
		}
	})

	t.Run("UnseededCycleJoinedWithSafeSeedRejected", func(t *testing.T) {
		fn, entry := newFn()
		loop := &mir.Block{Index: 1, Function: fn}
		entry.Successors = []*mir.Block{loop}
		loop.Predecessors = []*mir.Block{entry, loop}
		loop.Successors = []*mir.Block{loop}
		fn.Blocks = append(fn.Blocks, loop)

		callID := addVal(fn, mir.ValInstr, dialSig.Results(), &mir.Inst{
			Operation: mir.OpCall, Block: entry, Call: &mir.CallCommon{StaticExt: dialExt},
		})
		extID := addVal(fn, mir.ValInstr, errType, &mir.Inst{
			Operation: mir.OpExtract, FieldIdx: 1, Args: []mir.ValueID{callID}, Block: entry,
		})
		cycInst := &mir.Inst{Operation: mir.OpPhi, Block: loop}
		cycID := addVal(fn, mir.ValInstr, errType, cycInst)
		cycInst.PhiEdges = []mir.PhiEdge{{Pred: loop, Value: cycID}}

		joinInst := &mir.Inst{Operation: mir.OpPhi, Block: loop}
		joinID := addVal(fn, mir.ValInstr, errType, joinInst)
		joinInst.PhiEdges = []mir.PhiEdge{{Pred: entry, Value: extID}, {Pred: loop, Value: cycID}}
		if msg := validateEntryErrnoReturnIR(fn, joinID, "ruraq.dev", nil, nil); !strings.Contains(msg, "unproven cycle") {
			t.Fatalf("cycle+safe join msg = %q, want unproven cycle", msg)
		}
	})

	t.Run("UnsafeBackedgeRejected", func(t *testing.T) {
		fn, entry := newFn()
		loop := &mir.Block{Index: 1, Function: fn}
		entry.Successors = []*mir.Block{loop}
		loop.Predecessors = []*mir.Block{entry, loop}
		loop.Successors = []*mir.Block{loop}
		fn.Blocks = append(fn.Blocks, loop)

		dialID := addVal(fn, mir.ValInstr, dialSig.Results(), &mir.Inst{
			Operation: mir.OpCall, Block: entry, Call: &mir.CallCommon{StaticExt: dialExt},
		})
		dialErr := addVal(fn, mir.ValInstr, errType, &mir.Inst{
			Operation: mir.OpExtract, FieldIdx: 1, Args: []mir.ValueID{dialID}, Block: entry,
		})
		writeID := addVal(fn, mir.ValInstr, writeSig.Results(), &mir.Inst{
			Operation: mir.OpCall, Block: loop, Call: &mir.CallCommon{StaticExt: writeExt},
		})
		writeErr := addVal(fn, mir.ValInstr, errType, &mir.Inst{
			Operation: mir.OpExtract, FieldIdx: 1, Args: []mir.ValueID{writeID}, Block: loop,
		})
		phiInst := &mir.Inst{Operation: mir.OpPhi, Block: loop}
		phiID := addVal(fn, mir.ValInstr, errType, phiInst)
		phiInst.PhiEdges = []mir.PhiEdge{{Pred: entry, Value: dialErr}, {Pred: loop, Value: writeErr}}
		if msg := validateEntryErrnoReturnIR(fn, phiID, "ruraq.dev", nil, nil); !strings.Contains(msg, "io.ErrShortWrite") {
			t.Fatalf("unsafe backedge msg = %q, want io.ErrShortWrite", msg)
		}
	})

	t.Run("WrongTupleIndexRejected", func(t *testing.T) {
		fn, entry := newFn()
		dialID := addVal(fn, mir.ValInstr, dialSig.Results(), &mir.Inst{
			Operation: mir.OpCall, Block: entry, Call: &mir.CallCommon{StaticExt: dialExt},
		})
		// Deliberately extract index 0 even if typed as error.
		wrongIdx := addVal(fn, mir.ValInstr, errType, &mir.Inst{
			Operation: mir.OpExtract, FieldIdx: 0, Args: []mir.ValueID{dialID}, Block: entry,
		})
		if msg := validateEntryErrnoReturnIR(fn, wrongIdx, "ruraq.dev", nil, nil); msg == "" {
			t.Fatalf("wrong tuple index 0 was unexpectedly accepted")
		}
	})

	t.Run("ScalarResultZeroProducerAccepted", func(t *testing.T) {
		fn, entry := newFn()
		callID := addVal(fn, mir.ValInstr, errType, &mir.Inst{
			Operation: mir.OpCall, Block: entry, Call: &mir.CallCommon{StaticExt: adjustExt},
		})
		if msg := validateEntryErrnoReturnIR(fn, callID, "ruraq.dev", nil, nil); msg != "" {
			t.Fatalf("XDP.AdjustHead scalar result 0 rejected: %s", msg)
		}
	})

	t.Run("LegacyDynamicErrnoDirectAcceptedButMixedJoinRejected", func(t *testing.T) {
		fn, entry := newFn()
		b1 := &mir.Block{Index: 1, Function: fn}
		b2 := &mir.Block{Index: 2, Function: fn}
		entry.Successors = []*mir.Block{b1, b2}
		b1.Predecessors = []*mir.Block{entry}
		b2.Predecessors = []*mir.Block{entry, b1}
		fn.Blocks = append(fn.Blocks, b1, b2)

		pID := addVal(fn, mir.ValParam, errnoType, nil)
		fn.Params = []mir.ValueID{pID}
		boxedDyn := addVal(fn, mir.ValInstr, errType, &mir.Inst{
			Operation: mir.OpMakeInterface, Args: []mir.ValueID{pID}, Block: entry,
		})
		if msg := validateEntryErrnoReturnIR(fn, boxedDyn, "ruraq.dev", nil, nil); msg != "" {
			t.Fatalf("legacy direct dynamic syscall.Errno rejected: %s", msg)
		}

		dialID := addVal(fn, mir.ValInstr, dialSig.Results(), &mir.Inst{
			Operation: mir.OpCall, Block: b1, Call: &mir.CallCommon{StaticExt: dialExt},
		})
		dialErr := addVal(fn, mir.ValInstr, errType, &mir.Inst{
			Operation: mir.OpExtract, FieldIdx: 1, Args: []mir.ValueID{dialID}, Block: b1,
		})
		joinInst := &mir.Inst{Operation: mir.OpPhi, Block: b2}
		joinID := addVal(fn, mir.ValInstr, errType, joinInst)
		joinInst.PhiEdges = []mir.PhiEdge{{Pred: entry, Value: boxedDyn}, {Pred: b1, Value: dialErr}}
		if msg := validateEntryErrnoReturnIR(fn, joinID, "ruraq.dev", nil, nil); !strings.Contains(msg, "outside the proven range 0..4095") {
			t.Fatalf("mixed dynamic errno + dial join msg = %q, want range rejection", msg)
		}
	})

	t.Run("InterproceduralSummariesCallSiteIsolationAndRecursion", func(t *testing.T) {
		// Identity wrapper: func forward(err error) error { return err }
		fwdSig := types.NewSignatureType(nil, nil, nil,
			types.NewTuple(types.NewVar(token.NoPos, nil, "err", errType)),
			types.NewTuple(types.NewVar(token.NoPos, nil, "", errType)),
			false,
		)
		fwdFn, fwdBlk := newFn()
		fwdFn.Signature = fwdSig
		fwdFn.RelName = "sample.forward"
		fwdParam := addVal(fwdFn, mir.ValParam, errType, nil)
		fwdFn.Params = []mir.ValueID{fwdParam}
		fwdBlk.Instructions = append(fwdBlk.Instructions, &mir.Inst{Operation: mir.OpReturn, Args: []mir.ValueID{fwdParam}, Block: fwdBlk})

		// Reordered tuple wrapper: func dialSwapped() (error, *net.UDPConn)
		swapSig := types.NewSignatureType(nil, nil, nil, nil,
			types.NewTuple(
				types.NewVar(token.NoPos, nil, "", errType),
				types.NewVar(token.NoPos, nil, "", types.NewPointer(udpConn)),
			),
			false,
		)
		swapFn, swapBlk := newFn()
		swapFn.Signature = swapSig
		swapFn.RelName = "sample.dialSwapped"
		sDial := addVal(swapFn, mir.ValInstr, dialSig.Results(), &mir.Inst{
			Operation: mir.OpCall, Block: swapBlk, Call: &mir.CallCommon{StaticExt: dialExt},
		})
		sConn := addVal(swapFn, mir.ValInstr, types.NewPointer(udpConn), &mir.Inst{
			Operation: mir.OpExtract, FieldIdx: 0, Args: []mir.ValueID{sDial}, Block: swapBlk,
		})
		sErr := addVal(swapFn, mir.ValInstr, errType, &mir.Inst{
			Operation: mir.OpExtract, FieldIdx: 1, Args: []mir.ValueID{sDial}, Block: swapBlk,
		})
		swapBlk.Instructions = append(swapBlk.Instructions, &mir.Inst{Operation: mir.OpReturn, Args: []mir.ValueID{sErr, sConn}, Block: swapBlk})

		// Recursive wrapper: func rec(err error) error { return rec(err) }
		recFn, recBlk := newFn()
		recFn.Signature = fwdSig
		recFn.RelName = "sample.rec"
		recParam := addVal(recFn, mir.ValParam, errType, nil)
		recFn.Params = []mir.ValueID{recParam}
		recCall := addVal(recFn, mir.ValInstr, errType, &mir.Inst{
			Operation: mir.OpCall, Block: recBlk, Call: &mir.CallCommon{StaticCallee: recFn, Args: []mir.ValueID{recParam}},
		})
		recBlk.Instructions = append(recBlk.Instructions, &mir.Inst{Operation: mir.OpReturn, Args: []mir.ValueID{recCall}, Block: recBlk})

		// Caller exercising safe forward, unsafe forward (same cache!), swapped tuple, and recursive callee.
		caller, cBlk := newFn()
		cDial := addVal(caller, mir.ValInstr, dialSig.Results(), &mir.Inst{
			Operation: mir.OpCall, Block: cBlk, Call: &mir.CallCommon{StaticExt: dialExt},
		})
		cDialErr := addVal(caller, mir.ValInstr, errType, &mir.Inst{
			Operation: mir.OpExtract, FieldIdx: 1, Args: []mir.ValueID{cDial}, Block: cBlk,
		})
		cWrite := addVal(caller, mir.ValInstr, writeSig.Results(), &mir.Inst{
			Operation: mir.OpCall, Block: cBlk, Call: &mir.CallCommon{StaticExt: writeExt},
		})
		cWriteErr := addVal(caller, mir.ValInstr, errType, &mir.Inst{
			Operation: mir.OpExtract, FieldIdx: 1, Args: []mir.ValueID{cWrite}, Block: cBlk,
		})

		safeFwd := addVal(caller, mir.ValInstr, errType, &mir.Inst{
			Operation: mir.OpCall, Block: cBlk, Call: &mir.CallCommon{StaticCallee: fwdFn, Args: []mir.ValueID{cDialErr}},
		})
		unsafeFwd := addVal(caller, mir.ValInstr, errType, &mir.Inst{
			Operation: mir.OpCall, Block: cBlk, Call: &mir.CallCommon{StaticCallee: fwdFn, Args: []mir.ValueID{cWriteErr}},
		})
		swapCall := addVal(caller, mir.ValInstr, swapSig.Results(), &mir.Inst{
			Operation: mir.OpCall, Block: cBlk, Call: &mir.CallCommon{StaticCallee: swapFn},
		})
		swapErrIdx0 := addVal(caller, mir.ValInstr, errType, &mir.Inst{
			Operation: mir.OpExtract, FieldIdx: 0, Args: []mir.ValueID{swapCall}, Block: cBlk,
		})
		swapWrongIdx1 := addVal(caller, mir.ValInstr, errType, &mir.Inst{
			Operation: mir.OpExtract, FieldIdx: 1, Args: []mir.ValueID{swapCall}, Block: cBlk,
		})
		recResult := addVal(caller, mir.ValInstr, errType, &mir.Inst{
			Operation: mir.OpCall, Block: cBlk, Call: &mir.CallCommon{StaticCallee: recFn, Args: []mir.ValueID{cDialErr}},
		})

		cache := newErrnoSummaryCache("ruraq.dev", nil)
		if msg := validateEntryErrnoReturnIR(caller, safeFwd, "ruraq.dev", nil, cache); msg != "" {
			t.Fatalf("forward(dialErr) rejected: %s", msg)
		}
		if msg := validateEntryErrnoReturnIR(caller, unsafeFwd, "ruraq.dev", nil, cache); !strings.Contains(msg, "io.ErrShortWrite") {
			t.Fatalf("forward(writeErr) msg = %q, want io.ErrShortWrite", msg)
		}
		if msg := validateEntryErrnoReturnIR(caller, swapErrIdx0, "ruraq.dev", nil, cache); msg != "" {
			t.Fatalf("dialSwapped()[0] rejected: %s", msg)
		}
		if msg := validateEntryErrnoReturnIR(caller, swapWrongIdx1, "ruraq.dev", nil, cache); msg == "" {
			t.Fatalf("dialSwapped()[1] unexpectedly accepted")
		}
		if msg := validateEntryErrnoReturnIR(caller, recResult, "ruraq.dev", nil, cache); !strings.Contains(msg, "unproven cycle") {
			t.Fatalf("recursive wrapper msg = %q, want unproven cycle", msg)
		}
	})
}

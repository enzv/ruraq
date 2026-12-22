// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package internal

import (
	"go/ast"
	"go/constant"
	"go/parser"
	"go/token"
	"go/types"
	"path/filepath"
	"reflect"
	"strconv"
	"strings"
	"testing"

	"github.com/cilium/ebpf"
	"golang.org/x/tools/go/packages"
	"golang.org/x/tools/go/ssa"
)

func TestIRBoundaryNoSSALeak(t *testing.T) {
	allowed := map[string]bool{"packages.go": true, "ir.go": true}
	entries, err := filepath.Glob("*.go")
	if err != nil {
		t.Fatal(err)
	}
	for _, name := range entries {
		if strings.HasSuffix(name, "_test.go") || allowed[name] {
			continue
		}
		file, err := parser.ParseFile(token.NewFileSet(), name, nil, parser.ParseComments)
		if err != nil {
			t.Fatalf("parse %s: %v", name, err)
		}
		for _, imported := range file.Imports {
			path, err := strconv.Unquote(imported.Path.Value)
			if err != nil {
				t.Fatalf("unquote import in %s: %v", name, err)
			}
			if path == "golang.org/x/tools/go/ssa" || path == "golang.org/x/tools/go/ssa/ssautil" ||
				path == "golang.org/x/tools/go/analysis/passes/buildssa" {
				t.Errorf("%s imports %q; only packages.go and ir.go may touch go/ssa", name, path)
			}
		}
	}
}

func TestIRTestsDoNotUseFrontendBridgeFields(t *testing.T) {
	forbidden := map[string]struct{}{
		"SSA":               {},
		"Operands":          {},
		"ssaValue":          {},
		"bySSA":             {},
		"ValueForSSA":       {},
		"InstructionForSSA": {},
		"BlockForSSA":       {},
	}
	files, err := filepath.Glob("*_test.go")
	if err != nil {
		t.Fatal(err)
	}
	fileSet := token.NewFileSet()
	for _, name := range files {
		file, err := parser.ParseFile(fileSet, name, nil, parser.ParseComments)
		if err != nil {
			t.Fatalf("parse %s: %v", name, err)
		}
		ast.Inspect(file, func(node ast.Node) bool {
			var ident *ast.Ident
			switch node := node.(type) {
			case *ast.SelectorExpr:
				ident = node.Sel
			case *ast.KeyValueExpr:
				ident, _ = node.Key.(*ast.Ident)
			}
			if ident == nil {
				return true
			}
			if _, found := forbidden[ident.Name]; found {
				position := fileSet.Position(ident.Pos())
				t.Errorf("%s: test refers to temporary frontend bridge %q", position, ident.Name)
			}
			return true
		})
	}
}

func TestFunctionIRNewConst(t *testing.T) {
	function := &FunctionIR{}
	valueID := function.NewConst(constant.MakeInt64(42), types.Typ[types.Int64])
	value := function.Value(valueID)
	if valueID != 1 || value == nil || value.Kind != ValConst || value.Int64() != 42 || !value.IsConst() {
		t.Fatalf("NewConst() produced %#v at ID %d, want int64 constant 42", value, valueID)
	}
	nilID := function.NewConst(nil, types.NewPointer(types.Typ[types.Int]))
	if value := function.Value(nilID); value == nil || !value.IsNil() {
		t.Fatal("NewConst(nil) did not preserve the typed nil constant")
	}
}

func TestBuildModuleIRSealedValuesAndControlFlow(t *testing.T) {
	module := buildIRFixture(t, "IRRegionEntry")
	for _, function := range module.Functions {
		if len(function.Values) == 0 || function.Values[0] != nil {
			t.Fatalf("function %s did not reserve ValueID zero", function.Name)
		}
		if got, want := len(function.DomPreorder()), len(function.Blocks); got != want {
			t.Fatalf("function %s dominator preorder has %d blocks, want %d", function.Name, got, want)
		}
		if len(function.Blocks) > 0 {
			for _, block := range function.Blocks {
				if !function.Blocks[0].Dominates(block) {
					t.Fatalf("entry block does not dominate block %d in %s", block.Index, function.Name)
				}
			}
		}
		for index, value := range function.Values[1:] {
			if value == nil || value.ID != ValueID(index+1) || value.Function != function {
				t.Fatalf("function %s has invalid dense value at slot %d: %#v", function.Name, index+1, value)
			}
		}
		for _, block := range function.Blocks {
			for _, instruction := range block.Instructions {
				if instruction.Operation == IROpUnknown {
					t.Fatalf("function %s retained an unknown operation", function.Name)
				}
			}
		}
	}
}

func TestFunctionParameterPlanIRIncludesIteratorControlFlow(t *testing.T) {
	module := buildIRFixtureFrom(t, "testdata/iterators.go", "RangeFuncSum")
	for parameter, plan := range module.FunctionParameterIR {
		if parameter == nil || plan.Target == nil || plan.Target.Synthetic != "range-over-func yield" {
			continue
		}
		if plan.Parameter != parameter || plan.Parameter.Function == nil || len(plan.Calls) == 0 {
			t.Fatalf("iterator plan has incomplete IR identities: %#v", plan)
		}
		if !rangeFuncIteratorStopsOnFalseIR(plan) {
			t.Fatal("IR iterator proof rejected a callback that returns when yield is false")
		}
		return
	}
	t.Fatal("fixture has no range-over-function yield plan")
}

func TestVerifyModuleIRRejectsMissingValueUser(t *testing.T) {
	module := buildIRFixture(t, "IRRegionEntry")
	for _, function := range module.Functions {
		for _, block := range function.Blocks {
			for _, instruction := range block.Instructions {
				for _, id := range instruction.Args {
					if id == NoValue {
						continue
					}
					value := function.Value(id)
					for index, user := range value.Users {
						if user != instruction {
							continue
						}
						value.Users = append(value.Users[:index], value.Users[index+1:]...)
						if err := VerifyModuleIR(module); err == nil {
							t.Fatalf("VerifyModuleIR() accepted missing user edge for value %d", id)
						}
						return
					}
				}
			}
		}
	}
	t.Fatal("fixture has no value use to remove")
}

func TestIRSSAInstructionExhaustiveness(t *testing.T) {
	samples := []ssa.Instruction{
		new(ssa.Alloc), new(ssa.Phi), new(ssa.Call), new(ssa.Go), new(ssa.Defer),
		new(ssa.RunDefers), new(ssa.Store), new(ssa.UnOp), new(ssa.BinOp),
		new(ssa.Convert), new(ssa.MultiConvert), new(ssa.ChangeType),
		new(ssa.ChangeInterface), new(ssa.MakeInterface), new(ssa.SliceToArrayPointer),
		new(ssa.TypeAssert), new(ssa.Field), new(ssa.FieldAddr), new(ssa.Index),
		new(ssa.IndexAddr), new(ssa.Extract), new(ssa.Slice), new(ssa.MakeSlice),
		new(ssa.MakeMap), new(ssa.MakeChan), new(ssa.MakeClosure), new(ssa.Send),
		new(ssa.Select), new(ssa.Lookup), new(ssa.MapUpdate), new(ssa.Range),
		new(ssa.Next), new(ssa.If), new(ssa.Jump), new(ssa.Return), new(ssa.Panic),
		new(ssa.DebugRef),
	}
	byName := make(map[string]ssa.Instruction, len(samples))
	for _, sample := range samples {
		byName[reflect.TypeOf(sample).Elem().Name()] = sample
	}

	loaded, err := packages.Load(&packages.Config{Mode: packages.NeedName | packages.NeedTypes}, "golang.org/x/tools/go/ssa")
	if err != nil {
		t.Fatalf("load go/ssa package: %v", err)
	}
	if len(loaded) != 1 || loaded[0].Types == nil {
		t.Fatalf("load go/ssa package returned %d packages without type information", len(loaded))
	}
	for _, loadErr := range loaded[0].Errors {
		t.Errorf("load go/ssa package: %v", loadErr)
	}
	instructionObject := loaded[0].Types.Scope().Lookup("Instruction")
	if instructionObject == nil {
		t.Fatal("go/ssa package has no Instruction interface")
	}
	instructionInterface, ok := instructionObject.Type().Underlying().(*types.Interface)
	if !ok {
		t.Fatal("go/ssa Instruction is not an interface")
	}
	instructionInterface.Complete()
	for _, name := range loaded[0].Types.Scope().Names() {
		object := loaded[0].Types.Scope().Lookup(name)
		named, ok := object.Type().(*types.Named)
		if !ok || !object.Exported() {
			continue
		}
		if _, ok := named.Underlying().(*types.Struct); !ok || !types.Implements(types.NewPointer(named), instructionInterface) {
			continue
		}
		if name == "DebugRef" {
			continue
		}
		sample, exists := byName[name]
		if !exists {
			t.Errorf("SSA instruction %s is missing from the translator and this test", name)
			continue
		}
		if operation := classifyIROperation(sample); operation == IROpUnknown {
			t.Errorf("SSA instruction %s is classified as IROpUnknown", name)
		}
		if _, err := instructionOperandsInIROrder(sample); err != nil {
			t.Errorf("SSA instruction %s has no ordered operand translation: %v", name, err)
		}
		delete(byName, name)
	}
	for name := range byName {
		if name != "DebugRef" {
			t.Errorf("translator test names %s, which does not implement ssa.Instruction", name)
		}
	}
}

func TestVerifyModuleIRRejectsMissingMemoryWitness(t *testing.T) {
	module := buildIRFixture(t, "IRRegionEntry")
	if err := VerifyModuleIR(module); err != nil {
		t.Fatalf("VerifyModuleIR() rejected the compiler-built module: %v", err)
	}

	for _, function := range module.Functions {
		for _, block := range function.Blocks {
			for _, instruction := range block.Instructions {
				if len(instruction.Writes) == 0 {
					continue
				}
				access := MemoryAccess{Region: instruction.Writes[0].Regions[0], Range: instruction.Writes[0].Range}
				for index, proof := range module.Proofs {
					if proof.Rule == ProofMemoryRegion && proof.Function == qualifiedFunctionIR(function) &&
						proof.Position == instruction.Position && proof.Origin == instruction.Writes[0].Origin &&
						proof.AccessMode == MemoryWrite && proof.HasMemoryAccess && proof.MemoryAccess == access {
						module.Proofs = append(module.Proofs[:index], module.Proofs[index+1:]...)
						if err := VerifyModuleIR(module); err == nil {
							t.Fatal("VerifyModuleIR() accepted a memory write after its region witness was removed")
						}
						return
					}
				}
				t.Fatal("compiler-built write has no region witness to remove")
			}
		}
	}
	t.Fatal("fixture has no memory write to verify")
}

func TestBuildModuleIRUsesInterfacePayloadForCallPlan(t *testing.T) {
	module := buildIRFixtureFrom(t, "testdata/calls.go", "StaticInterfaceCallAfterMutation")
	for _, edge := range module.CallEdges {
		call := edge.CallSite
		if call == nil || call.Operation != IROpCall || call.Call == nil || edge.Kind != CallInterface || !call.Call.IsInvoke {
			continue
		}
		if edge.Caller.Name != "StaticInterfaceCallAfterMutation" {
			continue
		}
		if len(edge.Arguments) != len(call.Call.Args)+1 {
			t.Fatalf("interface call plan has %d arguments, want receiver plus %d explicit arguments", len(edge.Arguments), len(call.Call.Args))
		}
		want := call.Call.Value
		if edge.Arguments[0] != want {
			t.Fatalf("interface call plan receiver = ValueID %d, want interface payload ValueID %d", edge.Arguments[0], want)
		}
		return
	}
	t.Fatal("module has no planned interface call in StaticInterfaceCallAfterMutation")
}

func TestVerifyModuleIRRejectsMissingTypedMemoryReference(t *testing.T) {
	module := buildIRFixture(t, "IRRegionEntry")
	for _, function := range module.Functions {
		for _, block := range function.Blocks {
			for _, instruction := range block.Instructions {
				if len(instruction.Writes) == 0 {
					continue
				}
				instruction.Writes = nil
				if err := VerifyModuleIR(module); err == nil {
					t.Fatal("VerifyModuleIR() accepted a memory store without its typed MemoryRef")
				}
				return
			}
		}
	}
	t.Fatal("fixture has no memory write to remove from IR")
}

func TestVerifyModuleIRRejectsFabricatedMemoryRegion(t *testing.T) {
	module := buildIRFixture(t, "IRRegionEntry")
	for _, function := range module.Functions {
		for _, block := range function.Blocks {
			for _, instruction := range block.Instructions {
				if len(instruction.Writes) == 0 || len(instruction.Writes[0].Regions) == 0 {
					continue
				}
				instruction.Writes[0].PointerClass = VerifierMapValuePointer
				if err := VerifyModuleIR(module); err == nil {
					t.Fatal("VerifyModuleIR() accepted a fabricated map-value pointer class for a stack write")
				}
				return
			}
		}
	}
	t.Fatal("fixture has no resolved memory write to corrupt")
}

func TestVerifyModuleIRRejectsInconsistentCFG(t *testing.T) {
	module := buildIRFixture(t, "IRRegionEntry")
	var branch *BlockIR
	for _, block := range module.Entry.Blocks {
		if len(block.Successors) != 0 {
			branch = block
			break
		}
	}
	if branch == nil {
		t.Fatal("fixture has no CFG edge to corrupt")
	}
	branch.Successors = branch.Successors[:len(branch.Successors)-1]
	if err := VerifyModuleIR(module); err == nil {
		t.Fatal("VerifyModuleIR() accepted inconsistent predecessor/successor edges")
	}
}

func TestVerifyModuleIRRejectsNilCallEdge(t *testing.T) {
	module := buildIRFixture(t, "IRRegionEntry")
	module.Entry.Calls = append(module.Entry.Calls, nil)
	if err := VerifyModuleIR(module); err == nil {
		t.Fatal("VerifyModuleIR() accepted a nil function call edge")
	}
}

func TestVerifyModuleIRRejectsCallEdgeOutsideModuleList(t *testing.T) {
	module := buildIRFixture(t, "IRRegionEntry")
	if len(module.Entry.Calls) == 0 {
		t.Fatal("fixture has no call edge to remove")
	}
	module.Entry.Calls = module.Entry.Calls[1:]
	if err := VerifyModuleIR(module); err == nil {
		t.Fatal("VerifyModuleIR() accepted a function call edge missing from ModuleIR.CallEdges")
	}
}

func TestVerifyModuleIRRejectsInvalidCallArgument(t *testing.T) {
	module := buildIRFixture(t, "IRRegionEntry")
	if len(module.CallEdges) == 0 {
		t.Fatal("fixture has no call edge to corrupt")
	}
	edge := module.CallEdges[0]
	edge.Arguments = append(edge.Arguments, ValueID(len(edge.Caller.Values)+1))
	if err := VerifyModuleIR(module); err == nil {
		t.Fatal("VerifyModuleIR() accepted a call argument outside its caller")
	}
}

func TestVerifyModuleIRRejectsIncompleteBranchTargets(t *testing.T) {
	module := buildIRFixture(t, "IRRegionEntry")
	for _, function := range module.Functions {
		for _, block := range function.Blocks {
			for _, instruction := range block.Instructions {
				if instruction.Operation != IROpIf {
					continue
				}
				instruction.Targets = instruction.Targets[:1]
				if err := VerifyModuleIR(module); err == nil {
					t.Fatal("VerifyModuleIR() accepted an if instruction with one target")
				}
				return
			}
		}
	}
	t.Fatal("fixture has no if instruction to corrupt")
}

func TestVerifyModuleIRRejectsUseBeforeDefinition(t *testing.T) {
	function := &FunctionIR{ID: 0, Name: "invalid", RelName: "invalid", Values: []*ValueIR{nil}}
	block := &BlockIR{Function: function, Index: 0, domPre: 1, domPost: 2}
	definition := &InstructionIR{ID: 1, Operation: IROpBinOp, Type: types.Typ[types.Int], Block: block}
	use := &InstructionIR{ID: 2, Args: []ValueID{1}, Operation: IROpBinOp, Type: types.Typ[types.Int], Block: block}
	function.Values = append(function.Values,
		&ValueIR{ID: 1, Kind: ValInstr, Type: types.Typ[types.Int], Function: function, Def: definition, Users: []*InstructionIR{use}},
		&ValueIR{ID: 2, Kind: ValInstr, Type: types.Typ[types.Int], Function: function, Def: use},
	)
	function.Blocks = []*BlockIR{block}
	block.Instructions = []*InstructionIR{use, definition}
	module := &ModuleIR{Entry: function, Functions: []*FunctionIR{function}}
	if err := VerifyModuleIR(module); err == nil {
		t.Fatal("VerifyModuleIR() accepted a use before its value definition")
	}
}

func TestVerifyModuleIRRejectsMalformedPhiIncomingValue(t *testing.T) {
	module := buildIRFixtureFrom(t, "testdata/iterators.go", "RangeFuncSum")
	for _, function := range module.Functions {
		for _, block := range function.Blocks {
			for _, instruction := range block.Instructions {
				if instruction.Operation != IROpPhi || instruction.ID == NoValue || len(instruction.PhiEdges) == 0 {
					continue
				}
				candidate := NoValue
				for _, value := range function.Values[1:] {
					if value.ID != instruction.Args[0] {
						candidate = value.ID
						break
					}
				}
				if candidate == NoValue {
					t.Fatal("phi fixture has no alternate value ID")
				}
				instruction.PhiEdges[0].Value = candidate
				if err := VerifyModuleIR(module); err == nil {
					t.Fatal("VerifyModuleIR() accepted a phi edge that disagrees with its operand")
				}
				return
			}
		}
	}
	t.Fatal("iterator fixture has no phi node to corrupt")
}

func TestVerifyModuleIRRejectsDominatorCycle(t *testing.T) {
	module := buildIRFixture(t, "IRRegionEntry")
	root := module.Entry.Blocks[0]
	root.Dominees = append(root.Dominees, root)
	if got := len(module.Entry.DomPreorder()); got > len(module.Entry.Blocks) {
		t.Fatalf("DomPreorder() returned %d blocks for a %d-block function", got, len(module.Entry.Blocks))
	}
	if err := VerifyModuleIR(module); err == nil {
		t.Fatal("VerifyModuleIR() accepted a cyclic dominator tree")
	}
}

func buildIRFixture(t *testing.T, entryName string) *ModuleIR {
	return buildIRFixtureFrom(t, "testdata/memory.go", entryName)
}

func buildIRFixtureFrom(t *testing.T, fixture, entryName string) *ModuleIR {
	t.Helper()
	path, err := filepath.Abs(fixture)
	if err != nil {
		t.Fatalf("resolve IR fixture path: %v", err)
	}
	compiler := newCompiler()
	loaded, err := compiler.loadPackage(path, nil)
	if err != nil {
		t.Fatalf("load IR fixture: %v", err)
	}
	ssaPackage, err := loaded.buildSSA()
	if err != nil {
		t.Fatalf("build IR fixture SSA: %v", err)
	}
	entry := ssaPackage.Func(entryName)
	if entry == nil {
		t.Fatalf("SSA package has no %q", entryName)
	}
	functions, _, err := compiler.reachableFunctions(entry, compiler.sourcePackagePath, loaded.sources)
	if err != nil {
		t.Fatalf("discover IR fixture call graph: %v", err)
	}
	module, err := BuildModuleIR(functions, loaded.sources, compiler.sourcePackagePath)
	if err != nil {
		t.Fatalf("build IR fixture module: %v", err)
	}
	if _, err := ComputeEffectSummaries(module); err != nil {
		t.Fatalf("compute IR fixture effects: %v", err)
	}
	if _, err := ComputeEscapeSummaries(module); err != nil {
		t.Fatalf("compute IR fixture escape summaries: %v", err)
	}
	if err := VerifyModuleIR(module); err != nil {
		t.Fatalf("verify IR fixture escape summaries: %v", err)
	}
	return module
}

// buildIRFixtureUnchecked is used only to inspect source constructs that the
// current backend correctly rejects, such as pointer-valued Go returns.
func buildIRFixtureUnchecked(t *testing.T, fixture, entryName string) *ModuleIR {
	t.Helper()
	path, err := filepath.Abs(fixture)
	if err != nil {
		t.Fatalf("resolve IR fixture path: %v", err)
	}
	compiler := newCompiler()
	loaded, err := compiler.loadPackage(path, nil)
	if err != nil {
		t.Fatalf("load IR fixture: %v", err)
	}
	ssaPackage, err := loaded.buildSSA()
	if err != nil {
		t.Fatalf("build IR fixture SSA: %v", err)
	}
	entry := ssaPackage.Func(entryName)
	if entry == nil {
		t.Fatalf("SSA package has no %q", entryName)
	}
	if err := loaded.ensureFunctionBuilt(entry); err != nil {
		t.Fatalf("build IR fixture entry: %v", err)
	}
	var functions []*ssa.Function
	seen := make(map[*ssa.Function]bool)
	var visit func(*ssa.Function)
	visit = func(function *ssa.Function) {
		if function == nil || seen[function] {
			return
		}
		if err := loaded.ensureFunctionBuilt(function); err != nil {
			t.Fatalf("build IR fixture function %s: %v", function.Name(), err)
		}
		seen[function] = true
		functions = append(functions, function)
		for _, block := range reachableBlocks(function) {
			for _, instruction := range block.Instrs {
				common, _, _ := instructionCall(instruction)
				if common == nil {
					continue
				}
				callee := common.StaticCallee()
				if closure, ok := common.Value.(*ssa.MakeClosure); ok {
					callee, _ = closure.Fn.(*ssa.Function)
				}
				if callee != nil && callee.Pkg == ssaPackage {
					visit(callee)
				}
			}
		}
	}
	visit(entry)
	module, err := BuildModuleIR(functions, loaded.sources, compiler.sourcePackagePath)
	if err != nil {
		t.Fatalf("build unchecked IR fixture module: %v", err)
	}
	if _, err := ComputeEffectSummaries(module); err != nil {
		t.Fatalf("compute unchecked IR fixture effects: %v", err)
	}
	if _, err := ComputeEscapeSummaries(module); err != nil {
		t.Fatalf("compute unchecked IR fixture escape summaries: %v", err)
	}
	if err := VerifyModuleIR(module); err != nil {
		t.Fatalf("verify unchecked IR fixture: %v", err)
	}
	return module
}

func TestEscapeSummariesFollowRetentionAndReturnedAliases(t *testing.T) {
	for _, test := range []struct {
		entry           string
		wantStackEscape bool
	}{
		{entry: "EscapeNoEscapeEntry"},
		{entry: "EscapeTransitiveStoreEntry", wantStackEscape: true},
		{entry: "EscapeReturnedAliasStoreEntry", wantStackEscape: true},
	} {
		t.Run(test.entry, func(t *testing.T) {
			var module *ModuleIR
			if test.entry == "EscapeReturnedAliasStoreEntry" {
				module = buildIRFixtureUnchecked(t, "testdata/memory.go", test.entry)
			} else {
				module = buildIRFixtureFrom(t, "testdata/memory.go", test.entry)
			}
			entry := module.EscapeSummaries[module.Entry]
			if entry.Unknown && test.entry == "EscapeNoEscapeEntry" {
				t.Fatalf("read-only helper chain has unknown escape summary: %+v", entry)
			}
			foundStack := false
			for region := range entry.Regions {
				if region.Kind == RegionStack {
					foundStack = true
				}
			}
			if foundStack != test.wantStackEscape {
				t.Fatalf("entry stack escape = %t, want %t; summary=%+v", foundStack, test.wantStackEscape, entry)
			}
			if !test.wantStackEscape && (entry.Values || len(entry.Parameters) != 0 || len(entry.Captures) != 0) {
				t.Fatalf("non-retaining helper chain reported an escape: %+v", entry)
			}
			if test.entry == "EscapeTransitiveStoreEntry" {
				for _, function := range module.Functions {
					if function.Name != "escapeLeaf" && function.Name != "escapeMiddle" {
						continue
					}
					if _, ok := module.EscapeSummaries[function].Parameters[0]; !ok {
						t.Errorf("%s does not propagate its retained first parameter", function.Name)
					}
				}
			}
		})
	}
}

func TestEscapeNoEscapeHostReferenceAndCompilation(t *testing.T) {
	value := uint32(41)
	got := *(&value) //nolint:staticcheck // intentionally exercises address-of + dereference
	if got != 41 {
		t.Fatalf("native read-only helper reference = %d, want 41", got)
	}
	spec, err := testCompileFile("testdata/memory.go", "EscapeNoEscapeEntry", ebpf.XDP)
	if err != nil {
		t.Fatalf("compile EscapeNoEscapeEntry: %v", err)
	}
	if spec == nil || len(spec.Instructions) == 0 {
		t.Fatalf("CompileFile() = %#v, want a nonempty XDP program", spec)
	}
}

func TestVerifyModuleIRRejectsEscapeFactWithoutWitness(t *testing.T) {
	module := buildIRFixtureFrom(t, "testdata/memory.go", "EscapeTransitiveStoreEntry")
	for index, proof := range module.Proofs {
		if proof.Rule != ProofEscapeAnalysis {
			continue
		}
		module.Proofs = append(module.Proofs[:index], module.Proofs[index+1:]...)
		if err := VerifyModuleIR(module); err == nil || !strings.Contains(err.Error(), "lifetime witness") {
			t.Fatalf("VerifyModuleIR() after removing an escape witness = %v, want missing-witness error", err)
		}
		return
	}
	t.Fatal("escape fixture has no source-located escape witness")
}

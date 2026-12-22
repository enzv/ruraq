// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package internal

import (
	"bytes"
	"errors"
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"go/types"
	"strings"
	"testing"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/btf"
)

func TestExtendedLoopHostReferences(t *testing.T) {
	var ascending uint32
	for index := uint32(1); index < 10; index += 3 {
		ascending += index
	}
	var descending int32
	for index := int32(10); index > 0; index -= 3 {
		descending += index
	}
	var inclusive int32
	for index := int32(10); index >= 2; index -= 2 {
		inclusive += index
	}
	var reversed int32
	for index := int32(5); 0 < index; index-- {
		reversed += index
	}
	var unequal uint32
	for index := uint32(0); index != 12; index += 3 {
		unequal += index
	}
	for _, test := range []struct {
		name string
		got  uint32
		want uint32
	}{
		{name: "ascending step", got: ascending, want: 12},
		{name: "descending step", got: uint32(descending), want: 22},
		{name: "descending inclusive", got: uint32(inclusive), want: 30},
		{name: "reversed condition", got: uint32(reversed), want: 15},
		{name: "exact unequal stride", got: unequal, want: 18},
	} {
		if test.got != test.want {
			t.Errorf("%s host result = %d, want %d", test.name, test.got, test.want)
		}
	}
	for limit, want := range map[uint32]uint32{0: 120, 12: 42, 15: 0, 255: 0} {
		var got uint32
		for index := uint32(15); index > limit; index-- {
			got += index
		}
		if got != want {
			t.Errorf("descending dynamic limit %d host result = %d, want %d", limit, got, want)
		}
	}
	var breakAscending uint32
	for index := uint32(1); ; index++ {
		if index >= 7 {
			break
		}
		breakAscending += index
	}
	var breakDescending int32
	for index := int32(7); ; index-- {
		if index <= 2 {
			break
		}
		breakDescending += index
	}
	if breakAscending != 21 || breakDescending != 25 {
		t.Fatalf("break-controlled host references = %d/%d, want 21/25", breakAscending, breakDescending)
	}
	for limit, want := range map[uint32]uint32{0: 0, 1: 0, 5: 10, 7: 21} {
		var got uint32
		for index := uint32(0); ; index++ {
			if index >= limit {
				break
			}
			got += index
		}
		if got != want {
			t.Errorf("break-controlled dynamic limit %d host result = %d, want %d", limit, got, want)
		}
	}
}

func TestCompileExtendedLoopForms(t *testing.T) {
	for _, entry := range []string{
		"SteppedAscendingLoop",
		"SteppedDescendingLoop",
		"SteppedInclusiveDescendingLoop",
		"ReversedConditionLoop",
		"ExactUnequalStrideLoop",
		"DynamicDescendingLoopCompileOnly",
		"DescendingLoopWithRuntimeThreshold",
		"BreakControlledAscendingLoop",
		"BreakControlledDescendingLoop",
		"BreakControlledRuntimeBoundCompileOnly",
	} {
		t.Run(entry, func(t *testing.T) {
			program, err := testCompileFile("testdata/control_flow.go", entry, ebpf.XDP)
			if err != nil {
				t.Fatalf("CompileFile() error = %v", err)
			}
			if program == nil || len(program.Instructions) == 0 {
				t.Fatalf("CompileFile() = %#v, want nonempty XDP program", program)
			}
		})
	}
}

func TestCompileExtendedLoopRejectsUnprovenTermination(t *testing.T) {
	for _, entry := range []string{
		"UnreachableUnequalStrideLoop", "AscendingInclusiveOverflowLoop",
		"BreakControlledMutatedBoundRejected", "BreakControlledInclusiveWrapRejected",
	} {
		t.Run(entry, func(t *testing.T) {
			program, err := testCompileFile("testdata/control_flow.go", entry, ebpf.XDP)
			if err == nil || program != nil || !strings.Contains(err.Error(), "cannot prove loop termination for this for-loop form") {
				t.Fatalf("CompileFile() = (%v, %v), want source-located termination rejection", program, err)
			}
			if !strings.Contains(err.Error(), "control_flow.go:") {
				t.Fatalf("CompileFile() error = %q, want source position", err)
			}
		})
	}
}

func typeCheckLoopSource(t *testing.T, filename, packagePath, source string) (*token.FileSet, *ast.File, *types.Info) {
	t.Helper()
	fset := token.NewFileSet()
	file, err := parser.ParseFile(fset, filename, source, 0)
	if err != nil {
		t.Fatal(err)
	}
	info := &types.Info{
		Types: make(map[ast.Expr]types.TypeAndValue),
		Defs:  make(map[*ast.Ident]types.Object),
		Uses:  make(map[*ast.Ident]types.Object),
	}
	if _, err := new(types.Config).Check(packagePath, fset, []*ast.File{file}, info); err != nil {
		t.Fatal(err)
	}
	return fset, file, info
}

func TestSourceLoopPlanSeparatesTerminationFromStaticCapacity(t *testing.T) {
	const source = `package loops
func static() { for index := uint32(0); index < 32; index++ {} }
func dynamic(limit uint32) { for index := uint32(0); index < limit; index++ {} }
func mutated() {
	limit := uint32(8)
	for index := uint32(0); index < limit; index++ { limit-- }
}
`
	_, file, info := typeCheckLoopSource(t, "loop.go", "example.com/loops", source)
	loopFor := func(functionName string) (*ast.FuncDecl, *ast.ForStmt) {
		t.Helper()
		for _, declaration := range file.Decls {
			function, ok := declaration.(*ast.FuncDecl)
			if !ok || function.Name.Name != functionName {
				continue
			}
			for _, statement := range function.Body.List {
				if loop, ok := statement.(*ast.ForStmt); ok {
					return function, loop
				}
			}
		}
		t.Fatalf("function %s has no for-loop", functionName)
		return nil, nil
	}

	staticFunction, staticLoop := loopFor("static")
	staticPlan, ok := planSourceLoop(staticLoop, info, staticFunction.Body)
	if !ok || !staticPlan.hasStaticMaximum || staticPlan.maximumIterations != 32 {
		t.Fatalf("static loop plan = (%+v, %t), want exactly 32 iterations", staticPlan, ok)
	}

	dynamicFunction, dynamicLoop := loopFor("dynamic")
	dynamicPlan, ok := planSourceLoop(dynamicLoop, info, dynamicFunction.Body)
	if !ok || dynamicPlan.hasStaticMaximum {
		t.Fatalf("dynamic loop plan = (%+v, %t), want termination proof without static storage bound", dynamicPlan, ok)
	}

	mutatedFunction, mutatedLoop := loopFor("mutated")
	if plan, ok := planSourceLoop(mutatedLoop, info, mutatedFunction.Body); ok {
		t.Fatalf("mutated-bound loop plan = %+v, want failed termination proof", plan)
	}
}

func TestSourceLoopPlanProvesMonotonicInductionVariants(t *testing.T) {
	const source = `package loops
func ascendingStep() { for index := uint32(1); index < 10; index += 3 {} }
func descendingStep() { for index := int32(10); index > 0; index -= 3 {} }
func descendingInclusive() { for index := int32(10); index >= 2; index -= 2 {} }
func reversedCondition() { for index := int32(5); 0 < index; index-- {} }
func exactUnequalStride() { for index := uint32(0); index != 12; index += 3 {} }
func unreachableUnequalStride() { for index := uint32(0); index != 10; index += 4 {} }
func ascendingWrap() { for index := uint8(254); index <= 255; index++ {} }
func dynamicDescending(limit uint32) { for index := uint32(15); index > limit; index-- {} }
func dynamicNonUnit(limit uint32) { for index := uint32(0); index < limit; index += 2 {} }
func dynamicInclusive(limit uint32) { for index := uint32(0); index <= limit; index++ {} }
func dynamicStringLength(value string) { for index := 0; index < len(value); index++ {} }
`
	_, file, info := typeCheckLoopSource(t, "loop_variants.go", "example.com/loop-variants", source)
	type loopCase struct {
		name      string
		wantCount int
		wantBound bool
		wantOK    bool
	}
	for _, test := range []loopCase{
		{name: "ascendingStep", wantCount: 3, wantBound: true, wantOK: true},
		{name: "descendingStep", wantCount: 4, wantBound: true, wantOK: true},
		{name: "descendingInclusive", wantCount: 5, wantBound: true, wantOK: true},
		{name: "reversedCondition", wantCount: 5, wantBound: true, wantOK: true},
		{name: "exactUnequalStride", wantCount: 4, wantBound: true, wantOK: true},
		{name: "unreachableUnequalStride", wantOK: false},
		{name: "ascendingWrap", wantOK: false},
		{name: "dynamicDescending", wantOK: true},
		{name: "dynamicNonUnit", wantOK: false},
		{name: "dynamicInclusive", wantOK: false},
		{name: "dynamicStringLength", wantOK: true},
	} {
		t.Run(test.name, func(t *testing.T) {
			var function *ast.FuncDecl
			for _, declaration := range file.Decls {
				candidate, ok := declaration.(*ast.FuncDecl)
				if ok && candidate.Name.Name == test.name {
					function = candidate
					break
				}
			}
			if function == nil || len(function.Body.List) != 1 {
				t.Fatalf("function %s does not contain one loop", test.name)
			}
			loop, ok := function.Body.List[0].(*ast.ForStmt)
			if !ok {
				t.Fatalf("function body statement = %T, want *ast.ForStmt", function.Body.List[0])
			}
			plan, ok := planSourceLoop(loop, info, function.Body)
			if ok != test.wantOK {
				t.Fatalf("planSourceLoop() = (%+v, %t), want ok=%t", plan, ok, test.wantOK)
			}
			if ok && (plan.hasStaticMaximum != test.wantBound || test.wantBound && plan.maximumIterations != test.wantCount) {
				t.Fatalf("loop plan = %+v, want static=%t count=%d", plan, test.wantBound, test.wantCount)
			}
		})
	}
}

func TestSourceLoopPlanProvesLeadingBreakLoops(t *testing.T) {
	const source = `package loops
func ascendingStatic() {
	index := uint8(1)
	for {
		if index >= uint8(6) { break }
		index++
	}
}
func descendingStatic() {
	index := int8(7)
	for {
		if index <= int8(2) { break }
		index--
	}
}
func ascendingDynamic(limit uint32) {
	index := uint32(0)
	for {
		if index >= limit { break }
		index++
	}
}
func dynamicStride(limit uint32) {
	index := uint32(0)
	for {
		if index >= limit { break }
		index += 2
	}
}
func mutatedBound(limit uint32) {
	index := uint32(0)
	for {
		if index >= limit { break }
		limit++
		index++
	}
}
func skippedProgress(limit uint32) {
	index := uint32(0)
	for {
		if index >= limit { break }
		if index == 1 { continue }
		index++
	}
}
func wrongDirection() {
	index := uint32(0)
	for {
		if index <= 5 { break }
		index++
	}
}
func inclusiveWrap() {
	index := uint8(254)
	for {
		if index > uint8(255) { break }
		index++
	}
}
`
	_, file, info := typeCheckLoopSource(t, "break_loops.go", "example.com/break-loops", source)
	want := map[string]struct {
		ok      bool
		count   int
		bounded bool
	}{
		"ascendingStatic":  {ok: true, count: 5, bounded: true},
		"descendingStatic": {ok: true, count: 5, bounded: true},
		"ascendingDynamic": {ok: true},
		"dynamicStride":    {},
		"mutatedBound":     {},
		"skippedProgress":  {},
		"wrongDirection":   {},
		"inclusiveWrap":    {},
	}
	for _, declaration := range file.Decls {
		function, ok := declaration.(*ast.FuncDecl)
		if !ok {
			continue
		}
		expect, tested := want[function.Name.Name]
		if !tested {
			continue
		}
		t.Run(function.Name.Name, func(t *testing.T) {
			if len(function.Body.List) != 2 {
				t.Fatalf("function body has %d statements, want induction declaration and loop", len(function.Body.List))
			}
			loop, ok := function.Body.List[1].(*ast.ForStmt)
			if !ok {
				t.Fatalf("loop statement = %T, want *ast.ForStmt", function.Body.List[1])
			}
			plan, gotOK := planSourceLoop(loop, info, function.Body)
			if gotOK != expect.ok {
				t.Fatalf("planSourceLoop() = (%+v, %t), want ok=%t", plan, gotOK, expect.ok)
			}
			if gotOK && (plan.hasStaticMaximum != expect.bounded || expect.bounded && plan.maximumIterations != expect.count) {
				t.Fatalf("loop plan = %+v, want static=%t count=%d", plan, expect.bounded, expect.count)
			}
		})
	}
}

func TestCompileRangeFuncEntriesIndependently(t *testing.T) {
	for _, entry := range []string{
		"RangeFuncSum",
		"RangeFuncTwoValues",
		"RangeFuncSeq",
		"RangeFuncContinue",
		"RangeFuncBreak",
		"RangeFuncLabeledExit",
		"RangeFuncReturn",
	} {
		t.Run(entry, func(t *testing.T) {
			program, err := testCompileFile("testdata/iterators.go", entry, ebpf.XDP)
			if err != nil {
				t.Fatalf("CompileFile(%s) error = %v", entry, err)
			}
			if program == nil || len(program.Instructions) == 0 {
				t.Fatalf("CompileFile(%s) = %#v, want one nonempty XDP program", entry, program)
			}
		})
	}
}

func TestRangeFuncRejectsDynamicRecursiveAndUnboundedIterators(t *testing.T) {
	for _, tc := range []struct{ entry, want string }{
		{"RangeFuncDynamicRejected", "called function parameters must be supported"},
		{"RangeFuncRecursiveRejected", "recursive calls are not supported"},
		{"RangeFuncUnboundedRejected", "cannot prove loop termination"},
	} {
		t.Run(tc.entry, func(t *testing.T) {
			program, err := testCompileFile("testdata/iterators.go", tc.entry, ebpf.XDP)
			if err == nil || program != nil {
				t.Fatalf("CompileFile() = (%v, %v), want rejection for %s", program, err, tc.entry)
			}
			if !strings.Contains(err.Error(), tc.want) || !strings.Contains(err.Error(), "iterators.go:") {
				t.Fatalf("CompileFile() error = %q, want source-located diagnostic containing %q", err, tc.want)
			}
		})
	}
}

func TestRangeFuncBTFNamesEveryCallbackParameter(t *testing.T) {
	object, err := testCompileObject("testdata/iterators.go", "RangeFuncSum", ebpf.XDP, &Options{License: "GPL", EnableBTF: true})
	if err != nil {
		t.Fatalf("compile range-function entry: %v", err)
	}
	collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("parse range-function ELF and BTF: %v", err)
	}

	sawYieldCallback := false
	for index := range 16 {
		typ, err := collection.Types.AnyTypeByName(fmt.Sprintf("ruraq_func_%d", index))
		if errors.Is(err, btf.ErrNotFound) {
			continue
		}
		if err != nil {
			t.Fatalf("look up generated BTF function %d: %v", index, err)
		}
		function, ok := typ.(*btf.Func)
		if !ok {
			continue
		}
		proto, ok := function.Type.(*btf.FuncProto)
		if !ok {
			continue
		}
		for index, parameter := range proto.Params {
			if parameter.Name == "" {
				t.Errorf("BTF function %q parameter %d has an empty name", function.Name, index)
			}
		}
		if len(proto.Params) != 1 || proto.Return == nil {
			continue
		}
		result, isBool := btf.UnderlyingType(proto.Return).(*btf.Int)
		argument, isUint32 := btf.UnderlyingType(proto.Params[0].Type).(*btf.Int)
		if isBool && isUint32 && result.Encoding == btf.Bool && result.Size == 1 && argument.Name == "uint32" {
			sawYieldCallback = true
		}
	}
	if !sawYieldCallback {
		t.Fatal("BTF has no uint32-to-bool range yield callback")
	}
}

func TestRangeFuncHostReferences(t *testing.T) {
	rangeValues := func(yield func(uint32) bool) {
		for value := uint32(1); value <= 3; value++ {
			if !yield(value) {
				return
			}
		}
	}
	rangeIndexed := func(yield func(uint32, uint32) bool) {
		for index, value := range [3]uint32{1, 2, 3} {
			if !yield(uint32(index), value) {
				return
			}
		}
	}
	tests := []struct {
		name string
		got  uint32
		want uint32
	}{
		{name: "one yielded value", got: func() uint32 {
			var sum uint32
			for value := range rangeValues {
				sum += value
			}
			return sum
		}(), want: 6},
		{name: "two yielded values", got: func() uint32 {
			var weighted uint32
			for index, value := range rangeIndexed {
				weighted += index * value
			}
			return weighted
		}(), want: 8},
		{name: "continue requests another value", got: func() uint32 {
			var sum uint32
			for value := range rangeValues {
				if value == 2 {
					continue
				}
				sum += value
			}
			return sum
		}(), want: 4},
		{name: "break stops the iterator", got: func() uint32 {
			var sum uint32
			for value := range rangeValues {
				sum += value
				if value == 2 {
					break
				}
			}
			return sum
		}(), want: 3},
		{name: "labeled break stops the iterator", got: func() uint32 {
			var sum uint32
		outer:
			for value := range rangeValues {
				if value == 2 {
					break outer
				}
				sum += value
			}
			return sum
		}(), want: 1},
		{name: "return exits the enclosing function", got: func() uint32 {
			for value := range rangeValues {
				if value == 2 {
					return uint32(testXDPDrop)
				}
			}
			return uint32(testXDPPass)
		}(), want: uint32(testXDPDrop)},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			if test.got != test.want {
				t.Fatalf("native Go reference = %d, want %d", test.got, test.want)
			}
		})
	}
}

func TestRangeFuncRejectsIteratorThatIgnoresFalse(t *testing.T) {
	program, err := testCompileFile("testdata/iterators.go", "RangeFuncIgnoringFalseRejected", ebpf.XDP)
	if err == nil || program != nil {
		t.Fatalf("CompileFile() = (%v, %v), want rejection and no program", program, err)
	}
	if !strings.Contains(err.Error(), "iterators.go:") || !strings.Contains(err.Error(), "must branch on every yield result and return without yielding again when it is false") {
		t.Fatalf("CompileFile() error = %q, want source-located iterator protocol diagnostic", err)
	}
}

func TestRangeFuncRejectsIteratorPanic(t *testing.T) {
	program, err := testCompileFile("testdata/iterators.go", "RangeFuncIteratorPanicRejected", ebpf.XDP)
	if err == nil || program != nil {
		t.Fatalf("CompileFile() = (%v, %v), want rejection and no program", program, err)
	}
	if !strings.Contains(err.Error(), "iterators.go:") || !strings.Contains(err.Error(), "panic") {
		t.Fatalf("CompileFile() error = %q, want source-located panic diagnostic", err)
	}
}

// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package internal

import (
	"bytes"
	"go/token"
	"go/types"
	"path/filepath"
	"reflect"
	"strings"
	"testing"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/asm"
	"github.com/cilium/ebpf/btf"
)

func TestCompileMethodExpressions(t *testing.T) {
	for _, entry := range []string{"MethodExpressionValueReceiver", "MethodExpressionPointerReceiver"} {
		t.Run(entry, func(t *testing.T) {
			program, err := testCompileFile("testdata/calls.go", entry, ebpf.XDP)
			if err != nil {
				t.Fatalf("compile method expression: %v", err)
			}
			if program == nil || program.Type != ebpf.XDP || len(program.Instructions) == 0 {
				t.Fatalf("program = %#v, want nonempty XDP program", program)
			}
			directCalls := 0
			for index := range program.Instructions {
				instruction := &program.Instructions[index]
				if instruction.IsFunctionCall() {
					directCalls++
				}
				if instruction.OpCode.JumpOp() == asm.Call && !instruction.IsFunctionCall() &&
					!instruction.IsKfuncCall() && !instruction.IsBuiltinCall() {
					t.Fatalf("instruction %d uses an unsupported indirect BPF call: %s", index, instruction)
				}
			}
			if directCalls == 0 {
				t.Fatal("method expression lowering emitted no direct BPF subprogram call")
			}

			object, err := testCompileObject("testdata/calls.go", entry, ebpf.XDP, &Options{License: "GPL", EnableBTF: true})
			if err != nil {
				t.Fatalf("CompileObject() error = %v", err)
			}
			collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
			if err != nil {
				t.Fatalf("parse compiled object: %v", err)
			}
			objectProgram := collection.Programs[entry]
			if objectProgram == nil || len(objectProgram.Instructions) == 0 {
				t.Fatalf("object program = %#v, want nonempty entry %q", objectProgram, entry)
			}
			if _, err := collection.Types.AnyTypeByName("ruraq_func_0"); err != nil {
				t.Fatalf("object has no BTF entry function: %v", err)
			}
		})
	}
}

func TestBuildModuleIRKeepsFallbackForOutOfModuleCallbacks(t *testing.T) {
	for _, entry := range []string{"EscapeNoEscapeEntry", "LargeLocalScratchpadGlobalEscape"} {
		t.Run(entry, func(t *testing.T) {
			module := buildIRFixtureFrom(t, "testdata/memory.go", entry)
			if module == nil || module.Entry == nil {
				t.Fatal("BuildModuleIR returned no entry function")
			}
		})
	}
}

func TestFunctionValuePlanUsesFrontendFallbackForOutOfModuleCallback(t *testing.T) {
	callbackType := types.NewSignatureType(nil, nil, nil, types.NewTuple(), types.NewTuple(), false)
	consumerParameter := types.NewVar(token.NoPos, nil, "callback", callbackType)
	consumer := &FunctionIR{
		ID:        0,
		Name:      "consume",
		RelName:   "consume",
		Signature: types.NewSignatureType(nil, nil, nil, types.NewTuple(consumerParameter), types.NewTuple(), false),
		Params:    []ValueID{1},
	}
	parameter := &ValueIR{ID: 1, Kind: ValParam, Name: "callback", Type: callbackType, Function: consumer}
	consumer.Values = []*ValueIR{nil, parameter}

	caller := &FunctionIR{ID: 1, Name: "caller", RelName: "caller"}
	externalCallback := &ValueIR{
		ID:       1,
		Kind:     ValFunc,
		Name:     "packageCallback",
		Type:     callbackType,
		Function: caller,
		ExtFunc:  &ExternalFunc{Signature: callbackType},
	}
	caller.Values = []*ValueIR{nil, externalCallback}

	module := &ModuleIR{
		Entry:     caller,
		Functions: []*FunctionIR{consumer, caller},
		CallEdges: []*CallEdgeIR{{
			Caller:    caller,
			Callee:    consumer,
			Kind:      CallDirect,
			Arguments: []ValueID{externalCallback.ID},
		}},
	}
	plans, err := planFunctionValueParametersIR(module)
	if err != nil {
		t.Fatalf("planFunctionValueParametersIR: %v", err)
	}
	if len(plans) != 0 {
		t.Fatalf("IR plans = %d, want no plan for an out-of-module callback", len(plans))
	}
}

func TestFunctionValuePlanIgnoresCallbacksFromUnreachableEntries(t *testing.T) {
	callbackType := types.NewSignatureType(nil, nil, nil, types.NewTuple(), types.NewTuple(), false)
	parameterObject := types.NewVar(token.NoPos, nil, "callback", callbackType)
	consumer := &FunctionIR{
		ID:        1,
		Name:      "consume",
		RelName:   "consume",
		Signature: types.NewSignatureType(nil, nil, nil, types.NewTuple(parameterObject), types.NewTuple(), false),
		Params:    []ValueID{1},
	}
	parameter := &ValueIR{ID: 1, Kind: ValParam, Name: "callback", Type: callbackType, Function: consumer}
	callbackCall := &InstructionIR{Operation: IROpCall, Call: &CallCommonIR{Value: parameter.ID}}
	parameter.Users = []*InstructionIR{callbackCall}
	consumer.Values = []*ValueIR{nil, parameter}

	entry := &FunctionIR{ID: 0, Name: "entry", RelName: "entry"}
	unrelatedEntry := &FunctionIR{ID: 2, Name: "other", RelName: "other"}
	callbackA := &FunctionIR{ID: 3, Name: "callbackA", RelName: "callbackA", Signature: callbackType}
	callbackB := &FunctionIR{ID: 4, Name: "callbackB", RelName: "callbackB", Signature: callbackType}
	callbackAValue := &ValueIR{ID: 1, Kind: ValFunc, Name: callbackA.Name, Type: callbackType, Function: entry, Callee: callbackA}
	callbackBValue := &ValueIR{ID: 1, Kind: ValFunc, Name: callbackB.Name, Type: callbackType, Function: unrelatedEntry, Callee: callbackB}
	entry.Values = []*ValueIR{nil, callbackAValue}
	unrelatedEntry.Values = []*ValueIR{nil, callbackBValue}

	module := &ModuleIR{
		Entry:     entry,
		Functions: []*FunctionIR{entry, consumer, unrelatedEntry, callbackA, callbackB},
		CallEdges: []*CallEdgeIR{
			{Caller: entry, Callee: consumer, Kind: CallDirect, Arguments: []ValueID{callbackAValue.ID}},
			{Caller: unrelatedEntry, Callee: consumer, Kind: CallDirect, Arguments: []ValueID{callbackBValue.ID}},
		},
	}

	reachable := callbackPlanningReachableFunctions(module)
	if !reachable[callbackA] || reachable[unrelatedEntry] || reachable[callbackB] {
		t.Fatalf("callback reachability: entry target=%v unrelated caller=%v target=%v", reachable[callbackA], reachable[unrelatedEntry], reachable[callbackB])
	}
	plans, err := planFunctionValueParametersIR(module)
	if err != nil {
		t.Fatalf("planFunctionValueParametersIR: %v", err)
	}
	plan, ok := plans[parameter]
	if !ok || plan.Target != callbackA {
		t.Fatalf("callback plan = (%v, %v), want target %s", plan.Target, ok, callbackA.RelName)
	}
}

func TestCompileMethodExpressionDispatchesFiniteTargetSet(t *testing.T) {
	program, err := testCompileFile("testdata/calls.go", "MethodExpressionFiniteTargetSet", ebpf.XDP)
	if err != nil || program == nil || len(program.Instructions) == 0 {
		t.Fatalf("CompileFile() = (%v, %v), want finite method-expression dispatch", program, err)
	}
	directCalls := 0
	for _, instruction := range program.Instructions {
		if instruction.IsFunctionCall() {
			directCalls++
		}
	}
	if directCalls < 2 {
		t.Fatalf("finite method-expression dispatch emitted %d direct calls, want both targets", directCalls)
	}
}

func TestCompileMethodValueCaptureSemantics(t *testing.T) {
	for _, entry := range []string{"MethodValueSavedValueReceiver", "MethodValueSavedPointerReceiver"} {
		t.Run(entry, func(t *testing.T) {
			program, err := testCompileFile("testdata/calls.go", entry, ebpf.XDP)
			if err != nil {
				t.Fatalf("compile method value: %v", err)
			}
			if program == nil || program.Type != ebpf.XDP || len(program.Instructions) == 0 {
				t.Fatalf("program = %#v, want nonempty XDP program", program)
			}
			directCalls := 0
			for index := range program.Instructions {
				instruction := &program.Instructions[index]
				if instruction.IsFunctionCall() {
					directCalls++
				}
				if instruction.OpCode.JumpOp() == asm.Call && !instruction.IsFunctionCall() &&
					!instruction.IsKfuncCall() && !instruction.IsBuiltinCall() {
					t.Fatalf("instruction %d uses an unsupported indirect BPF call: %s", index, instruction)
				}
			}
			if directCalls == 0 {
				t.Fatal("method value lowering emitted no direct BPF subprogram call")
			}
			object, err := testCompileObject("testdata/calls.go", entry, ebpf.XDP, &Options{License: "GPL", EnableBTF: true})
			if err != nil {
				t.Fatalf("CompileObject() error = %v", err)
			}
			collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
			if err != nil {
				t.Fatalf("parse compiled object: %v", err)
			}
			if objectProgram := collection.Programs[entry]; objectProgram == nil || len(objectProgram.Instructions) == 0 {
				t.Fatalf("object program = %#v, want nonempty entry %q", objectProgram, entry)
			}
			if _, err := collection.Types.AnyTypeByName("ruraq_func_0"); err != nil {
				t.Fatalf("object has no BTF entry function: %v", err)
			}
		})
	}
}

type methodExpressionReference uint32

func (number methodExpressionReference) Add(value uint32) methodExpressionReference {
	return number + methodExpressionReference(value)
}

func (number methodExpressionReference) Sub(value uint32) methodExpressionReference {
	return number - methodExpressionReference(value)
}

func (number *methodExpressionReference) Increment() uint32 {
	(*number)++
	return uint32(*number)
}

func TestMethodExpressionHostReference(t *testing.T) {
	add := methodExpressionReference.Add
	if got, want := uint32(add(7, 11)), uint32(18); got != want {
		t.Fatalf("value-receiver method expression = %d, want %d", got, want)
	}

	increment := (*methodExpressionReference).Increment
	number := methodExpressionReference(5)
	result := increment(&number) + uint32(number)
	if got, want := result, uint32(12); got != want {
		t.Fatalf("pointer-receiver method expression = %d, want %d", got, want)
	}

	operations := []func(methodExpressionReference, uint32) methodExpressionReference{
		methodExpressionReference.Add,
		methodExpressionReference.Sub,
	}
	for _, test := range []struct {
		name      string
		operation int
		want      uint32
	}{
		{name: "finite Add target", operation: 0, want: 25},
		{name: "finite Sub target", operation: 1, want: 15},
	} {
		t.Run(test.name, func(t *testing.T) {
			if got := uint32(operations[test.operation](20, 5)); got != test.want {
				t.Fatalf("native method-expression result = %d, want %d", got, test.want)
			}
		})
	}
}

func TestMethodValueCaptureHostReference(t *testing.T) {
	number := methodExpressionReference(7)
	add := number.Add
	number = 100
	if got, want := uint32(add(11)), uint32(18); got != want {
		t.Fatalf("saved value-receiver method value = %d, want %d", got, want)
	}

	number = 5
	increment := number.Increment
	if got, want := increment()+uint32(number), uint32(12); got != want {
		t.Fatalf("saved pointer-receiver method value = %d, want %d", got, want)
	}
}

func TestVariadicHostReferences(t *testing.T) {
	t.Run("empty non-nil spread preserves slice identity", func(t *testing.T) {
		values := make([]uint32, 0)
		got := variadicReferenceIsNil(values...)
		if got {
			t.Fatal("expanded non-nil empty slice became nil")
		}
	})
	t.Run("fixed prefix and expanded backing", func(t *testing.T) {
		values := []uint32{2, 3, 5}
		got := variadicReferenceWithPrefix(7, values...)
		if got != 30 {
			t.Fatalf("variadic result = %d, want 30", got)
		}
	})
	t.Run("argument expressions are evaluated left to right", func(t *testing.T) {
		var sequence uint32
		got := variadicReferenceWeighted(
			variadicReferenceNext(&sequence, 1),
			variadicReferenceNext(&sequence, 2),
			variadicReferenceNext(&sequence, 3),
		)
		if got != 14 || sequence != 123 {
			t.Fatalf("variadic result/order = %d/%d, want 14/123", got, sequence)
		}
	})
	t.Run("named scalar element type", func(t *testing.T) {
		got := variadicReferenceWordSum(variadicReferenceWord(4), variadicReferenceWord(6))
		if got != 10 {
			t.Fatalf("variadic named-element sum = %d, want 10", got)
		}
	})
}

type variadicReferenceWord uint32

func variadicReferenceIsNil(values ...uint32) bool { return values == nil }

func variadicReferenceWithPrefix(prefix uint32, values ...uint32) uint32 {
	for index, value := range values {
		prefix += uint32(index+1) * value
	}
	return prefix
}

func variadicReferenceNext(sequence *uint32, value uint32) uint32 {
	*sequence = *sequence*10 + value
	return value
}

func variadicReferenceWeighted(values ...uint32) uint32 {
	if len(values) != 3 {
		return 0
	}
	return values[0] + 2*values[1] + 3*values[2]
}

func variadicReferenceWordSum(values ...variadicReferenceWord) variadicReferenceWord {
	var sum variadicReferenceWord
	for _, value := range values {
		sum += value
	}
	return sum
}

func TestCompileStaticTypeAssertions(t *testing.T) {
	for _, entry := range []string{
		"TypeAssertKnownSuccess",
		"TypeAssertKnownFailureCommaOK",
		"TypeAssertClosedWorldPhi",
		"TypeSwitchClosedScalarSet",
		"TypeSwitchGroupedScalarCases",
	} {
		t.Run(entry, func(t *testing.T) {
			program, err := testCompileFile("testdata/calls.go", entry, ebpf.XDP)
			if err != nil {
				t.Fatal(err)
			}
			if program == nil || program.Type != ebpf.XDP || len(program.Instructions) == 0 {
				t.Fatalf("compiled program = %#v, want a non-empty XDP program", program)
			}
			object, err := testCompileObject("testdata/calls.go", entry, ebpf.XDP, &Options{License: "GPL", EnableBTF: true})
			if err != nil {
				t.Fatalf("CompileObject() error = %v", err)
			}
			collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
			if err != nil {
				t.Fatalf("parse compiled object: %v", err)
			}
			if objectProgram := collection.Programs[entry]; objectProgram == nil || len(objectProgram.Instructions) == 0 {
				t.Fatalf("object program = %#v, want non-empty program %q", objectProgram, entry)
			}
			typ, err := collection.Types.AnyTypeByName("ruraq_func_0")
			if err != nil {
				t.Fatalf("look up entry BTF function: %v", err)
			}
			if _, ok := typ.(*btf.Func); !ok {
				t.Fatalf("entry BTF type = %T, want *btf.Func", typ)
			}
		})
	}
	program, err := testCompileFile("testdata/calls.go", "TypeAssertClosedWorldMayPanicRejected", ebpf.XDP)
	if err == nil || program != nil || !strings.Contains(err.Error(), "type assertion may panic and requires Go panic/recovery semantics") {
		t.Fatalf("CompileFile() = (%v, %v), want source-located rejection for a possibly failing assertion", program, err)
	}
	if !strings.Contains(err.Error(), "calls.go:") {
		t.Fatalf("CompileFile() error = %q, want source position", err)
	}
}

func TestTypeSwitchGroupedScalarCasesHostReference(t *testing.T) {
	type scalar interface{} // The host oracle intentionally uses dynamic interface values.
	type first uint32
	type second uint32
	type fallback uint32
	tests := []struct {
		value scalar
		want  uint32
	}{
		{value: first(19), want: 10},
		{value: second(119), want: 10},
		{value: fallback(219), want: 20},
	}
	for _, test := range tests {
		var got uint32
		switch test.value.(type) {
		case first, second:
			got = 10
		default:
			got = 20
		}
		if got != test.want {
			t.Fatalf("host type-switch result for %T = %d, want %d", test.value, got, test.want)
		}
	}
}

type hostClosedFirstAdder uint32

func (value hostClosedFirstAdder) Add(delta uint32) uint32 {
	return uint32(value) + delta
}

type hostClosedSecondAdder uint32

func (value hostClosedSecondAdder) Add(delta uint32) uint32 {
	return uint32(value) + delta + 100
}

type hostInterfaceSnapshotNumber uint32

func (number hostInterfaceSnapshotNumber) Add(value uint32) uint32 {
	return uint32(number) + value
}

func TestStaticInterfaceCallAfterMutationHostReference(t *testing.T) {
	type adder interface {
		Add(uint32) uint32
	}
	for input := uint32(0); input <= 255; input++ {
		number := hostInterfaceSnapshotNumber(input)
		var value adder = number
		number += 3

		got := value.Add(uint32(number))
		want := input*2 + 3
		if got != want {
			t.Fatalf("interface receiver snapshot for input %d = %d, want %d", input, got, want)
		}
	}
}

func TestClosedInterfaceDispatchHostReference(t *testing.T) {
	type adder interface {
		Add(uint32) uint32
	}
	var tests = []struct {
		condition uint8
		want      uint32
	}{
		{condition: 0, want: 4},
		{condition: 1, want: 105},
		{condition: 255, want: 105},
	}
	for _, test := range tests {
		var value adder
		if test.condition == 0 {
			value = hostClosedFirstAdder(1)
		} else {
			value = hostClosedSecondAdder(2)
		}
		got := value.Add(3)
		if got != test.want {
			t.Fatalf("host interface dispatch for condition %d = %d, want %d", test.condition, got, test.want)
		}
	}
}

func TestCompileObjectKeepsImportedSubprogramCalls(t *testing.T) {
	moduleRoot := materializeModule(t, "module_import_external")
	path := filepath.Join(moduleRoot, "app", "kernel", "entry.go")
	object, err := testCompileObject(path, "ImportedEntry", ebpf.TracePoint, &Options{
		License: "GPL",
	})
	if err != nil {
		t.Fatal(err)
	}
	collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatal(err)
	}
	program := collection.Programs["ImportedEntry"]
	if program == nil {
		t.Fatalf("program names = %v, want ImportedEntry", collection.Programs)
	}
	calls := localCallCount(program.Instructions)
	if calls != 6 {
		t.Fatalf("BPF subprogram calls = %d, want six", calls)
	}
	inMemory, err := testCompileFile(path, "ImportedEntry", ebpf.TracePoint)
	if err != nil {
		t.Fatal(err)
	}
	if got, want := localCallReferences(program.Instructions), localCallReferences(inMemory.Instructions); !reflect.DeepEqual(got, want) {
		t.Fatalf("round-trip subprogram references differ:\n got %v\nwant %v", got, want)
	}
}

func localCallReferences(instructions asm.Instructions) map[string]int {
	references := make(map[string]int)
	for _, instruction := range instructions {
		if instruction.OpCode.JumpOp() == asm.Call && instruction.Reference() != "" {
			references[instruction.Reference()]++
		}
	}
	return references
}

func TestCompileClosedFunctionValueCalls(t *testing.T) {
	for _, entry := range []string{"IndirectFunctionStaticValue", "IndirectFunctionClosedPhi"} {
		t.Run(entry, func(t *testing.T) {
			program, err := compileTestProgram(t, "testdata/calls.go", entry, ebpf.XDP)
			if err != nil {
				t.Fatalf("compile %s: %v", entry, err)
			}
			if program == nil || len(program.Instructions) == 0 {
				t.Fatalf("compiled program = %#v, want nonempty XDP program", program)
			}
			directCalls := 0
			for _, instruction := range program.Instructions {
				if instruction.IsFunctionCall() {
					directCalls++
				}
			}
			wantCalls := 1
			if entry == "IndirectFunctionClosedPhi" {
				wantCalls = 2
			}
			if directCalls != wantCalls {
				t.Fatalf("direct subprogram calls = %d, want %d", directCalls, wantCalls)
			}

			object, err := testCompileObject("testdata/calls.go", entry, ebpf.XDP, &Options{License: "GPL", EnableBTF: true})
			if err != nil {
				t.Fatalf("compile BTF-enabled ELF: %v", err)
			}
			collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
			if err != nil {
				t.Fatalf("parse ELF: %v", err)
			}
			objectProgram := collection.Programs[entry]
			if objectProgram == nil || len(objectProgram.Instructions) == 0 {
				t.Fatalf("ELF entry = %#v, want nonempty program %q", objectProgram, entry)
			}
		})
	}
}

func TestCompileClosedFunctionValueCallsRejectOpenTargetSet(t *testing.T) {
	program, err := compileTestProgram(t, "testdata/calls.go", "IndirectFunctionNilTarget", ebpf.XDP)
	if err == nil || program != nil || !strings.Contains(err.Error(), "call target is not statically resolvable") ||
		!strings.Contains(err.Error(), "calls.go:") {
		t.Fatalf("compile nil-containing function target set = (%v, %v), want source-located rejection", program, err)
	}
}

func TestClosedFunctionValueNativeReference(t *testing.T) {
	operations := []func(uint32) uint32{
		func(value uint32) uint32 { return value + 1 },
		func(value uint32) uint32 { return value * 3 },
	}
	for _, test := range []struct {
		name string
		mode uint32
		want uint32
	}{
		{name: "first Phi edge", mode: 0, want: 8},
		{name: "second Phi edge", mode: 1, want: 21},
	} {
		t.Run(test.name, func(t *testing.T) {
			operation := operations[0]
			if test.mode != 0 {
				operation = operations[1]
			}
			if got := operation(7); got != test.want {
				t.Fatalf("native function-value result = %d, want %d", got, test.want)
			}
		})
	}
}

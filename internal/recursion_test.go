// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package internal

import (
	"bytes"
	"go/constant"
	"strings"
	"testing"

	"github.com/cilium/ebpf"
)

func TestConstantRecursionEvaluatorUsesModuleIR(t *testing.T) {
	module := buildIRFixtureUnchecked(t, "testdata/recursion.go", "FactorialBoundedInput")
	var recursive *FunctionIR
	for _, function := range module.Functions {
		if function.Name == "factorialRecursive" {
			recursive = function
			break
		}
	}
	if recursive == nil || recursive.Source == nil || recursive.Source.TypesSizes == nil {
		t.Fatal("IR fixture has no factorialRecursive function with source type sizes")
	}

	evaluator := constantRecursionEvaluator{sizes: recursive.Source.TypesSizes}
	results, err := evaluator.call(recursive, []constant.Value{constant.MakeUint64(5)}, 0)
	if err != nil {
		t.Fatalf("evaluate factorialRecursive(5) in IR: %v", err)
	}
	if len(results) != 1 {
		t.Fatalf("IR evaluation returned %d values, want one", len(results))
	}
	got, ok := constant.Uint64Val(results[0])
	if !ok || got != 120 {
		t.Fatalf("IR evaluation returned %v, want uint32(120)", results[0])
	}
}

func TestCompileConstantFiniteRecursion(t *testing.T) {
	for _, test := range []struct {
		file  string
		entry string
		kind  ebpf.ProgramType
	}{
		{file: "testdata/recursion.go", entry: "FactorialConstants", kind: ebpf.XDP},
		{file: "testdata/recursion.go", entry: "MutualRecursionConstants", kind: ebpf.XDP},
		{file: "testdata/recursion.go", entry: "FactorialBoundedInput", kind: ebpf.XDP},
		{file: "testdata/recursion.go", entry: "MutualRecursionBoundedInput", kind: ebpf.XDP},
		{file: "testdata/semantic.go", entry: "ReachableMutualRecursion", kind: ebpf.TracePoint},
	} {
		t.Run(test.entry, func(t *testing.T) {
			program, err := testCompileFile(test.file, test.entry, test.kind)
			if err != nil || program == nil {
				t.Fatalf("CompileFile() = (%v, %v), want finite recursive source to compile", program, err)
			}
			if program.Type != test.kind {
				t.Fatalf("program type = %v, want %v", program.Type, test.kind)
			}
			for _, instruction := range program.Instructions {
				if instruction.IsFunctionCall() {
					t.Fatalf("constant-specialized entry retains BPF subprogram call %q", instruction.Reference())
				}
			}
		})
	}
}

func TestCompileRejectsUnboundedOrNonTerminatingRecursion(t *testing.T) {
	for _, entry := range []string{
		"UnboundedRecursiveInput", "UnboundedMutualRecursiveInput", "NonTerminatingConstantRecursion",
		"FactorialBeyondSpecializationLimit", "FactorialBeyondDepthBudget",
	} {
		t.Run(entry, func(t *testing.T) {
			program, err := testCompileFile("testdata/recursion.go", entry, ebpf.XDP)
			if err == nil || program != nil || !strings.Contains(err.Error(), "recursive calls are not supported") || !strings.Contains(err.Error(), "recursion.go:") {
				t.Fatalf("CompileFile() = (%v, %v), want source-located rejection of dynamic recursion", program, err)
			}
		})
	}
}

func TestCompileFiniteRecursionELFRoundTrip(t *testing.T) {
	for _, entry := range []string{"FactorialConstants", "MutualRecursionConstants", "FactorialBoundedInput", "MutualRecursionBoundedInput"} {
		t.Run(entry, func(t *testing.T) {
			object, err := testCompileObject("testdata/recursion.go", entry, ebpf.XDP, &Options{
				License:   "GPL",
				EnableBTF: true,
			})
			if err != nil {
				t.Fatalf("CompileObject() error = %v", err)
			}
			collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
			if err != nil {
				t.Fatalf("LoadCollectionSpecFromReader() error = %v", err)
			}
			if collection.Programs[entry] == nil {
				t.Fatalf("ELF object does not contain entry %q", entry)
			}
		})
	}
}

func TestFiniteRecursionFactorialHostReference(t *testing.T) {
	want := uint32(1)
	for n := uint32(0); n <= 15; n++ {
		if n > 1 {
			want *= n
		}
		if got := factorialReference(n); got != want {
			t.Fatalf("factorialReference(%d) = %d, want %d", n, got, want)
		}
	}
}

func TestFiniteRecursionMutualHostReference(t *testing.T) {
	for n, want := range []uint32{1, 0, 1, 0, 1, 0, 1, 0, 1} {
		if got := evenRecursiveReference(uint32(n)); got != want {
			t.Fatalf("evenRecursiveReference(%d) = %d, want %d", n, got, want)
		}
	}
}

func factorialReference(n uint32) uint32 {
	if n <= 1 {
		return 1
	}
	return n * factorialReference(n-1)
}

func evenRecursiveReference(n uint32) uint32 {
	if n == 0 {
		return 1
	}
	return oddRecursiveReference(n - 1)
}

func oddRecursiveReference(n uint32) uint32 {
	if n == 0 {
		return 0
	}
	return evenRecursiveReference(n - 1)
}

func TestSemanticValidationAllowsConstantMutualRecursion(t *testing.T) {
	spec, err := testCompileFile("testdata/semantic.go", "ReachableMutualRecursion", ebpf.TracePoint)
	if err != nil || spec == nil {
		t.Fatalf("CompileFile() = (%v, %v), want constant mutual recursion to be specialized", spec, err)
	}
}

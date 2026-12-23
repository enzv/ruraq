// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package internal

import (
	"bytes"
	"math"
	"testing"

	"github.com/cilium/ebpf"

	"ruraq.dev/internal/bpf"
	"github.com/cilium/ebpf/btf"
)

var floatArithmeticEntries = [...]string{
	"Float32Add",
	"Float32Subtract",
	"Float32Multiply",
	"Float32Divide",
	"Float64Add",
	"Float64Subtract",
	"Float64Multiply",
	"Float64Divide",
}

type floatArithmeticInput struct {
	name        string
	left, right uint64
}

var float32ArithmeticInputs = [...]floatArithmeticInput{
	{name: "positive zeros", left: 0, right: 0},
	{name: "negative zeros", left: 0x80000000, right: 0x80000000},
	{name: "opposite zeros", left: 0x80000000, right: 0},
	{name: "minimum subnormals", left: 1, right: 1},
	{name: "subnormal cancellation", left: 0x800002, right: 0x800001},
	{name: "normal and subnormal", left: 0x00800000, right: 1},
	{name: "finite and negative", left: 0x3fc00000, right: 0xc0000000},
	{name: "minimum subnormal times or divided by one half", left: 1, right: 0x3f000000},
	{name: "three subnormals times or divided by one half", left: 3, right: 0x3f000000},
	{name: "minimum normal times or divided by one half", left: 0x00800000, right: 0x3f000000},
	{name: "finite and zero", left: 0x3f800000, right: 0},
	{name: "zero and zero", left: 0, right: 0},
	{name: "infinity and zero", left: 0x7f800000, right: 0},
	{name: "zero and infinity", left: 0, right: 0x7f800000},
	{name: "round tie even", left: 0x3f800000, right: 0x33800000},
	{name: "round tie odd", left: 0x3f800001, right: 0x33800000},
	{name: "negative cancellation", left: 0xbf800000, right: 0x3f800000},
	{name: "large exponent gap", left: 0x7e800000, right: 1},
	{name: "overflow", left: 0x7f7fffff, right: 0x7f7fffff},
	{name: "finite overflow boundary", left: 0x7f7fffff, right: 0x40000000},
	{name: "same infinities", left: 0x7f800000, right: 0x7f800000},
	{name: "opposite infinities", left: 0x7f800000, right: 0xff800000},
	{name: "quiet NaN", left: 0x7fc12345, right: 0x3f800000},
	{name: "signaling NaN", left: 0x7f812345, right: 0x3f800000},
}

var float64ArithmeticInputs = [...]floatArithmeticInput{
	{name: "positive zeros", left: 0, right: 0},
	{name: "negative zeros", left: 0x8000000000000000, right: 0x8000000000000000},
	{name: "opposite zeros", left: 0x8000000000000000, right: 0},
	{name: "minimum subnormals", left: 1, right: 1},
	{name: "subnormal cancellation", left: 0x000fffffffffffff, right: 0x000ffffffffffffe},
	{name: "normal and subnormal", left: 0x0010000000000000, right: 1},
	{name: "finite and negative", left: 0x3ff8000000000000, right: 0xc000000000000000},
	{name: "minimum subnormal times or divided by one half", left: 1, right: 0x3fe0000000000000},
	{name: "three subnormals times or divided by one half", left: 3, right: 0x3fe0000000000000},
	{name: "minimum normal times or divided by one half", left: 0x0010000000000000, right: 0x3fe0000000000000},
	{name: "finite and zero", left: 0x3ff0000000000000, right: 0},
	{name: "zero and zero", left: 0, right: 0},
	{name: "infinity and zero", left: 0x7ff0000000000000, right: 0},
	{name: "zero and infinity", left: 0, right: 0x7ff0000000000000},
	{name: "round tie even", left: 0x3ff0000000000000, right: 0x3ca0000000000000},
	{name: "round tie odd", left: 0x3ff0000000000001, right: 0x3ca0000000000000},
	{name: "negative cancellation", left: 0xbff0000000000000, right: 0x3ff0000000000000},
	{name: "large exponent gap", left: 0x7fd0000000000000, right: 1},
	{name: "float32-derived exponent extremes", left: 0x47efffffe0000000, right: 0x36a0000000000000},
	{name: "overflow", left: 0x7fefffffffffffff, right: 0x7fefffffffffffff},
	{name: "finite overflow boundary", left: 0x7fefffffffffffff, right: 0x4000000000000000},
	{name: "same infinities", left: 0x7ff0000000000000, right: 0x7ff0000000000000},
	{name: "opposite infinities", left: 0x7ff0000000000000, right: 0xfff0000000000000},
	{name: "quiet NaN", left: 0x7ff8123456789abc, right: 0x3ff0000000000000},
	{name: "signaling NaN", left: 0x7ff0123456789abc, right: 0x3ff0000000000000},
}

func TestCompileFloatArithmeticEntries(t *testing.T) {
	for _, entry := range floatArithmeticEntries {
		t.Run(entry, func(t *testing.T) {
			program, err := testCompileFile("testdata/float.go", entry, ebpf.XDP)
			if err != nil {
				t.Fatal(err)
			}
			if program == nil || len(program.Instructions) == 0 {
				t.Fatal("compiled program has no instructions")
			}
		})
	}
}

func TestCompileFloatArithmeticBTFELFRoundTrip(t *testing.T) {
	for _, entry := range floatArithmeticEntries {
		entry := entry
		t.Run(entry, func(t *testing.T) {
			object, err := testCompileObject("testdata/float.go", entry, ebpf.XDP,
				&Options{License: "GPL", EnableBTF: true})
			if err != nil {
				t.Fatalf("compile %s BTF object: %v", entry, err)
			}
			collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
			if err != nil {
				t.Fatalf("parse %s BTF object: %v", entry, err)
			}
			program := collection.Programs[entry]
			if program == nil || len(program.Instructions) == 0 {
				t.Fatalf("BTF object has no executable %s program", entry)
			}
			hasFunction, hasPrototype := false, false
			for btfType, err := range collection.Types.All() {
				if err != nil {
					t.Fatalf("iterate %s BTF types: %v", entry, err)
				}
				switch btfType.(type) {
				case *btf.Func:
					hasFunction = true
				case *btf.FuncProto:
					hasPrototype = true
				}
			}
			if !hasFunction || !hasPrototype {
				t.Fatalf("BTF object for %s has function=%t prototype=%t, want both", entry, hasFunction, hasPrototype)
			}
		})
	}
}

func TestFloatArithmeticExpectedValuesMatchGo(t *testing.T) {
	for _, test := range float32ArithmeticInputs {
		left, right := math.Float32frombits(uint32(test.left)), math.Float32frombits(uint32(test.right))
		checkFloat32Result(t, "add", uint32(test.left), uint32(test.right), bpf.SoftFloatAdd32(uint32(test.left), uint32(test.right)), math.Float32bits(left+right))
		checkFloat32Result(t, "subtract", uint32(test.left), uint32(test.right), bpf.SoftFloatSub32(uint32(test.left), uint32(test.right)), math.Float32bits(left-right))
		checkFloat32Result(t, "multiply", uint32(test.left), uint32(test.right), bpf.SoftFloatMul32(uint32(test.left), uint32(test.right)), math.Float32bits(left*right))
		checkFloat32Result(t, "divide", uint32(test.left), uint32(test.right), bpf.SoftFloatDiv32(uint32(test.left), uint32(test.right)), math.Float32bits(left/right))
	}
	for _, test := range float64ArithmeticInputs {
		left, right := math.Float64frombits(test.left), math.Float64frombits(test.right)
		checkFloat64Result(t, "add", test.left, test.right, bpf.SoftFloatAdd64(test.left, test.right), math.Float64bits(left+right))
		checkFloat64Result(t, "subtract", test.left, test.right, bpf.SoftFloatSub64(test.left, test.right), math.Float64bits(left-right))
		checkFloat64Result(t, "multiply", test.left, test.right, bpf.SoftFloatMul64(test.left, test.right), math.Float64bits(left*right))
		checkFloat64Result(t, "divide", test.left, test.right, bpf.SoftFloatDiv64(test.left, test.right), math.Float64bits(left/right))
	}
}

func checkFloat32Result(t *testing.T, operation string, left, right, got, want uint32) {
	t.Helper()
	if math.IsNaN(float64(math.Float32frombits(want))) {
		if !math.IsNaN(float64(math.Float32frombits(got))) {
			t.Fatalf("SoftFloat32 %s(%08x, %08x) = %08x, want a NaN", operation, left, right, got)
		}
		return
	}
	if got != want {
		t.Fatalf("SoftFloat32 %s(%08x, %08x) = %08x, want %08x", operation, left, right, got, want)
	}
}

func checkFloat64Result(t *testing.T, operation string, left, right, got, want uint64) {
	t.Helper()
	if math.IsNaN(math.Float64frombits(want)) {
		if !math.IsNaN(math.Float64frombits(got)) {
			t.Fatalf("SoftFloat64 %s(%016x, %016x) = %016x, want a NaN", operation, left, right, got)
		}
		return
	}
	if got != want {
		t.Fatalf("SoftFloat64 %s(%016x, %016x) = %016x, want %016x", operation, left, right, got, want)
	}
}

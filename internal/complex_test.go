// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package internal

import (
	"bytes"
	"testing"

	"github.com/cilium/ebpf"
)

var complexArithmeticEntries = [...]string{
	"Complex64Add",
	"Complex64Subtract",
	"Complex64Multiply",
	"Complex64Divide",
	"Complex128Add",
	"Complex128Subtract",
	"Complex128Multiply",
	"Complex128Divide",
}

func TestCompileComplexArithmeticEntries(t *testing.T) {
	for _, entry := range complexArithmeticEntries {
		t.Run(entry, func(t *testing.T) {
			program, err := testCompileFile("testdata/complex.go", entry, ebpf.XDP)
			if err != nil {
				t.Fatal(err)
			}
			if program == nil || len(program.Instructions) == 0 {
				t.Fatal("compiled program has no instructions")
			}
		})
	}
}

func TestCompileComplexArithmeticBTFELFRoundTrip(t *testing.T) {
	for _, entry := range complexArithmeticEntries {
		t.Run(entry, func(t *testing.T) {
			object, err := testCompileObject("testdata/complex.go", entry, ebpf.XDP,
				&Options{License: "GPL", EnableBTF: true})
			if err != nil {
				t.Fatalf("compile BTF object: %v", err)
			}
			collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
			if err != nil {
				t.Fatalf("parse BTF object: %v", err)
			}
			if program := collection.Programs[entry]; program == nil || len(program.Instructions) == 0 {
				t.Fatalf("BTF object has no executable %s program", entry)
			}
		})
	}
}

var complexWidthConversionEntries = [...]string{"Complex64To128", "Complex128To64"}

func TestCompileComplexWidthConversions(t *testing.T) {
	for _, entry := range complexWidthConversionEntries {
		t.Run(entry, func(t *testing.T) {
			program, err := testCompileFile("testdata/complex.go", entry, ebpf.XDP)
			if err != nil {
				t.Fatal(err)
			}
			if program == nil || len(program.Instructions) == 0 {
				t.Fatal("compiled program has no instructions")
			}
		})
	}
}

func TestCompileComplexWidthConversionsBTFELFRoundTrip(t *testing.T) {
	for _, entry := range complexWidthConversionEntries {
		t.Run(entry, func(t *testing.T) {
			object, err := testCompileObject("testdata/complex.go", entry, ebpf.XDP,
				&Options{License: "GPL", EnableBTF: true})
			if err != nil {
				t.Fatalf("compile BTF object: %v", err)
			}
			collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
			if err != nil {
				t.Fatalf("parse BTF object: %v", err)
			}
			if program := collection.Programs[entry]; program == nil || len(program.Instructions) == 0 {
				t.Fatalf("BTF object has no executable %s program", entry)
			}
		})
	}
}

type complex64Input struct {
	name      string
	leftReal  uint32
	leftImag  uint32
	rightReal uint32
	rightImag uint32
}

type complex128Input struct {
	name      string
	leftReal  uint64
	leftImag  uint64
	rightReal uint64
	rightImag uint64
}

var complex64Inputs = [...]complex64Input{
	{name: "ordinary", leftReal: 0x3fc00000, leftImag: 0xc0000000, rightReal: 0x40400000, rightImag: 0x3f800000},
	{name: "imaginary denominator dominates", leftReal: 0x41200000, leftImag: 0xc0a00000, rightReal: 0x3f800000, rightImag: 0x40800000},
	{name: "real denominator dominates", leftReal: 0xc1200000, leftImag: 0x40a00000, rightReal: 0x40800000, rightImag: 0x3f800000},
	{name: "subnormal components", leftReal: 1, leftImag: 2, rightReal: 0x3f800000, rightImag: 1},
	{name: "minimum subnormal identity", leftReal: 1, rightReal: 0x3f800000},
	{name: "second subnormal identity", leftReal: 2, rightReal: 0x3f800000},
	{name: "largest subnormal identity", leftReal: 0x007fffff, rightReal: 0x3f800000},
	{name: "negative minimum subnormal identity", leftReal: 0x80000001, rightReal: 0x3f800000},
	{name: "zero denominator", leftReal: 0x3f800000, leftImag: 0xc0000000},
	{name: "negative zero denominator", leftReal: 0x3f800000, leftImag: 0xc0000000, rightReal: 0x80000000},
	{name: "infinite numerator", leftReal: 0x7f800000, leftImag: 0x3f800000, rightReal: 0x3f800000},
	{name: "infinite denominator", leftReal: 0x3f800000, leftImag: 0x40000000, rightReal: 0x7f800000},
	{name: "infinite denominator components", leftReal: 0x3f800000, leftImag: 0xc0000000, rightReal: 0x7f800000, rightImag: 0xff800000},
	{name: "nan numerator", leftReal: 0x7fc00001, leftImag: 0x3f800000, rightReal: 0x3f800000, rightImag: 0x40000000},
}

var complex64DivisionInputs = [...]complex64Input{
	{name: "zero real denominator component", leftReal: 0x3f800000, leftImag: 0xc0000000, rightImag: 0x40000000},
	{name: "zero imaginary denominator component", leftReal: 0x3f800000, leftImag: 0xc0000000, rightReal: 0x40000000},
	{name: "zero real numerator component", leftImag: 0x3f800000, rightReal: 0x3f800000, rightImag: 0x40000000},
	{name: "zero imaginary numerator component", leftReal: 0x3f800000, rightReal: 0x3f800000, rightImag: 0x40000000},
	{name: "cancellation to signed zero", leftReal: 0x3f800000, leftImag: 0x3f800000, rightReal: 0x3f800000, rightImag: 0x3f800000},
	{name: "maximum finite over minimum subnormal", leftReal: 0x7f7fffff, rightReal: 1},
	{name: "minimum subnormal over maximum finite", leftReal: 1, rightReal: 0x7f7fffff},
	{name: "zero numerator over zero denominator"},
	{name: "both NaN numerator components over zero denominator", leftReal: 0x7fc00001, leftImag: 0xffc00001},
	{name: "infinite numerator C99 cancellation", leftReal: 0x7f800000, leftImag: 0x7f800000, rightReal: 0x3f800000, rightImag: 0xbf800000},
	{name: "NaN and infinity numerator", leftReal: 0x7fc00001, leftImag: 0x7f800000, rightReal: 0x3f800000},
	{name: "infinite numerator and denominator", leftReal: 0x7f800000, rightReal: 0x7f800000, rightImag: 0x3f800000},
	{name: "NaN denominator", leftReal: 0x3f800000, leftImag: 0x40000000, rightReal: 0x7fc00001, rightImag: 0x3f800000},
	{name: "infinite and NaN denominator", leftReal: 0x3f800000, leftImag: 0xc0000000, rightReal: 0x7f800000, rightImag: 0x7fc00001},
	{name: "zero numerator over infinite denominator", leftImag: 0x80000000, rightReal: 0x7f800000},
}

var complex128Inputs = [...]complex128Input{
	{name: "ordinary", leftReal: 0x3ff8000000000000, leftImag: 0xc000000000000000, rightReal: 0x4008000000000000, rightImag: 0x3ff0000000000000},
	{name: "imaginary denominator dominates", leftReal: 0x4024000000000000, leftImag: 0xc014000000000000, rightReal: 0x3ff0000000000000, rightImag: 0x4010000000000000},
	{name: "real denominator dominates", leftReal: 0xc024000000000000, leftImag: 0x4014000000000000, rightReal: 0x4010000000000000, rightImag: 0x3ff0000000000000},
	{name: "subnormal components", leftReal: 1, leftImag: 2, rightReal: 0x3ff0000000000000, rightImag: 1},
	{name: "zero denominator", leftReal: 0x3ff0000000000000, leftImag: 0xc000000000000000},
	{name: "negative zero denominator", leftReal: 0x3ff0000000000000, leftImag: 0xc000000000000000, rightReal: 0x8000000000000000},
	{name: "infinite numerator", leftReal: 0x7ff0000000000000, leftImag: 0x3ff0000000000000, rightReal: 0x3ff0000000000000},
	{name: "infinite denominator", leftReal: 0x3ff0000000000000, leftImag: 0x4000000000000000, rightReal: 0x7ff0000000000000},
	{name: "infinite denominator components", leftReal: 0x3ff0000000000000, leftImag: 0xc000000000000000, rightReal: 0x7ff0000000000000, rightImag: 0xfff0000000000000},
	{name: "nan numerator", leftReal: 0x7ff8000000000001, leftImag: 0x3ff0000000000000, rightReal: 0x3ff0000000000000, rightImag: 0x4000000000000000},
}

var complex128DivisionInputs = [...]complex128Input{
	{
		name:      "float32 exponent extremes",
		leftReal:  0x47efffffe0000000, // maximum finite float32, represented exactly as float64
		rightReal: 0x36a0000000000000, // minimum positive float32 subnormal, represented exactly as float64
	},
}

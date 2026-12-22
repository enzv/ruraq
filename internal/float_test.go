// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package internal

import (
	"bytes"
	"encoding/binary"
	"math"
	"strconv"
	"strings"
	"testing"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/btf"
)

var float32ComparisonEntries = [...]string{
	"Float32Equal",
	"Float32NotEqual",
	"Float32Less",
	"Float32LessEqual",
	"Float32Greater",
	"Float32GreaterEqual",
}

var float64ComparisonEntries = [...]string{
	"Float64Equal",
	"Float64NotEqual",
	"Float64Less",
	"Float64LessEqual",
	"Float64Greater",
	"Float64GreaterEqual",
}

var floatMinMaxEntries = [...]string{
	"Float32Min", "Float32Max", "Float64Min", "Float64Max",
}

type floatMinMaxCase struct {
	name    string
	left    uint64
	right   uint64
	wantMin uint64
	wantMax uint64
	wantNaN bool
}

var float32MinMaxCases = [...]floatMinMaxCase{
	{name: "signed zeros", left: 0x00000000, right: 0x80000000, wantMin: 0x80000000, wantMax: 0x00000000},
	{name: "negative zero and positive value", left: 0x80000000, right: 0x3f800000, wantMin: 0x80000000, wantMax: 0x3f800000},
	{name: "negative value and negative zero", left: 0xbf800000, right: 0x80000000, wantMin: 0xbf800000, wantMax: 0x80000000},
	{name: "equal finite values preserve first", left: 0x3fc00000, right: 0x3fc00000, wantMin: 0x3fc00000, wantMax: 0x3fc00000},
	{name: "negative and positive infinity", left: 0xff800000, right: 0x7f800000, wantMin: 0xff800000, wantMax: 0x7f800000},
	{name: "subnormal and zero", left: 0x00000001, right: 0x00000000, wantMin: 0x00000000, wantMax: 0x00000001},
	{name: "quiet NaN on left", left: 0x7fc00001, right: 0x3f800000, wantNaN: true},
	{name: "quiet NaN on right", left: 0x3f800000, right: 0x7fc00001, wantNaN: true},
	{name: "two signaling NaNs", left: 0x7f800001, right: 0xff800001, wantNaN: true},
}

var float64MinMaxCases = [...]floatMinMaxCase{
	{name: "signed zeros", left: 0x0000000000000000, right: 0x8000000000000000, wantMin: 0x8000000000000000, wantMax: 0x0000000000000000},
	{name: "negative zero and positive value", left: 0x8000000000000000, right: 0x3ff0000000000000, wantMin: 0x8000000000000000, wantMax: 0x3ff0000000000000},
	{name: "negative value and negative zero", left: 0xbff0000000000000, right: 0x8000000000000000, wantMin: 0xbff0000000000000, wantMax: 0x8000000000000000},
	{name: "equal finite values preserve first", left: 0x3ff8000000000000, right: 0x3ff8000000000000, wantMin: 0x3ff8000000000000, wantMax: 0x3ff8000000000000},
	{name: "negative and positive infinity", left: 0xfff0000000000000, right: 0x7ff0000000000000, wantMin: 0xfff0000000000000, wantMax: 0x7ff0000000000000},
	{name: "subnormal and zero", left: 0x0000000000000001, right: 0x0000000000000000, wantMin: 0x0000000000000000, wantMax: 0x0000000000000001},
	{name: "quiet NaN on left", left: 0x7ff8000000000001, right: 0x3ff0000000000000, wantNaN: true},
	{name: "quiet NaN on right", left: 0x3ff0000000000000, right: 0x7ff8000000000001, wantNaN: true},
	{name: "two signaling NaNs", left: 0x7ff0000000000001, right: 0xfff0000000000001, wantNaN: true},
}

type float32ComparisonCase struct {
	name        string
	left, right uint32
	want        [6]uint32
}

type float64ComparisonCase struct {
	name        string
	left, right uint64
	want        [6]uint32
}

var float32ComparisonCases = [...]float32ComparisonCase{
	{name: "signed zero equality", left: 0x00000000, right: 0x80000000, want: [6]uint32{1, 0, 0, 1, 0, 1}},
	{name: "positive order", left: 0x3f800000, right: 0x40000000, want: [6]uint32{0, 1, 1, 1, 0, 0}},
	{name: "negative to zero", left: 0xbf800000, right: 0x00000000, want: [6]uint32{0, 1, 1, 1, 0, 0}},
	{name: "infinities", left: 0xff800000, right: 0x7f800000, want: [6]uint32{0, 1, 1, 1, 0, 0}},
	{name: "minimum subnormal", left: 0x00000001, right: 0x00000000, want: [6]uint32{0, 1, 0, 0, 1, 1}},
	{name: "quiet NaN on left", left: 0x7fc00001, right: 0x3f800000, want: [6]uint32{0, 1, 0, 0, 0, 0}},
	{name: "quiet NaN on right", left: 0x3f800000, right: 0x7fc00001, want: [6]uint32{0, 1, 0, 0, 0, 0}},
	{name: "signaling NaNs", left: 0x7f800001, right: 0xff800001, want: [6]uint32{0, 1, 0, 0, 0, 0}},
}

var float64ComparisonCases = [...]float64ComparisonCase{
	{name: "signed zero equality", left: 0x0000000000000000, right: 0x8000000000000000, want: [6]uint32{1, 0, 0, 1, 0, 1}},
	{name: "positive order", left: 0x3ff0000000000000, right: 0x4000000000000000, want: [6]uint32{0, 1, 1, 1, 0, 0}},
	{name: "negative to zero", left: 0xbff0000000000000, right: 0x0000000000000000, want: [6]uint32{0, 1, 1, 1, 0, 0}},
	{name: "infinities", left: 0xfff0000000000000, right: 0x7ff0000000000000, want: [6]uint32{0, 1, 1, 1, 0, 0}},
	{name: "minimum subnormal", left: 0x0000000000000001, right: 0x0000000000000000, want: [6]uint32{0, 1, 0, 0, 1, 1}},
	{name: "quiet NaN on left", left: 0x7ff8000000000001, right: 0x3ff0000000000000, want: [6]uint32{0, 1, 0, 0, 0, 0}},
	{name: "quiet NaN on right", left: 0x3ff0000000000000, right: 0x7ff8000000000001, want: [6]uint32{0, 1, 0, 0, 0, 0}},
	{name: "signaling NaNs", left: 0x7ff0000000000001, right: 0xfff0000000000001, want: [6]uint32{0, 1, 0, 0, 0, 0}},
}

func TestCompileFloatComparisonEntries(t *testing.T) {
	for _, entry := range float32ComparisonEntries {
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
	for _, entry := range float64ComparisonEntries {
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
	for _, entry := range []string{
		"Float32RoundTripBits", "Float64RoundTripBits", "Float32Negate", "Float64Negate",
		"FloatMultipleResults", "FloatAggregateResult",
	} {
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
	for _, entry := range floatMinMaxEntries {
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

func TestCompileFloatNegationEntries(t *testing.T) {
	for _, entry := range []string{"Float32Negate", "Float64Negate"} {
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

func TestFloatNegationExpectedValuesMatchGo(t *testing.T) {
	for _, input := range []uint32{
		0x00000000, 0x80000000, 0x3f800000, 0xbf800000,
		0x7f800000, 0xff800000, 0x00000001, 0x007fffff,
		0x7fc12345, 0x7f812345,
	} {
		value := math.Float32frombits(input)
		got := math.Float32bits(-value)
		if math.IsNaN(float64(value)) {
			if !math.IsNaN(float64(math.Float32frombits(got))) {
				t.Fatalf("negate float32 %#08x = %#08x, want NaN", input, got)
			}
			continue
		}
		want := input ^ 0x80000000
		if got != want {
			t.Fatalf("negate float32 %#08x = %#08x, want %#08x", input, got, want)
		}
	}
	for _, input := range []uint64{
		0x0000000000000000, 0x8000000000000000,
		0x3ff0000000000000, 0xbff0000000000000,
		0x7ff0000000000000, 0xfff0000000000000,
		0x0000000000000001, 0x000fffffffffffff,
		0x7ff8123456789abc, 0x7ff0123456789abc,
	} {
		value := math.Float64frombits(input)
		got := math.Float64bits(-value)
		if math.IsNaN(value) {
			if !math.IsNaN(math.Float64frombits(got)) {
				t.Fatalf("negate float64 %#016x = %#016x, want NaN", input, got)
			}
			continue
		}
		want := input ^ 0x8000000000000000
		if got != want {
			t.Fatalf("negate float64 %#016x = %#016x, want %#016x", input, got, want)
		}
	}
}

func TestCompileFloatComparisonBTFELFRoundTrip(t *testing.T) {
	entries := append(append([]string(nil), float32ComparisonEntries[:]...), float64ComparisonEntries[:]...)
	entries = append(entries, floatMinMaxEntries[:]...)
	entries = append(entries, "Float32Negate", "Float64Negate")
	for _, entry := range entries {
		t.Run(entry, func(t *testing.T) {
			object, err := testCompileObject("testdata/float.go", entry, ebpf.XDP, &Options{License: "GPL", EnableBTF: true})
			if err != nil {
				t.Fatalf("CompileObject() error = %v", err)
			}
			collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
			if err != nil {
				t.Fatalf("parse compiled object: %v", err)
			}
			program := collection.Programs[entry]
			if program == nil || len(program.Instructions) == 0 {
				t.Fatalf("object program = %#v, want nonempty %s entry", program, entry)
			}
		})
	}
	for _, test := range []struct {
		entry        string
		typeName     string
		floatSize    uint32
		structFields int
	}{
		{entry: "Float32Less", typeName: "float32", floatSize: 4},
		{entry: "Float64Less", typeName: "float64", floatSize: 8},
		{entry: "FloatAggregateResult", typeName: "FloatPair", structFields: 2},
	} {
		object, err := testCompileObject("testdata/float.go", test.entry, ebpf.XDP, &Options{License: "GPL", EnableBTF: true})
		if err != nil {
			t.Fatalf("compile %s BTF object: %v", test.entry, err)
		}
		collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
		if err != nil {
			t.Fatalf("parse %s BTF object: %v", test.entry, err)
		}
		types, err := collection.Types.AnyTypesByName(test.typeName)
		if err != nil {
			t.Fatalf("look up BTF floating-point type %s: %v", test.typeName, err)
		}
		foundFloat := false
		for _, typ := range types {
			typ = btf.UnderlyingType(typ)
			if test.floatSize != 0 {
				if floating, ok := typ.(*btf.Float); ok && floating.Size == test.floatSize {
					foundFloat = true
				}
			} else if structure, ok := typ.(*btf.Struct); ok && len(structure.Members) == test.structFields &&
				structure.Size == 16 && structure.Members[0].Offset == 0 && structure.Members[1].Offset == 64 {
				first, firstOK := structure.Members[0].Type.(*btf.Float)
				second, secondOK := structure.Members[1].Type.(*btf.Float)
				foundFloat = firstOK && secondOK && first.Size == 4 && second.Size == 8
			}
		}
		if !foundFloat {
			t.Fatalf("BTF types named %s = %v, want a float with the matching width", test.typeName, types)
		}
	}
}

func TestFloatComparisonExpectedValuesMatchGo(t *testing.T) {
	for _, test := range float32ComparisonCases {
		left, right := math.Float32frombits(test.left), math.Float32frombits(test.right)
		got := [6]bool{left == right, left != right, left < right, left <= right, left > right, left >= right}
		for index, value := range got {
			if value != (test.want[index] == 1) {
				t.Errorf("float32 %s %s oracle = %t, want %d", test.name, float32ComparisonEntries[index], value, test.want[index])
			}
		}
	}
	for _, test := range float64ComparisonCases {
		left, right := math.Float64frombits(test.left), math.Float64frombits(test.right)
		got := [6]bool{left == right, left != right, left < right, left <= right, left > right, left >= right}
		for index, value := range got {
			if value != (test.want[index] == 1) {
				t.Errorf("float64 %s %s oracle = %t, want %d", test.name, float64ComparisonEntries[index], value, test.want[index])
			}
		}
	}
}

func TestFloatResultHostReferences(t *testing.T) {
	smallInput := math.Float32frombits(0x7fc00001)
	wideInput := math.Float64frombits(0x8000000000000000)
	returnValues := func(small float32, wide float64) (float32, float64) {
		return small, wide
	}
	small, wide := returnValues(smallInput, wideInput)
	if got := math.Float32bits(small); got != 0x7fc00001 {
		t.Fatalf("float32 tuple result bits = %#08x, want %#08x", got, uint32(0x7fc00001))
	}
	if got := math.Float64bits(wide); got != 0x8000000000000000 {
		t.Fatalf("float64 tuple result bits = %#016x, want %#016x", got, uint64(0x8000000000000000))
	}

	pair := struct {
		Small float32
		Wide  float64
	}{Small: smallInput, Wide: wideInput}
	if got := math.Float32bits(pair.Small); got != 0x7fc00001 {
		t.Fatalf("float32 aggregate result bits = %#08x, want %#08x", got, uint32(0x7fc00001))
	}
	if got := math.Float64bits(pair.Wide); got != 0x8000000000000000 {
		t.Fatalf("float64 aggregate result bits = %#016x, want %#016x", got, uint64(0x8000000000000000))
	}
}

func TestFloatMinMaxExpectedValuesMatchGo(t *testing.T) {
	for _, test := range float32MinMaxCases {
		left, right := math.Float32frombits(uint32(test.left)), math.Float32frombits(uint32(test.right))
		checkFloatMinMaxOracle(t, "float32", test, uint64(math.Float32bits(min(left, right))), uint64(math.Float32bits(max(left, right))))
	}
	for _, test := range float64MinMaxCases {
		left, right := math.Float64frombits(test.left), math.Float64frombits(test.right)
		checkFloatMinMaxOracle(t, "float64", test, math.Float64bits(min(left, right)), math.Float64bits(max(left, right)))
	}
}

func checkFloatMinMaxOracle(t *testing.T, width string, test floatMinMaxCase, gotMin, gotMax uint64) {
	t.Helper()
	if test.wantNaN {
		if !floatBitsAreNaN(gotMin, width) || !floatBitsAreNaN(gotMax, width) {
			t.Errorf("%s %s host min/max = %#x/%#x, want NaNs", width, test.name, gotMin, gotMax)
		}
		return
	}
	if gotMin != test.wantMin || gotMax != test.wantMax {
		t.Errorf("%s %s host min/max = %#x/%#x, want %#x/%#x", width, test.name, gotMin, gotMax, test.wantMin, test.wantMax)
	}
}

func floatBitsAreNaN(bits uint64, width string) bool {
	if width == "float32" {
		return bits&0x7f800000 == 0x7f800000 && bits&0x007fffff != 0
	}
	return bits&0x7ff0000000000000 == 0x7ff0000000000000 && bits&0x000fffffffffffff != 0
}

var floatNumericConversionEntries = [...]string{
	"Float32ToInt32", "Float32ToUint32", "Float32ToInt64", "Float32ToUint64",
	"Float64ToInt32", "Float64ToUint32", "Float64ToInt64", "Float64ToUint64",
	"Float32ToInt8", "Float32ToUint8", "Float32ToInt16", "Float32ToUint16",
	"Float64ToInt8", "Float64ToUint8", "Float64ToInt16", "Float64ToUint16",
	"Int32ToFloat32", "Uint32ToFloat32", "Int64ToFloat32", "Uint64ToFloat32",
	"Int32ToFloat64", "Uint32ToFloat64", "Int64ToFloat64", "Uint64ToFloat64",
	"Int8ToFloat32", "Uint8ToFloat32", "Int16ToFloat32", "Uint16ToFloat32",
	"Int8ToFloat64", "Uint8ToFloat64", "Int16ToFloat64", "Uint16ToFloat64",
}

type floatConversionVector struct {
	name        string
	input       uint64
	want        uint64
	inputOffset int
	inputWidth  int
	outputWidth int
}

func floatConversionVectors() map[string][]floatConversionVector {
	input32 := func(name string, input uint32, want uint64, outputWidth int) floatConversionVector {
		return floatConversionVector{name: name, input: uint64(input), want: want, inputOffset: 4, inputWidth: 4, outputWidth: outputWidth}
	}
	input64 := func(name string, input, want uint64, inputOffset, outputWidth int) floatConversionVector {
		return floatConversionVector{name: name, input: input, want: want, inputOffset: inputOffset, inputWidth: 8, outputWidth: outputWidth}
	}
	f32 := math.Float32bits
	f64 := math.Float64bits
	return map[string][]floatConversionVector{
		"Float32ToInt32": {
			input32("fraction truncates toward zero", f32(19.875), float32ToInt32(19.875), 4),
			input32("negative fraction truncates toward zero", f32(-19.875), float32ToInt32(-19.875), 4),
			input32("minimum signed value", f32(math.MinInt32), 0x80000000, 4),
			input32("largest representable value below signed limit", f32(math.Nextafter32(1<<31, 0)), float32ToInt32(math.Nextafter32(1<<31, 0)), 4),
			input32("positive overflow uses deterministic zero", f32(1<<31), 0, 4),
			input32("NaN uses deterministic zero", 0x7fc12345, 0, 4),
			input32("infinity uses deterministic zero", 0x7f800000, 0, 4),
		},
		"Float32ToUint32": {
			input32("fraction truncates toward zero", f32(19.875), float32ToUint32(19.875), 4),
			input32("negative fraction truncates to zero", f32(-0.875), 0, 4),
			input32("largest representable value below unsigned limit", f32(math.Nextafter32(1<<32, 0)), uint64(uint32(math.Nextafter32(1<<32, 0))), 4),
			input32("unsigned overflow uses deterministic zero", f32(1<<32), 0, 4),
			input32("negative integer uses deterministic zero", f32(-1), 0, 4),
		},
		"Float32ToInt64": {
			input32("fraction truncates toward zero", f32(-8193.75), float32ToInt64(-8193.75), 8),
			input32("minimum signed value", f32(-1<<63), 0x8000000000000000, 8),
			input32("largest representable positive value", f32(math.Nextafter32(1<<63, 0)), float32ToInt64(math.Nextafter32(1<<63, 0)), 8),
			input32("positive overflow uses deterministic zero", f32(1<<63), 0, 8),
			input32("NaN uses deterministic zero", 0x7fc12345, 0, 8),
		},
		"Float32ToUint64": {
			input32("fraction truncates toward zero", f32(8193.75), uint64(8193), 8),
			input32("largest representable value below unsigned limit", f32(math.Nextafter32(1<<64, 0)), uint64(math.Nextafter32(1<<64, 0)), 8),
			input32("unsigned overflow uses deterministic zero", f32(1<<64), 0, 8),
			input32("negative fraction truncates to zero", f32(-0.875), 0, 8),
		},
		"Float64ToInt32": {
			input64("fraction truncates toward zero", f64(19.875), float64ToInt32(19.875), 8, 4),
			input64("negative fraction truncates toward zero", f64(-19.875), float64ToInt32(-19.875), 8, 4),
			input64("minimum signed value", f64(math.MinInt32), 0x80000000, 8, 4),
			input64("largest value below signed limit", f64(math.Nextafter(1<<31, 0)), float64ToInt32(math.Nextafter(1<<31, 0)), 8, 4),
			input64("positive overflow uses deterministic zero", f64(1<<31), 0, 8, 4),
			input64("negative overflow uses deterministic zero", f64(-1<<31-1), 0, 8, 4),
			input64("infinity uses deterministic zero", 0x7ff0000000000000, 0, 8, 4),
		},
		"Float64ToUint32": {
			input64("fraction truncates toward zero", f64(19.875), float64ToUint32(19.875), 8, 4),
			input64("largest value below unsigned limit", f64(math.Nextafter(1<<32, 0)), float64ToUint32(math.Nextafter(1<<32, 0)), 8, 4),
			input64("unsigned overflow uses deterministic zero", f64(1<<32), 0, 8, 4),
			input64("negative fraction truncates to zero", f64(-0.875), 0, 8, 4),
			input64("NaN uses deterministic zero", 0x7ff8123456789abc, 0, 8, 4),
		},
		"Float64ToInt64": {
			input64("fraction truncates toward zero", f64(-8193.75), float64ToInt64(-8193.75), 8, 8),
			input64("minimum signed value", f64(math.MinInt64), 0x8000000000000000, 8, 8),
			input64("largest representable positive value", f64(math.Nextafter(1<<63, 0)), float64ToInt64(math.Nextafter(1<<63, 0)), 8, 8),
			input64("positive overflow uses deterministic zero", f64(1<<63), 0, 8, 8),
			input64("negative overflow uses deterministic zero", f64(-1<<63-2048), 0, 8, 8),
			input64("infinity uses deterministic zero", 0xfff0000000000000, 0, 8, 8),
		},
		"Float64ToUint64": {
			input64("fraction truncates toward zero", f64(8193.75), 8193, 8, 8),
			input64("largest representable value below unsigned limit", f64(math.Nextafter(1<<64, 0)), uint64(math.Nextafter(1<<64, 0)), 8, 8),
			input64("unsigned overflow uses deterministic zero", f64(1<<64), 0, 8, 8),
			input64("negative fraction truncates to zero", f64(-0.875), 0, 8, 8),
			input64("negative integer uses deterministic zero", f64(-1), 0, 8, 8),
		},
		"Float32ToInt8":   floatToSmallIntegerCases(32, 8, true),
		"Float32ToUint8":  floatToSmallIntegerCases(32, 8, false),
		"Float32ToInt16":  floatToSmallIntegerCases(32, 16, true),
		"Float32ToUint16": floatToSmallIntegerCases(32, 16, false),
		"Float64ToInt8":   floatToSmallIntegerCases(64, 8, true),
		"Float64ToUint8":  floatToSmallIntegerCases(64, 8, false),
		"Float64ToInt16":  floatToSmallIntegerCases(64, 16, true),
		"Float64ToUint16": floatToSmallIntegerCases(64, 16, false),
		"Int32ToFloat32":  integerToFloat32Cases(true, 32),
		"Uint32ToFloat32": integerToFloat32Cases(false, 32),
		"Int64ToFloat32":  integerToFloat32Cases(true, 64),
		"Uint64ToFloat32": integerToFloat32Cases(false, 64),
		"Int32ToFloat64":  integerToFloat64Cases(true, 32),
		"Uint32ToFloat64": integerToFloat64Cases(false, 32),
		"Int64ToFloat64":  integerToFloat64Cases(true, 64),
		"Uint64ToFloat64": integerToFloat64Cases(false, 64),
		"Int8ToFloat32":   smallIntegerToFloatCases(8, true, 32),
		"Uint8ToFloat32":  smallIntegerToFloatCases(8, false, 32),
		"Int16ToFloat32":  smallIntegerToFloatCases(16, true, 32),
		"Uint16ToFloat32": smallIntegerToFloatCases(16, false, 32),
		"Int8ToFloat64":   smallIntegerToFloatCases(8, true, 64),
		"Uint8ToFloat64":  smallIntegerToFloatCases(8, false, 64),
		"Int16ToFloat64":  smallIntegerToFloatCases(16, true, 64),
		"Uint16ToFloat64": smallIntegerToFloatCases(16, false, 64),
	}
}

func floatToSmallIntegerCases(sourceWidth, targetWidth int, signed bool) []floatConversionVector {
	values := []float64{-65537.75, -65536, -32769.75, -32768.75, -129.75, -128.75, -1.9, -0.9, 0, 0.9, 1.9, 127.9, 128, 255.9, 256, 32767.9, 32768, 65535.9, 65536, math.Inf(1), math.NaN()}
	cases := make([]floatConversionVector, 0, len(values))
	for _, value := range values {
		inputOffset, inputBytes := 4, 4
		var raw uint64
		if sourceWidth == 32 {
			f := float32(value)
			raw = uint64(math.Float32bits(f))
			value = float64(f)
		} else {
			inputOffset, inputBytes = 8, 8
			raw = math.Float64bits(value)
		}
		var want uint64
		truncated := math.Trunc(value)
		if !math.IsNaN(value) && !math.IsInf(value, 0) {
			if signed {
				minimum, maximum := -float64(uint64(1)<<(targetWidth-1)), float64((uint64(1)<<(targetWidth-1))-1)
				if truncated >= minimum && truncated <= maximum {
					if targetWidth == 8 {
						want = uint64(uint32(int32(int8(value))))
					} else {
						want = uint64(uint32(int32(int16(value))))
					}
				}
			} else {
				maximum := float64((uint64(1) << targetWidth) - 1)
				if truncated >= 0 && truncated <= maximum || value > -1 && truncated == 0 {
					if targetWidth == 8 {
						want = uint64(uint8(value))
					} else {
						want = uint64(uint16(value))
					}
				}
			}
		}
		cases = append(cases, floatConversionVector{name: "input " + formatInteger(raw), input: raw, want: want, inputOffset: inputOffset, inputWidth: inputBytes, outputWidth: 4})
	}
	return cases
}

func smallIntegerToFloatCases(sourceWidth int, signed bool, targetWidth int) []floatConversionVector {
	values := []uint64{0, 1, 127, 128, 255}
	if sourceWidth == 16 {
		values = []uint64{0, 1, 0x7fff, 0x8000, 0xffff}
	}
	if signed {
		values = []uint64{0, 1, ^uint64(0)}
		if sourceWidth == 8 {
			values = append(values, 0x80, 0x7f)
		} else {
			values = append(values, 0x8000, 0x7fff)
		}
	}
	cases := make([]floatConversionVector, 0, len(values))
	for _, raw := range values {
		var value int64
		if signed {
			if sourceWidth == 8 {
				value = int64(int8(raw))
			} else {
				value = int64(int16(raw))
			}
		} else if sourceWidth == 8 {
			value = int64(uint8(raw))
		} else {
			value = int64(uint16(raw))
		}
		input := uint64(uint32(value))
		var want uint64
		if targetWidth == 32 {
			want = uint64(math.Float32bits(float32(value)))
		} else {
			want = math.Float64bits(float64(value))
		}
		cases = append(cases, floatConversionVector{name: "input " + formatInteger(input), input: input, want: want, inputOffset: 4, inputWidth: 4, outputWidth: targetWidth / 8})
	}
	return cases
}

func float32ToInt32(value float32) uint64 { return uint64(uint32(int32(value))) }

func float32ToUint32(value float32) uint64 { return uint64(uint32(value)) }

func float32ToInt64(value float32) uint64 { return uint64(int64(value)) }

func float64ToInt32(value float64) uint64 { return uint64(uint32(int32(value))) }

func float64ToUint32(value float64) uint64 { return uint64(uint32(value)) }

func float64ToInt64(value float64) uint64 { return uint64(int64(value)) }

func integerToFloat32Cases(signed bool, inputWidth int) []floatConversionVector {
	var values []uint64
	switch {
	case signed && inputWidth == 32:
		values = []uint64{0, 1, 1<<24 + 1, ^uint64(0), 0x80000000, math.MaxInt32}
	case signed:
		values = []uint64{0, 1, 1<<53 + 1, ^uint64(0), 0x8000000000000000, math.MaxInt64}
	case inputWidth == 32:
		values = []uint64{0, 1, 1<<24 + 1, 1 << 31, math.MaxUint32}
	default:
		values = []uint64{0, 1, 1<<53 + 1, 1 << 63, math.MaxUint64}
	}
	cases := make([]floatConversionVector, 0, len(values))
	for _, raw := range values {
		inputOffset, inputBytes := 4, 4
		var converted float32
		if inputWidth == 64 {
			inputOffset, inputBytes = 8, 8
			if signed {
				converted = float32(int64(raw))
			} else {
				converted = float32(raw)
			}
		} else if signed {
			value := int32(raw)
			raw = uint64(uint32(value))
			converted = float32(value)
		} else {
			raw = uint64(uint32(raw))
			converted = float32(uint32(raw))
		}
		cases = append(cases, floatConversionVector{
			name: "input " + formatInteger(raw), input: raw, want: uint64(math.Float32bits(converted)),
			inputOffset: inputOffset, inputWidth: inputBytes, outputWidth: 4,
		})
	}
	return cases
}

func integerToFloat64Cases(signed bool, inputWidth int) []floatConversionVector {
	var values []uint64
	switch {
	case signed && inputWidth == 32:
		values = []uint64{0, 1, 1<<24 + 1, ^uint64(0), 0x80000000, math.MaxInt32}
	case signed:
		values = []uint64{0, 1, 1<<53 + 1, ^uint64(0), 0x8000000000000000, math.MaxInt64}
	case inputWidth == 32:
		values = []uint64{0, 1, 1<<24 + 1, 1 << 31, math.MaxUint32}
	default:
		values = []uint64{0, 1, 1<<53 + 1, 1 << 63, math.MaxUint64}
	}
	cases := make([]floatConversionVector, 0, len(values))
	for _, raw := range values {
		inputOffset, inputBytes := 4, 4
		var converted float64
		if inputWidth == 64 {
			inputOffset, inputBytes = 8, 8
			if signed {
				converted = float64(int64(raw))
			} else {
				converted = float64(raw)
			}
		} else if signed {
			value := int32(raw)
			raw = uint64(uint32(value))
			converted = float64(value)
		} else {
			raw = uint64(uint32(raw))
			converted = float64(uint32(raw))
		}
		cases = append(cases, floatConversionVector{
			name: "input " + formatInteger(raw), input: raw, want: math.Float64bits(converted),
			inputOffset: inputOffset, inputWidth: inputBytes, outputWidth: 8,
		})
	}
	return cases
}

func formatInteger(value uint64) string {
	return "0x" + strconv.FormatUint(value, 16)
}

func TestCompileFloatNumericConversionEntries(t *testing.T) {
	for _, entry := range floatNumericConversionEntries {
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

func TestCompileFloatNumericConversionBTFELFRoundTrip(t *testing.T) {
	for _, entry := range floatNumericConversionEntries {
		entry := entry
		t.Run(entry, func(t *testing.T) {
			object, err := testCompileObject("testdata/float.go", entry, ebpf.XDP,
				&Options{License: "GPL", EnableBTF: true})
			if err != nil {
				t.Fatalf("compile BTF object: %v", err)
			}
			collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
			if err != nil {
				t.Fatalf("parse BTF object: %v", err)
			}
			program := collection.Programs[entry]
			if program == nil || len(program.Instructions) == 0 {
				t.Fatalf("BTF object has no executable %s program", entry)
			}
		})
	}
}

func TestFloatNumericConversionHostReferences(t *testing.T) {
	for entry, vectors := range floatConversionVectors() {
		if len(vectors) == 0 {
			t.Errorf("%s has no conversion vectors", entry)
		}
		for _, vector := range vectors {
			if vector.inputWidth != 4 && vector.inputWidth != 8 || vector.outputWidth != 4 && vector.outputWidth != 8 {
				t.Errorf("%s/%s has invalid input/output width %d/%d", entry, vector.name, vector.inputWidth, vector.outputWidth)
			}
			if got := hostFloatConversion(entry, vector.input); got != vector.want {
				t.Errorf("%s/%s host reference = %#x, want %#x", entry, vector.name, got, vector.want)
			}
		}
	}
}

func hostFloatConversion(entry string, input uint64) uint64 {
	parts := strings.Split(entry, "To")
	if len(parts) != 2 {
		return 0
	}
	sourceWidth, err := strconv.Atoi(strings.TrimPrefix(parts[0], "Float"))
	if err != nil {
		integerWidth, signed, ok := integerTypeWidth(parts[0])
		if !ok {
			return 0
		}
		targetWidth, err := strconv.Atoi(strings.TrimPrefix(parts[1], "Float"))
		if err != nil {
			return 0
		}
		if !signed && integerWidth == 64 {
			if targetWidth == 32 {
				return uint64(math.Float32bits(float32(input)))
			}
			return math.Float64bits(float64(input))
		}
		var value int64
		if signed {
			switch integerWidth {
			case 8:
				value = int64(int8(input))
			case 16:
				value = int64(int16(input))
			case 32:
				value = int64(int32(input))
			case 64:
				value = int64(input)
			}
		} else {
			switch integerWidth {
			case 8:
				value = int64(uint8(input))
			case 16:
				value = int64(uint16(input))
			case 32:
				value = int64(uint32(input))
			}
		}
		if targetWidth == 32 {
			return uint64(math.Float32bits(float32(value)))
		}
		return math.Float64bits(float64(value))
	}

	var value float64
	if sourceWidth == 32 {
		value = float64(math.Float32frombits(uint32(input)))
	} else {
		value = math.Float64frombits(input)
	}
	targetWidth, signed, ok := integerTypeWidth(parts[1])
	if !ok || math.IsNaN(value) || math.IsInf(value, 0) {
		return 0
	}
	truncated := math.Trunc(value)
	if signed {
		minimum := -math.Ldexp(1, targetWidth-1)
		limit := math.Ldexp(1, targetWidth-1)
		if truncated < minimum || truncated >= limit {
			return 0
		}
	} else if truncated < 0 || truncated >= math.Ldexp(1, targetWidth) {
		return 0
	}
	switch targetWidth {
	case 8:
		if signed {
			return uint64(uint32(int32(int8(value))))
		}
		return uint64(uint8(value))
	case 16:
		if signed {
			return uint64(uint32(int32(int16(value))))
		}
		return uint64(uint16(value))
	case 32:
		if signed {
			return uint64(uint32(int32(value)))
		}
		return uint64(uint32(value))
	case 64:
		if signed {
			return uint64(int64(value))
		}
		return uint64(value)
	default:
		return 0
	}
}

func integerTypeWidth(name string) (int, bool, bool) {
	signed := strings.HasPrefix(name, "Int")
	widthText := strings.TrimPrefix(strings.TrimPrefix(name, "Int"), "Uint")
	width, err := strconv.Atoi(widthText)
	return width, signed, err == nil && (width == 8 || width == 16 || width == 32 || width == 64)
}

func TestKernel_Float_Conversions(t *testing.T) {
	subject(t, subjectFloat)
	t.Parallel()
	if testing.Short() {
		skipDisabled(t, "skipping kernel integration test in -short mode")
	}
	requireKernelTests(t)
	vectors := floatConversionVectors()
	for _, entry := range floatNumericConversionEntries {
		entry := entry
		t.Run(entry, func(t *testing.T) {
			program, err := kernelTestXDPProgram(t, "internal/testdata/float.go", entry)
			if err != nil {
				t.Fatalf("load %s: %v", entry, err)
			}
			for _, vector := range vectors[entry] {
				packet := make([]byte, 24)
				if vector.inputWidth == 4 {
					binary.NativeEndian.PutUint32(packet[vector.inputOffset:], uint32(vector.input))
				} else {
					binary.NativeEndian.PutUint64(packet[vector.inputOffset:], vector.input)
				}
				action, output, err := kernelProgramTest(t, program, networkTestRunPacket(packet))
				if err != nil {
					t.Fatalf("run %s for %s (%#x): %v", entry, vector.name, vector.input, err)
				}
				if action != testXDPPass || len(output) != len(packet) {
					t.Fatalf("%s/%s action/length = (%d, %d), want XDP_PASS and %d bytes", entry, vector.name, action, len(output), len(packet))
				}
				var got uint64
				if vector.outputWidth == 4 {
					got = uint64(binary.NativeEndian.Uint32(output[:4]))
				} else {
					got = binary.NativeEndian.Uint64(output[:8])
				}
				if got != vector.want {
					t.Fatalf("%s/%s input %#x = %#x, want %#x", entry, vector.name, vector.input, got, vector.want)
				}
				if !bytes.Equal(output[vector.outputWidth:], packet[vector.outputWidth:]) {
					t.Fatalf("%s/%s changed bytes outside output: got %x, want %x", entry, vector.name, output[vector.outputWidth:], packet[vector.outputWidth:])
				}
			}
		})
	}
}

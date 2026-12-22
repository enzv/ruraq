// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package internal

import (
	"math"
	"math/rand/v2"
	"testing"
)

func TestSoftFloat32OperationsMatchGo(t *testing.T) {
	cases := []struct {
		name        string
		left, right uint32
	}{
		{name: "positive zeros", left: 0, right: 0},
		{name: "negative zeros", left: 0x80000000, right: 0x80000000},
		{name: "opposite zeros", left: 0x80000000, right: 0},
		{name: "minimum subnormals", left: 1, right: 1},
		{name: "subnormal cancellation", left: 0x800002, right: 0x800001},
		{name: "normal and subnormal", left: 0x00800000, right: 1},
		{name: "round tie even", left: 0x3f800000, right: 0x33800000},
		{name: "round tie odd", left: 0x3f800001, right: 0x33800000},
		{name: "overflow", left: 0x7f7fffff, right: 0x7f7fffff},
		{name: "same infinities", left: 0x7f800000, right: 0x7f800000},
		{name: "opposite infinities", left: 0x7f800000, right: 0xff800000},
		{name: "finite times negative", left: 0x3fc00000, right: 0xc0000000},
		{name: "minimum normal times one half", left: 0x00800000, right: 0x3f000000},
		{name: "minimum subnormal divided by two", left: 1, right: 0x40000000},
		{name: "maximum finite divided by maximum finite", left: 0x7f7fffff, right: 0x7f7fffff},
		{name: "finite divided by zero", left: 0x3f800000, right: 0},
		{name: "zero divided by zero", left: 0, right: 0},
		{name: "infinity times zero", left: 0x7f800000, right: 0},
		{name: "quiet nan", left: 0x7fc12345, right: 0x3f800000},
		{name: "signaling nan", left: 0x7f812345, right: 0x3f800000},
	}
	for _, test := range cases {
		t.Run(test.name, func(t *testing.T) {
			checkSoftFloat32(t, test.left, test.right)
		})
	}

	random := rand.New(rand.NewPCG(0x534f4654464c4f41, 0x33322d6269747321))
	for range 250_000 {
		checkSoftFloat32(t, random.Uint32(), random.Uint32())
	}
}

func TestSoftFloat64OperationsMatchGo(t *testing.T) {
	cases := []struct {
		name        string
		left, right uint64
	}{
		{name: "positive zeros", left: 0, right: 0},
		{name: "negative zeros", left: 0x8000000000000000, right: 0x8000000000000000},
		{name: "opposite zeros", left: 0x8000000000000000, right: 0},
		{name: "minimum subnormals", left: 1, right: 1},
		{name: "subnormal cancellation", left: 0x000fffffffffffff, right: 0x000ffffffffffffe},
		{name: "normal and subnormal", left: 0x0010000000000000, right: 1},
		{name: "round tie even", left: 0x3ff0000000000000, right: 0x3ca0000000000000},
		{name: "round tie odd", left: 0x3ff0000000000001, right: 0x3ca0000000000000},
		{name: "overflow", left: 0x7fefffffffffffff, right: 0x7fefffffffffffff},
		{name: "same infinities", left: 0x7ff0000000000000, right: 0x7ff0000000000000},
		{name: "opposite infinities", left: 0x7ff0000000000000, right: 0xfff0000000000000},
		{name: "finite times negative", left: 0x3ff8000000000000, right: 0xc000000000000000},
		{name: "minimum normal times one half", left: 0x0010000000000000, right: 0x3fe0000000000000},
		{name: "minimum subnormal divided by two", left: 1, right: 0x4000000000000000},
		{name: "maximum finite divided by maximum finite", left: 0x7fefffffffffffff, right: 0x7fefffffffffffff},
		{name: "finite divided by zero", left: 0x3ff0000000000000, right: 0},
		{name: "zero divided by zero", left: 0, right: 0},
		{name: "infinity times zero", left: 0x7ff0000000000000, right: 0},
		{name: "quiet nan", left: 0x7ff8123456789abc, right: 0x3ff0000000000000},
		{name: "signaling nan", left: 0x7ff0123456789abc, right: 0x3ff0000000000000},
	}
	for _, test := range cases {
		t.Run(test.name, func(t *testing.T) {
			checkSoftFloat64(t, test.left, test.right)
		})
	}

	random := rand.New(rand.NewPCG(0x534f4654464c4f41, 0x36342d6269747321))
	for range 250_000 {
		checkSoftFloat64(t, random.Uint64(), random.Uint64())
	}
}

func FuzzSoftFloat32(f *testing.F) {
	seeds := [][2]uint32{
		{0, 0},
		{0x80000000, 0},
		{1, 1},
		{0x00800000, 1},
		{0x3f800000, 0x33800000},
		{0x7f7fffff, 0x7f7fffff},
		{0x7f800000, 0xff800000},
		{0x3f800000, 0},
		{0x7fc12345, 0x3f800000},
	}
	for _, s := range seeds {
		f.Add(s[0], s[1])
	}
	f.Fuzz(func(t *testing.T, left, right uint32) {
		checkSoftFloat32(t, left, right)
	})
}

func FuzzSoftFloat64(f *testing.F) {
	seeds := [][2]uint64{
		{0, 0},
		{0x8000000000000000, 0},
		{1, 1},
		{0x0010000000000000, 1},
		{0x3ff0000000000000, 0x3ca0000000000000},
		{0x7fefffffffffffff, 0x7fefffffffffffff},
		{0x7ff0000000000000, 0xfff0000000000000},
		{0x3ff0000000000000, 0},
		{0x7ff8123456789abc, 0x3ff0000000000000},
	}
	for _, s := range seeds {
		f.Add(s[0], s[1])
	}
	f.Fuzz(func(t *testing.T, left, right uint64) {
		checkSoftFloat64(t, left, right)
	})
}

func checkSoftFloat32(t *testing.T, left, right uint32) {
	t.Helper()
	x := math.Float32frombits(left)
	y := math.Float32frombits(right)
	checkFloat32Result(t, "add", left, right, softFloatAdd32(left, right), math.Float32bits(float32(x+y)))
	checkFloat32Result(t, "subtract", left, right, softFloatSub32(left, right), math.Float32bits(float32(x-y)))
	checkFloat32Result(t, "multiply", left, right, softFloatMul32(left, right), math.Float32bits(float32(x*y)))
	checkFloat32Result(t, "divide", left, right, softFloatDiv32(left, right), math.Float32bits(float32(x/y)))
}

func checkSoftFloat64(t *testing.T, left, right uint64) {
	t.Helper()
	x := math.Float64frombits(left)
	y := math.Float64frombits(right)
	checkFloat64Result(t, "add", left, right, softFloatAdd64(left, right), math.Float64bits(x+y))
	checkFloat64Result(t, "subtract", left, right, softFloatSub64(left, right), math.Float64bits(x-y))
	checkFloat64Result(t, "multiply", left, right, softFloatMul64(left, right), math.Float64bits(x*y))
	checkFloat64Result(t, "divide", left, right, softFloatDiv64(left, right), math.Float64bits(x/y))
}

func checkFloat32Result(t *testing.T, operation string, left, right, got, want uint32) {
	t.Helper()
	if math.IsNaN(float64(math.Float32frombits(want))) {
		if !math.IsNaN(float64(math.Float32frombits(got))) {
			t.Fatalf("softFloat32 %s(%08x, %08x) = %08x, want a NaN", operation, left, right, got)
		}
		return
	}
	if got != want {
		t.Fatalf("softFloat32 %s(%08x, %08x) = %08x, want %08x", operation, left, right, got, want)
	}
}

func checkFloat64Result(t *testing.T, operation string, left, right, got, want uint64) {
	t.Helper()
	if math.IsNaN(math.Float64frombits(want)) {
		if !math.IsNaN(math.Float64frombits(got)) {
			t.Fatalf("softFloat64 %s(%016x, %016x) = %016x, want a NaN", operation, left, right, got)
		}
		return
	}
	if got != want {
		t.Fatalf("softFloat64 %s(%016x, %016x) = %016x, want %016x", operation, left, right, got, want)
	}
}

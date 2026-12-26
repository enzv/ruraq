// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package bpf

import (
	"math"
	"math/rand/v2"
	"testing"

	"github.com/cilium/ebpf/asm"

	"ruraq.dev/internal/isa"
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
	for range 100_000 {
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
	for range 100_000 {
		checkSoftFloat64(t, random.Uint64(), random.Uint64())
	}
}

func TestSoftFloatComparisonsAndMinMaxMatchGo(t *testing.T) {
	edges32 := []uint32{
		0, 0x80000000, 1, 0x80000001, 0x007fffff, 0x00800000,
		0x3f800000, 0xbf800000, 0x7f7fffff, 0xff7fffff,
		0x7f800000, 0xff800000, 0x7fc00000, 0x7f800001, 0xffc12345,
	}
	for _, a := range edges32 {
		for _, b := range edges32 {
			checkSoftFloat32Cmp(t, a, b)
		}
	}
	edges64 := []uint64{
		0, 0x8000000000000000, 1, 0x8000000000000001, 0x000fffffffffffff, 0x0010000000000000,
		0x3ff0000000000000, 0xbff0000000000000, 0x7fefffffffffffff, 0xffefffffffffffff,
		0x7ff0000000000000, 0xfff0000000000000, 0x7ff8000000000000, 0x7ff0000000000001, 0xfff8123456789abc,
	}
	for _, a := range edges64 {
		for _, b := range edges64 {
			checkSoftFloat64Cmp(t, a, b)
		}
	}
	random := rand.New(rand.NewPCG(0x636d70666c6f6174, 0x3132333435363738))
	for range 50_000 {
		checkSoftFloat32Cmp(t, random.Uint32(), random.Uint32())
		checkSoftFloat64Cmp(t, random.Uint64(), random.Uint64())
	}
}

func TestSoftFloatConversionsMatchGo(t *testing.T) {
	intEdges := []int64{
		0, 1, -1, 2, -2, 127, -128, 32767, -32768,
		1<<23 - 1, 1 << 23, 1<<24 - 1, 1 << 24, 1<<24 + 1, 1<<24 + 2, 1<<24 + 3,
		-(1<<24 + 1), math.MaxInt32, math.MinInt32,
		1<<53 - 1, 1 << 53, 1<<53 + 1, 1<<53 + 2, 1<<53 + 3,
		math.MaxInt64 - 1024, math.MaxInt64, math.MinInt64 + 1, math.MinInt64,
	}
	for _, v := range intEdges {
		if got, want := SoftFloatFromInt6432(v), math.Float32bits(float32(v)); got != want {
			t.Fatalf("FromInt6432(%d) = %08x, want %08x", v, got, want)
		}
		if got, want := SoftFloatFromInt6464(v), math.Float64bits(float64(v)); got != want {
			t.Fatalf("FromInt6464(%d) = %016x, want %016x", v, got, want)
		}
	}
	uintEdges := []uint64{
		0, 1, 2, 255, 65535, 1<<24 - 1, 1 << 24, 1<<24 + 1, 1<<24 + 2, 1<<24 + 3,
		math.MaxUint32, 1<<53 - 1, 1 << 53, 1<<53 + 1, 1<<53 + 2, 1<<53 + 3,
		1 << 63, 1<<63 + 1024, math.MaxUint64 - 1, math.MaxUint64,
	}
	for _, v := range uintEdges {
		if got, want := SoftFloatFromUint6432(v), math.Float32bits(float32(v)); got != want {
			t.Fatalf("FromUint6432(%d) = %08x, want %08x", v, got, want)
		}
		if got, want := SoftFloatFromUint6464(v), math.Float64bits(float64(v)); got != want {
			t.Fatalf("FromUint6464(%d) = %016x, want %016x", v, got, want)
		}
	}

	f32Edges := []uint32{
		0, 0x80000000, 1, 0x007fffff, 0x00800000, 0x3f000000, 0xbf000000,
		0x3f800000, 0xbf800000, 0x4b800000, 0x4f000000, 0xcf000000,
		0x5f000000, 0xdf000000, 0x5f800000, 0x7f7fffff, 0x7f800000, 0xff800000, 0x7fc00000,
	}
	for _, b := range f32Edges {
		checkFloat32Conversions(t, b)
	}
	f64Edges := []uint64{
		0, 0x8000000000000000, 1, 0x000fffffffffffff, 0x0010000000000000,
		0x380fffffe0000000, 0x3810000000000000, 0x3fe0000000000000, 0xbfe0000000000000,
		0x3ff0000000000000, 0xbff0000000000000, 0x43dfffffffffffff, 0x43e0000000000000,
		0xc3e0000000000000, 0xc3e0000000000001, 0x43f0000000000000,
		0x47effffff0000000, 0x47effffff8000000, 0x7fefffffffffffff,
		0x7ff0000000000000, 0xfff0000000000000, 0x7ff8000000000000, 0x7ff0000000000001,
	}
	for _, b := range f64Edges {
		checkFloat64Conversions(t, b)
	}

	random := rand.New(rand.NewPCG(0x636f6e7665727421, 0x3938373635343332))
	for range 50_000 {
		u := random.Uint64()
		if got, want := SoftFloatFromInt6432(int64(u)), math.Float32bits(float32(int64(u))); got != want {
			t.Fatalf("FromInt6432(%d) = %08x, want %08x", int64(u), got, want)
		}
		if got, want := SoftFloatFromUint6432(u), math.Float32bits(float32(u)); got != want {
			t.Fatalf("FromUint6432(%d) = %08x, want %08x", u, got, want)
		}
		if got, want := SoftFloatFromInt6464(int64(u)), math.Float64bits(float64(int64(u))); got != want {
			t.Fatalf("FromInt6464(%d) = %016x, want %016x", int64(u), got, want)
		}
		if got, want := SoftFloatFromUint6464(u), math.Float64bits(float64(u)); got != want {
			t.Fatalf("FromUint6464(%d) = %016x, want %016x", u, got, want)
		}
		checkFloat32Conversions(t, random.Uint32())
		checkFloat64Conversions(t, random.Uint64())
	}
}

func TestSoftComplexOperationsMatchGo(t *testing.T) {
	f64Vals := []float64{
		0, math.Copysign(0, -1), 1, -1, 2.5, -3.25,
		1e300, -1e300, 1e-300, -1e-300,
		math.MaxFloat64, math.SmallestNonzeroFloat64,
		math.Inf(1), math.Inf(-1), math.NaN(),
	}
	for _, ar := range f64Vals[:8] {
		for _, ai := range f64Vals[:8] {
			for _, br := range f64Vals {
				for _, bi := range f64Vals[:6] {
					checkSoftComplex128(t, math.Float64bits(ar), math.Float64bits(ai), math.Float64bits(br), math.Float64bits(bi))
				}
			}
		}
	}
	// Specific C99 / Smith division edge pairs.
	c128Edges := [][2]complex128{
		{complex(1e300, 1e300), complex(1e300, 1e300)},
		{complex(1e-300, 1e-300), complex(1e-300, 1e-300)},
		{complex(1, 2), complex(0, 0)},
		{complex(1, 2), complex(math.Copysign(0, -1), 0)},
		{complex(math.Inf(1), 1), complex(1, 2)},
		{complex(1, math.Inf(-1)), complex(3, 4)},
		{complex(1, 2), complex(math.Inf(1), 1)},
		{complex(1, 2), complex(1, math.Inf(-1))},
		{complex(math.Inf(1), math.Inf(1)), complex(math.Inf(1), math.Inf(1))},
		{complex(0, 0), complex(0, 0)},
		{complex(math.NaN(), 1), complex(1, 2)},
		{complex(1, 2), complex(math.NaN(), 1)},
	}
	for _, pair := range c128Edges {
		a, b := pair[0], pair[1]
		checkSoftComplex128(t,
			math.Float64bits(real(a)), math.Float64bits(imag(a)),
			math.Float64bits(real(b)), math.Float64bits(imag(b)),
		)
		checkSoftComplex64(t,
			math.Float32bits(float32(real(a))), math.Float32bits(float32(imag(a))),
			math.Float32bits(float32(real(b))), math.Float32bits(float32(imag(b))),
		)
	}

	random := rand.New(rand.NewPCG(0x636f6d706c657821, 0x3132383634303030))
	for range 25_000 {
		checkSoftComplex64(t, random.Uint32(), random.Uint32(), random.Uint32(), random.Uint32())
		checkSoftComplex128(t, random.Uint64(), random.Uint64(), random.Uint64(), random.Uint64())
	}
}

func TestSelfHostedSoftFloatBPFVerifyAndExecute(t *testing.T) {
	// Verify every self-hosted routine compiles cleanly, passes isa.VerifyEmitted,
	// stays within the 512-byte BPF stack limit, and executes to the exact Go result.
	type unaryCase struct {
		fn   string
		argT sfType
		in   uint64
		want uint64
	}
	unaryCases := []unaryCase{
		{"SoftFloatFromInt6432", sfInt64, ^uint64(41), uint64(SoftFloatFromInt6432(-42))},
		{"SoftFloatFromUint6432", sfUint64, 1<<24 + 3, uint64(SoftFloatFromUint6432(1<<24 + 3))},
		{"SoftFloatFromInt6464", sfInt64, uint64(1) << 63, SoftFloatFromInt6464(math.MinInt64)},
		{"SoftFloatFromUint6464", sfUint64, math.MaxUint64, SoftFloatFromUint6464(math.MaxUint64)},
		{"SoftFloatToInt6432", sfUint32, uint64(math.Float32bits(-123.75)), uint64(SoftFloatToInt6432(math.Float32bits(-123.75)))},
		{"SoftFloatToUint6432", sfUint32, uint64(math.Float32bits(456.5)), SoftFloatToUint6432(math.Float32bits(456.5))},
		{"SoftFloatToInt6464", sfUint64, math.Float64bits(-987654.25), uint64(SoftFloatToInt6464(math.Float64bits(-987654.25)))},
		{"SoftFloatToUint6464", sfUint64, math.Float64bits(123456.75), SoftFloatToUint6464(math.Float64bits(123456.75))},
		{"SoftFloatExt32To64", sfUint32, 0x00400001, SoftFloatExt32To64(0x00400001)},
		{"SoftFloatTrunc64To32", sfUint64, math.Float64bits(3.141592653589793), uint64(SoftFloatTrunc64To32(math.Float64bits(3.141592653589793)))},
	}
	for _, tc := range unaryCases {
		t.Run(tc.fn, func(t *testing.T) {
			got := compileVerifyRunSoftFloat(t, tc.fn, []sfType{tc.argT}, []uint64{tc.in}, 1)[0]
			if got != tc.want {
				t.Fatalf("BPF %s(%#x) = %#x, want %#x", tc.fn, tc.in, got, tc.want)
			}
		})
	}

	type binaryCase struct {
		fn   string
		argT sfType
		a, b uint64
		want uint64
	}
	binaryCases := []binaryCase{
		{"SoftFloatAdd32", sfUint32, uint64(math.Float32bits(1.5)), uint64(math.Float32bits(-2.25)), uint64(SoftFloatAdd32(math.Float32bits(1.5), math.Float32bits(-2.25)))},
		{"SoftFloatSub32", sfUint32, uint64(math.Float32bits(1.5)), uint64(math.Float32bits(2.25)), uint64(SoftFloatSub32(math.Float32bits(1.5), math.Float32bits(2.25)))},
		{"SoftFloatMul32", sfUint32, uint64(math.Float32bits(3.5)), uint64(math.Float32bits(-4.25)), uint64(SoftFloatMul32(math.Float32bits(3.5), math.Float32bits(-4.25)))},
		{"SoftFloatDiv32", sfUint32, uint64(math.Float32bits(10.0)), uint64(math.Float32bits(3.0)), uint64(SoftFloatDiv32(math.Float32bits(10.0), math.Float32bits(3.0)))},
		{"SoftFloatAdd64", sfUint64, math.Float64bits(1.5), math.Float64bits(-2.25), SoftFloatAdd64(math.Float64bits(1.5), math.Float64bits(-2.25))},
		{"SoftFloatSub64", sfUint64, math.Float64bits(1.5), math.Float64bits(2.25), SoftFloatSub64(math.Float64bits(1.5), math.Float64bits(2.25))},
		{"SoftFloatMul64", sfUint64, math.Float64bits(3.5), math.Float64bits(-4.25), SoftFloatMul64(math.Float64bits(3.5), math.Float64bits(-4.25))},
		{"SoftFloatDiv64", sfUint64, math.Float64bits(10.0), math.Float64bits(3.0), SoftFloatDiv64(math.Float64bits(10.0), math.Float64bits(3.0))},
		{"SoftFloatEq32", sfUint32, 0x80000000, 0, 1},
		{"SoftFloatLt32", sfUint32, 0x80000000, 0, 0},
		{"SoftFloatLe32", sfUint32, 0x80000000, 0, 1},
		{"SoftFloatEq64", sfUint64, 0x8000000000000000, 0, 1},
		{"SoftFloatLt64", sfUint64, math.Float64bits(-2.0), math.Float64bits(-1.0), 1},
		{"SoftFloatLe64", sfUint64, math.Float64bits(math.NaN()), math.Float64bits(1.0), 0},
		{"SoftFloatMin64", sfUint64, 0, 0x8000000000000000, 0x8000000000000000},
		{"SoftFloatMax64", sfUint64, 0, 0x8000000000000000, 0},
	}
	for _, tc := range binaryCases {
		t.Run(tc.fn, func(t *testing.T) {
			got := compileVerifyRunSoftFloat(t, tc.fn, []sfType{tc.argT, tc.argT}, []uint64{tc.a, tc.b}, 1)[0]
			if got != tc.want {
				t.Fatalf("BPF %s(%#x, %#x) = %#x, want %#x", tc.fn, tc.a, tc.b, got, tc.want)
			}
		})
	}

	// Complex64 and Complex128 multiply & Smith divide.
	ar64, ai64 := math.Float64bits(1e300), math.Float64bits(2e300)
	br64, bi64 := math.Float64bits(3e300), math.Float64bits(-4e300)
	wantRe64, wantIm64 := SoftComplexDiv128(ar64, ai64, br64, bi64)
	gotDiv128 := compileVerifyRunSoftFloat(t, "SoftComplexDiv128",
		[]sfType{sfUint64, sfUint64, sfUint64, sfUint64},
		[]uint64{ar64, ai64, br64, bi64}, 2)
	if gotDiv128[0] != wantRe64 || gotDiv128[1] != wantIm64 {
		t.Fatalf("BPF SoftComplexDiv128 = (%#x, %#x), want (%#x, %#x)", gotDiv128[0], gotDiv128[1], wantRe64, wantIm64)
	}

	ar32, ai32 := math.Float32bits(3.0), math.Float32bits(4.0)
	br32, bi32 := math.Float32bits(1.0), math.Float32bits(-2.0)
	wantMRe32, wantMIm32 := SoftComplexMul64(ar32, ai32, br32, bi32)
	gotMul64 := compileVerifyRunSoftFloat(t, "SoftComplexMul64",
		[]sfType{sfUint32, sfUint32, sfUint32, sfUint32},
		[]uint64{uint64(ar32), uint64(ai32), uint64(br32), uint64(bi32)}, 2)
	if uint32(gotMul64[0]) != wantMRe32 || uint32(gotMul64[1]) != wantMIm32 {
		t.Fatalf("BPF SoftComplexMul64 = (%#x, %#x), want (%#x, %#x)", gotMul64[0], gotMul64[1], wantMRe32, wantMIm32)
	}
	wantDRe32, wantDIm32 := SoftComplexDiv64(ar32, ai32, br32, bi32)
	gotDiv64 := compileVerifyRunSoftFloat(t, "SoftComplexDiv64",
		[]sfType{sfUint32, sfUint32, sfUint32, sfUint32},
		[]uint64{uint64(ar32), uint64(ai32), uint64(br32), uint64(bi32)}, 2)
	if uint32(gotDiv64[0]) != wantDRe32 || uint32(gotDiv64[1]) != wantDIm32 {
		t.Fatalf("BPF SoftComplexDiv64 = (%#x, %#x), want (%#x, %#x)", gotDiv64[0], gotDiv64[1], wantDRe32, wantDIm32)
	}
}

func compileVerifyRunSoftFloat(t *testing.T, fn string, argTypes []sfType, args []uint64, nRet int) []uint64 {
	t.Helper()
	b := &backend{emitter: emitter{symbolAliases: make(map[string]string)}}
	slots, err := b.allocSoftFloatPoolSlots(len(args) + nRet)
	if err != nil {
		t.Fatalf("allocSoftFloatPoolSlots(%s): %v", fn, err)
	}
	bindings := make([]sfBinding, len(args))
	for i, val := range args {
		b.emit(
			asm.LoadImm(asm.R0, int64(val), asm.DWord),
			asm.StoreMem(asm.R10, slots[i], asm.R0, asm.DWord),
		)
		bindings[i] = sfBinding{slot: slots[i], typ: argTypes[i]}
	}
	retSlots := slots[len(args) : len(args)+nRet]
	if err := b.emitSoftFloatCall(fn, bindings, retSlots); err != nil {
		t.Fatalf("emitSoftFloatCall(%s): %v", fn, err)
	}
	b.emit(asm.LoadMem(asm.R0, asm.R10, retSlots[0], asm.DWord))
	if nRet > 1 {
		b.emit(asm.LoadMem(asm.R1, asm.R10, retSlots[1], asm.DWord))
	}
	b.emit(asm.Return())

	if b.frame.bytes() > 512 {
		t.Fatalf("%s frame size = %d bytes, exceeds 512-byte BPF stack limit", fn, b.frame.bytes())
	}
	b.resolveSymbolAliases()
	if err := isa.VerifyEmitted(b.code, int16(b.frame.bytes())); err != nil {
		t.Fatalf("VerifyEmitted(%s) failed: %v", fn, err)
	}
	code := append(asm.Instructions(nil), b.code...)
	for _, sym := range b.SoftFloatSubprograms() {
		sub, _, err := LowerSoftFloatSubprogram(sym)
		if err != nil {
			t.Fatalf("LowerSoftFloatSubprogram(%s) failed: %v", sym, err)
		}
		code = append(code, sub...)
	}
	r0, r1 := evalSimpleBPF(t, code)
	if nRet == 1 {
		return []uint64{r0}
	}
	return []uint64{r0, r1}
}

// evalSimpleBPF executes straight-line/looping scalar BPF instructions with R10 stack.
func evalSimpleBPF(t *testing.T, insns asm.Instructions) (uint64, uint64) {
	t.Helper()
	labels := make(map[string]int, len(insns))
	for i, inst := range insns {
		if sym := inst.Symbol(); sym != "" {
			labels[sym] = i
		}
	}
	type frame struct {
		retPC int
		r6    uint64
		r7    uint64
		r8    uint64
		r9    uint64
		r10   uint64
	}
	var frames []frame
	var regs [11]uint64
	const frameSize = 512
	var stack [frameSize * 4]byte
	regs[10] = frameSize

	for pc, steps := 0, 0; pc < len(insns); steps++ {
		if steps > 1_000_000 {
			t.Fatal("BPF evaluator exceeded step limit")
		}
		inst := insns[pc]
		op := inst.OpCode
		switch {
		case op.Class().IsJump():
			jmp := op.JumpOp()
			if jmp == asm.Exit {
				if len(frames) == 0 {
					return regs[0], regs[1]
				}
				top := frames[len(frames)-1]
				frames = frames[:len(frames)-1]
				regs[6], regs[7], regs[8], regs[9], regs[10] = top.r6, top.r7, top.r8, top.r9, top.r10
				pc = top.retPC
				continue
			}
			if jmp == asm.Call {
				target, ok := labels[inst.Reference()]
				if !ok {
					t.Fatalf("missing call target %q at pc=%d", inst.Reference(), pc)
				}
				frames = append(frames, frame{retPC: pc + 1, r6: regs[6], r7: regs[7], r8: regs[8], r9: regs[9], r10: regs[10]})
				regs[10] += frameSize
				pc = target
				continue
			}
			if jmp == asm.Ja {
				pc = labels[inst.Reference()]
				continue
			}
			var lhs, rhs uint64
			lhs = regs[inst.Dst]
			if op.Source() == asm.RegSource {
				rhs = regs[inst.Src]
			} else {
				rhs = uint64(inst.Constant)
			}
			taken := false
			switch jmp {
			case asm.JEq:
				taken = lhs == rhs
			case asm.JNE:
				taken = lhs != rhs
			case asm.JGT:
				taken = lhs > rhs
			case asm.JGE:
				taken = lhs >= rhs
			case asm.JLT:
				taken = lhs < rhs
			case asm.JLE:
				taken = lhs <= rhs
			case asm.JSGT:
				taken = int64(lhs) > int64(rhs)
			case asm.JSGE:
				taken = int64(lhs) >= int64(rhs)
			case asm.JSLT:
				taken = int64(lhs) < int64(rhs)
			case asm.JSLE:
				taken = int64(lhs) <= int64(rhs)
			default:
				t.Fatalf("unsupported jump op %v at pc=%d", jmp, pc)
			}
			if taken {
				pc = labels[inst.Reference()]
				continue
			}
		case op.Class() == asm.LdClass && op.Mode() == asm.ImmMode:
			regs[inst.Dst] = uint64(inst.Constant)
		case op.Class() == asm.LdXClass:
			addr := int(int64(regs[inst.Src]) + int64(inst.Offset))
			var v uint64
			for i := 0; i < inst.OpCode.Size().Sizeof(); i++ {
				v |= uint64(stack[addr+i]) << (8 * i)
			}
			regs[inst.Dst] = v
		case op.Class() == asm.StXClass:
			addr := int(int64(regs[inst.Dst]) + int64(inst.Offset))
			v := regs[inst.Src]
			for i := 0; i < inst.OpCode.Size().Sizeof(); i++ {
				stack[addr+i] = byte(v >> (8 * i))
			}
		case op.Class().IsALU():
			is32 := op.Class() == asm.ALUClass
			alu := op.ALUOp()
			var rhs uint64
			if op.Source() == asm.RegSource {
				rhs = regs[inst.Src]
			} else {
				rhs = uint64(inst.Constant)
			}
			lhs := regs[inst.Dst]
			var out uint64
			switch alu {
			case asm.Mov:
				out = rhs
			case asm.Add:
				out = lhs + rhs
			case asm.Sub:
				out = lhs - rhs
			case asm.Mul:
				out = lhs * rhs
			case asm.Div:
				if rhs != 0 {
					out = lhs / rhs
				}
			case asm.And:
				out = lhs & rhs
			case asm.Or:
				out = lhs | rhs
			case asm.Xor:
				out = lhs ^ rhs
			case asm.LSh:
				out = lhs << (rhs & 63)
			case asm.RSh:
				out = lhs >> (rhs & 63)
			case asm.ArSh:
				out = uint64(int64(lhs) >> (rhs & 63))
			case asm.Neg:
				out = uint64(-int64(lhs))
			default:
				t.Fatalf("unsupported ALU op %v at pc=%d", alu, pc)
			}
			if is32 {
				out = uint64(uint32(out))
			}
			regs[inst.Dst] = out
		default:
			t.Fatalf("unsupported BPF instruction %v at pc=%d", inst, pc)
		}
		pc++
	}
	return regs[0], regs[1]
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
		checkSoftFloat32Cmp(t, left, right)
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
		checkSoftFloat64Cmp(t, left, right)
	})
}

func checkSoftFloat32(t *testing.T, left, right uint32) {
	t.Helper()
	x := math.Float32frombits(left)
	y := math.Float32frombits(right)
	checkFloat32Result(t, "add", left, right, SoftFloatAdd32(left, right), math.Float32bits(float32(x+y)))
	checkFloat32Result(t, "subtract", left, right, SoftFloatSub32(left, right), math.Float32bits(float32(x-y)))
	checkFloat32Result(t, "multiply", left, right, SoftFloatMul32(left, right), math.Float32bits(float32(x*y)))
	checkFloat32Result(t, "divide", left, right, SoftFloatDiv32(left, right), math.Float32bits(float32(x/y)))
}

func checkSoftFloat64(t *testing.T, left, right uint64) {
	t.Helper()
	x := math.Float64frombits(left)
	y := math.Float64frombits(right)
	checkFloat64Result(t, "add", left, right, SoftFloatAdd64(left, right), math.Float64bits(x+y))
	checkFloat64Result(t, "subtract", left, right, SoftFloatSub64(left, right), math.Float64bits(x-y))
	checkFloat64Result(t, "multiply", left, right, SoftFloatMul64(left, right), math.Float64bits(x*y))
	checkFloat64Result(t, "divide", left, right, SoftFloatDiv64(left, right), math.Float64bits(x/y))
}

func checkSoftFloat32Cmp(t *testing.T, left, right uint32) {
	t.Helper()
	x := math.Float32frombits(left)
	y := math.Float32frombits(right)
	if got, want := SoftFloatEq32(left, right), x == y; got != want {
		t.Fatalf("SoftFloatEq32(%08x, %08x) = %t, want %t", left, right, got, want)
	}
	if got, want := SoftFloatLt32(left, right), x < y; got != want {
		t.Fatalf("SoftFloatLt32(%08x, %08x) = %t, want %t", left, right, got, want)
	}
	if got, want := SoftFloatLe32(left, right), x <= y; got != want {
		t.Fatalf("SoftFloatLe32(%08x, %08x) = %t, want %t", left, right, got, want)
	}
	checkFloat32Result(t, "min", left, right, SoftFloatMin32(left, right), math.Float32bits(min(x, y)))
	checkFloat32Result(t, "max", left, right, SoftFloatMax32(left, right), math.Float32bits(max(x, y)))
}

func checkSoftFloat64Cmp(t *testing.T, left, right uint64) {
	t.Helper()
	x := math.Float64frombits(left)
	y := math.Float64frombits(right)
	if got, want := SoftFloatEq64(left, right), x == y; got != want {
		t.Fatalf("SoftFloatEq64(%016x, %016x) = %t, want %t", left, right, got, want)
	}
	if got, want := SoftFloatLt64(left, right), x < y; got != want {
		t.Fatalf("SoftFloatLt64(%016x, %016x) = %t, want %t", left, right, got, want)
	}
	if got, want := SoftFloatLe64(left, right), x <= y; got != want {
		t.Fatalf("SoftFloatLe64(%016x, %016x) = %t, want %t", left, right, got, want)
	}
	checkFloat64Result(t, "min", left, right, SoftFloatMin64(left, right), math.Float64bits(min(x, y)))
	checkFloat64Result(t, "max", left, right, SoftFloatMax64(left, right), math.Float64bits(max(x, y)))
}

func checkFloat32Conversions(t *testing.T, b uint32) {
	t.Helper()
	f := math.Float32frombits(b)
	checkFloat64Result(t, "ext32to64", uint64(b), 0, SoftFloatExt32To64(b), math.Float64bits(float64(f)))
	wantI64 := int64(0)
	if !math.IsNaN(float64(f)) && !math.IsInf(float64(f), 0) {
		tr := math.Trunc(float64(f))
		if tr >= -math.Ldexp(1, 63) && tr < math.Ldexp(1, 63) {
			wantI64 = int64(f)
		}
	}
	if got := SoftFloatToInt6432(b); got != wantI64 {
		t.Fatalf("SoftFloatToInt6432(%08x) = %d, want %d", b, got, wantI64)
	}
	wantU64 := uint64(0)
	if !math.IsNaN(float64(f)) && !math.IsInf(float64(f), 0) {
		tr := math.Trunc(float64(f))
		if tr >= 0 && tr < math.Ldexp(1, 64) {
			wantU64 = uint64(f)
		}
	}
	if got := SoftFloatToUint6432(b); got != wantU64 {
		t.Fatalf("SoftFloatToUint6432(%08x) = %d, want %d", b, got, wantU64)
	}
}

func checkFloat64Conversions(t *testing.T, b uint64) {
	t.Helper()
	f := math.Float64frombits(b)
	checkFloat32Result(t, "trunc64to32", uint32(b), uint32(b>>32), SoftFloatTrunc64To32(b), math.Float32bits(float32(f)))
	wantI64 := int64(0)
	if !math.IsNaN(f) && !math.IsInf(f, 0) {
		tr := math.Trunc(f)
		if tr >= -math.Ldexp(1, 63) && tr < math.Ldexp(1, 63) {
			wantI64 = int64(f)
		}
	}
	if got := SoftFloatToInt6464(b); got != wantI64 {
		t.Fatalf("SoftFloatToInt6464(%016x) = %d, want %d", b, got, wantI64)
	}
	wantU64 := uint64(0)
	if !math.IsNaN(f) && !math.IsInf(f, 0) {
		tr := math.Trunc(f)
		if tr >= 0 && tr < math.Ldexp(1, 64) {
			wantU64 = uint64(f)
		}
	}
	if got := SoftFloatToUint6464(b); got != wantU64 {
		t.Fatalf("SoftFloatToUint6464(%016x) = %d, want %d", b, got, wantU64)
	}
}

func checkSoftComplex64(t *testing.T, ar, ai, br, bi uint32) {
	t.Helper()
	af, aif := math.Float32frombits(ar), math.Float32frombits(ai)
	bf, bif := math.Float32frombits(br), math.Float32frombits(bi)
	mre, mim := SoftComplexMul64(ar, ai, br, bi)
	// Explicit float32(...) prevents Go compiler FMA contraction, matching IEEE-754 non-FMA softfloat.
	checkFloat32Result(t, "cmul64.re", ar, br, mre, math.Float32bits(float32(af*bf)-float32(aif*bif)))
	checkFloat32Result(t, "cmul64.im", ai, bi, mim, math.Float32bits(float32(af*bif)+float32(aif*bf)))

	dre, dim := SoftComplexDiv64(ar, ai, br, bi)
	wd := complex(af, aif) / complex(bf, bif)
	checkFloat32Result(t, "cdiv64.re", ar, br, dre, math.Float32bits(real(wd)))
	checkFloat32Result(t, "cdiv64.im", ai, bi, dim, math.Float32bits(imag(wd)))
}

func checkSoftComplex128(t *testing.T, ar, ai, br, bi uint64) {
	t.Helper()
	af, aif := math.Float64frombits(ar), math.Float64frombits(ai)
	bf, bif := math.Float64frombits(br), math.Float64frombits(bi)
	mre, mim := SoftComplexMul128(ar, ai, br, bi)
	checkFloat64Result(t, "cmul128.re", ar, br, mre, math.Float64bits(float64(af*bf)-float64(aif*bif)))
	checkFloat64Result(t, "cmul128.im", ai, bi, mim, math.Float64bits(float64(af*bif)+float64(aif*bf)))

	dre, dim := SoftComplexDiv128(ar, ai, br, bi)
	wd := complex(af, aif) / complex(bf, bif)
	checkFloat64Result(t, "cdiv128.re", ar, br, dre, math.Float64bits(real(wd)))
	checkFloat64Result(t, "cdiv128.im", ai, bi, dim, math.Float64bits(imag(wd)))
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

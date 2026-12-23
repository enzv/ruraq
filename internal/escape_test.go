// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package internal_test

import (
	"bytes"
	"encoding/binary"
	"fmt"
	"go/types"
	"math"
	"math/rand/v2"
	"os"
	"runtime"
	"sort"
	"strings"
	"sync/atomic"
	"testing"

	"github.com/cilium/ebpf"
	"golang.org/x/tools/go/packages"
	"ruraq.dev"
	"ruraq.dev/internal"
	fixtures "ruraq.dev/internal/testdata"
)

const minXDPPacketBytes = 14

// diffRunXDP executes fn natively under gc and compares its XDP verdict and
// resulting packet bytes against the ruraq-compiled BPF program via BPF_PROG_RUN.
func xdpVerdictABI(v ruraq.Verdict) uint32 {
	switch v {
	case ruraq.Aborted:
		return 0
	case ruraq.Drop:
		return 1
	case ruraq.Pass:
		return 2
	case ruraq.Tx:
		return 3
	case ruraq.Redirect:
		return 4
	default:
		return uint32(v)
	}
}

func diffRunXDP(t *testing.T, prog *ebpf.Program, fn func(*ruraq.XDP) ruraq.Verdict, packet []byte) {
	t.Helper()
	if len(packet) < minXDPPacketBytes {
		t.Fatalf("XDP packet length %d < %d (ETH_HLEN)", len(packet), minXDPPacketBytes)
	}

	gcBuf := bytes.Clone(packet)
	var ctx ruraq.XDP
	ctx.Data = gcBuf
	wantRet := xdpVerdictABI(fn(&ctx))
	wantOut := ctx.Data

	bpfOut := make([]byte, max(len(packet), len(wantOut)))
	opts := &ebpf.RunOptions{
		Data:    bytes.Clone(packet),
		DataOut: bpfOut,
	}
	gotRet, err := internal.KernelProgramRun(t, prog, opts)
	if err != nil {
		t.Fatalf("BPF_PROG_RUN: %v", err)
	}
	if gotRet != wantRet {
		internal.RecordGoParity(t, false)
		t.Fatalf("XDP action mismatch: ruraq=%d, gc=%d", gotRet, wantRet)
	}
	if len(opts.DataOut) < len(wantOut) {
		internal.RecordGoParity(t, false)
		t.Fatalf("packet length mismatch: ruraq=%d, gc=%d", len(opts.DataOut), len(wantOut))
	}
	if !bytes.Equal(opts.DataOut[:len(wantOut)], wantOut) {
		internal.RecordGoParity(t, false)
		t.Fatalf("packet bytes mismatch:\n  ruraq: %x\n  gc:    %x", opts.DataOut[:len(wantOut)], wantOut)
	}
	internal.RecordGoParity(t, true)
}

// diffRunXDPFloat compares an XDP program against gc while treating any two NaN
// bit patterns at the specified float32 or float64 byte offsets as equivalent.
func diffRunXDPFloat(t *testing.T, prog *ebpf.Program, fn func(*ruraq.XDP) ruraq.Verdict, packet []byte, floatWidth int, floatOffsets ...int) {
	t.Helper()
	if len(packet) < minXDPPacketBytes {
		t.Fatalf("XDP packet length %d < %d (ETH_HLEN)", len(packet), minXDPPacketBytes)
	}

	gcBuf := bytes.Clone(packet)
	var ctx ruraq.XDP
	ctx.Data = gcBuf
	wantRet := xdpVerdictABI(fn(&ctx))
	wantOut := ctx.Data

	bpfOut := make([]byte, max(len(packet), len(wantOut)))
	opts := &ebpf.RunOptions{
		Data:    bytes.Clone(packet),
		DataOut: bpfOut,
	}
	gotRet, err := internal.KernelProgramRun(t, prog, opts)
	if err != nil {
		t.Fatalf("BPF_PROG_RUN: %v", err)
	}
	if gotRet != wantRet {
		internal.RecordGoParity(t, false)
		t.Fatalf("XDP action mismatch: ruraq=%d, gc=%d", gotRet, wantRet)
	}
	if len(opts.DataOut) < len(wantOut) {
		internal.RecordGoParity(t, false)
		t.Fatalf("packet length mismatch: ruraq=%d, gc=%d", len(opts.DataOut), len(wantOut))
	}
	gotOut := bytes.Clone(opts.DataOut[:len(wantOut)])
	normWant := bytes.Clone(wantOut)
	for _, off := range floatOffsets {
		switch floatWidth {
		case 32:
			if off+4 <= len(gotOut) {
				g := math.Float32frombits(binary.NativeEndian.Uint32(gotOut[off:]))
				w := math.Float32frombits(binary.NativeEndian.Uint32(normWant[off:]))
				if math.IsNaN(float64(g)) && math.IsNaN(float64(w)) {
					binary.NativeEndian.PutUint32(gotOut[off:], 0x7fc00000)
					binary.NativeEndian.PutUint32(normWant[off:], 0x7fc00000)
				}
			}
		case 64:
			if off+8 <= len(gotOut) {
				g := math.Float64frombits(binary.NativeEndian.Uint64(gotOut[off:]))
				w := math.Float64frombits(binary.NativeEndian.Uint64(normWant[off:]))
				if math.IsNaN(g) && math.IsNaN(w) {
					binary.NativeEndian.PutUint64(gotOut[off:], 0x7ff8000000000000)
					binary.NativeEndian.PutUint64(normWant[off:], 0x7ff8000000000000)
				}
			}
		}
	}
	if !bytes.Equal(gotOut, normWant) {
		internal.RecordGoParity(t, false)
		t.Fatalf("packet bytes mismatch:\n  ruraq: %x\n  gc:    %x", opts.DataOut[:len(wantOut)], wantOut)
	}
	internal.RecordGoParity(t, true)
}

func loadDiffXDP(t *testing.T, source, entry string, cleanupOwner ...*testing.T) *ebpf.Program {
	t.Helper()
	prog, err := internal.KernelTestXDPProgram(t, source, entry, cleanupOwner...)
	if internal.PermissionUnavailable(err) {
		t.Fatalf("kernel XDP loading unavailable in the enabled integration job: %v", err)
	}
	if err != nil {
		t.Fatalf("load %s: %v", entry, err)
	}
	return prog
}

func TestKernel_ABI_Frames(t *testing.T) {
	internal.Subject(t, internal.SubjectSubprogramABI)
	t.Parallel()
	internal.RequireKernelTests(t)
	tests := []struct {
		entry string
		fn    func(*ruraq.XDP) ruraq.Verdict
		input []uint32
		words int
	}{
		{entry: "ABIFrameTwelveArguments", fn: fixtures.ABIFrameTwelveArguments, words: 4},
		{entry: "ABIFrameMixedTuple", fn: fixtures.ABIFrameMixedTuple, words: 4},
		{entry: "ABIFrameZeroArguments", fn: fixtures.ABIFrameZeroArguments, words: 4},
		{entry: "ABIFrameOneArgument", fn: fixtures.ABIFrameOneArgument, input: []uint32{0, 0x12345678}},
		{entry: "ABIFrameTwoArguments", fn: fixtures.ABIFrameTwoArguments, input: []uint32{0, 0x12, 0x21}},
		{entry: "ABIFrameFourArguments", fn: fixtures.ABIFrameFourArguments, input: []uint32{0, 2, 3, 5, 7}},
		{entry: "ABIFrameFiveArguments", fn: fixtures.ABIFrameFiveArguments, input: []uint32{0, 1, 2, 3, 4, 5}},
		{entry: "ABIFrameSixArguments", fn: fixtures.ABIFrameSixArguments, input: []uint32{0, 1, 2, 3, 4, 5, 6}},
		{entry: "ABIFrameFiveResults", fn: fixtures.ABIFrameFiveResults, input: []uint32{0, 0, 0, 0, 0, 0, 0x12345678}, words: 12},
		{entry: "ABIFrameNestedCall", fn: fixtures.ABIFrameNestedCall, words: 6},
		{entry: "ABIFramePointerAlias", fn: fixtures.ABIFramePointerAlias, input: []uint32{0, 10}},
	}
	for _, tc := range tests {
		t.Run(tc.entry, func(t *testing.T) {
			prog := loadDiffXDP(t, "internal/testdata/abi.go", tc.entry)
			words := append([]uint32(nil), tc.input...)
			if len(words) < tc.words {
				words = append(words, make([]uint32, tc.words-len(words))...)
			}
			diffRunXDP(t, prog, tc.fn, internal.XDPPacketWords(words...))
		})
	}
}

func TestKernel_ABI_MultipleResults(t *testing.T) {
	internal.Subject(t, internal.SubjectMultipleReturns)
	t.Parallel()
	internal.RequireKernelTests(t)
	tests := []struct {
		entry   string
		fn      func(*ruraq.XDP) ruraq.Verdict
		packet  []byte
		mapName string
	}{
		{
			entry:  "MultiResultScalarForward",
			fn:     fixtures.MultiResultScalarForward,
			packet: internal.XDPPacketWords(0, 0, 0x12345678),
		},
		{
			entry:  "MultiResultAggregateLayout",
			fn:     fixtures.MultiResultAggregateLayout,
			packet: internal.XDPPacketWords(0, 0, 0, 0, 0x12345678),
		},
		{
			entry:  "MultiResultNamedReturns",
			fn:     fixtures.MultiResultNamedReturns,
			packet: internal.XDPPacketWords(0, 0, 0x12345679),
		},
		{
			entry:   "MultiResultBoundedString",
			fn:      fixtures.MultiResultBoundedString,
			packet:  internal.XDPPacketWords(0, 39),
			mapName: "DeferOut",
		},
	}
	for _, tc := range tests {
		t.Run(tc.entry, func(t *testing.T) {
			if tc.mapName == "" {
				prog := loadDiffXDP(t, "internal/testdata/abi.go", tc.entry)
				diffRunXDP(t, prog, tc.fn, tc.packet)
				return
			}
			fixtures.DeferOut[0] = 0
			col, err := internal.KernelTestCollection(t, "internal/testdata/abi.go", tc.entry, ebpf.XDP)
			if internal.PermissionUnavailable(err) {
				t.Fatalf("kernel XDP collection loading unavailable: %v", err)
			}
			if err != nil {
				t.Fatalf("load %s: %v", tc.entry, err)
			}
			diffRunXDP(t, col.Programs[tc.entry], tc.fn, tc.packet)
			var got uint32
			if err := col.Maps[tc.mapName].Lookup(uint32(0), &got); err != nil {
				t.Fatalf("read %s[0]: %v", tc.mapName, err)
			}
			if want := fixtures.DeferOut[0]; got != want {
				t.Fatalf("%s[0] mismatch: ruraq=%d, gc=%d", tc.mapName, got, want)
			}
		})
	}
	t.Run("deferred results are discarded after side effects", func(t *testing.T) {
		fixtures.DeferOut[0] = 0
		col, err := internal.KernelTestCollection(t, "internal/testdata/abi.go", "MultiResultDeferredDiscard", ebpf.XDP)
		if internal.PermissionUnavailable(err) {
			t.Fatalf("kernel XDP collection loading unavailable: %v", err)
		}
		if err != nil {
			t.Fatalf("load deferred multiple-result collection: %v", err)
		}
		diffRunXDP(t, col.Programs["MultiResultDeferredDiscard"], fixtures.MultiResultDeferredDiscard, internal.XDPPacketWords(0, 0x89abcdef))
		var key, got uint32
		if err := col.Maps["DeferOut"].Lookup(&key, &got); err != nil {
			t.Fatalf("read deferred result side effect: %v", err)
		}
		if want := fixtures.DeferOut[0]; got != want {
			t.Fatalf("deferred map value mismatch: ruraq=%#x, gc=%#x", got, want)
		}
	})
}

func TestKernel_Integers_DivisionAndRemainder(t *testing.T) {
	internal.Subject(t, internal.SubjectIntegers)
	t.Parallel()
	internal.RequireKernelTests(t)
	entries := []struct {
		entry string
		fn    func(*ruraq.XDP) ruraq.Verdict
		cases [][2]uint32
	}{
		{
			entry: "DivideUnsigned",
			fn:    fixtures.DivideUnsigned,
			cases: [][2]uint32{{0xffffffff, 3}, {17, 0}},
		},
		{
			entry: "RemainderUnsigned",
			fn:    fixtures.RemainderUnsigned,
			cases: [][2]uint32{{11, 3}, {17, 0}},
		},
		{
			entry: "DivideSigned",
			fn:    fixtures.DivideSigned,
			cases: [][2]uint32{{0xffffffef, 5}, {17, 0xfffffffb}, {17, 0}, {0x80000000, 0xffffffff}},
		},
		{
			entry: "RemainderSigned",
			fn:    fixtures.RemainderSigned,
			cases: [][2]uint32{{0xffffffef, 5}, {17, 0xfffffffb}, {17, 0}},
		},
	}
	rng := rand.New(rand.NewPCG(0x6469766d6f64, 0x32303236))
	for _, item := range entries {
		prog := loadDiffXDP(t, "internal/testdata/integers.go", item.entry)
		for _, pair := range item.cases {
			t.Run(fmt.Sprintf("%s/%08x/%08x", item.entry, pair[0], pair[1]), func(t *testing.T) {
				input := make([]byte, 8)
				binary.LittleEndian.PutUint32(input, pair[0])
				binary.LittleEndian.PutUint32(input[4:], pair[1])
				diffRunXDP(t, prog, item.fn, internal.NetworkTestRunPacket(input))
			})
		}
		t.Run(item.entry+"/random", func(t *testing.T) {
			for range 32 {
				input := make([]byte, 8)
				binary.LittleEndian.PutUint32(input, rng.Uint32())
				binary.LittleEndian.PutUint32(input[4:], rng.Uint32())
				diffRunXDP(t, prog, item.fn, internal.NetworkTestRunPacket(input))
			}
		})
	}
}

func TestKernel_Integers_UnaryAndBitClear(t *testing.T) {
	internal.Subject(t, internal.SubjectIntegers)
	t.Parallel()
	internal.RequireKernelTests(t)
	tests := []struct {
		entry string
		fn    func(*ruraq.XDP) ruraq.Verdict
		cases [][]uint32
	}{
		{
			entry: "UnaryIntegerOperators",
			fn:    fixtures.UnaryIntegerOperators,
			cases: [][]uint32{{0}, {1}, {0x7fffffff}, {0x80000000}, {0xffffffff}},
		},
		{
			entry: "BitClear32",
			fn:    fixtures.BitClear32,
			cases: [][]uint32{{0, 0xffffffff}, {0xaaaaaaaa, 0x55555555}},
		},
		{
			entry: "BitClear64",
			fn:    fixtures.BitClear64,
			cases: [][]uint32{{0x89abcdef, 0x01234567, 0xf0f0f0f0, 0x0ff00ff0}},
		},
	}
	rng := rand.New(rand.NewPCG(0x756e617279, 0x626974636c72))
	for _, tc := range tests {
		t.Run(tc.entry, func(t *testing.T) {
			prog := loadDiffXDP(t, "internal/testdata/integers.go", tc.entry)
			for _, vec := range tc.cases {
				packet := make([]byte, len(vec)*4)
				for i, v := range vec {
					binary.LittleEndian.PutUint32(packet[i*4:], v)
				}
				diffRunXDP(t, prog, tc.fn, internal.NetworkTestRunPacket(packet))
			}
			nWords := len(tc.cases[0])
			for range 16 {
				packet := make([]byte, nWords*4)
				for i := range nWords {
					binary.LittleEndian.PutUint32(packet[i*4:], rng.Uint32())
				}
				diffRunXDP(t, prog, tc.fn, internal.NetworkTestRunPacket(packet))
			}
		})
	}
}

func TestKernel_Integers_BitwiseAndShortCircuit(t *testing.T) {
	internal.Subject(t, internal.SubjectIntegers)
	t.Parallel()
	internal.RequireKernelTests(t)
	entries := []struct {
		entry string
		fn    func(*ruraq.XDP) ruraq.Verdict
		cases [][]uint32
	}{
		{entry: "IntegerBitwiseMask", fn: fixtures.IntegerBitwiseMask, cases: [][]uint32{{0, 11, 13}}},
		{entry: "ShortCircuitAnd", fn: fixtures.ShortCircuitAnd, cases: [][]uint32{{0, 0, 0, 1}, {0, 0, 5, 1}, {0, 1, 5, 0}, {0, 2, 5, 1}}},
		{entry: "ShortCircuitOr", fn: fixtures.ShortCircuitOr, cases: [][]uint32{{0, 2, 5, 1}, {0, 0, 0, 1}, {0, 0, 5, 1}, {0, 1, 5, 0}}},
		{entry: "ShiftVariable", fn: fixtures.ShiftVariable, cases: [][]uint32{{0, 1, 0}, {0, 1, 31}, {0, 1, 32}}},
		{entry: "SignedShift", fn: fixtures.SignedShift, cases: [][]uint32{{0, 0x80000000, 1}, {0, 0x80000000, 32}, {0, 0x7fffffff, 31}}},
	}
	rng := rand.New(rand.NewPCG(0x7368696674, 0x626974776973))
	for _, item := range entries {
		prog := loadDiffXDP(t, "internal/testdata/integers.go", item.entry)
		for _, words := range item.cases {
			t.Run(fmt.Sprintf("%s/%08x/%08x", item.entry, words[1], words[2]), func(t *testing.T) {
				diffRunXDP(t, prog, item.fn, internal.XDPPacketWords(words...))
			})
		}
		if item.entry == "ShiftVariable" || item.entry == "SignedShift" {
			t.Run(item.entry+"/random", func(t *testing.T) {
				for range 32 {
					diffRunXDP(t, prog, item.fn, internal.XDPPacketWords(0, rng.Uint32(), rng.Uint32()%65))
				}
			})
		}
	}
}

func TestKernel_Lowering_ScalarBoundariesAndPhi(t *testing.T) {
	internal.Subject(t, internal.SubjectIntegers)
	t.Parallel()
	internal.RequireKernelTests(t)
	tests := []struct {
		file   string
		entry  string
		fn     func(*ruraq.XDP) ruraq.Verdict
		packet []byte
	}{
		{file: "internal/testdata/integers.go", entry: "ScalarBoundaries", fn: fixtures.ScalarBoundaries, packet: internal.XDPPacketWords(0, 0, 0, 0, 0)},
		{file: "internal/testdata/integers.go", entry: "ScalarBoundaries", fn: fixtures.ScalarBoundaries, packet: internal.XDPPacketWords(0, 255, 127, 65535, 0x80000000)},
		{file: "internal/testdata/integers.go", entry: "ScalarBoundaries", fn: fixtures.ScalarBoundaries, packet: internal.XDPPacketWords(0, 1, 127, 2, 0)},
		{file: "internal/testdata/integers.go", entry: "ScalarBoundaries", fn: fixtures.ScalarBoundaries, packet: internal.XDPPacketWords(0, 1, 0, 65535, 0)},
		{file: "internal/testdata/control_flow.go", entry: "ParallelAssignmentCycle", fn: fixtures.ParallelAssignmentCycle, packet: internal.XDPPacketWords(0, 0)},
		{file: "internal/testdata/control_flow.go", entry: "ParallelAssignmentCycle", fn: fixtures.ParallelAssignmentCycle, packet: internal.XDPPacketWords(0, 1)},
		{file: "internal/testdata/control_flow.go", entry: "ParallelAssignmentCycle", fn: fixtures.ParallelAssignmentCycle, packet: internal.XDPPacketWords(0, 2)},
		{file: "internal/testdata/control_flow.go", entry: "ParallelAssignmentCycle", fn: fixtures.ParallelAssignmentCycle, packet: internal.XDPPacketWords(0, 3)},
	}
	for _, tc := range tests {
		t.Run(fmt.Sprintf("%s/%08x", tc.entry, binary.LittleEndian.Uint32(tc.packet[4:8])), func(t *testing.T) {
			prog := loadDiffXDP(t, tc.file, tc.entry)
			diffRunXDP(t, prog, tc.fn, tc.packet)
		})
	}
}

func TestKernel_Lowering_StaticConstants(t *testing.T) {
	internal.Subject(t, internal.SubjectIntegers)
	t.Parallel()
	internal.RequireKernelTests(t)
	tests := []struct {
		source string
		entry  string
		fn     func(*ruraq.XDP) ruraq.Verdict
	}{
		{source: "internal/testdata/strings.go", entry: "StaticStringLength", fn: fixtures.StaticStringLength},
		{source: "internal/testdata/strings.go", entry: "StaticStringComparison", fn: fixtures.StaticStringComparison},
		{source: "internal/testdata/unsafe.go", entry: "StaticUnsafeLayout", fn: fixtures.StaticUnsafeLayout},
	}
	for _, tc := range tests {
		t.Run(tc.entry, func(t *testing.T) {
			prog := loadDiffXDP(t, tc.source, tc.entry)
			diffRunXDP(t, prog, tc.fn, internal.NetworkTestRunPacket([]byte{0xa5}))
		})
	}
}

func TestKernel_Float_Comparison(t *testing.T) {
	internal.Subject(t, internal.SubjectFloat)
	t.Parallel()
	if testing.Short() {
		internal.SkipDisabled(t, "skipping kernel integration test in -short mode")
	}
	internal.RequireKernelTests(t)
	f32Entries := []struct {
		entry string
		fn    func(*ruraq.XDP) ruraq.Verdict
	}{
		{"Float32Equal", fixtures.Float32Equal},
		{"Float32NotEqual", fixtures.Float32NotEqual},
		{"Float32Less", fixtures.Float32Less},
		{"Float32LessEqual", fixtures.Float32LessEqual},
		{"Float32Greater", fixtures.Float32Greater},
		{"Float32GreaterEqual", fixtures.Float32GreaterEqual},
	}
	f32Cases := []struct {
		name        string
		left, right uint32
	}{
		{"signed zero equality", 0x00000000, 0x80000000},
		{"positive order", 0x3f800000, 0x40000000},
		{"negative to zero", 0xbf800000, 0x00000000},
		{"infinities", 0xff800000, 0x7f800000},
		{"minimum subnormal", 0x00000001, 0x00000000},
		{"nan comparison", 0x7fc00001, 0x3f800000},
	}
	for _, item := range f32Entries {
		prog := loadDiffXDP(t, "internal/testdata/float.go", item.entry)
		for _, tc := range f32Cases {
			t.Run(item.entry+"/"+tc.name, func(t *testing.T) {
				pkt := make([]byte, 12)
				binary.NativeEndian.PutUint32(pkt[4:8], tc.left)
				binary.NativeEndian.PutUint32(pkt[8:12], tc.right)
				diffRunXDP(t, prog, item.fn, internal.NetworkTestRunPacket(pkt))
			})
		}
	}
	f64Entries := []struct {
		entry string
		fn    func(*ruraq.XDP) ruraq.Verdict
	}{
		{"Float64Equal", fixtures.Float64Equal},
		{"Float64NotEqual", fixtures.Float64NotEqual},
		{"Float64Less", fixtures.Float64Less},
		{"Float64LessEqual", fixtures.Float64LessEqual},
		{"Float64Greater", fixtures.Float64Greater},
		{"Float64GreaterEqual", fixtures.Float64GreaterEqual},
	}
	f64Cases := []struct {
		name        string
		left, right uint64
	}{
		{"signed zero equality", 0x0000000000000000, 0x8000000000000000},
		{"positive order", 0x3ff0000000000000, 0x4000000000000000},
		{"negative to zero", 0xbff0000000000000, 0x0000000000000000},
		{"infinities", 0xfff0000000000000, 0x7ff0000000000000},
		{"minimum subnormal", 0x0000000000000001, 0x0000000000000000},
		{"nan comparison", 0x7ff8000000000001, 0x3ff0000000000000},
	}
	for _, item := range f64Entries {
		prog := loadDiffXDP(t, "internal/testdata/float.go", item.entry)
		for _, tc := range f64Cases {
			t.Run(item.entry+"/"+tc.name, func(t *testing.T) {
				pkt := make([]byte, 24)
				binary.NativeEndian.PutUint64(pkt[8:16], tc.left)
				binary.NativeEndian.PutUint64(pkt[16:24], tc.right)
				diffRunXDP(t, prog, item.fn, internal.NetworkTestRunPacket(pkt))
			})
		}
	}
	prog32RT := loadDiffXDP(t, "internal/testdata/float.go", "Float32RoundTripBits")
	for _, input := range []uint32{0x80000000, 0x7fc00001} {
		pkt := make([]byte, 8)
		binary.NativeEndian.PutUint32(pkt[4:8], input)
		diffRunXDP(t, prog32RT, fixtures.Float32RoundTripBits, internal.NetworkTestRunPacket(pkt))
	}
	prog64RT := loadDiffXDP(t, "internal/testdata/float.go", "Float64RoundTripBits")
	for _, input := range []uint64{0x8000000000000000, 0x7ff8000000000001} {
		pkt := make([]byte, 16)
		binary.NativeEndian.PutUint64(pkt[8:16], input)
		diffRunXDP(t, prog64RT, fixtures.Float64RoundTripBits, internal.NetworkTestRunPacket(pkt))
	}
	for _, item := range []struct {
		entry string
		fn    func(*ruraq.XDP) ruraq.Verdict
	}{
		{"FloatMultipleResults", fixtures.FloatMultipleResults},
		{"FloatAggregateResult", fixtures.FloatAggregateResult},
	} {
		t.Run(item.entry, func(t *testing.T) {
			prog := loadDiffXDP(t, "internal/testdata/float.go", item.entry)
			pkt := make([]byte, 32)
			binary.NativeEndian.PutUint32(pkt[16:20], 0x7fc00001)
			binary.NativeEndian.PutUint64(pkt[24:32], 0x8000000000000000)
			diffRunXDP(t, prog, item.fn, pkt)
		})
	}
}

func TestKernel_Float_Negation(t *testing.T) {
	internal.Subject(t, internal.SubjectFloat)
	t.Parallel()
	if testing.Short() {
		internal.SkipDisabled(t, "skipping kernel integration test in -short mode")
	}
	internal.RequireKernelTests(t)
	prog32 := loadDiffXDP(t, "internal/testdata/float.go", "Float32Negate")
	for _, input := range []uint32{
		0x00000000, 0x80000000, 0x3f800000, 0xbf800000,
		0x7f800000, 0xff800000, 0x00000001, 0x007fffff,
		0x7fc12345, 0x7f812345,
	} {
		pkt := make([]byte, 8)
		binary.NativeEndian.PutUint32(pkt[4:8], input)
		diffRunXDPFloat(t, prog32, fixtures.Float32Negate, internal.NetworkTestRunPacket(pkt), 32, 0)
	}
	prog64 := loadDiffXDP(t, "internal/testdata/float.go", "Float64Negate")
	for _, input := range []uint64{
		0x0000000000000000, 0x8000000000000000,
		0x3ff0000000000000, 0xbff0000000000000,
		0x7ff0000000000000, 0xfff0000000000000,
		0x0000000000000001, 0x000fffffffffffff,
		0x7ff8123456789abc, 0x7ff0123456789abc,
	} {
		pkt := make([]byte, 16)
		binary.NativeEndian.PutUint64(pkt[8:16], input)
		diffRunXDPFloat(t, prog64, fixtures.Float64Negate, internal.NetworkTestRunPacket(pkt), 64, 0)
	}
}

func TestKernel_Float_MinMax(t *testing.T) {
	internal.Subject(t, internal.SubjectFloat)
	t.Parallel()
	if testing.Short() {
		internal.SkipDisabled(t, "skipping kernel integration test in -short mode")
	}
	internal.RequireKernelTests(t)
	f32Cases := []struct {
		name        string
		left, right uint32
	}{
		{"signed zeros", 0x00000000, 0x80000000},
		{"negative zero and positive value", 0x80000000, 0x3f800000},
		{"negative value and negative zero", 0xbf800000, 0x80000000},
		{"equal finite values preserve first", 0x3fc00000, 0x3fc00000},
		{"negative and positive infinity", 0xff800000, 0x7f800000},
		{"subnormal and zero", 0x00000001, 0x00000000},
		{"quiet NaN on left", 0x7fc00001, 0x3f800000},
		{"quiet NaN on right", 0x3f800000, 0x7fc00001},
		{"two signaling NaNs", 0x7f800001, 0xff800001},
	}
	for _, item := range []struct {
		entry string
		fn    func(*ruraq.XDP) ruraq.Verdict
	}{
		{"Float32Min", fixtures.Float32Min},
		{"Float32Max", fixtures.Float32Max},
	} {
		prog := loadDiffXDP(t, "internal/testdata/float.go", item.entry)
		for _, tc := range f32Cases {
			t.Run(item.entry+"/"+tc.name, func(t *testing.T) {
				pkt := make([]byte, 12)
				binary.NativeEndian.PutUint32(pkt[4:8], tc.left)
				binary.NativeEndian.PutUint32(pkt[8:12], tc.right)
				diffRunXDPFloat(t, prog, item.fn, internal.NetworkTestRunPacket(pkt), 32, 0)
			})
		}
	}
	f64Cases := []struct {
		name        string
		left, right uint64
	}{
		{"signed zeros", 0x0000000000000000, 0x8000000000000000},
		{"negative zero and positive value", 0x8000000000000000, 0x3ff0000000000000},
		{"negative value and negative zero", 0xbff0000000000000, 0x8000000000000000},
		{"equal finite values preserve first", 0x3ff8000000000000, 0x3ff8000000000000},
		{"negative and positive infinity", 0xfff0000000000000, 0x7ff0000000000000},
		{"subnormal and zero", 0x0000000000000001, 0x0000000000000000},
		{"quiet NaN on left", 0x7ff8000000000001, 0x3ff0000000000000},
		{"quiet NaN on right", 0x3ff0000000000000, 0x7ff8000000000001},
		{"two signaling NaNs", 0x7ff0000000000001, 0xfff0000000000001},
	}
	for _, item := range []struct {
		entry string
		fn    func(*ruraq.XDP) ruraq.Verdict
	}{
		{"Float64Min", fixtures.Float64Min},
		{"Float64Max", fixtures.Float64Max},
	} {
		prog := loadDiffXDP(t, "internal/testdata/float.go", item.entry)
		for _, tc := range f64Cases {
			t.Run(item.entry+"/"+tc.name, func(t *testing.T) {
				pkt := make([]byte, 24)
				binary.NativeEndian.PutUint64(pkt[8:16], tc.left)
				binary.NativeEndian.PutUint64(pkt[16:24], tc.right)
				diffRunXDPFloat(t, prog, item.fn, internal.NetworkTestRunPacket(pkt), 64, 0)
			})
		}
	}
}

func TestKernel_Float_Arithmetic(t *testing.T) {
	internal.Subject(t, internal.SubjectFloat)
	t.Parallel()
	if testing.Short() {
		internal.SkipDisabled(t, "skipping kernel integration test in -short mode")
	}
	internal.RequireKernelTests(t)
	rng := rand.New(rand.NewPCG(0x666c6f6174, 0x6172697468))
	f32Entries := []struct {
		entry string
		fn    func(*ruraq.XDP) ruraq.Verdict
	}{
		{"Float32Add", fixtures.Float32Add},
		{"Float32Subtract", fixtures.Float32Subtract},
		{"Float32Multiply", fixtures.Float32Multiply},
		{"Float32Divide", fixtures.Float32Divide},
	}
	f32Inputs := internal.Float32ArithmeticInputs()
	for _, item := range f32Entries {
		t.Run(item.entry, func(t *testing.T) {
			prog := loadDiffXDP(t, "internal/testdata/float.go", item.entry)
			for _, in := range f32Inputs {
				pkt := make([]byte, 16)
				binary.NativeEndian.PutUint32(pkt[4:8], uint32(in.Left))
				binary.NativeEndian.PutUint32(pkt[8:12], uint32(in.Right))
				diffRunXDPFloat(t, prog, item.fn, internal.NetworkTestRunPacket(pkt), 32, 0)
			}
			for range 32 {
				pkt := make([]byte, 16)
				binary.NativeEndian.PutUint32(pkt[4:8], rng.Uint32())
				binary.NativeEndian.PutUint32(pkt[8:12], rng.Uint32())
				diffRunXDPFloat(t, prog, item.fn, internal.NetworkTestRunPacket(pkt), 32, 0)
			}
		})
	}
	f64Entries := []struct {
		entry string
		fn    func(*ruraq.XDP) ruraq.Verdict
	}{
		{"Float64Add", fixtures.Float64Add},
		{"Float64Subtract", fixtures.Float64Subtract},
		{"Float64Multiply", fixtures.Float64Multiply},
		{"Float64Divide", fixtures.Float64Divide},
	}
	f64Inputs := internal.Float64ArithmeticInputs()
	for _, item := range f64Entries {
		t.Run(item.entry, func(t *testing.T) {
			prog := loadDiffXDP(t, "internal/testdata/float.go", item.entry)
			for _, in := range f64Inputs {
				pkt := make([]byte, 24)
				binary.NativeEndian.PutUint64(pkt[8:16], in.Left)
				binary.NativeEndian.PutUint64(pkt[16:24], in.Right)
				diffRunXDPFloat(t, prog, item.fn, internal.NetworkTestRunPacket(pkt), 64, 0)
			}
			for range 32 {
				pkt := make([]byte, 24)
				binary.NativeEndian.PutUint64(pkt[8:16], rng.Uint64())
				binary.NativeEndian.PutUint64(pkt[16:24], rng.Uint64())
				diffRunXDPFloat(t, prog, item.fn, internal.NetworkTestRunPacket(pkt), 64, 0)
			}
		})
	}
}

func TestKernel_Complex_Arithmetic(t *testing.T) {
	internal.Subject(t, internal.SubjectComplex)
	t.Parallel()
	if testing.Short() {
		internal.SkipDisabled(t, "skipping kernel integration test in -short mode")
	}
	internal.RequireKernelTests(t)
	rng := rand.New(rand.NewPCG(0x636f6d706c65, 0x786172697468))
	c64Entries := []struct {
		entry string
		fn    func(*ruraq.XDP) ruraq.Verdict
	}{
		{"Complex64Add", fixtures.Complex64Add},
		{"Complex64Subtract", fixtures.Complex64Subtract},
		{"Complex64Multiply", fixtures.Complex64Multiply},
		{"Complex64Divide", fixtures.Complex64Divide},
	}
	for _, item := range c64Entries {
		t.Run(item.entry, func(t *testing.T) {
			prog := loadDiffXDP(t, "internal/testdata/complex.go", item.entry)
			for _, in := range internal.Complex64Inputs(item.entry == "Complex64Divide") {
				pkt := make([]byte, 24)
				binary.NativeEndian.PutUint32(pkt[8:12], in.LeftReal)
				binary.NativeEndian.PutUint32(pkt[12:16], in.LeftImag)
				binary.NativeEndian.PutUint32(pkt[16:20], in.RightReal)
				binary.NativeEndian.PutUint32(pkt[20:24], in.RightImag)
				diffRunXDPFloat(t, prog, item.fn, internal.NetworkTestRunPacket(pkt), 32, 0, 4)
			}
			for range 16 {
				pkt := make([]byte, 24)
				binary.NativeEndian.PutUint32(pkt[8:12], rng.Uint32())
				binary.NativeEndian.PutUint32(pkt[12:16], rng.Uint32())
				binary.NativeEndian.PutUint32(pkt[16:20], rng.Uint32())
				binary.NativeEndian.PutUint32(pkt[20:24], rng.Uint32())
				diffRunXDPFloat(t, prog, item.fn, internal.NetworkTestRunPacket(pkt), 32, 0, 4)
			}
		})
	}
	c128Entries := []struct {
		entry string
		fn    func(*ruraq.XDP) ruraq.Verdict
	}{
		{"Complex128Add", fixtures.Complex128Add},
		{"Complex128Subtract", fixtures.Complex128Subtract},
		{"Complex128Multiply", fixtures.Complex128Multiply},
		{"Complex128Divide", fixtures.Complex128Divide},
	}
	for _, item := range c128Entries {
		t.Run(item.entry, func(t *testing.T) {
			prog := loadDiffXDP(t, "internal/testdata/complex.go", item.entry)
			for _, in := range internal.Complex128Inputs(item.entry == "Complex128Divide") {
				pkt := make([]byte, 40)
				binary.NativeEndian.PutUint64(pkt[8:16], in.LeftReal)
				binary.NativeEndian.PutUint64(pkt[16:24], in.LeftImag)
				binary.NativeEndian.PutUint64(pkt[24:32], in.RightReal)
				binary.NativeEndian.PutUint64(pkt[32:40], in.RightImag)
				diffRunXDPFloat(t, prog, item.fn, internal.NetworkTestRunPacket(pkt), 64, 0, 8)
			}
			for range 16 {
				pkt := make([]byte, 40)
				binary.NativeEndian.PutUint64(pkt[8:16], rng.Uint64())
				binary.NativeEndian.PutUint64(pkt[16:24], rng.Uint64())
				binary.NativeEndian.PutUint64(pkt[24:32], rng.Uint64())
				binary.NativeEndian.PutUint64(pkt[32:40], rng.Uint64())
				diffRunXDPFloat(t, prog, item.fn, internal.NetworkTestRunPacket(pkt), 64, 0, 8)
			}
		})
	}
}

func TestKernel_Complex_WidthConversions(t *testing.T) {
	internal.Subject(t, internal.SubjectComplex)
	t.Parallel()
	if testing.Short() {
		internal.SkipDisabled(t, "skipping kernel integration test in -short mode")
	}
	internal.RequireKernelTests(t)
	t.Run("Complex64To128", func(t *testing.T) {
		prog := loadDiffXDP(t, "internal/testdata/complex.go", "Complex64To128")
		for _, in := range [][2]uint32{
			{0, 0x80000000}, {1, 2}, {0x007fffff, 0x00800000},
			{0x3fc00000, 0xc0000000}, {0x7f7fffff, 0xff800000}, {0x7fc00001, 0xff800001},
		} {
			pkt := make([]byte, 24)
			binary.NativeEndian.PutUint32(pkt[16:20], in[0])
			binary.NativeEndian.PutUint32(pkt[20:24], in[1])
			diffRunXDPFloat(t, prog, fixtures.Complex64To128, internal.NetworkTestRunPacket(pkt), 64, 0, 8)
		}
	})
	t.Run("Complex128To64", func(t *testing.T) {
		prog := loadDiffXDP(t, "internal/testdata/complex.go", "Complex128To64")
		for _, in := range [][2]uint64{
			{0, 0x8000000000000000},
			{1, 0x000fffffffffffff},
			{0x36a0000000000000, 0x3690000000000000},
			{0x3ff0000010000000, 0x3ff0000030000000},
			{math.Float64bits(float64(math.MaxFloat32)), 0x7ff0000000000000},
			{0x47effffff0000000, 0xc7effffff0000000},
			{0x47f0000000000000, 0xc7f0000000000000},
			{math.Float64bits(math.Ldexp(1, 276)), math.Float64bits(-math.Ldexp(1, 276))},
			{0x513fffffe0000000, 0xd13fffffe0000000},
			{math.Float64bits(math.MaxFloat64), math.Float64bits(-math.MaxFloat64)},
			{0x7ff8000000000001, 0xfff0000000000001},
		} {
			pkt := make([]byte, 32)
			binary.NativeEndian.PutUint64(pkt[16:24], in[0])
			binary.NativeEndian.PutUint64(pkt[24:32], in[1])
			diffRunXDPFloat(t, prog, fixtures.Complex128To64, internal.NetworkTestRunPacket(pkt), 32, 0, 4)
		}
	})
}

func TestKernel_Calls_MethodExpressions(t *testing.T) {
	internal.Subject(t, internal.SubjectCalls)
	t.Parallel()
	internal.RequireKernelTests(t)
	tests := []struct {
		entry string
		fn    func(*ruraq.XDP) ruraq.Verdict
		input []uint32
	}{
		{entry: "MethodExpressionValueReceiver", fn: fixtures.MethodExpressionValueReceiver, input: []uint32{0, 7, 11}},
		{entry: "MethodExpressionPointerReceiver", fn: fixtures.MethodExpressionPointerReceiver, input: []uint32{0, 5}},
		{entry: "MethodExpressionFiniteTargetSet", fn: fixtures.MethodExpressionFiniteTargetSet, input: []uint32{0, 20, 5}},
		{entry: "MethodExpressionFiniteTargetSet", fn: fixtures.MethodExpressionFiniteTargetSet, input: []uint32{1, 20, 5}},
	}
	for _, tc := range tests {
		t.Run(tc.entry, func(t *testing.T) {
			prog := loadDiffXDP(t, "internal/testdata/calls.go", tc.entry)
			diffRunXDP(t, prog, tc.fn, internal.XDPPacketWords(tc.input...))
		})
	}
}

func TestKernel_Calls_FunctionValueDispatch(t *testing.T) {
	internal.Subject(t, internal.SubjectCalls)
	t.Parallel()
	internal.RequireKernelTests(t)
	tests := []struct {
		entry string
		fn    func(*ruraq.XDP) ruraq.Verdict
		input []uint32
	}{
		{entry: "IndirectFunctionStaticValue", fn: fixtures.IndirectFunctionStaticValue, input: []uint32{0, 41}},
		{entry: "IndirectFunctionClosedPhi", fn: fixtures.IndirectFunctionClosedPhi, input: []uint32{0, 7, 0}},
		{entry: "IndirectFunctionClosedPhi", fn: fixtures.IndirectFunctionClosedPhi, input: []uint32{0, 7, 1}},
	}
	progs := make(map[string]*ebpf.Program)
	cleanupOwner := t
	for _, tc := range tests {
		t.Run(fmt.Sprintf("%s/%v", tc.entry, tc.input), func(t *testing.T) {
			prog := progs[tc.entry]
			if prog == nil {
				prog = loadDiffXDP(t, "internal/testdata/calls.go", tc.entry, cleanupOwner)
				progs[tc.entry] = prog
			}
			diffRunXDP(t, prog, tc.fn, internal.XDPPacketWords(tc.input...))
		})
	}
}

func TestKernel_Calls_MethodValues(t *testing.T) {
	internal.Subject(t, internal.SubjectCalls)
	t.Parallel()
	internal.RequireKernelTests(t)
	tests := []struct {
		entry string
		fn    func(*ruraq.XDP) ruraq.Verdict
		input []uint32
	}{
		{entry: "MethodValueSavedValueReceiver", fn: fixtures.MethodValueSavedValueReceiver, input: []uint32{0, 7, 11}},
		{entry: "MethodValueSavedPointerReceiver", fn: fixtures.MethodValueSavedPointerReceiver, input: []uint32{0, 5}},
	}
	for _, tc := range tests {
		t.Run(tc.entry, func(t *testing.T) {
			prog := loadDiffXDP(t, "internal/testdata/calls.go", tc.entry)
			diffRunXDP(t, prog, tc.fn, internal.XDPPacketWords(tc.input...))
		})
	}
}

func TestKernel_Calls_ClosureCapture(t *testing.T) {
	internal.Subject(t, internal.SubjectCalls)
	t.Parallel()
	internal.RequireKernelTests(t)
	progs := make(map[string]*ebpf.Program)
	cleanupOwner := t
	tests := []struct {
		entry  string
		fn     func(*ruraq.XDP) ruraq.Verdict
		packet []byte
	}{
		{entry: "ClosureCapture", fn: fixtures.ClosureCapture, packet: internal.NetworkTestRunPacket([]byte{5})},
		{entry: "ClosureCaptureAfterMutation", fn: fixtures.ClosureCaptureAfterMutation, packet: internal.NetworkTestRunPacket([]byte{5})},
		{entry: "ClosurePassedToFunctionParameter", fn: fixtures.ClosurePassedToFunctionParameter, packet: internal.NetworkTestRunPacket([]byte{5})},
		{entry: "ClosureMutatesCapture", fn: fixtures.ClosureMutatesCapture, packet: internal.NetworkTestRunPacket([]byte{5})},
		{entry: "ClosureSharedCapture", fn: fixtures.ClosureSharedCapture, packet: internal.NetworkTestRunPacket([]byte{5})},
		{entry: "ClosureMutatesStruct", fn: fixtures.ClosureMutatesStruct, packet: internal.XDPPacketWords(0, 1, 2, 3, 1)},
		{entry: "ClosureSharedStruct", fn: fixtures.ClosureSharedStruct, packet: internal.NetworkTestRunPacket([]byte{5})},
		{entry: "ClosureMutatesArray", fn: fixtures.ClosureMutatesArray, packet: internal.XDPPacketWords(0, 2, 3, 4, 0, 2)},
		{entry: "ClosureMutatesArray", fn: fixtures.ClosureMutatesArray, packet: internal.XDPPacketWords(0, 2, 3, 4, 3, 2)},
	}
	for _, tc := range tests {
		t.Run(tc.entry, func(t *testing.T) {
			prog := progs[tc.entry]
			if prog == nil {
				prog = loadDiffXDP(t, "internal/testdata/calls.go", tc.entry, cleanupOwner)
				progs[tc.entry] = prog
			}
			diffRunXDP(t, prog, tc.fn, tc.packet)
		})
	}
}

func TestKernel_Calls_InterfaceDispatch(t *testing.T) {
	internal.Subject(t, internal.SubjectInterface)
	t.Parallel()
	internal.RequireKernelTests(t)
	entries := []struct {
		entry string
		fn    func(*ruraq.XDP) ruraq.Verdict
	}{
		{"StaticInterfaceCall", fixtures.StaticInterfaceCall},
		{"StaticInterfaceCallAfterMutation", fixtures.StaticInterfaceCallAfterMutation},
		{"StaticInterfacePhiCall", fixtures.StaticInterfacePhiCall},
		{"DynamicInterfaceTarget", fixtures.DynamicInterfaceTarget},
		{"StaticPointerInterfaceCall", fixtures.StaticPointerInterfaceCall},
	}
	inputs := [][2]uint8{{0, 0}, {1, 1}, {127, 127}, {255, 255}}
	for _, item := range entries {
		prog := loadDiffXDP(t, "internal/testdata/calls.go", item.entry)
		for _, in := range inputs {
			t.Run(fmt.Sprintf("%s/%d/%d", item.entry, in[0], in[1]), func(t *testing.T) {
				diffRunXDP(t, prog, item.fn, internal.NetworkTestRunPacket([]byte{in[0], in[1]}))
			})
		}
	}
}

func TestKernel_Calls_TypeAssertionsAndSwitches(t *testing.T) {
	internal.Subject(t, internal.SubjectInterface)
	t.Parallel()
	internal.RequireKernelTests(t)
	tests := []struct {
		entry string
		fn    func(*ruraq.XDP) ruraq.Verdict
		input []byte
	}{
		{entry: "TypeAssertKnownSuccess", fn: fixtures.TypeAssertKnownSuccess, input: []byte{19}},
		{entry: "TypeAssertKnownSuccess", fn: fixtures.TypeAssertKnownSuccess, input: []byte{255}},
		{entry: "TypeAssertKnownFailureCommaOK", fn: fixtures.TypeAssertKnownFailureCommaOK, input: []byte{19}},
		{entry: "TypeAssertClosedWorldPhi", fn: fixtures.TypeAssertClosedWorldPhi, input: []byte{0, 19}},
		{entry: "TypeAssertClosedWorldPhi", fn: fixtures.TypeAssertClosedWorldPhi, input: []byte{1, 19}},
		{entry: "TypeSwitchClosedScalarSet", fn: fixtures.TypeSwitchClosedScalarSet, input: []byte{0, 19}},
		{entry: "TypeSwitchClosedScalarSet", fn: fixtures.TypeSwitchClosedScalarSet, input: []byte{1, 19}},
		{entry: "TypeSwitchClosedScalarSet", fn: fixtures.TypeSwitchClosedScalarSet, input: []byte{2, 19}},
		{entry: "TypeSwitchGroupedScalarCases", fn: fixtures.TypeSwitchGroupedScalarCases, input: []byte{0, 19}},
		{entry: "TypeSwitchGroupedScalarCases", fn: fixtures.TypeSwitchGroupedScalarCases, input: []byte{1, 19}},
		{entry: "TypeSwitchGroupedScalarCases", fn: fixtures.TypeSwitchGroupedScalarCases, input: []byte{2, 19}},
	}
	progs := make(map[string]*ebpf.Program)
	cleanupOwner := t
	for _, tc := range tests {
		t.Run(fmt.Sprintf("%s/%v", tc.entry, tc.input), func(t *testing.T) {
			prog := progs[tc.entry]
			if prog == nil {
				prog = loadDiffXDP(t, "internal/testdata/calls.go", tc.entry, cleanupOwner)
				progs[tc.entry] = prog
			}
			diffRunXDP(t, prog, tc.fn, internal.NetworkTestRunPacket(tc.input))
		})
	}
}

func TestKernel_Calls_Variadic(t *testing.T) {
	internal.Subject(t, internal.SubjectVariadic)
	t.Parallel()
	internal.RequireKernelTests(t)
	tests := []struct {
		entry string
		fn    func(*ruraq.XDP) ruraq.Verdict
		words int
	}{
		{entry: "VariadicZeroArguments", fn: fixtures.VariadicZeroArguments, words: 4},
		{entry: "VariadicZeroArgumentsIsNil", fn: fixtures.VariadicZeroArgumentsIsNil, words: 4},
		{entry: "VariadicPackedArguments", fn: fixtures.VariadicPackedArguments, words: 4},
		{entry: "VariadicPackedValues", fn: fixtures.VariadicPackedValues, words: 4},
		{entry: "VariadicSliceSpread", fn: fixtures.VariadicSliceSpread, words: 4},
		{entry: "VariadicSliceSpreadPreservesBacking", fn: fixtures.VariadicSliceSpreadPreservesBacking, words: 6},
		{entry: "VariadicEmptyNonNilSpread", fn: fixtures.VariadicEmptyNonNilSpread, words: 4},
		{entry: "VariadicPrefixAndSpread", fn: fixtures.VariadicPrefixAndSpread, words: 4},
		{entry: "VariadicArgumentsEvaluatedLeftToRight", fn: fixtures.VariadicArgumentsEvaluatedLeftToRight, words: 4},
		{entry: "VariadicNamedElementType", fn: fixtures.VariadicNamedElementType, words: 4},
	}
	for _, tc := range tests {
		t.Run(tc.entry, func(t *testing.T) {
			prog := loadDiffXDP(t, "internal/testdata/calls.go", tc.entry)
			diffRunXDP(t, prog, tc.fn, internal.XDPPacketWords(make([]uint32, tc.words)...))
		})
	}
}

func TestKernel_Generics_Methods(t *testing.T) {
	internal.Subject(t, internal.SubjectGenerics)
	t.Parallel()
	internal.RequireKernelTests(t)
	tests := []struct {
		entry  string
		fn     func(*ruraq.XDP) ruraq.Verdict
		packet []byte
	}{
		{entry: "GenericMethod", fn: fixtures.GenericMethod, packet: internal.XDPPacketWords(5, 0)},
		{entry: "GenericMethodDistinctTypeArgs", fn: fixtures.GenericMethodDistinctTypeArgs, packet: internal.XDPPacketWords(5, 6, 0)},
	}
	for _, tc := range tests {
		t.Run(tc.entry, func(t *testing.T) {
			prog := loadDiffXDP(t, "internal/testdata/generics.go", tc.entry)
			diffRunXDP(t, prog, tc.fn, tc.packet)
		})
	}
}

func TestKernel_Generics_FunctionAssignment(t *testing.T) {
	internal.Subject(t, internal.SubjectGenerics)
	t.Parallel()
	internal.RequireKernelTests(t)
	prog := loadDiffXDP(t, "internal/testdata/generics.go", "GenericFunctionAssignment")
	diffRunXDP(t, prog, fixtures.GenericFunctionAssignment, internal.XDPPacketWords(0x12345678, 0))
}

func TestKernel_Generics_Aliases(t *testing.T) {
	internal.Subject(t, internal.SubjectGenerics)
	t.Parallel()
	internal.RequireKernelTests(t)
	prog := loadDiffXDP(t, "internal/testdata/generics.go", "GenericAlias")
	diffRunXDP(t, prog, fixtures.GenericAlias, internal.XDPPacketWords(77, 0))
}

func TestKernel_ControlFlow_RangeAndValueSemantics(t *testing.T) {
	internal.Subject(t, internal.SubjectControlFlow)
	t.Parallel()
	internal.RequireKernelTests(t)
	tests := []struct {
		name   string
		file   string
		entry  string
		fn     func(*ruraq.XDP) ruraq.Verdict
		packet []byte
	}{
		{file: "internal/testdata/control_flow.go", entry: "RangeArray", fn: fixtures.RangeArray},
		{file: "internal/testdata/control_flow.go", entry: "RangeArrayValueCopies", fn: fixtures.RangeArrayValueCopies, packet: internal.XDPPacketWords(0, 1, 2, 3, 99)},
		{file: "internal/testdata/control_flow.go", entry: "RangeArrayIndexOnlyExpressionEvaluatedOnce", fn: fixtures.RangeArrayIndexOnlyExpressionEvaluatedOnce},
		{file: "internal/testdata/control_flow.go", entry: "RangeArrayIndexOnlyConstantLengthSkipsExpression", fn: fixtures.RangeArrayIndexOnlyConstantLengthSkipsExpression},
		{file: "internal/testdata/control_flow.go", entry: "RangeArrayExpressionEvaluatedOnce", fn: fixtures.RangeArrayExpressionEvaluatedOnce},
		{file: "internal/testdata/control_flow.go", entry: "RangePointerArray", fn: fixtures.RangePointerArray, packet: internal.XDPPacketWords(0, 1, 2, 3, 9)},
		{file: "internal/testdata/control_flow.go", entry: "RangeIntegerMax", fn: fixtures.RangeIntegerMax},
		{file: "internal/testdata/control_flow.go", entry: "RangeIntegerTooLarge", fn: fixtures.RangeIntegerTooLarge},
		{file: "internal/testdata/iterators.go", entry: "RangeFuncSum", fn: fixtures.RangeFuncSum},
		{file: "internal/testdata/iterators.go", entry: "RangeFuncTwoValues", fn: fixtures.RangeFuncTwoValues},
		{file: "internal/testdata/iterators.go", entry: "RangeFuncContinue", fn: fixtures.RangeFuncContinue},
		{file: "internal/testdata/iterators.go", entry: "RangeFuncBreak", fn: fixtures.RangeFuncBreak},
		{file: "internal/testdata/iterators.go", entry: "RangeFuncLabeledExit", fn: fixtures.RangeFuncLabeledExit},
		{name: "range return exits the enclosing function", file: "internal/testdata/iterators.go", entry: "RangeFuncReturn", fn: fixtures.RangeFuncReturn},
		{file: "internal/testdata/control_flow.go", entry: "SteppedAscendingLoop", fn: fixtures.SteppedAscendingLoop},
		{file: "internal/testdata/control_flow.go", entry: "SteppedDescendingLoop", fn: fixtures.SteppedDescendingLoop},
		{file: "internal/testdata/control_flow.go", entry: "SteppedInclusiveDescendingLoop", fn: fixtures.SteppedInclusiveDescendingLoop},
		{file: "internal/testdata/control_flow.go", entry: "ReversedConditionLoop", fn: fixtures.ReversedConditionLoop},
		{file: "internal/testdata/control_flow.go", entry: "ExactUnequalStrideLoop", fn: fixtures.ExactUnequalStrideLoop},
		{file: "internal/testdata/control_flow.go", entry: "BreakControlledAscendingLoop", fn: fixtures.BreakControlledAscendingLoop},
		{file: "internal/testdata/control_flow.go", entry: "BreakControlledDescendingLoop", fn: fixtures.BreakControlledDescendingLoop},
		{name: "descending threshold/empty", file: "internal/testdata/control_flow.go", entry: "DescendingLoopWithRuntimeThreshold", fn: fixtures.DescendingLoopWithRuntimeThreshold, packet: internal.XDPPacketWords(15)},
		{name: "descending threshold/partial", file: "internal/testdata/control_flow.go", entry: "DescendingLoopWithRuntimeThreshold", fn: fixtures.DescendingLoopWithRuntimeThreshold, packet: internal.XDPPacketWords(12)},
		{name: "descending threshold/full", file: "internal/testdata/control_flow.go", entry: "DescendingLoopWithRuntimeThreshold", fn: fixtures.DescendingLoopWithRuntimeThreshold, packet: internal.XDPPacketWords(0)},
		{name: "descending threshold/above start", file: "internal/testdata/control_flow.go", entry: "DescendingLoopWithRuntimeThreshold", fn: fixtures.DescendingLoopWithRuntimeThreshold, packet: internal.XDPPacketWords(255)},
		{file: "internal/testdata/structs.go", entry: "StructCopy", fn: fixtures.StructCopy, packet: internal.XDPPacketWords(0, 5, 9, 2)},
		{file: "internal/testdata/structs.go", entry: "StructArgument", fn: fixtures.StructArgument, packet: internal.XDPPacketWords(0, 5, 9, 7)},
		{file: "internal/testdata/structs.go", entry: "StructResult", fn: fixtures.StructResult, packet: internal.XDPPacketWords(0, 5, 9)},
		{file: "internal/testdata/arrays.go", entry: "ArrayCopy", fn: fixtures.ArrayCopy, packet: internal.XDPPacketWords(0, 5, 9, 2)},
		{file: "internal/testdata/arrays.go", entry: "ArrayArgument", fn: fixtures.ArrayArgument, packet: internal.XDPPacketWords(0, 5, 9, 7)},
		{file: "internal/testdata/arrays.go", entry: "ArrayResult", fn: fixtures.ArrayResult, packet: internal.XDPPacketWords(0, 5, 9)},
		{file: "internal/testdata/arrays.go", entry: "ArrayStructValueIndex", fn: fixtures.ArrayStructValueIndex, packet: internal.XDPPacketWords(0, 1, 10, 3, 20, 9)},
		{file: "internal/testdata/arrays.go", entry: "GuardedSignedIndex", fn: fixtures.GuardedSignedIndex, packet: internal.XDPPacketWords(0, 1)},
		{name: "signed index/negative", file: "internal/testdata/arrays.go", entry: "GuardedSignedIndex", fn: fixtures.GuardedSignedIndex, packet: internal.XDPPacketWords(0, 0xffffffff)},
		{name: "signed index/lower bound", file: "internal/testdata/arrays.go", entry: "GuardedSignedIndex", fn: fixtures.GuardedSignedIndex, packet: internal.XDPPacketWords(0, 0)},
		{name: "signed index/upper bound", file: "internal/testdata/arrays.go", entry: "GuardedSignedIndex", fn: fixtures.GuardedSignedIndex, packet: internal.XDPPacketWords(0, 2)},
		{file: "internal/testdata/arrays.go", entry: "GuardedOrIndex", fn: fixtures.GuardedOrIndex, packet: internal.XDPPacketWords(0, 0xffffffff)},
		{name: "or guard/lower bound", file: "internal/testdata/arrays.go", entry: "GuardedOrIndex", fn: fixtures.GuardedOrIndex, packet: internal.XDPPacketWords(0, 0)},
		{name: "or guard/upper bound", file: "internal/testdata/arrays.go", entry: "GuardedOrIndex", fn: fixtures.GuardedOrIndex, packet: internal.XDPPacketWords(0, 2)},
		{file: "internal/testdata/arrays.go", entry: "GuardedUnsignedIndex", fn: fixtures.GuardedUnsignedIndex, packet: internal.XDPPacketWords(0, 2)},
		{name: "unsigned index/first element", file: "internal/testdata/arrays.go", entry: "GuardedUnsignedIndex", fn: fixtures.GuardedUnsignedIndex, packet: internal.XDPPacketWords(0, 0)},
		{name: "unsigned index/last element", file: "internal/testdata/arrays.go", entry: "GuardedUnsignedIndex", fn: fixtures.GuardedUnsignedIndex, packet: internal.XDPPacketWords(0, 1)},
		{name: "unsigned index/max uint32", file: "internal/testdata/arrays.go", entry: "GuardedUnsignedIndex", fn: fixtures.GuardedUnsignedIndex, packet: internal.XDPPacketWords(0, 0xffffffff)},
		{file: "internal/testdata/arrays.go", entry: "JoinedIndex", fn: fixtures.JoinedIndex, packet: internal.XDPPacketWords(0, 9)},
		{name: "joined index/first arm", file: "internal/testdata/arrays.go", entry: "JoinedIndex", fn: fixtures.JoinedIndex, packet: internal.XDPPacketWords(0, 0)},
		{file: "internal/testdata/arrays.go", entry: "BoundedLoopIndex", fn: fixtures.BoundedLoopIndex, packet: internal.XDPPacketWords(0, 1, 2, 3, 4)},
		{file: "internal/testdata/arrays.go", entry: "GuardedStructArrayIndex", fn: fixtures.GuardedStructArrayIndex, packet: internal.XDPPacketWords(0, 3, 4, 1)},
		{name: "struct array/first element", file: "internal/testdata/arrays.go", entry: "GuardedStructArrayIndex", fn: fixtures.GuardedStructArrayIndex, packet: internal.XDPPacketWords(0, 3, 4, 0)},
		{name: "struct array/out of range", file: "internal/testdata/arrays.go", entry: "GuardedStructArrayIndex", fn: fixtures.GuardedStructArrayIndex, packet: internal.XDPPacketWords(0, 3, 4, 2)},
		{file: "internal/testdata/arrays.go", entry: "DynamicArrayIndex", fn: fixtures.DynamicArrayIndex, packet: internal.XDPPacketWords(0, 1, 3, 4)},
		{name: "masked index/even", file: "internal/testdata/arrays.go", entry: "DynamicArrayIndex", fn: fixtures.DynamicArrayIndex, packet: internal.XDPPacketWords(0, 2, 3, 4)},
		{name: "masked index/odd", file: "internal/testdata/arrays.go", entry: "DynamicArrayIndex", fn: fixtures.DynamicArrayIndex, packet: internal.XDPPacketWords(0, 3, 3, 4)},
		{file: "internal/testdata/calls.go", entry: "MethodValue", fn: fixtures.MethodValue, packet: internal.XDPPacketWords(0, 7, 11)},
		{file: "internal/testdata/calls.go", entry: "StructMethodValue", fn: fixtures.StructMethodValue, packet: internal.XDPPacketWords(0, 5, 9)},
		{file: "internal/testdata/calls.go", entry: "PointerMethod", fn: fixtures.PointerMethod, packet: internal.XDPPacketWords(0, 5)},
		{file: "internal/testdata/calls.go", entry: "PointerStructMethod", fn: fixtures.PointerStructMethod, packet: internal.XDPPacketWords(0, 5, 9)},
		{file: "internal/testdata/generics.go", entry: "GenericMaxSigned", fn: fixtures.GenericMaxSigned, packet: internal.XDPPacketWords(0, 0xfffffff9, 4)},
		{file: "internal/testdata/generics.go", entry: "GenericMaxUnsigned", fn: fixtures.GenericMaxUnsigned, packet: internal.XDPPacketWords(0, 1, 0xffffffff)},
	}
	progs := make(map[string]*ebpf.Program)
	cleanupOwner := t
	for _, tc := range tests {
		name := tc.name
		if name == "" {
			name = tc.entry
		}
		t.Run(name, func(t *testing.T) {
			key := tc.file + "/" + tc.entry
			prog := progs[key]
			if prog == nil {
				prog = loadDiffXDP(t, tc.file, tc.entry, cleanupOwner)
				progs[key] = prog
			}
			pkt := tc.packet
			if pkt == nil {
				pkt = internal.NetworkTestRunPacket([]byte{0})
			}
			diffRunXDP(t, prog, tc.fn, pkt)
		})
	}
}

func TestKernel_ControlFlow_LoopsAndBranches(t *testing.T) {
	internal.Subject(t, internal.SubjectControlFlow)
	t.Parallel()
	internal.RequireKernelTests(t)
	progs := make(map[string]*ebpf.Program)
	getProg := func(entry string) *ebpf.Program {
		if progs[entry] == nil {
			progs[entry] = loadDiffXDP(t, "internal/testdata/control_flow.go", entry)
		}
		return progs[entry]
	}
	loopProg := getProg("LoopControl")
	for _, tc := range []struct {
		name   string
		stop   uint8
		swapAt uint8
	}{
		{"break before loop", 0, 4},
		{"continue before swap", 4, 1},
		{"loop-carried swap", 8, 3},
		{"break after swap", 5, 3},
		{"stop exceeds static bound", 255, 7},
	} {
		t.Run(tc.name, func(t *testing.T) {
			diffRunXDP(t, loopProg, fixtures.LoopControl, internal.NetworkTestRunPacket([]byte{tc.stop, tc.swapAt}))
		})
	}
	for _, tc := range []struct {
		entry  string
		fn     func(*ruraq.XDP) ruraq.Verdict
		packet []byte
	}{
		{"LoopCarriedSwap", fixtures.LoopCarriedSwap, make([]byte, 64)},
		{"LabeledLoop", fixtures.LabeledLoop, []byte{1, 2}},
		{"LabeledLoop", fixtures.LabeledLoop, []byte{0, 0}},
		{"LabeledLoop", fixtures.LabeledLoop, []byte{255, 255}},
		{"LabeledContinue", fixtures.LabeledContinue, []byte{1, 2}},
		{"LabeledContinue", fixtures.LabeledContinue, []byte{0, 0}},
		{"LabeledContinue", fixtures.LabeledContinue, []byte{255, 255}},
		{"NestedLoops", fixtures.NestedLoops, []byte{0}},
		{"DynamicBoundedLoop", fixtures.DynamicBoundedLoop, []byte{0}},
		{"DynamicBoundedLoop", fixtures.DynamicBoundedLoop, []byte{15}},
		{"DynamicBoundedLoop", fixtures.DynamicBoundedLoop, []byte{2}},
		{"DynamicBoundedLoop", fixtures.DynamicBoundedLoop, []byte{16}},
		{"DynamicBoundedLoop", fixtures.DynamicBoundedLoop, []byte{17}},
		{"DynamicBoundedLoop", fixtures.DynamicBoundedLoop, []byte{255}},
		{"SignedNonzeroStartLoop", fixtures.SignedNonzeroStartLoop, []byte{0}},
		{"DynamicIntegerRange", fixtures.DynamicIntegerRange, []byte{0}},
		{"DynamicIntegerRange", fixtures.DynamicIntegerRange, []byte{15}},
		{"DynamicIntegerRange", fixtures.DynamicIntegerRange, []byte{2}},
		{"DynamicIntegerRange", fixtures.DynamicIntegerRange, []byte{16}},
		{"DynamicIntegerRange", fixtures.DynamicIntegerRange, []byte{17}},
		{"DynamicIntegerRange", fixtures.DynamicIntegerRange, []byte{255}},
		{"FallthroughSwitch", fixtures.FallthroughSwitch, []byte{1}},
		{"FallthroughSwitch", fixtures.FallthroughSwitch, []byte{2}},
	} {
		t.Run(tc.entry, func(t *testing.T) {
			diffRunXDP(t, getProg(tc.entry), tc.fn, internal.NetworkTestRunPacket(tc.packet))
		})
	}
}

func TestKernel_Strings_Operations(t *testing.T) {
	internal.Subject(t, internal.SubjectStrings)
	t.Parallel()
	internal.RequireKernelTests(t)
	tests := []struct {
		name  string
		entry string
		fn    func(*ruraq.XDP) ruraq.Verdict
		input []uint32
		words int
	}{
		{name: "literal byte length", entry: "StringLiteralLength", fn: fixtures.StringLiteralLength, words: 4},
		{name: "byte to string copies backing", entry: "StringBytesConversionCopies", fn: fixtures.StringBytesConversionCopies, words: 4},
		{name: "invalid UTF-8 advances by one byte", entry: "StringRangeInvalidUTF8", fn: fixtures.StringRangeInvalidUTF8, words: 4},
		{name: "concatenation and equality", entry: "StringConcatAndCompare", fn: fixtures.StringConcatAndCompare, words: 4},
		{name: "byte index and substring", entry: "StringIndexAndSlice", fn: fixtures.StringIndexAndSlice, words: 4},
		{name: "range uses UTF-8 byte offsets", entry: "StringRangeUTF8Widths", fn: fixtures.StringRangeUTF8Widths, words: 4},
		{name: "rune conversion emits UTF-8", entry: "StringRuneToUTF8", fn: fixtures.StringRuneToUTF8, words: 4},
		{name: "invalid rune uses replacement character", entry: "StringInvalidRuneReplacement", fn: fixtures.StringInvalidRuneReplacement, words: 4},
		{name: "string to bytes is mutable and independent", entry: "StringToBytesCopies", fn: fixtures.StringToBytesCopies, words: 4},
		{name: "copy from string preserves remaining bytes", entry: "StringCopyFromString", fn: fixtures.StringCopyFromString, words: 4},
		{name: "copy from string truncates to destination", entry: "StringCopyTruncatesToDestination", fn: fixtures.StringCopyTruncatesToDestination, words: 4},
		{name: "min and max compare unsigned bytes", entry: "StringLexicographicMinMax", fn: fixtures.StringLexicographicMinMax, words: 4},
		{name: "parameter and phi call path, left", entry: "StringCallAndPhi", fn: fixtures.StringCallAndPhi, input: []uint32{0, 0}},
		{name: "parameter and phi call path, right", entry: "StringCallAndPhi", fn: fixtures.StringCallAndPhi, input: []uint32{0, 1}},
		{name: "32-byte backing boundary", entry: "StringBoundary32", fn: fixtures.StringBoundary32, words: 4},
		{name: "64-byte backing boundaries", entry: "StringBoundary64", fn: fixtures.StringBoundary64, words: 4},
		{name: "128-byte backing boundaries", entry: "StringBoundary128", fn: fixtures.StringBoundary128, words: 4},
		{name: "bytes 0 through 63", entry: "StringByteSpectrum0", fn: fixtures.StringByteSpectrum0, words: 4},
		{name: "bytes 64 through 127", entry: "StringByteSpectrum1", fn: fixtures.StringByteSpectrum1, words: 4},
		{name: "bytes 128 through 191", entry: "StringByteSpectrum2", fn: fixtures.StringByteSpectrum2, words: 4},
		{name: "bytes 192 through 255", entry: "StringByteSpectrum3", fn: fixtures.StringByteSpectrum3, words: 4},
	}
	progs := make(map[string]*ebpf.Program)
	cleanupOwner := t
	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			prog := progs[tc.entry]
			if prog == nil {
				prog = loadDiffXDP(t, "internal/testdata/strings.go", tc.entry, cleanupOwner)
				progs[tc.entry] = prog
			}
			words := append([]uint32(nil), tc.input...)
			if len(words) < tc.words {
				words = append(words, make([]uint32, tc.words-len(words))...)
			}
			diffRunXDP(t, prog, tc.fn, internal.XDPPacketWords(words...))
		})
	}
}

func TestKernel_Stdlib_BinaryEndian(t *testing.T) {
	internal.Subject(t, internal.SubjectStdlibBinary)
	t.Parallel()
	internal.RequireKernelTests(t)
	tests := []struct {
		entry string
		fn    func(*ruraq.XDP) ruraq.Verdict
		name  string
		mode  uint32
		value uint64
	}{
		{"StdlibBinaryRead", fixtures.StdlibBinaryRead, "little-endian uint16 read", 0, 0},
		{"StdlibBinaryRead", fixtures.StdlibBinaryRead, "big-endian uint16 read", 1, 0},
		{"StdlibBinaryRead", fixtures.StdlibBinaryRead, "little-endian uint32 read", 2, 0},
		{"StdlibBinaryRead", fixtures.StdlibBinaryRead, "big-endian uint32 read", 3, 0},
		{"StdlibBinaryRead", fixtures.StdlibBinaryRead, "little-endian uint64 read", 4, 0},
		{"StdlibBinaryRead", fixtures.StdlibBinaryRead, "big-endian uint64 read", 5, 0},
		{"StdlibBinaryWrite", fixtures.StdlibBinaryWrite, "little-endian uint16 write", 0, 0x0123456789abcdef},
		{"StdlibBinaryWrite", fixtures.StdlibBinaryWrite, "big-endian uint16 write", 1, 0x0123456789abcdef},
		{"StdlibBinaryWrite", fixtures.StdlibBinaryWrite, "little-endian uint32 write", 2, 0x0123456789abcdef},
		{"StdlibBinaryWrite", fixtures.StdlibBinaryWrite, "big-endian uint32 write", 3, 0x0123456789abcdef},
		{"StdlibBinaryWrite", fixtures.StdlibBinaryWrite, "little-endian uint64 write", 4, 0x0123456789abcdef},
		{"StdlibBinaryWrite", fixtures.StdlibBinaryWrite, "big-endian uint64 write", 5, 0x0123456789abcdef},
	}
	progs := make(map[string]*ebpf.Program)
	cleanupOwner := t
	for _, tc := range tests {
		t.Run(tc.entry+"/"+tc.name, func(t *testing.T) {
			prog := progs[tc.entry]
			if prog == nil {
				prog = loadDiffXDP(t, "internal/testdata/stdlib.go", tc.entry, cleanupOwner)
				progs[tc.entry] = prog
			}
			pkt := make([]byte, 24)
			if tc.entry == "StdlibBinaryRead" {
				binary.LittleEndian.PutUint32(pkt, tc.mode)
			} else {
				binary.LittleEndian.PutUint64(pkt, tc.value)
				binary.LittleEndian.PutUint32(pkt[8:], tc.mode)
			}
			diffRunXDP(t, prog, tc.fn, pkt)
		})
	}
}

func TestKernel_Stdlib_ByteSliceComparison(t *testing.T) {
	internal.Subject(t, internal.SubjectStdlibBytes)
	t.Parallel()
	internal.RequireKernelTests(t)
	tests := []struct {
		entry string
		fn    func(*ruraq.XDP) ruraq.Verdict
		name  string
		mode  uint32
	}{
		{"StdlibBytesEqual", fixtures.StdlibBytesEqual, "equal with NUL and high bytes", 0},
		{"StdlibBytesEqual", fixtures.StdlibBytesEqual, "first differing byte", 1},
		{"StdlibBytesCompare", fixtures.StdlibBytesCompare, "equal", 0},
		{"StdlibBytesCompare", fixtures.StdlibBytesCompare, "left greater", 1},
		{"StdlibBytesCompare", fixtures.StdlibBytesCompare, "left less", 2},
		{"StdlibBytesCompare", fixtures.StdlibBytesCompare, "left is prefix", 3},
		{"StdlibBytesCompare", fixtures.StdlibBytesCompare, "right is prefix", 4},
		{"StdlibBytesNilEmpty", fixtures.StdlibBytesNilEmpty, "nil equals empty", 0},
	}
	progs := make(map[string]*ebpf.Program)
	cleanupOwner := t
	for _, tc := range tests {
		t.Run(tc.entry+"/"+tc.name, func(t *testing.T) {
			prog := progs[tc.entry]
			if prog == nil {
				prog = loadDiffXDP(t, "internal/testdata/stdlib.go", tc.entry, cleanupOwner)
				progs[tc.entry] = prog
			}
			pkt := make([]byte, 14)
			binary.LittleEndian.PutUint32(pkt, tc.mode)
			diffRunXDP(t, prog, tc.fn, pkt)
		})
	}
}

func TestKernel_Stdlib_MathBits(t *testing.T) {
	internal.Subject(t, internal.SubjectStdlibMathBits)
	t.Parallel()
	internal.RequireKernelTests(t)
	rotPkt := func(v uint8, k int32) []byte {
		p := make([]byte, 14)
		p[0] = v
		binary.LittleEndian.PutUint32(p[4:], uint32(k))
		return p
	}
	tests := []struct {
		entry string
		fn    func(*ruraq.XDP) ruraq.Verdict
		name  string
		input []byte
	}{
		{"StdlibBitsLeadingZeros32", fixtures.StdlibBitsLeadingZeros32, "interior", internal.XDPPacketWords(0x00102000)},
		{"StdlibBitsLeadingZeros32", fixtures.StdlibBitsLeadingZeros32, "zero", internal.XDPPacketWords(0)},
		{"StdlibBitsLeadingZeros32", fixtures.StdlibBitsLeadingZeros32, "top bit", internal.XDPPacketWords(0x80000000)},
		{"StdlibBitsTrailingZeros64", fixtures.StdlibBitsTrailingZeros64, "interior", internal.XDPPacketWords(0x00102000, 0)},
		{"StdlibBitsTrailingZeros64", fixtures.StdlibBitsTrailingZeros64, "zero", internal.XDPPacketWords(0, 0)},
		{"StdlibBitsTrailingZeros64", fixtures.StdlibBitsTrailingZeros64, "one", internal.XDPPacketWords(1, 0)},
		{"StdlibBitsLen16", fixtures.StdlibBitsLen16, "interior", internal.XDPPacketWords(0x0401)},
		{"StdlibBitsLen16", fixtures.StdlibBitsLen16, "zero", internal.XDPPacketWords(0)},
		{"StdlibBitsLen16", fixtures.StdlibBitsLen16, "full width", internal.XDPPacketWords(0xffff)},
		{"StdlibBitsOnesCount32", fixtures.StdlibBitsOnesCount32, "mixed", internal.XDPPacketWords(0xf0f00f0f)},
		{"StdlibBitsOnesCount32", fixtures.StdlibBitsOnesCount32, "zero", internal.XDPPacketWords(0)},
		{"StdlibBitsOnesCount32", fixtures.StdlibBitsOnesCount32, "full width", internal.XDPPacketWords(0xffffffff)},
		{"StdlibBitsRotateLeft8", fixtures.StdlibBitsRotateLeft8, "negative", rotPkt(0x96, -3)},
		{"StdlibBitsRotateLeft8", fixtures.StdlibBitsRotateLeft8, "positive", rotPkt(0x96, 3)},
		{"StdlibBitsRotateLeft8", fixtures.StdlibBitsRotateLeft8, "full width", rotPkt(0x96, 8)},
		{"StdlibBitsRotateLeft8", fixtures.StdlibBitsRotateLeft8, "wrapped", rotPkt(0x96, 11)},
		{"StdlibBitsReverse16", fixtures.StdlibBitsReverse16, "mixed", internal.XDPPacketWords(0x1234)},
		{"StdlibBitsReverse16", fixtures.StdlibBitsReverse16, "zero", internal.XDPPacketWords(0)},
		{"StdlibBitsReverse16", fixtures.StdlibBitsReverse16, "low bit", internal.XDPPacketWords(1)},
		{"StdlibBitsReverseBytes32", fixtures.StdlibBitsReverseBytes32, "mixed", internal.XDPPacketWords(0x12345678)},
		{"StdlibBitsReverseBytes32", fixtures.StdlibBitsReverseBytes32, "zero", internal.XDPPacketWords(0)},
	}
	progs := make(map[string]*ebpf.Program)
	cleanupOwner := t
	for _, tc := range tests {
		t.Run(tc.entry+"/"+tc.name, func(t *testing.T) {
			prog := progs[tc.entry]
			if prog == nil {
				prog = loadDiffXDP(t, "internal/testdata/stdlib.go", tc.entry, cleanupOwner)
				progs[tc.entry] = prog
			}
			diffRunXDP(t, prog, tc.fn, tc.input)
		})
	}
}

func TestKernel_Memory_UnsafeSlices(t *testing.T) {
	internal.Subject(t, internal.SubjectMemory)
	t.Parallel()
	internal.RequireKernelTests(t)
	tests := []struct {
		entry string
		fn    func(*ruraq.XDP) ruraq.Verdict
		input uint32
	}{
		{"UnsafeSliceDataOffset", fixtures.UnsafeSliceDataOffset, 9},
		{"UnsafeSliceDataZeroLengthWithCapacity", fixtures.UnsafeSliceDataZeroLengthWithCapacity, 0},
		{"UnsafeSliceDataMakeZeroLengthWithCapacity", fixtures.UnsafeSliceDataMakeZeroLengthWithCapacity, 12},
		{"UnsafeSliceDataNil", fixtures.UnsafeSliceDataNil, 0},
		{"UnsafeAddPositiveOffset", fixtures.UnsafeAddPositiveOffset, 9},
		{"UnsafeAddNegativeOffset", fixtures.UnsafeAddNegativeOffset, 9},
		{"UnsafeSliceLocalPrefix", fixtures.UnsafeSliceLocalPrefix, 9},
		{"UnsafeSliceNilZero", fixtures.UnsafeSliceNilZero, 0},
		{"UnsafeSliceZeroLengthNonNil", fixtures.UnsafeSliceZeroLengthNonNil, 0},
	}
	for _, tc := range tests {
		t.Run(tc.entry, func(t *testing.T) {
			prog := loadDiffXDP(t, "internal/testdata/unsafe.go", tc.entry)
			pkt := make([]byte, 14)
			binary.LittleEndian.PutUint32(pkt, tc.input)
			diffRunXDP(t, prog, tc.fn, pkt)
		})
	}
}

func TestKernel_Builtins_CopyClear(t *testing.T) {
	internal.Subject(t, internal.SubjectMemory)
	t.Parallel()
	internal.RequireKernelTests(t)
	tests := []struct {
		entry string
		fn    func(*ruraq.XDP) ruraq.Verdict
		input []uint32
		words int
	}{
		{entry: "CopyOverlappingRight", fn: fixtures.CopyOverlappingRight, words: 5},
		{entry: "CopyOverlappingLeft", fn: fixtures.CopyOverlappingLeft, words: 5},
		{entry: "CopyBoundedDynamicLength", fn: fixtures.CopyBoundedDynamicLength, input: []uint32{0}, words: 4},
		{entry: "CopyBoundedDynamicLength", fn: fixtures.CopyBoundedDynamicLength, input: []uint32{1}, words: 4},
		{entry: "CopyBoundedDynamicLength", fn: fixtures.CopyBoundedDynamicLength, input: []uint32{3}, words: 4},
		{entry: "CopyBoundedDynamicLength", fn: fixtures.CopyBoundedDynamicLength, input: []uint32{4}, words: 4},
		{entry: "CopyAggregateElements", fn: fixtures.CopyAggregateElements, words: 5},
		{entry: "CopyZeroSizedElements", fn: fixtures.CopyZeroSizedElements, words: 4},
		{entry: "CopyNilSource", fn: fixtures.CopyNilSource, words: 4},
		{entry: "CopyNilDestination", fn: fixtures.CopyNilDestination, words: 4},
		{entry: "CopyBothNil", fn: fixtures.CopyBothNil, words: 4},
		{entry: "ClearNilMapNoop", fn: fixtures.ClearNilMapNoop, words: 4},
		{entry: "ClearOnlySliceLength", fn: fixtures.ClearOnlySliceLength, words: 4},
		{entry: "ClearBoundedDynamicLength", fn: fixtures.ClearBoundedDynamicLength, input: []uint32{0}, words: 5},
		{entry: "ClearBoundedDynamicLength", fn: fixtures.ClearBoundedDynamicLength, input: []uint32{2}, words: 5},
		{entry: "ClearBoundedDynamicLength", fn: fixtures.ClearBoundedDynamicLength, input: []uint32{4}, words: 5},
		{entry: "ClearBoundedDynamicLength", fn: fixtures.ClearBoundedDynamicLength, input: []uint32{5}, words: 5},
		{entry: "ClearAggregateElements", fn: fixtures.ClearAggregateElements, words: 4},
	}
	progs := make(map[string]*ebpf.Program)
	cleanupOwner := t
	for _, tc := range tests {
		t.Run(fmt.Sprintf("%s/%v", tc.entry, tc.input), func(t *testing.T) {
			prog := progs[tc.entry]
			if prog == nil {
				prog = loadDiffXDP(t, "internal/testdata/builtins.go", tc.entry, cleanupOwner)
				progs[tc.entry] = prog
			}
			words := append([]uint32(nil), tc.input...)
			if len(words) < tc.words {
				words = append(words, make([]uint32, tc.words-len(words))...)
			}
			diffRunXDP(t, prog, tc.fn, internal.XDPPacketWords(words...))
		})
	}
	overlapProg := loadDiffXDP(t, "internal/testdata/builtins.go", "CopyOverlapAllRanges")
	for _, input := range [][]uint32{
		{9, 0, 0, 0, 0},
		{8, 2, 1, 0, 0},
		{8, 0, 9, 0, 0},
		{8, 0, 0, 3, 2},
		{8, 0, 0, 0, 9},
	} {
		pkt := internal.XDPPacketWords(append(input, make([]uint32, 9)...)...)
		diffRunXDP(t, overlapProg, fixtures.CopyOverlapAllRanges, pkt)
	}
	for arrayLength := uint32(0); arrayLength <= 8; arrayLength++ {
		for dstStart := uint32(0); dstStart <= arrayLength; dstStart++ {
			for dstEnd := dstStart; dstEnd <= arrayLength; dstEnd++ {
				for srcStart := uint32(0); srcStart <= arrayLength; srcStart++ {
					for srcEnd := srcStart; srcEnd <= arrayLength; srcEnd++ {
						pkt := internal.XDPPacketWords(arrayLength, dstStart, dstEnd, srcStart, srcEnd, 0, 0, 0, 0, 0, 0, 0, 0, 0)
						diffRunXDP(t, overlapProg, fixtures.CopyOverlapAllRanges, pkt)
					}
				}
			}
		}
	}
}

func TestKernel_Builtins_MinMax(t *testing.T) {
	internal.Subject(t, internal.SubjectMemory)
	t.Parallel()
	internal.RequireKernelTests(t)
	tests := []struct {
		entry string
		fn    func(*ruraq.XDP) ruraq.Verdict
		input []uint32
		words int
	}{
		{"MinSignedValues", fixtures.MinSignedValues, []uint32{^uint32(8), 6, ^uint32(1)}, 4},
		{"MaxSignedValues", fixtures.MaxSignedValues, []uint32{^uint32(9), ^uint32(1), ^uint32(6)}, 4},
		{"MinUnsignedValues", fixtures.MinUnsignedValues, []uint32{0xffffffff, 0x7fffffff, 0x80000000}, 4},
		{"MaxUnsignedValues", fixtures.MaxUnsignedValues, []uint32{0xffffffff, 0x7fffffff, 0x80000000}, 4},
		{"MinNamedSignedValue", fixtures.MinNamedSignedValue, []uint32{^uint32(4), ^uint32(16)}, 4},
		{"MaxSingleValue", fixtures.MaxSingleValue, []uint32{0x12345678}, 4},
		{"MinArgumentsEvaluatedOnceInOrder", fixtures.MinArgumentsEvaluatedOnceInOrder, nil, 4},
		{"StaticMinMixedConstants", fixtures.StaticMinMixedConstants, nil, 4},
		{"StaticMaxIotaConstants", fixtures.StaticMaxIotaConstants, nil, 4},
	}
	for _, tc := range tests {
		t.Run(tc.entry, func(t *testing.T) {
			prog := loadDiffXDP(t, "internal/testdata/builtins.go", tc.entry)
			words := append([]uint32(nil), tc.input...)
			if len(words) < tc.words {
				words = append(words, make([]uint32, tc.words-len(words))...)
			}
			diffRunXDP(t, prog, tc.fn, internal.XDPPacketWords(words...))
		})
	}
}

func TestKernel_Builtins_New(t *testing.T) {
	internal.Subject(t, internal.SubjectMemory)
	t.Parallel()
	internal.RequireKernelTests(t)
	tests := []struct {
		entry string
		fn    func(*ruraq.XDP) ruraq.Verdict
		input []uint32
	}{
		{"NewScalarZero", fixtures.NewScalarZero, nil},
		{"NewScalarAliasMutation", fixtures.NewScalarAliasMutation, []uint32{0x12345678, 0}},
		{"NewAggregateZero", fixtures.NewAggregateZero, nil},
		{"NewArrayIndex", fixtures.NewArrayIndex, []uint32{0x89abcdef, 0}},
		{"NewExpressionSnapshot", fixtures.NewExpressionSnapshot, []uint32{10, 0}},
		{"NewAggregateExpressionSnapshot", fixtures.NewAggregateExpressionSnapshot, []uint32{4, 0}},
		{"NewExpressionEvaluatedOnce", fixtures.NewExpressionEvaluatedOnce, []uint32{10, 0}},
		{"NewLoopAllocationReset", fixtures.NewLoopAllocationReset, nil},
	}
	for _, tc := range tests {
		t.Run(tc.entry, func(t *testing.T) {
			prog := loadDiffXDP(t, "internal/testdata/builtins.go", tc.entry)
			diffRunXDP(t, prog, tc.fn, internal.XDPPacketWords(tc.input...))
		})
	}
}

func TestKernel_Memory_UnsafeAlignof(t *testing.T) {
	internal.Subject(t, internal.SubjectMemory)
	t.Parallel()
	internal.RequireKernelTests(t)
	tests := []struct {
		entry string
		fn    func(*ruraq.XDP) ruraq.Verdict
	}{
		{"StaticAlignofScalar", fixtures.StaticAlignofScalar},
		{"StaticAlignofArray", fixtures.StaticAlignofArray},
		{"StaticAlignofStruct", fixtures.StaticAlignofStruct},
		{"StaticAlignofNamedAlias", fixtures.StaticAlignofNamedAlias},
		{"StaticAlignofGenericInstance", fixtures.StaticAlignofGenericInstance},
		{"StaticAlignofOperandNotEvaluated", fixtures.StaticAlignofOperandNotEvaluated},
	}
	for _, tc := range tests {
		t.Run(tc.entry, func(t *testing.T) {
			prog := loadDiffXDP(t, "internal/testdata/unsafe.go", tc.entry)
			diffRunXDP(t, prog, tc.fn, internal.NetworkTestRunPacket(make([]byte, 4)))
		})
	}
}

func TestKernel_Structs_PromotedFieldSelectors(t *testing.T) {
	internal.Subject(t, internal.SubjectMemory)
	t.Parallel()
	internal.RequireKernelTests(t)
	tests := []struct {
		entry string
		fn    func(*ruraq.XDP) ruraq.Verdict
		input []uint32
	}{
		{"PromotedSelectorNestedValue", fixtures.PromotedSelectorNestedValue, []uint32{5, 7, 11, 0}},
		{"PromotedSelectorShallowShadow", fixtures.PromotedSelectorShallowShadow, []uint32{11, 29, 0}},
	}
	for _, tc := range tests {
		t.Run(tc.entry, func(t *testing.T) {
			prog := loadDiffXDP(t, "internal/testdata/structs.go", tc.entry)
			diffRunXDP(t, prog, tc.fn, internal.XDPPacketWords(tc.input...))
		})
	}
}

func TestKernel_Structs_PromotedFieldKeys(t *testing.T) {
	internal.Subject(t, internal.SubjectMemory)
	t.Parallel()
	internal.RequireKernelTests(t)
	for _, tc := range []struct {
		entry string
		fn    func(*ruraq.XDP) ruraq.Verdict
	}{
		{"PromotedFieldKey", fixtures.PromotedFieldKey},
		{"PromotedFieldKeyNested", fixtures.PromotedFieldKeyNested},
	} {
		t.Run(tc.entry, func(t *testing.T) {
			prog := loadDiffXDP(t, "internal/testdata/structs.go", tc.entry)
			diffRunXDP(t, prog, tc.fn, internal.XDPPacketWords(99, 0))
		})
	}
}

func TestKernel_Memory_Slices(t *testing.T) {
	internal.Subject(t, internal.SubjectMemory)
	t.Parallel()
	internal.RequireKernelTests(t)
	for _, tc := range []struct {
		entry string
		fn    func(*ruraq.XDP) ruraq.Verdict
	}{
		{"SliceIndexSubprogramCall", fixtures.SliceIndexSubprogramCall},
		{"StaticSlice", fixtures.StaticSlice},
		{"SliceLiteralAlias", fixtures.SliceLiteralAlias},
		{"SliceRange", fixtures.SliceRange},
		{"SliceReslice", fixtures.SliceReslice},
		{"SliceLengthCapacity", fixtures.SliceLengthCapacity},
		{"SliceAppendNoGrowth", fixtures.SliceAppendNoGrowth},
		{"SliceAppendOverlap", fixtures.SliceAppendOverlap},
		{"SliceAppendFromOtherBacking", fixtures.SliceAppendFromOtherBacking},
	} {
		t.Run(tc.entry, func(t *testing.T) {
			prog := loadDiffXDP(t, "internal/testdata/slices.go", tc.entry)
			diffRunXDP(t, prog, tc.fn, internal.NetworkTestRunPacket([]byte{0}))
		})
	}
	for _, tc := range []struct {
		entry   string
		fn      func(*ruraq.XDP) ruraq.Verdict
		lengths []uint8
	}{
		{"BoundedDynamicByteSlice", fixtures.BoundedDynamicByteSlice, []uint8{0, 1, 5, 6, 255}},
		{"BoundedDynamicMakeSlice", fixtures.BoundedDynamicMakeSlice, []uint8{0, 1, 255}},
		{"DynamicMakeSliceReslice", fixtures.DynamicMakeSliceReslice, []uint8{0, 1, 255}},
		{"DynamicAppendNoGrowth", fixtures.DynamicAppendNoGrowth, []uint8{0, 1, 4, 5, 255}},
		{"SliceDescriptorPhi", fixtures.SliceDescriptorPhi, []uint8{0, 1, 255}},
		{"SliceDescriptorSubprogramCall", fixtures.SliceDescriptorSubprogramCall, []uint8{0}},
		{"SliceDescriptorAggregateResultCall", fixtures.SliceDescriptorAggregateResultCall, []uint8{0}},
		{"SliceDescriptorDynamicSubprogramCall", fixtures.SliceDescriptorDynamicSubprogramCall, []uint8{0, 1, 4, 5, 255}},
	} {
		t.Run(tc.entry, func(t *testing.T) {
			prog := loadDiffXDP(t, "internal/testdata/slices.go", tc.entry)
			for _, v := range tc.lengths {
				diffRunXDP(t, prog, tc.fn, internal.NetworkTestRunPacket([]byte{v}))
			}
		})
	}
}

func TestKernel_Recursion_Finite(t *testing.T) {
	internal.Subject(t, internal.SubjectRecursion)
	t.Parallel()
	internal.RequireKernelTests(t)
	factorial := loadDiffXDP(t, "internal/testdata/recursion.go", "FactorialConstants")
	for n := uint32(0); n <= 12; n++ {
		t.Run(fmt.Sprintf("factorial/%d", n), func(t *testing.T) {
			diffRunXDP(t, factorial, fixtures.FactorialConstants, internal.XDPPacketWords(n, 0xfeedface))
		})
	}
	diffRunXDP(t, factorial, fixtures.FactorialConstants, internal.XDPPacketWords(13, 0))

	boundedFactorial := loadDiffXDP(t, "internal/testdata/recursion.go", "FactorialBoundedInput")
	for n := uint32(0); n <= 15; n++ {
		t.Run(fmt.Sprintf("bounded-factorial/%d", n), func(t *testing.T) {
			diffRunXDP(t, boundedFactorial, fixtures.FactorialBoundedInput, internal.XDPPacketWords(n, 0xfeedface))
		})
	}
	diffRunXDP(t, boundedFactorial, fixtures.FactorialBoundedInput, internal.XDPPacketWords(16, 0xfeedface))

	mutual := loadDiffXDP(t, "internal/testdata/recursion.go", "MutualRecursionConstants")
	diffRunXDP(t, mutual, fixtures.MutualRecursionConstants, internal.XDPPacketWords(0))

	boundedMutual := loadDiffXDP(t, "internal/testdata/recursion.go", "MutualRecursionBoundedInput")
	for n := uint32(0); n <= 8; n++ {
		t.Run(fmt.Sprintf("bounded-mutual/%d", n), func(t *testing.T) {
			diffRunXDP(t, boundedMutual, fixtures.MutualRecursionBoundedInput, internal.XDPPacketWords(n, 0xfeedface))
		})
	}
	diffRunXDP(t, boundedMutual, fixtures.MutualRecursionBoundedInput, internal.XDPPacketWords(9, 0xfeedface))
}

func TestKernel_Unwind_RecoverOutsideDefer(t *testing.T) {
	internal.Subject(t, internal.SubjectDefer)
	t.Parallel()
	internal.RequireKernelTests(t)
	for _, tc := range []struct {
		entry string
		fn    func(*ruraq.XDP) ruraq.Verdict
	}{
		{"RecoverOutsideDefer", fixtures.RecoverOutsideDefer},
		{"RecoverOutsideDeferCommaOk", fixtures.RecoverOutsideDeferCommaOk},
	} {
		t.Run(tc.entry, func(t *testing.T) {
			prog := loadDiffXDP(t, "internal/testdata/unwind.go", tc.entry)
			diffRunXDP(t, prog, tc.fn, internal.XDPPacketWords(0))
		})
	}
}

func TestKernel_Unwind_RecoverExplicitPanic(t *testing.T) {
	internal.Subject(t, internal.SubjectDefer)
	t.Parallel()
	internal.RequireKernelTests(t)
	prog := loadDiffXDP(t, "internal/testdata/unwind.go", "RecoverExplicitPanic")
	diffRunXDP(t, prog, fixtures.RecoverExplicitPanic, internal.XDPPacketWords(0))
}

func TestKernel_Unwind_RecoverThreeDefers(t *testing.T) {
	internal.Subject(t, internal.SubjectDefer)
	t.Parallel()
	internal.RequireKernelTests(t)
	prog := loadDiffXDP(t, "internal/testdata/unwind.go", "RecoverExplicitPanicThreeDefers")
	diffRunXDP(t, prog, fixtures.RecoverExplicitPanicThreeDefers, internal.XDPPacketWords(0))
}

func TestKernel_Unwind_RecoverConditional(t *testing.T) {
	internal.Subject(t, internal.SubjectDefer)
	t.Parallel()
	internal.RequireKernelTests(t)
	prog := loadDiffXDP(t, "internal/testdata/unwind.go", "RecoverExplicitPanicConditional")
	for _, tc := range []struct {
		name      string
		condition byte
	}{
		{"normal return", 0},
		{"recovered panic", 1},
	} {
		t.Run(tc.name, func(t *testing.T) {
			pkt := make([]byte, 8)
			pkt[0] = tc.condition
			diffRunXDP(t, prog, fixtures.RecoverExplicitPanicConditional, internal.NetworkTestRunPacket(pkt))
		})
	}
}

func TestKernel_Unwind_StaticDefer(t *testing.T) {
	internal.Subject(t, internal.SubjectDefer)
	t.Parallel()
	internal.RequireKernelTests(t)
	input := make([]byte, 8)
	binary.LittleEndian.PutUint32(input, 0x12345678)
	diffRunXDP(t, loadDiffXDP(t, "internal/testdata/unwind.go", "DeferLIFO"), fixtures.DeferLIFO, internal.NetworkTestRunPacket(input))
	diffRunXDP(t, loadDiffXDP(t, "internal/testdata/unwind.go", "DeferArgumentTiming"), fixtures.DeferArgumentTiming, internal.NetworkTestRunPacket(make([]byte, 8)))
	input = make([]byte, 8)
	binary.LittleEndian.PutUint32(input, 0xffffffff)
	diffRunXDP(t, loadDiffXDP(t, "internal/testdata/unwind.go", "DeferInLoop"), fixtures.DeferInLoop, internal.NetworkTestRunPacket(input))
	diffRunXDP(t, loadDiffXDP(t, "internal/testdata/unwind.go", "DeferEightCalls"), fixtures.DeferEightCalls, internal.NetworkTestRunPacket(input))
}

func TestKernel_Unwind_ConditionalDefer(t *testing.T) {
	internal.Subject(t, internal.SubjectDefer)
	t.Parallel()
	internal.RequireKernelTests(t)
	entries := []struct {
		entry string
		fn    func(*ruraq.XDP) ruraq.Verdict
	}{
		{"DeferInBranch", fixtures.DeferInBranch},
		{"DeferConditionalOrder", fixtures.DeferConditionalOrder},
		{"DeferMultipleReturns", fixtures.DeferMultipleReturns},
	}
	for _, item := range entries {
		prog := loadDiffXDP(t, "internal/testdata/unwind.go", item.entry)
		for _, cond := range []uint8{0, 1} {
			t.Run(fmt.Sprintf("%s/%d", item.entry, cond), func(t *testing.T) {
				pkt := make([]byte, 8)
				pkt[0] = cond
				diffRunXDP(t, prog, item.fn, internal.NetworkTestRunPacket(pkt))
			})
		}
	}
}

func TestKernel_Unwind_DeferNamedResultClosures(t *testing.T) {
	internal.Subject(t, internal.SubjectDefer)
	t.Parallel()
	internal.RequireKernelTests(t)
	prog := loadDiffXDP(t, "internal/testdata/unwind.go", "DeferNamedResultClosures")
	diffRunXDP(t, prog, fixtures.DeferNamedResultClosures, internal.XDPPacketWords(0))
}

func TestKernel_GoMaps_Operations(t *testing.T) {
	internal.Subject(t, internal.SubjectGoMaps)
	t.Parallel()
	internal.RequireKernelTests(t)
	tests := []struct {
		entry string
		fn    func(*ruraq.XDP) ruraq.Verdict
		input []uint32
		words int
	}{
		{"NativeGoMapLookup", fixtures.NativeGoMapLookup, []uint32{11, 22, 0}, 4},
		{"NativeGoMapPaddedStructKey", fixtures.NativeGoMapPaddedStructKey, nil, 4},
		{"NativeGoMapPaddedStructKeyRange", fixtures.NativeGoMapPaddedStructKeyRange, nil, 4},
		{"NativeGoMapArrayKey", fixtures.NativeGoMapArrayKey, nil, 4},
		{"NativeGoMapFloatSignedZero", fixtures.NativeGoMapFloatSignedZero, nil, 4},
		{"NativeGoMapFloatNaNKey", fixtures.NativeGoMapFloatNaNKey, nil, 4},
		{"NativeGoMapOverwriteDelete", fixtures.NativeGoMapOverwriteDelete, nil, 4},
		{"NativeGoMapClearAndLength", fixtures.NativeGoMapClearAndLength, nil, 4},
		{"NativeGoMapAbsentValue", fixtures.NativeGoMapAbsentValue, nil, 4},
		{"NativeGoMapBranchBound", fixtures.NativeGoMapBranchBound, []uint32{0}, 4},
		{"NativeGoMapBranchBound", fixtures.NativeGoMapBranchBound, []uint32{1}, 4},
		{"NativeGoMapIdentityThroughAlias", fixtures.NativeGoMapIdentityThroughAlias, []uint32{1, 0}, 4},
		{"NativeGoMapReadOnlyRangeSum", fixtures.NativeGoMapReadOnlyRangeSum, nil, 4},
		{"NativeGoMapDeleteCurrentDuringRange", fixtures.NativeGoMapDeleteCurrentDuringRange, nil, 4},
		{"NativeGoMapDeleteFutureDuringRange", fixtures.NativeGoMapDeleteFutureDuringRange, nil, 4},
		{"NativeGoMapInsertDuringRange", fixtures.NativeGoMapInsertDuringRange, nil, 4},
		{"NativeGoMapUpdateCurrentDuringRange", fixtures.NativeGoMapUpdateCurrentDuringRange, nil, 4},
		{"NativeGoMapBoundedPopulation", fixtures.NativeGoMapBoundedPopulation, nil, 4},
		{"NativeGoMapBoundedLifecycle", fixtures.NativeGoMapBoundedLifecycle, nil, 4},
		{"NativeNilGoMapReads", fixtures.NativeNilGoMapReads, nil, 4},
	}
	progs := make(map[string]*ebpf.Program)
	cleanupOwner := t
	for _, tc := range tests {
		t.Run(fmt.Sprintf("%s/%v", tc.entry, tc.input), func(t *testing.T) {
			prog := progs[tc.entry]
			if prog == nil {
				prog = loadDiffXDP(t, "internal/testdata/go_map.go", tc.entry, cleanupOwner)
				progs[tc.entry] = prog
			}
			words := append([]uint32(nil), tc.input...)
			if len(words) < tc.words {
				words = append(words, make([]uint32, tc.words-len(words))...)
			}
			diffRunXDP(t, prog, tc.fn, internal.XDPPacketWords(words...))
		})
	}
}

func TestKernel_Memory_Effects(t *testing.T) {
	internal.Subject(t, internal.SubjectMemory)
	t.Parallel()
	internal.RequireKernelTests(t)
	for _, tc := range []struct {
		entry string
		fn    func(*ruraq.XDP) ruraq.Verdict
	}{
		{"CopyThenClearAliasedSlice", fixtures.CopyThenClearAliasedSlice},
		{"EffectsClearTailEntry", fixtures.EffectsClearTailEntry},
		{"EffectsAliasSameBackingEntry", fixtures.EffectsAliasSameBackingEntry},
	} {
		t.Run(tc.entry, func(t *testing.T) {
			prog := loadDiffXDP(t, "internal/testdata/memory.go", tc.entry)
			diffRunXDP(t, prog, tc.fn, internal.XDPPacketWords())
		})
	}
}

func TestKernel_Memory_StackEscape(t *testing.T) {
	internal.Subject(t, internal.SubjectMemory)
	t.Parallel()
	internal.RequireKernelTests(t)
	prog := loadDiffXDP(t, "internal/testdata/memory.go", "EscapeNoEscapeEntry")
	diffRunXDP(t, prog, fixtures.EscapeNoEscapeEntry, internal.XDPPacketWords(0))
}

func TestKernel_Atomics_Local(t *testing.T) {
	internal.Subject(t, internal.SubjectAtomics)
	t.Parallel()
	internal.RequireKernelTests(t)
	tests := []struct {
		entry string
		fn    func(*ruraq.XDP) ruraq.Verdict
		input []uint32
	}{
		{"AtomicLocalStoreLoad", fixtures.AtomicLocalStoreLoad, nil},
		{"AtomicLocalAdd", fixtures.AtomicLocalAdd, []uint32{0x89abcdef, 0x01234567, 5, 0}},
		{"AtomicLocalSwap", fixtures.AtomicLocalSwap, []uint32{0, 23, 91}},
		{"AtomicLocalCompareAndSwap", fixtures.AtomicLocalCompareAndSwap, nil},
		{"AtomicLocalBitwise", fixtures.AtomicLocalBitwise, nil},
		{"AtomicLocalTypedAdd", fixtures.AtomicLocalTypedAdd, nil},
		{"AtomicLocalTypedInt32", fixtures.AtomicLocalTypedInt32, nil},
		{"AtomicLocalTypedInt64", fixtures.AtomicLocalTypedInt64, nil},
		{"AtomicLocalTypedUint32", fixtures.AtomicLocalTypedUint32, nil},
		{"AtomicLocalTypedUintptr", fixtures.AtomicLocalTypedUintptr, nil},
		{"AtomicLocalBool", fixtures.AtomicLocalBool, nil},
		{"AtomicLocalWrap", fixtures.AtomicLocalWrap, nil},
	}
	for _, tc := range tests {
		t.Run(tc.entry, func(t *testing.T) {
			prog := loadDiffXDP(t, "internal/testdata/atomic.go", tc.entry)
			diffRunXDP(t, prog, tc.fn, internal.XDPPacketWords(tc.input...))
		})
	}
}

type stdlibAuditFixture struct {
	pkg         string
	symbols     []string
	entry       string
	fn          func(*ruraq.XDP) ruraq.Verdict
	vectors     [][]byte
	compilerGap bool
}

func curatedStdlibAuditFixtures() []stdlibAuditFixture {
	wordPacket := func(words ...uint32) []byte {
		buf := make([]byte, max(24, len(words)*4))
		for i, w := range words {
			binary.LittleEndian.PutUint32(buf[i*4:i*4+4], w)
		}
		return buf
	}
	bytesPacket := func(payload string) []byte {
		buf := make([]byte, 24)
		copy(buf, payload)
		return buf
	}
	return []stdlibAuditFixture{
		{
			pkg: "cmp", symbols: []string{"Compare"}, entry: "StdlibAuditCmpCompare",
			fn: fixtures.StdlibAuditCmpCompare,
			vectors: [][]byte{
				wordPacket(0, 0),
				wordPacket(1, 2),
				wordPacket(math.MaxInt32, 0),
				wordPacket(uint32(0xffffffff), 1),
			},
		},
		{
			pkg: "cmp", symbols: []string{"Less"}, entry: "StdlibAuditCmpLess",
			fn: fixtures.StdlibAuditCmpLess,
			vectors: [][]byte{
				wordPacket(0, 0),
				wordPacket(1, 2),
				wordPacket(math.MaxUint32, 0),
			},
		},
		{
			pkg: "cmp", symbols: []string{"Or"}, entry: "StdlibAuditCmpOr",
			fn: fixtures.StdlibAuditCmpOr,
			vectors: [][]byte{
				wordPacket(0, 0, 0),
				wordPacket(0, 0, 7),
				wordPacket(0, 5, 7),
				wordPacket(3, 5, 7),
			},
		},
		{
			pkg: "math/bits", symbols: []string{"RotateLeft32", "RotateLeft64"}, entry: "StdlibAuditBitsRotateLeft",
			fn: fixtures.StdlibAuditBitsRotateLeft,
			vectors: [][]byte{
				wordPacket(0x12345678, 0, 0xdeadbeef, 0x01234567),
				wordPacket(0x12345678, 7, 0xdeadbeef, 0x01234567),
				wordPacket(0x80000001, uint32(0xfffffffd), 0x80000000, 0x00000001),
			},
		},
		{
			pkg: "math/bits", symbols: []string{"ReverseBytes16", "ReverseBytes32", "ReverseBytes64"}, entry: "StdlibAuditBitsReverseBytes",
			fn: fixtures.StdlibAuditBitsReverseBytes,
			vectors: [][]byte{
				wordPacket(0, 0, 0, 0),
				wordPacket(0x00001234, 0x11223344, 0x01020304, 0x05060708),
			},
		},
		{
			pkg: "math/bits", symbols: []string{"LeadingZeros32", "LeadingZeros64"}, entry: "StdlibAuditBitsLeadingZeros",
			fn: fixtures.StdlibAuditBitsLeadingZeros,
			vectors: [][]byte{
				wordPacket(0, 0, 0, 0),
				wordPacket(1, 0, 1, 0),
				wordPacket(0x80000000, 0, 0xffffffff, 0xffffffff),
			},
		},
		{
			pkg: "math/bits", symbols: []string{"TrailingZeros32", "TrailingZeros64"}, entry: "StdlibAuditBitsTrailingZeros",
			fn: fixtures.StdlibAuditBitsTrailingZeros,
			vectors: [][]byte{
				wordPacket(0, 0, 0, 0),
				wordPacket(1, 0, 1, 0),
				wordPacket(0x80000000, 0, 0xffffffff, 0xffffffff),
			},
		},
		{
			pkg: "math/bits", symbols: []string{"OnesCount32", "OnesCount64"}, entry: "StdlibAuditBitsOnesCount",
			fn: fixtures.StdlibAuditBitsOnesCount,
			vectors: [][]byte{
				wordPacket(0, 0, 0, 0),
				wordPacket(1, 0, 1, 0),
				wordPacket(0x80000000, 0, 0xffffffff, 0xffffffff),
			},
		},
		{
			pkg: "math/bits", symbols: []string{"Add32", "Sub32", "Mul32"}, entry: "StdlibAuditBitsAddSubMul",
			fn: fixtures.StdlibAuditBitsAddSubMul,
			vectors: [][]byte{
				wordPacket(0, 0, 0),
				wordPacket(math.MaxUint32, 1, 1),
				wordPacket(0x12345678, 0x9abcdef0, 0),
			},
		},
		{
			pkg: "slices", symbols: []string{"Equal", "Compare"}, entry: "StdlibAuditSlicesEqualCompare",
			fn: fixtures.StdlibAuditSlicesEqualCompare,
			vectors: [][]byte{
				bytesPacket("ABCDABCD"),
				bytesPacket("ABCDABCE"),
				bytesPacket("ABCEABCD"),
			},
		},
		{
			pkg: "slices", symbols: []string{"Contains", "Index"}, entry: "StdlibAuditSlicesContainsIndex",
			fn: fixtures.StdlibAuditSlicesContainsIndex,
			vectors: [][]byte{
				bytesPacket("ABCDB"),
				bytesPacket("ABCDZ"),
			},
		},
		{
			pkg: "slices", symbols: []string{"Reverse"}, entry: "StdlibAuditSlicesReverse",
			fn: fixtures.StdlibAuditSlicesReverse,
			vectors: [][]byte{bytesPacket("ABCD")},
		},
		{
			pkg: "slices", symbols: []string{"Min", "Max"}, entry: "StdlibAuditSlicesMinMax",
			fn: fixtures.StdlibAuditSlicesMinMax,
			vectors: [][]byte{
				wordPacket(10, 2, 99, 4),
				wordPacket(0, 0, 0, 0),
				wordPacket(math.MaxUint32, 1, 2, 3),
			},
		},
		{
			pkg: "encoding/binary", symbols: []string{"BigEndian", "LittleEndian"}, entry: "StdlibAuditBinaryEndian",
			fn: fixtures.StdlibAuditBinaryEndian,
			vectors: [][]byte{
				wordPacket(0x01020304, 0x05060708, 0x090a0b0c, 0x0d0e0f10),
				wordPacket(0, 0, 0, 0),
			},
		},
		{
			pkg: "hash/fnv", symbols: []string{"New32a", "New64a"}, entry: "StdlibAuditHashFNV",
			fn: fixtures.StdlibAuditHashFNV,
			vectors: [][]byte{
				bytesPacket("ruraqdev"),
				make([]byte, 24),
			},
		},
		{
			pkg: "unicode/utf8", symbols: []string{"ValidRune", "RuneLen"}, entry: "StdlibAuditUTF8ValidAndLen",
			fn: fixtures.StdlibAuditUTF8ValidAndLen,
			vectors: [][]byte{
				wordPacket('A'),
				wordPacket(0x03bb),
				wordPacket(0x1f600),
				wordPacket(0xd800),
				wordPacket(0x110000),
				wordPacket(0xffffffff),
			},
		},
		{
			pkg: "bytes", symbols: []string{"Equal", "HasPrefix", "HasSuffix"}, entry: "StdlibAuditBytesPrefixSuffix",
			fn: fixtures.StdlibAuditBytesPrefixSuffix,
			vectors: [][]byte{
				bytesPacket("GOeBPF!!"),
				bytesPacket("NOPE...."),
			},
		},
		{
			pkg: "bytes", symbols: []string{"Contains", "IndexByte", "LastIndexByte"}, entry: "StdlibAuditBytesSearch",
			fn: fixtures.StdlibAuditBytesSearch,
			vectors: [][]byte{
				bytesPacket("GOeBPF!!"),
				bytesPacket("NOPE...."),
			},
		},
		{
			pkg: "strings", symbols: []string{"HasPrefix", "HasSuffix", "Contains", "IndexByte"}, entry: "StdlibAuditStringsOps",
			fn: fixtures.StdlibAuditStringsOps,
			vectors: [][]byte{
				bytesPacket("GOBPF!!!"),
				bytesPacket("xxxxxxxx"),
			},
		},
		{
			pkg: "net/netip", symbols: []string{"AddrFrom4", "AddrPortFrom", "PrefixFrom"}, entry: "StdlibAuditNetipOps",
			fn: fixtures.StdlibAuditNetipOps,
			vectors: [][]byte{
				{10, 0, 0, 1, 0x01, 0xbb, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0},
				{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0},
			},
		},
		{
			pkg: "sync/atomic", symbols: []string{"Uint32"}, entry: "StdlibAuditAtomicOps",
			fn: fixtures.StdlibAuditAtomicOps,
			vectors: [][]byte{
				wordPacket(0, 0),
				wordPacket(10, 5),
				wordPacket(math.MaxUint32, 1),
			},
		},
		{
			pkg: "time", symbols: []string{"Duration"}, entry: "StdlibAuditTimeDuration",
			fn: fixtures.StdlibAuditTimeDuration,
			vectors: [][]byte{
				wordPacket(0),
				wordPacket(42),
				wordPacket(1000),
			},
		},
		{
			pkg: "unicode", symbols: []string{"IsUpper"}, entry: "StdlibAuditUnicodeUpper",
			fn: fixtures.StdlibAuditUnicodeUpper,
			vectors: [][]byte{
				wordPacket('A'),
				wordPacket('z'),
				wordPacket(0x03A9), // 'Ω' Greek capital letter omega
				wordPacket(0x03C9), // 'ω' Greek small letter omega
			},
		},
		{
			pkg: "unicode", symbols: []string{"IsDigit"}, entry: "StdlibAuditUnicodeDigit",
			fn: fixtures.StdlibAuditUnicodeDigit,
			vectors: [][]byte{
				wordPacket('7'),
				wordPacket('A'),
				wordPacket(0x0663), // '٣' Arabic-Indic digit three
				wordPacket(0x2014), // '—' Em dash
			},
		},
		{
			pkg: "go/token", symbols: []string{"Lookup", "IsKeyword"}, entry: "StdlibAuditGoToken",
			fn: fixtures.StdlibAuditGoToken,
			vectors: [][]byte{
				func() []byte { b := make([]byte, 24); b[0] = 4; copy(b[1:], "func"); return b }(),
				func() []byte { b := make([]byte, 24); b[0] = 6; copy(b[1:], "return"); return b }(),
				func() []byte { b := make([]byte, 24); b[0] = 6; copy(b[1:], "foobar"); return b }(),
			},
		},
		{
			pkg: "encoding/hex", symbols: []string{"Decode"}, entry: "StdlibAuditHexDecode",
			fn: fixtures.StdlibAuditHexDecode,
			vectors: [][]byte{
				bytesPacket("deadbeef"),
				bytesPacket("01234567"),
				bytesPacket("zzzzzzzz"),
			},
		},
		{
			pkg: "encoding/ascii85", symbols: []string{"Decode"}, entry: "StdlibAuditAscii85Decode",
			fn: fixtures.StdlibAuditAscii85Decode,
			vectors: [][]byte{
				bytesPacket("87cUR"),
				bytesPacket("!!!!!"),
				bytesPacket("~~~~~"),
			},
		},
		{
			pkg: "math/bits", symbols: []string{"Div32", "Rem32"}, entry: "StdlibAuditMathBitsDivRem",
			fn: fixtures.StdlibAuditMathBitsDivRem,
			vectors: [][]byte{
				wordPacket(0, 100, 7),
				wordPacket(3, 0x12345678, 10),
				wordPacket(5, 99, 5),
			},
		},
		{
			pkg: "slices", symbols: []string{"ContainsFunc"}, entry: "StdlibAuditSlicesContainsFunc",
			fn: fixtures.StdlibAuditSlicesContainsFunc,
			vectors: [][]byte{
				wordPacket(1, 42, 200, 3),
				wordPacket(10, 20, 30, 40),
				wordPacket(500, 0, 0, 42),
			},
		},
		{
			pkg: "crypto/subtle", symbols: []string{"XORBytes"}, entry: "StdlibAuditSubtleXORBytes",
			fn: fixtures.StdlibAuditSubtleXORBytes,
			vectors: [][]byte{
				wordPacket(0x11223344, 0xaabbccdd),
				wordPacket(0xffffffff, 0x0f0f0f0f),
			},
		},
		{
			pkg: "crypto/fips140", symbols: []string{"Enabled"}, entry: "StdlibAuditFips140Enabled",
			fn: fixtures.StdlibAuditFips140Enabled,
			vectors: [][]byte{
				wordPacket(0, 0, 0),
			},
		},
	}
}

func runCuratedStdlibAuditFixture(t *testing.T, fixture stdlibAuditFixture, sym string, kernelEnabled bool) (outcome, reason string) {
	t.Helper()
	obj, err := internal.CompileTestObject("testdata/stdlib.go", fixture.entry, ebpf.XDP, &internal.Options{License: "GPL"})
	if err != nil {
		internal.RecordStdlibAuditCompiler(t, "rejected", 0)
		internal.RecordStdlibAuditError(t, "compiler.error", err.Error())
		o, r := internal.ClassifyStdlibAuditError(err)
		internal.RecordStdlibAuditSymbol(t, fixture.pkg, sym, o, r)
		if fixture.compilerGap {
			return o, r
		}
		t.Fatalf("curated stdlib fixture %s/%s (%s) failed to compile: %v", fixture.pkg, sym, fixture.entry, err)
	}
	spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(obj))
	if err != nil {
		t.Fatalf("parse compiled ELF for %s: %v", fixture.entry, err)
	}
	progSpec := spec.Programs[fixture.entry]
	if progSpec == nil {
		t.Fatalf("compiled ELF missing program %s", fixture.entry)
	}
	internal.RecordStdlibAuditCompiler(t, "compiled", len(progSpec.Instructions))

	if !kernelEnabled {
		internal.RecordStdlibAuditCapability(t)
		internal.RecordStdlibAuditSymbol(t, fixture.pkg, sym, "compiled_only", "no_kernel")
		return "compiled_only", "no_kernel"
	}
	prog, err := internal.KernelTestXDPProgram(t, "internal/testdata/stdlib.go", fixture.entry)
	if err != nil {
		internal.RecordStdlibAuditSymbol(t, fixture.pkg, sym, "compiled_only", "verifier_rejected")
		t.Fatalf("curated stdlib fixture %s/%s (%s) rejected by kernel verifier: %v", fixture.pkg, sym, fixture.entry, err)
	}

	for _, vec := range fixture.vectors {
		gcBuf := bytes.Clone(vec)
		var x ruraq.XDP
		x.Data = gcBuf
		wantRet := xdpVerdictABI(fixture.fn(&x))
		wantOut := x.Data

		bpfOut := make([]byte, max(len(vec), len(wantOut)))
		opts := &ebpf.RunOptions{
			Data:    bytes.Clone(vec),
			DataOut: bpfOut,
		}
		gotRet, runErr := internal.KernelProgramRun(t, prog, opts)
		if runErr != nil {
			internal.RecordStdlibAuditRun(t, "error")
			internal.RecordStdlibAuditSymbol(t, fixture.pkg, sym, "diverged", "other")
			t.Fatalf("BPF_PROG_RUN(%s): %v", fixture.entry, runErr)
		}
		internal.RecordStdlibAuditRun(t, "returned")
		if gotRet != wantRet || len(opts.DataOut) < len(wantOut) || !bytes.Equal(opts.DataOut[:len(wantOut)], wantOut) {
			internal.RecordGoParity(t, false)
			internal.RecordStdlibAuditSymbol(t, fixture.pkg, sym, "diverged", "other")
			t.Fatalf("differential parity divergence in %s/%s (%s): ruraq=(ret=%d, out=%x), gc=(ret=%d, out=%x)",
				fixture.pkg, sym, fixture.entry, gotRet, opts.DataOut[:min(len(opts.DataOut), len(wantOut))], wantRet, wantOut)
		}
	}
	internal.RecordGoParity(t, true)
	internal.RecordStdlibAuditSymbol(t, fixture.pkg, sym, "verified", "")
	return "verified", ""
}

func TestKernel_StdlibAudit_Parity(t *testing.T) {
	internal.Subject(t, internal.SubjectStdlibAudit)
	t.Parallel()
	internal.RequireKernelTests(t)

	for _, fixture := range curatedStdlibAuditFixtures() {
		if fixture.compilerGap {
			continue
		}
		sym := strings.Join(fixture.symbols, ",")
		t.Run(fixture.pkg+"/"+sym, func(t *testing.T) {
			t.Parallel()
			runCuratedStdlibAuditFixture(t, fixture, sym, true)
		})
	}
}

func TestKernel_Rodata_Tables(t *testing.T) {
	internal.Subject(t, internal.SubjectStdlibAudit)
	t.Parallel()
	internal.RequireKernelTests(t)

	wordPacket := func(words ...uint32) []byte {
		buf := make([]byte, max(24, len(words)*4))
		for i, w := range words {
			binary.LittleEndian.PutUint32(buf[i*4:i*4+4], w)
		}
		return buf
	}

	tests := []struct {
		entry   string
		fn      func(*ruraq.XDP) ruraq.Verdict
		vectors [][]byte
	}{
		{
			entry: "RodataHex16FastAndGeneral",
			fn:    fixtures.RodataHex16FastAndGeneral,
			vectors: [][]byte{
				wordPacket(0x00, 0),
				wordPacket(0x0f, 15),
				wordPacket(0xab, uint32(0xffffffff)), // -1 OOB
				wordPacket(0x12, 16),                 // >= len OOB
			},
		},
		{
			entry: "RodataNonPow2SignedIndex",
			fn:    fixtures.RodataNonPow2SignedIndex,
			vectors: [][]byte{
				wordPacket(uint32(0xffffffff)), // -1
				wordPacket(0),                  // lower bound
				wordPacket(199),                // upper bound
				wordPacket(200),                // OOB
			},
		},
		{
			entry: "RodataUint32AndSignedArrays",
			fn:    fixtures.RodataUint32AndSignedArrays,
			vectors: [][]byte{
				{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0},
				{1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0},
				{15, 31, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0},
				{255, 63, 31, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0},
			},
		},
		{
			entry: "RodataUint64Array",
			fn:    fixtures.RodataUint64Array,
			vectors: [][]byte{
				wordPacket(0),
				wordPacket(1),
				wordPacket(7),
				wordPacket(15),
			},
		},
		{
			entry: "RodataLocalConstArray",
			fn:    fixtures.RodataLocalConstArray,
			vectors: [][]byte{
				wordPacket(0),
				wordPacket(1),
				wordPacket(3),
				wordPacket(15),
			},
		},
		{
			entry: "RodataReadOnlySliceAndSentinel",
			fn:    fixtures.RodataReadOnlySliceAndSentinel,
			vectors: [][]byte{
				{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0},
				{5, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0},
				{15, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0},
			},
		},
		{
			entry: "StdlibAuditSubtleConstantTime",
			fn:    fixtures.StdlibAuditSubtleConstantTime,
			vectors: [][]byte{
				{1, 2, 3, 4, 1, 2, 3, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0},
				{1, 2, 3, 4, 1, 2, 3, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0},
				{0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0},
			},
		},
		{
			entry: "StdlibAuditUnicodeCase",
			fn:    fixtures.StdlibAuditUnicodeCase,
			vectors: [][]byte{
				{'A', 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0},
				{'z', 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0},
				{0xc9, 0x00, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0},
				{0x2a, 0x21, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0},
			},
		},
		{
			entry: "StdlibAuditBinaryAppendVarint",
			fn:    fixtures.StdlibAuditBinaryAppendVarint,
			vectors: [][]byte{
				{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0},
				{0x80, 0x01, 0, 0, 0, 0, 0, 0, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0, 0, 0, 0, 0, 0, 0, 0},
				{0xff, 0xff, 0x01, 0, 0, 0, 0, 0, 0x42, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0},
			},
		},
		{
			entry: "StdlibAuditStringsCut",
			fn:    fixtures.StdlibAuditStringsCut,
			vectors: [][]byte{
				{'a', 'b', ':', ':', 'c', 'd', ':', ':', ':', ':', 0, 0, 0, 0, 0, 0, 0, 0, 0, 0},
				{'h', 'e', 'l', 'l', 'o', '!', '!', '!', 'x', 'y', 0, 0, 0, 0, 0, 0, 0, 0, 0, 0},
			},
		},
		{
			entry: "StdlibAuditUtf8DecodeLastRune",
			fn:    fixtures.StdlibAuditUtf8DecodeLastRune,
			vectors: [][]byte{
				{'a', 'b', 'c', 'd', 'e', 'f', 'g', 'h', 0, 0, 0, 0, 0, 0, 0, 0},
				{'h', 'e', 'l', 'l', 'o', '!', 0xc3, 0xa9, 0, 0, 0, 0, 0, 0, 0, 0},
			},
		},
		{
			entry: "StdlibAuditBytesCutAndLastIndex",
			fn:    fixtures.StdlibAuditBytesCutAndLastIndex,
			vectors: [][]byte{
				{'a', 'b', ':', ':', 'c', 'd', ':', ':', ':', ':', 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0},
				{'h', 'e', 'l', 'l', 'o', '!', '!', '!', 'x', 'y', 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0},
			},
		},
		{
			entry: "StdlibAuditStrconvAppendBool",
			fn:    fixtures.StdlibAuditStrconvAppendBool,
			vectors: [][]byte{
				{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0},
				{1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0},
			},
		},
		{
			entry: "StdlibAuditPathBase",
			fn:    fixtures.StdlibAuditPathBase,
			vectors: [][]byte{
				{'/', 'a', '/', 'b', '/', 'c', 'd', 'e', 0, 0, 0, 0, 0, 0, 0, 0},
				{'/', '/', '/', '/', '/', '/', '/', '/', 0, 0, 0, 0, 0, 0, 0, 0},
				{'f', 'o', 'o', 'b', 'a', 'r', 'b', 'z', 0, 0, 0, 0, 0, 0, 0, 0},
			},
		},
		{
			entry: "StdlibAuditImagePtRect",
			fn:    fixtures.StdlibAuditImagePtRect,
			vectors: [][]byte{
				{10, 0, 0, 0, 20, 0, 0, 0, 30, 0, 0, 0, 40, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0},
				{50, 0, 0, 0, 60, 0, 0, 0, 10, 0, 0, 0, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0},
			},
		},
		{
			entry: "StdlibAuditBitsUint",
			fn:    fixtures.StdlibAuditBitsUint,
			vectors: [][]byte{
				{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0},
				{0x80, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0},
				{0x10, 0x20, 0x30, 0x40, 0x50, 0x60, 0x70, 0x80, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0},
			},
		},
	}

	for _, tc := range tests {
		t.Run(tc.entry, func(t *testing.T) {
			t.Parallel()
			prog := loadDiffXDP(t, "internal/testdata/stdlib.go", tc.entry)
			for _, vec := range tc.vectors {
				diffRunXDP(t, prog, tc.fn, vec)
			}
		})
	}
}

func runSyntheticStdlibAuditProbe(t *testing.T, path, name string, fn *types.Func, kernelEnabled bool) (outcome, reason string) {
	t.Helper()
	src, ok := internal.BuildStdlibAuditProbe(path, fn)
	if !ok {
		internal.RecordStdlibAuditSymbol(t, path, name, "untested", "probe_unsupported")
		return "untested", "probe_unsupported"
	}
	obj, err := internal.CompileStdlibAuditProbe(src, "Probe", &internal.Options{License: "GPL"})
	if err != nil {
		internal.RecordStdlibAuditCompiler(t, "rejected", 0)
		internal.RecordStdlibAuditError(t, "compiler.error", err.Error())
		o, r := internal.ClassifyStdlibAuditError(err)
		internal.RecordStdlibAuditSymbol(t, path, name, o, r)
		return o, r
	}
	spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(obj))
	if err != nil {
		internal.RecordStdlibAuditCompiler(t, "rejected", 0)
		internal.RecordStdlibAuditError(t, "compiler.error", err.Error())
		internal.RecordStdlibAuditSymbol(t, path, name, "compiler_gap", "other")
		return "compiler_gap", "other"
	}
	insns := 0
	if progSpec := spec.Programs["Probe"]; progSpec != nil {
		insns = len(progSpec.Instructions)
	}
	internal.RecordStdlibAuditCompiler(t, "compiled", insns)

	if !kernelEnabled {
		internal.RecordStdlibAuditCapability(t)
		internal.RecordStdlibAuditSymbol(t, path, name, "compiled_only", "no_kernel")
		return "compiled_only", "no_kernel"
	}
	if err := internal.VerifyTestXDPObject(t, obj, "Probe"); err != nil {
		internal.RecordStdlibAuditError(t, "verifier.error", err.Error())
		internal.RecordStdlibAuditSymbol(t, path, name, "compiled_only", "verifier_rejected")
		return "compiled_only", "verifier_rejected"
	}
	internal.RecordStdlibAuditSymbol(t, path, name, "compiled_only", "probe_only")
	return "compiled_only", "probe_only"
}

func TestStdlibAudit(t *testing.T) {
	if os.Getenv("RURAQ_STDLIB_AUDIT") != "1" {
		internal.SkipOptIn(t, "set RURAQ_STDLIB_AUDIT=1 to run the full Go stdlib audit")
	}
	kernelEnabled := os.Getenv("RURAQ_KERNEL_TESTS") == "1"

	cfg := &packages.Config{
		Mode:       packages.NeedName | packages.NeedTypes,
		Env:        append(os.Environ(), "GOOS=linux", "GOARCH=amd64"),
		BuildFlags: []string{"-tags=purego"},
	}
	pkgs, err := packages.Load(cfg, "std")
	if err != nil {
		t.Fatalf("packages.Load(std): %v", err)
	}

	curatedByKey := make(map[string]stdlibAuditFixture)
	for _, f := range curatedStdlibAuditFixtures() {
		for _, s := range f.symbols {
			curatedByKey[f.pkg+"/"+s] = f
		}
	}

	var (
		pkgCount     atomic.Int64
		symCount     atomic.Int64
		verified     atomic.Int64
		compiledOnly atomic.Int64
		diverged     atomic.Int64
		outOfScope   atomic.Int64
		compilerGap  atomic.Int64
		untested     atomic.Int64
		panics       atomic.Int64
	)

	t.Cleanup(func() {
		internal.RecordStdlibAuditSummary(t, internal.StdlibAuditSummary{
			GoVersion:     runtime.Version(),
			KernelRelease: os.Getenv("RURAQ_KERNEL_RELEASE"),
			Packages:      pkgCount.Load(),
			Symbols:       symCount.Load(),
			Verified:      verified.Load(),
			CompiledOnly:  compiledOnly.Load(),
			Diverged:      diverged.Load(),
			OutOfScope:    outOfScope.Load(),
			CompilerGap:   compilerGap.Load(),
			Untested:      untested.Load(),
			Panics:        panics.Load(),
		})
	})

	sort.Slice(pkgs, func(i, j int) bool { return pkgs[i].PkgPath < pkgs[j].PkgPath })
	for _, pkg := range pkgs {
		if pkg == nil || pkg.Types == nil || pkg.Types.Scope() == nil {
			continue
		}
		path := pkg.PkgPath
		if path == "unsafe" || path == "C" || strings.HasPrefix(path, "internal/") ||
			strings.Contains(path, "/internal/") || strings.HasSuffix(path, "/internal") ||
			strings.HasPrefix(path, "vendor/") || strings.Contains(path, "/vendor/") {
			continue
		}
		pkgCount.Add(1)

		scope := pkg.Types.Scope()
		for _, name := range scope.Names() {
			obj := scope.Lookup(name)
			if obj == nil || !obj.Exported() {
				continue
			}
			key := path + "/" + name
			fixture, isCurated := curatedByKey[key]
			fn, isFunc := obj.(*types.Func)
			if !isFunc && !isCurated {
				continue
			}
			symCount.Add(1)

			t.Run(key, func(t *testing.T) {
				t.Parallel()
				defer func() {
					if r := recover(); r != nil {
						panics.Add(1)
						internal.RecordStdlibAuditSymbol(t, path, name, "panic", "other")
						t.Fatalf("compiler panic auditing %s: %v", key, r)
					}
				}()

				if isCurated {
					outcome, _ := runCuratedStdlibAuditFixture(t, fixture, name, kernelEnabled)
					switch outcome {
					case "verified":
						verified.Add(1)
					case "compiled_only":
						compiledOnly.Add(1)
					case "diverged":
						diverged.Add(1)
					case "compiler_gap":
						compilerGap.Add(1)
					case "out_of_scope":
						outOfScope.Add(1)
					}
					return
				}

				sig, _ := fn.Type().(*types.Signature)
				if !internal.ClassifyStdlibSignature(sig) {
					outOfScope.Add(1)
					internal.RecordStdlibAuditSymbol(t, path, name, "out_of_scope", "signature")
					return
				}
				outcome, _ := runSyntheticStdlibAuditProbe(t, path, name, fn, kernelEnabled)
				switch outcome {
				case "compiled_only":
					compiledOnly.Add(1)
				case "out_of_scope":
					outOfScope.Add(1)
				case "compiler_gap":
					compilerGap.Add(1)
				default:
					untested.Add(1)
				}
			})
		}
	}
}

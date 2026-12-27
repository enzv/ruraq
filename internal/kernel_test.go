// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package internal_test

import (
	"bytes"
	"debug/elf"
	"encoding/binary"
	"errors"
	"fmt"
	"math"
	"math/rand/v2"
	"os"
	"path/filepath"
	"strings"
	"sync"
	"testing"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/asm"
	"github.com/cilium/ebpf/btf"
	"golang.org/x/sys/unix"
	"golang.org/x/tools/txtar"

	"ruraq.dev"
	"ruraq.dev/internal"
	"ruraq.dev/internal/check"
	"ruraq.dev/internal/isa"
	fixtures "ruraq.dev/internal/testdata"
	"ruraq.dev/internal/testenv"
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
			prog := loadDiffXDP(t, "internal/testdata/calls.go", tc.entry)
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
				prog := loadDiffXDP(t, "internal/testdata/calls.go", tc.entry)
				diffRunXDP(t, prog, tc.fn, tc.packet)
				return
			}
			fixtures.DeferOut[0] = 0
			col, err := internal.KernelTestCollection(t, "internal/testdata/calls.go", tc.entry, ebpf.XDP)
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
		col, err := internal.KernelTestCollection(t, "internal/testdata/calls.go", "MultiResultDeferredDiscard", ebpf.XDP)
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
		prog := loadDiffXDP(t, "internal/testdata/numeric.go", item.entry)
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
			prog := loadDiffXDP(t, "internal/testdata/numeric.go", tc.entry)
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
		prog := loadDiffXDP(t, "internal/testdata/numeric.go", item.entry)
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
		{file: "internal/testdata/numeric.go", entry: "ScalarBoundaries", fn: fixtures.ScalarBoundaries, packet: internal.XDPPacketWords(0, 0, 0, 0, 0)},
		{file: "internal/testdata/numeric.go", entry: "ScalarBoundaries", fn: fixtures.ScalarBoundaries, packet: internal.XDPPacketWords(0, 255, 127, 65535, 0x80000000)},
		{file: "internal/testdata/numeric.go", entry: "ScalarBoundaries", fn: fixtures.ScalarBoundaries, packet: internal.XDPPacketWords(0, 1, 127, 2, 0)},
		{file: "internal/testdata/numeric.go", entry: "ScalarBoundaries", fn: fixtures.ScalarBoundaries, packet: internal.XDPPacketWords(0, 1, 0, 65535, 0)},
		{file: "internal/testdata/control.go", entry: "ParallelAssignmentCycle", fn: fixtures.ParallelAssignmentCycle, packet: internal.XDPPacketWords(0, 0)},
		{file: "internal/testdata/control.go", entry: "ParallelAssignmentCycle", fn: fixtures.ParallelAssignmentCycle, packet: internal.XDPPacketWords(0, 1)},
		{file: "internal/testdata/control.go", entry: "ParallelAssignmentCycle", fn: fixtures.ParallelAssignmentCycle, packet: internal.XDPPacketWords(0, 2)},
		{file: "internal/testdata/control.go", entry: "ParallelAssignmentCycle", fn: fixtures.ParallelAssignmentCycle, packet: internal.XDPPacketWords(0, 3)},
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
		{source: "internal/testdata/slices.go", entry: "StaticStringLength", fn: fixtures.StaticStringLength},
		{source: "internal/testdata/slices.go", entry: "StaticStringComparison", fn: fixtures.StaticStringComparison},
		{source: "internal/testdata/memory.go", entry: "StaticUnsafeLayout", fn: fixtures.StaticUnsafeLayout},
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
		prog := loadDiffXDP(t, "internal/testdata/numeric.go", item.entry)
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
		prog := loadDiffXDP(t, "internal/testdata/numeric.go", item.entry)
		for _, tc := range f64Cases {
			t.Run(item.entry+"/"+tc.name, func(t *testing.T) {
				pkt := make([]byte, 24)
				binary.NativeEndian.PutUint64(pkt[8:16], tc.left)
				binary.NativeEndian.PutUint64(pkt[16:24], tc.right)
				diffRunXDP(t, prog, item.fn, internal.NetworkTestRunPacket(pkt))
			})
		}
	}
	prog32RT := loadDiffXDP(t, "internal/testdata/numeric.go", "Float32RoundTripBits")
	for _, input := range []uint32{0x80000000, 0x7fc00001} {
		pkt := make([]byte, 8)
		binary.NativeEndian.PutUint32(pkt[4:8], input)
		diffRunXDP(t, prog32RT, fixtures.Float32RoundTripBits, internal.NetworkTestRunPacket(pkt))
	}
	prog64RT := loadDiffXDP(t, "internal/testdata/numeric.go", "Float64RoundTripBits")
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
			prog := loadDiffXDP(t, "internal/testdata/numeric.go", item.entry)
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
	prog32 := loadDiffXDP(t, "internal/testdata/numeric.go", "Float32Negate")
	for _, input := range []uint32{
		0x00000000, 0x80000000, 0x3f800000, 0xbf800000,
		0x7f800000, 0xff800000, 0x00000001, 0x007fffff,
		0x7fc12345, 0x7f812345,
	} {
		pkt := make([]byte, 8)
		binary.NativeEndian.PutUint32(pkt[4:8], input)
		diffRunXDPFloat(t, prog32, fixtures.Float32Negate, internal.NetworkTestRunPacket(pkt), 32, 0)
	}
	prog64 := loadDiffXDP(t, "internal/testdata/numeric.go", "Float64Negate")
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
		prog := loadDiffXDP(t, "internal/testdata/numeric.go", item.entry)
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
		prog := loadDiffXDP(t, "internal/testdata/numeric.go", item.entry)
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
			prog := loadDiffXDP(t, "internal/testdata/numeric.go", item.entry)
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
			prog := loadDiffXDP(t, "internal/testdata/numeric.go", item.entry)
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
	// Host gc may contract complex multiplication with FMA on x86_64/arm64,
	// whereas eBPF has no FMA instruction. Explicit float conversions disable
	// FMA contraction per the Go spec so the host reference matches IEEE-754.
	complex64MultiplyNoFMA := func(ctx *ruraq.XDP) ruraq.Verdict {
		pkt := ctx.Bytes()
		if len(pkt) < 24 {
			return ruraq.Drop
		}
		ar := math.Float32frombits(binary.NativeEndian.Uint32(pkt[8:12]))
		ai := math.Float32frombits(binary.NativeEndian.Uint32(pkt[12:16]))
		br := math.Float32frombits(binary.NativeEndian.Uint32(pkt[16:20]))
		bi := math.Float32frombits(binary.NativeEndian.Uint32(pkt[20:24]))
		re := float32(ar*br) - float32(ai*bi)
		im := float32(ar*bi) + float32(ai*br)
		binary.NativeEndian.PutUint32(pkt[0:4], math.Float32bits(re))
		binary.NativeEndian.PutUint32(pkt[4:8], math.Float32bits(im))
		return ruraq.Pass
	}
	complex128MultiplyNoFMA := func(ctx *ruraq.XDP) ruraq.Verdict {
		pkt := ctx.Bytes()
		if len(pkt) < 40 {
			return ruraq.Drop
		}
		ar := math.Float64frombits(binary.NativeEndian.Uint64(pkt[8:16]))
		ai := math.Float64frombits(binary.NativeEndian.Uint64(pkt[16:24]))
		br := math.Float64frombits(binary.NativeEndian.Uint64(pkt[24:32]))
		bi := math.Float64frombits(binary.NativeEndian.Uint64(pkt[32:40]))
		re := float64(ar*br) - float64(ai*bi)
		im := float64(ar*bi) + float64(ai*br)
		binary.NativeEndian.PutUint64(pkt[0:8], math.Float64bits(re))
		binary.NativeEndian.PutUint64(pkt[8:16], math.Float64bits(im))
		return ruraq.Pass
	}
	c64Entries := []struct {
		entry string
		fn    func(*ruraq.XDP) ruraq.Verdict
	}{
		{"Complex64Add", fixtures.Complex64Add},
		{"Complex64Subtract", fixtures.Complex64Subtract},
		{"Complex64Multiply", complex64MultiplyNoFMA},
		{"Complex64Divide", fixtures.Complex64Divide},
	}
	for _, item := range c64Entries {
		t.Run(item.entry, func(t *testing.T) {
			prog := loadDiffXDP(t, "internal/testdata/numeric.go", item.entry)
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
		{"Complex128Multiply", complex128MultiplyNoFMA},
		{"Complex128Divide", fixtures.Complex128Divide},
	}
	for _, item := range c128Entries {
		t.Run(item.entry, func(t *testing.T) {
			prog := loadDiffXDP(t, "internal/testdata/numeric.go", item.entry)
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
		prog := loadDiffXDP(t, "internal/testdata/numeric.go", "Complex64To128")
		for _, in := range [][2]uint32{
			{0, 0x80000000},
			{1, 2},
			{0x007fffff, 0x00800000},
			{0x3fc00000, 0xc0000000},
			{0x7f7fffff, 0xff800000},
			{0x7fc00001, 0xff800001},
		} {
			pkt := make([]byte, 24)
			binary.NativeEndian.PutUint32(pkt[16:20], in[0])
			binary.NativeEndian.PutUint32(pkt[20:24], in[1])
			diffRunXDPFloat(t, prog, fixtures.Complex64To128, internal.NetworkTestRunPacket(pkt), 64, 0, 8)
		}
	})
	t.Run("Complex128To64", func(t *testing.T) {
		prog := loadDiffXDP(t, "internal/testdata/numeric.go", "Complex128To64")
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
			prog := loadDiffXDP(t, "internal/testdata/structs.go", tc.entry)
			diffRunXDP(t, prog, tc.fn, tc.packet)
		})
	}
}

func TestKernel_Generics_FunctionAssignment(t *testing.T) {
	internal.Subject(t, internal.SubjectGenerics)
	t.Parallel()
	internal.RequireKernelTests(t)
	prog := loadDiffXDP(t, "internal/testdata/structs.go", "GenericFunctionAssignment")
	diffRunXDP(t, prog, fixtures.GenericFunctionAssignment, internal.XDPPacketWords(0x12345678, 0))
}

func TestKernel_Generics_Aliases(t *testing.T) {
	internal.Subject(t, internal.SubjectGenerics)
	t.Parallel()
	internal.RequireKernelTests(t)
	prog := loadDiffXDP(t, "internal/testdata/structs.go", "GenericAlias")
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
		{file: "internal/testdata/control.go", entry: "RangeArray", fn: fixtures.RangeArray},
		{file: "internal/testdata/control.go", entry: "RangeArrayValueCopies", fn: fixtures.RangeArrayValueCopies, packet: internal.XDPPacketWords(0, 1, 2, 3, 99)},
		{file: "internal/testdata/control.go", entry: "RangeArrayIndexOnlyExpressionEvaluatedOnce", fn: fixtures.RangeArrayIndexOnlyExpressionEvaluatedOnce},
		{file: "internal/testdata/control.go", entry: "RangeArrayIndexOnlyConstantLengthSkipsExpression", fn: fixtures.RangeArrayIndexOnlyConstantLengthSkipsExpression},
		{file: "internal/testdata/control.go", entry: "RangeArrayExpressionEvaluatedOnce", fn: fixtures.RangeArrayExpressionEvaluatedOnce},
		{file: "internal/testdata/control.go", entry: "RangePointerArray", fn: fixtures.RangePointerArray, packet: internal.XDPPacketWords(0, 1, 2, 3, 9)},
		{file: "internal/testdata/control.go", entry: "RangeIntegerMax", fn: fixtures.RangeIntegerMax},
		{file: "internal/testdata/control.go", entry: "RangeIntegerTooLarge", fn: fixtures.RangeIntegerTooLarge},
		{file: "internal/testdata/control.go", entry: "RangeFuncSum", fn: fixtures.RangeFuncSum},
		{file: "internal/testdata/control.go", entry: "RangeFuncTwoValues", fn: fixtures.RangeFuncTwoValues},
		{file: "internal/testdata/control.go", entry: "RangeFuncContinue", fn: fixtures.RangeFuncContinue},
		{file: "internal/testdata/control.go", entry: "RangeFuncBreak", fn: fixtures.RangeFuncBreak},
		{file: "internal/testdata/control.go", entry: "RangeFuncLabeledExit", fn: fixtures.RangeFuncLabeledExit},
		{name: "range return exits the enclosing function", file: "internal/testdata/control.go", entry: "RangeFuncReturn", fn: fixtures.RangeFuncReturn},
		{file: "internal/testdata/control.go", entry: "SteppedAscendingLoop", fn: fixtures.SteppedAscendingLoop},
		{file: "internal/testdata/control.go", entry: "SteppedDescendingLoop", fn: fixtures.SteppedDescendingLoop},
		{file: "internal/testdata/control.go", entry: "SteppedInclusiveDescendingLoop", fn: fixtures.SteppedInclusiveDescendingLoop},
		{file: "internal/testdata/control.go", entry: "ReversedConditionLoop", fn: fixtures.ReversedConditionLoop},
		{file: "internal/testdata/control.go", entry: "ExactUnequalStrideLoop", fn: fixtures.ExactUnequalStrideLoop},
		{file: "internal/testdata/control.go", entry: "BreakControlledAscendingLoop", fn: fixtures.BreakControlledAscendingLoop},
		{file: "internal/testdata/control.go", entry: "BreakControlledDescendingLoop", fn: fixtures.BreakControlledDescendingLoop},
		{name: "descending threshold/empty", file: "internal/testdata/control.go", entry: "DescendingLoopWithRuntimeThreshold", fn: fixtures.DescendingLoopWithRuntimeThreshold, packet: internal.XDPPacketWords(15)},
		{name: "descending threshold/partial", file: "internal/testdata/control.go", entry: "DescendingLoopWithRuntimeThreshold", fn: fixtures.DescendingLoopWithRuntimeThreshold, packet: internal.XDPPacketWords(12)},
		{name: "descending threshold/full", file: "internal/testdata/control.go", entry: "DescendingLoopWithRuntimeThreshold", fn: fixtures.DescendingLoopWithRuntimeThreshold, packet: internal.XDPPacketWords(0)},
		{name: "descending threshold/above start", file: "internal/testdata/control.go", entry: "DescendingLoopWithRuntimeThreshold", fn: fixtures.DescendingLoopWithRuntimeThreshold, packet: internal.XDPPacketWords(255)},
		{file: "internal/testdata/structs.go", entry: "StructCopy", fn: fixtures.StructCopy, packet: internal.XDPPacketWords(0, 5, 9, 2)},
		{file: "internal/testdata/structs.go", entry: "StructArgument", fn: fixtures.StructArgument, packet: internal.XDPPacketWords(0, 5, 9, 7)},
		{file: "internal/testdata/structs.go", entry: "StructResult", fn: fixtures.StructResult, packet: internal.XDPPacketWords(0, 5, 9)},
		{file: "internal/testdata/slices.go", entry: "ArrayCopy", fn: fixtures.ArrayCopy, packet: internal.XDPPacketWords(0, 5, 9, 2)},
		{file: "internal/testdata/slices.go", entry: "ArrayArgument", fn: fixtures.ArrayArgument, packet: internal.XDPPacketWords(0, 5, 9, 7)},
		{file: "internal/testdata/slices.go", entry: "ArrayResult", fn: fixtures.ArrayResult, packet: internal.XDPPacketWords(0, 5, 9)},
		{file: "internal/testdata/slices.go", entry: "ArrayStructValueIndex", fn: fixtures.ArrayStructValueIndex, packet: internal.XDPPacketWords(0, 1, 10, 3, 20, 9)},
		{file: "internal/testdata/slices.go", entry: "GuardedSignedIndex", fn: fixtures.GuardedSignedIndex, packet: internal.XDPPacketWords(0, 1)},
		{name: "signed index/negative", file: "internal/testdata/slices.go", entry: "GuardedSignedIndex", fn: fixtures.GuardedSignedIndex, packet: internal.XDPPacketWords(0, 0xffffffff)},
		{name: "signed index/lower bound", file: "internal/testdata/slices.go", entry: "GuardedSignedIndex", fn: fixtures.GuardedSignedIndex, packet: internal.XDPPacketWords(0, 0)},
		{name: "signed index/upper bound", file: "internal/testdata/slices.go", entry: "GuardedSignedIndex", fn: fixtures.GuardedSignedIndex, packet: internal.XDPPacketWords(0, 2)},
		{file: "internal/testdata/slices.go", entry: "GuardedOrIndex", fn: fixtures.GuardedOrIndex, packet: internal.XDPPacketWords(0, 0xffffffff)},
		{name: "or guard/lower bound", file: "internal/testdata/slices.go", entry: "GuardedOrIndex", fn: fixtures.GuardedOrIndex, packet: internal.XDPPacketWords(0, 0)},
		{name: "or guard/upper bound", file: "internal/testdata/slices.go", entry: "GuardedOrIndex", fn: fixtures.GuardedOrIndex, packet: internal.XDPPacketWords(0, 2)},
		{file: "internal/testdata/slices.go", entry: "GuardedUnsignedIndex", fn: fixtures.GuardedUnsignedIndex, packet: internal.XDPPacketWords(0, 2)},
		{name: "unsigned index/first element", file: "internal/testdata/slices.go", entry: "GuardedUnsignedIndex", fn: fixtures.GuardedUnsignedIndex, packet: internal.XDPPacketWords(0, 0)},
		{name: "unsigned index/last element", file: "internal/testdata/slices.go", entry: "GuardedUnsignedIndex", fn: fixtures.GuardedUnsignedIndex, packet: internal.XDPPacketWords(0, 1)},
		{name: "unsigned index/max uint32", file: "internal/testdata/slices.go", entry: "GuardedUnsignedIndex", fn: fixtures.GuardedUnsignedIndex, packet: internal.XDPPacketWords(0, 0xffffffff)},
		{file: "internal/testdata/slices.go", entry: "JoinedIndex", fn: fixtures.JoinedIndex, packet: internal.XDPPacketWords(0, 9)},
		{name: "joined index/first arm", file: "internal/testdata/slices.go", entry: "JoinedIndex", fn: fixtures.JoinedIndex, packet: internal.XDPPacketWords(0, 0)},
		{file: "internal/testdata/slices.go", entry: "BoundedLoopIndex", fn: fixtures.BoundedLoopIndex, packet: internal.XDPPacketWords(0, 1, 2, 3, 4)},
		{file: "internal/testdata/slices.go", entry: "GuardedStructArrayIndex", fn: fixtures.GuardedStructArrayIndex, packet: internal.XDPPacketWords(0, 3, 4, 1)},
		{name: "struct array/first element", file: "internal/testdata/slices.go", entry: "GuardedStructArrayIndex", fn: fixtures.GuardedStructArrayIndex, packet: internal.XDPPacketWords(0, 3, 4, 0)},
		{name: "struct array/out of range", file: "internal/testdata/slices.go", entry: "GuardedStructArrayIndex", fn: fixtures.GuardedStructArrayIndex, packet: internal.XDPPacketWords(0, 3, 4, 2)},
		{file: "internal/testdata/slices.go", entry: "DynamicArrayIndex", fn: fixtures.DynamicArrayIndex, packet: internal.XDPPacketWords(0, 1, 3, 4)},
		{name: "masked index/even", file: "internal/testdata/slices.go", entry: "DynamicArrayIndex", fn: fixtures.DynamicArrayIndex, packet: internal.XDPPacketWords(0, 2, 3, 4)},
		{name: "masked index/odd", file: "internal/testdata/slices.go", entry: "DynamicArrayIndex", fn: fixtures.DynamicArrayIndex, packet: internal.XDPPacketWords(0, 3, 3, 4)},
		{file: "internal/testdata/calls.go", entry: "MethodValue", fn: fixtures.MethodValue, packet: internal.XDPPacketWords(0, 7, 11)},
		{file: "internal/testdata/calls.go", entry: "StructMethodValue", fn: fixtures.StructMethodValue, packet: internal.XDPPacketWords(0, 5, 9)},
		{file: "internal/testdata/calls.go", entry: "PointerMethod", fn: fixtures.PointerMethod, packet: internal.XDPPacketWords(0, 5)},
		{file: "internal/testdata/calls.go", entry: "PointerStructMethod", fn: fixtures.PointerStructMethod, packet: internal.XDPPacketWords(0, 5, 9)},
		{file: "internal/testdata/structs.go", entry: "GenericMaxSigned", fn: fixtures.GenericMaxSigned, packet: internal.XDPPacketWords(0, 0xfffffff9, 4)},
		{file: "internal/testdata/structs.go", entry: "GenericMaxUnsigned", fn: fixtures.GenericMaxUnsigned, packet: internal.XDPPacketWords(0, 1, 0xffffffff)},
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
			progs[entry] = loadDiffXDP(t, "internal/testdata/control.go", entry)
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
				prog = loadDiffXDP(t, "internal/testdata/slices.go", tc.entry, cleanupOwner)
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
			prog := loadDiffXDP(t, "internal/testdata/memory.go", tc.entry)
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
				prog = loadDiffXDP(t, "internal/testdata/memory.go", tc.entry, cleanupOwner)
				progs[tc.entry] = prog
			}
			words := append([]uint32(nil), tc.input...)
			if len(words) < tc.words {
				words = append(words, make([]uint32, tc.words-len(words))...)
			}
			diffRunXDP(t, prog, tc.fn, internal.XDPPacketWords(words...))
		})
	}
	overlapProg := loadDiffXDP(t, "internal/testdata/memory.go", "CopyOverlapAllRanges")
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
			prog := loadDiffXDP(t, "internal/testdata/memory.go", tc.entry)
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
			prog := loadDiffXDP(t, "internal/testdata/memory.go", tc.entry)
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
			prog := loadDiffXDP(t, "internal/testdata/memory.go", tc.entry)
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
	factorial := loadDiffXDP(t, "internal/testdata/control.go", "FactorialConstants")
	for n := uint32(0); n <= 12; n++ {
		t.Run(fmt.Sprintf("factorial/%d", n), func(t *testing.T) {
			diffRunXDP(t, factorial, fixtures.FactorialConstants, internal.XDPPacketWords(n, 0xfeedface))
		})
	}
	diffRunXDP(t, factorial, fixtures.FactorialConstants, internal.XDPPacketWords(13, 0))

	boundedFactorial := loadDiffXDP(t, "internal/testdata/control.go", "FactorialBoundedInput")
	for n := uint32(0); n <= 15; n++ {
		t.Run(fmt.Sprintf("bounded-factorial/%d", n), func(t *testing.T) {
			diffRunXDP(t, boundedFactorial, fixtures.FactorialBoundedInput, internal.XDPPacketWords(n, 0xfeedface))
		})
	}
	diffRunXDP(t, boundedFactorial, fixtures.FactorialBoundedInput, internal.XDPPacketWords(16, 0xfeedface))

	mutual := loadDiffXDP(t, "internal/testdata/control.go", "MutualRecursionConstants")
	diffRunXDP(t, mutual, fixtures.MutualRecursionConstants, internal.XDPPacketWords(0))

	boundedMutual := loadDiffXDP(t, "internal/testdata/control.go", "MutualRecursionBoundedInput")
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
			prog := loadDiffXDP(t, "internal/testdata/async.go", tc.entry)
			diffRunXDP(t, prog, tc.fn, internal.XDPPacketWords(0))
		})
	}
}

func TestKernel_Unwind_RecoverExplicitPanic(t *testing.T) {
	internal.Subject(t, internal.SubjectDefer)
	t.Parallel()
	internal.RequireKernelTests(t)
	prog := loadDiffXDP(t, "internal/testdata/async.go", "RecoverExplicitPanic")
	diffRunXDP(t, prog, fixtures.RecoverExplicitPanic, internal.XDPPacketWords(0))
}

func TestKernel_Unwind_RecoverThreeDefers(t *testing.T) {
	internal.Subject(t, internal.SubjectDefer)
	t.Parallel()
	internal.RequireKernelTests(t)
	prog := loadDiffXDP(t, "internal/testdata/async.go", "RecoverExplicitPanicThreeDefers")
	diffRunXDP(t, prog, fixtures.RecoverExplicitPanicThreeDefers, internal.XDPPacketWords(0))
}

func TestKernel_Unwind_RecoverConditional(t *testing.T) {
	internal.Subject(t, internal.SubjectDefer)
	t.Parallel()
	internal.RequireKernelTests(t)
	prog := loadDiffXDP(t, "internal/testdata/async.go", "RecoverExplicitPanicConditional")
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
	diffRunXDP(t, loadDiffXDP(t, "internal/testdata/async.go", "DeferLIFO"), fixtures.DeferLIFO, internal.NetworkTestRunPacket(input))
	diffRunXDP(t, loadDiffXDP(t, "internal/testdata/async.go", "DeferArgumentTiming"), fixtures.DeferArgumentTiming, internal.NetworkTestRunPacket(make([]byte, 8)))
	input = make([]byte, 8)
	binary.LittleEndian.PutUint32(input, 0xffffffff)
	diffRunXDP(t, loadDiffXDP(t, "internal/testdata/async.go", "DeferInLoop"), fixtures.DeferInLoop, internal.NetworkTestRunPacket(input))
	diffRunXDP(t, loadDiffXDP(t, "internal/testdata/async.go", "DeferEightCalls"), fixtures.DeferEightCalls, internal.NetworkTestRunPacket(input))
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
		prog := loadDiffXDP(t, "internal/testdata/async.go", item.entry)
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
	prog := loadDiffXDP(t, "internal/testdata/async.go", "DeferNamedResultClosures")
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
				prog = loadDiffXDP(t, "internal/testdata/structs.go", tc.entry, cleanupOwner)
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
			prog := loadDiffXDP(t, "internal/testdata/async.go", tc.entry)
			diffRunXDP(t, prog, tc.fn, internal.XDPPacketWords(tc.input...))
		})
	}
}

func testCompileObject(path, entry string, kind ebpf.ProgramType, opts *internal.Options) ([]byte, error) {
	return internal.NewCompiler("ruraq.dev").CompileObject(path, entry, kind, opts)
}

func testCompileCollection(path, entry string, kind ebpf.ProgramType) (*ebpf.CollectionSpec, error) {
	return internal.NewCompiler("ruraq.dev").CompileCollection(path, entry, kind)
}

func TestPublicCompileRoundTrip(t *testing.T) {
	objects, err := ruraq.Compile(&ruraq.Options{
		Dir:     "testdata",
		Entry:   "XDPFilterMarker",
		License: "GPL",
	})
	if err != nil {
		t.Fatalf("ruraq.Compile(): %v", err)
	}
	if len(objects) != 1 {
		t.Fatalf("len(objects) = %d, want 1", len(objects))
	}
	for _, object := range objects {
		if _, err := elf.NewFile(bytes.NewReader(object)); err != nil {
			t.Fatalf("elf.NewFile(): %v", err)
		}
		spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
		if err != nil {
			t.Fatalf("LoadCollectionSpecFromReader(): %v", err)
		}
		if spec.Programs["XDPFilterMarker"] == nil {
			t.Fatal("missing XDPFilterMarker program in compiled ELF")
		}
	}
}

type nativeSpinStats struct {
	mu    sync.Mutex
	count uint64
}

func TestGoNativeSpinLockCollections(t *testing.T) {
	queue := make(chan uint32, 2)
	queue <- 7
	select {
	case got := <-queue:
		if got != 7 {
			t.Fatalf("queue value = %d, want 7", got)
		}
	default:
		t.Fatal("buffered queue send was not available to receive")
	}

	var task *ruraq.Task
	tasks := make(map[*ruraq.Task]*nativeSpinStats)
	shared := &nativeSpinStats{}
	tasks[task] = shared
	if got, ok := tasks[task]; !ok || got != shared {
		t.Fatalf("task storage lookup = (%p, %t), want (%p, true)", got, ok, shared)
	}

	var arrays [1]map[uint32]uint64
	arrays[0] = make(map[uint32]uint64)
	arrays[0][9] = 11
	nested := make(map[uint32]map[uint32]uint64)
	nested[3] = make(map[uint32]uint64)
	nested[3][9] = 12
	if arrays[0][9] != 11 || nested[3][9] != 12 {
		t.Fatalf("nested Go maps = (%d, %d), want (11, 12)", arrays[0][9], nested[3][9])
	}

	flows := make(map[uint32]*nativeSpinStats)
	flows[1] = shared
	var slots [1]nativeSpinStats
	var workers sync.WaitGroup
	for range 8 {
		workers.Add(1)
		go func() {
			defer workers.Done()
			flow := flows[1]
			flow.mu.Lock()
			flow.count++
			flow.mu.Unlock()
			slot := &slots[0]
			slot.mu.Lock()
			slot.count++
			slot.mu.Unlock()
		}()
	}
	workers.Wait()
	if shared.count != 8 || slots[0].count != 8 {
		t.Fatalf("locked counts = (%d, %d), want (8, 8)", shared.count, slots[0].count)
	}
}

func TestCompileObjectCiliumRoundTrip(t *testing.T) {
	object, err := testCompileObject("testdata/tracing.go", "TracepointRingbufEvent", ebpf.TracePoint, &internal.Options{
		License: "GPL",
	})
	if err != nil {
		t.Fatal(err)
	}

	file, err := elf.NewFile(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("parse ELF: %v", err)
	}
	if file.Class != elf.ELFCLASS64 || file.Machine != elf.EM_BPF || file.Type != elf.ET_REL || file.ByteOrder != binary.LittleEndian {
		t.Fatalf("ELF header = class %s, machine %s, type %s, byte order %T", file.Class, file.Machine, file.Type, file.ByteOrder)
	}
	if file.Section("tracepoint") == nil || file.Section("license") == nil {
		t.Fatalf("ELF lacks tracepoint or license section")
	}

	collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("Cilium ELF round trip: %v", err)
	}
	program := collection.Programs["TracepointRingbufEvent"]
	if program == nil {
		t.Fatalf("program names = %v, want TracepointRingbufEvent", collection.Programs)
	}
	if program.Type != ebpf.TracePoint || program.Name != "TracepointRingbufEvent" || program.SectionName != "tracepoint" || program.License != "GPL" {
		t.Fatalf("recovered program metadata = %#v", program)
	}
	if len(collection.Maps) != 1 {
		t.Fatalf("recovered maps = %v, want only HelloEvents", collection.Maps)
	}
	events := collection.Maps["HelloEvents"]
	if events == nil || events.Type != ebpf.RingBuf || events.MaxEntries != 1<<20 {
		t.Fatalf("recovered HelloEvents map = %#v, want a 1 MiB ring buffer", events)
	}

	inMemoryCollection, err := testCompileCollection("testdata/tracing.go", "TracepointRingbufEvent", ebpf.TracePoint)
	if err != nil {
		t.Fatal(err)
	}
	inMemory := inMemoryCollection.Programs["TracepointRingbufEvent"]
	if inMemory == nil {
		t.Fatalf("in-memory collection programs = %v, want TracepointRingbufEvent", inMemoryCollection.Programs)
	}
	if got, want := marshalForTest(t, program.Instructions), marshalForTest(t, inMemory.Instructions); !bytes.Equal(got, want) {
		t.Fatalf("round-trip instructions differ:\n got %x\nwant %x", got, want)
	}
}

func TestCompileObjectTracepointAttachSection(t *testing.T) {
	const section = "tracepoint/sched/sched_process_exec"
	object, err := testCompileObject("testdata/tracing.go", "TracepointRingbufEvent", ebpf.TracePoint, &internal.Options{
		License: "GPL",
		Section: section,
	})
	if err != nil {
		t.Fatal(err)
	}
	collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("Cilium ELF round trip: %v", err)
	}
	program := collection.Programs["TracepointRingbufEvent"]
	if program == nil || program.Type != ebpf.TracePoint || program.SectionName != section {
		t.Fatalf("recovered program = %#v, want tracepoint section %q", program, section)
	}
}

func TestCompileXDPObjectCiliumRoundTrip(t *testing.T) {
	object, err := testCompileObject("testdata/network.go", "XDPFilterMarker", ebpf.XDP, &internal.Options{License: "GPL"})
	if err != nil {
		t.Fatal(err)
	}
	collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("Cilium ELF round trip: %v", err)
	}
	program := collection.Programs["XDPFilterMarker"]
	if program == nil || program.Type != ebpf.XDP || program.SectionName != "xdp" || program.License != "GPL" {
		t.Fatalf("recovered XDP program = %#v", program)
	}
}

func TestCompileObjectBTFMapsRoundTrip(t *testing.T) {
	for _, test := range []struct {
		name       string
		file       string
		entry      string
		mapName    string
		kind       ebpf.MapType
		keySize    uint32
		valueSize  uint32
		maxEntries uint32
	}{
		{name: "array", file: "testdata/maps.go", entry: "ArrayUpdate", mapName: "Results", kind: ebpf.Array, keySize: 4, valueSize: 4, maxEntries: 8},
		{name: "ring buffer", file: "testdata/maps.go", entry: "EmitEvent", mapName: "Events", kind: ebpf.RingBuf, maxEntries: 1 << 20},
		{name: "program array", file: "testdata/calls.go", entry: "TCTailCaller", mapName: "TCProgramArray", kind: ebpf.ProgramArray, keySize: 4, valueSize: 4, maxEntries: 4},
	} {
		t.Run(test.name, func(t *testing.T) {
			programType := ebpf.TracePoint
			if test.kind == ebpf.ProgramArray {
				programType = ebpf.SchedCLS
			}
			object, err := testCompileObject(test.file, test.entry, programType, &internal.Options{License: "GPL"})
			if err != nil {
				t.Fatal(err)
			}
			elfFile, err := elf.NewFile(bytes.NewReader(object))
			if err != nil {
				t.Fatalf("read ELF sections: %v", err)
			}
			defer elfFile.Close()
			mapsSection := elfFile.Section(".maps")
			if mapsSection == nil || mapsSection.Flags&elf.SHF_WRITE == 0 {
				t.Fatalf(".maps section = %#v, want writable section", mapsSection)
			}
			collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
			if err != nil {
				t.Fatalf("read BTF map object with Cilium: %v", err)
			}
			mapSpec := collection.Maps[test.mapName]
			if mapSpec == nil || mapSpec.Type != test.kind || mapSpec.KeySize != test.keySize ||
				mapSpec.ValueSize != test.valueSize || mapSpec.MaxEntries != test.maxEntries {
				t.Fatalf("map spec = %#v, want type %v key %d value %d max entries %d", mapSpec, test.kind, test.keySize, test.valueSize, test.maxEntries)
			}
			var mapReference bool
			for _, instruction := range collection.Programs[test.entry].Instructions {
				mapReference = mapReference || (instruction.IsLoadFromMap() && instruction.Reference() == test.mapName)
			}
			if !mapReference {
				t.Fatalf("program has no relocation to map %q", test.mapName)
			}
		})
	}
}

func TestCompileObjectImplicitMapBTFMatchesExplicitBTF(t *testing.T) {
	const source = "testdata/maps.go"
	const entry = "ArrayUpdate"
	options := &internal.Options{License: "GPL"}
	implicit, err := testCompileObject(source, entry, ebpf.TracePoint, options)
	if err != nil {
		t.Fatalf("compile object with implicit map BTF: %v", err)
	}

	explicit, err := testCompileObject(source, entry, ebpf.TracePoint, &internal.Options{
		License:   options.License,
		EnableBTF: true,
	})
	if err != nil {
		t.Fatalf("compile object with explicit BTF: %v", err)
	}
	if !bytes.Equal(implicit, explicit) {
		t.Fatal("implicit map BTF object differs from the explicit-BTF reference object")
	}
}

func TestCompileObjectPacketResultsDoNotAddMapDependencies(t *testing.T) {
	for _, test := range []struct {
		file  string
		entry string
	}{
		{file: "testdata/calls.go", entry: "StaticInterfaceCall"},
		{file: "testdata/calls.go", entry: "ClosureCapture"},
	} {
		t.Run(test.entry, func(t *testing.T) {
			object, err := testCompileObject(test.file, test.entry, ebpf.XDP, &internal.Options{
				License: "GPL",
			})
			if err != nil {
				t.Fatalf("compile packet-result object: %v", err)
			}
			collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
			if err != nil {
				t.Fatalf("parse packet-result object: %v", err)
			}
			if len(collection.Maps) != 0 {
				t.Fatalf("packet-result object has %d maps, want none", len(collection.Maps))
			}
			if collection.Programs[test.entry] == nil {
				t.Fatalf("packet-result object has no %q program", test.entry)
			}
		})
	}
}

func TestCompileObjectBTFMetadata(t *testing.T) {
	object, err := testCompileObject("testdata/calls.go", "CallABIRegisters", ebpf.TracePoint, &internal.Options{
		License:   "GPL",
		EnableBTF: true,
	})
	if err != nil {
		t.Fatal(err)
	}
	localSpec, extInfo, err := btf.LoadSpecAndExtInfosFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("read BTF metadata: %v", err)
	}
	if _, _, relos := extInfo.Section("tracepoint"); len(relos) != 0 {
		t.Fatalf("unexpected CO-RE metadata in BTF-only object: %v", relos)
	}
	entryFuncs, entryLines, _ := extInfo.Section("tracepoint")
	textFuncs, textLines, _ := extInfo.Section(".text")
	if len(entryFuncs) != 1 || len(textFuncs) != 1 {
		t.Fatalf("BTF function records = entry %d, text %d; want one each", len(entryFuncs), len(textFuncs))
	}
	if len(entryLines) != 1 || len(textLines) != 1 {
		t.Fatalf("BTF source records = entry %d, text %d; want one each", len(entryLines), len(textLines))
	}
	for _, function := range append(entryFuncs, textFuncs...) {
		if function.Func == nil || function.Func.Name == "" {
			t.Fatal("BTF function record has no function type")
		}
	}
	for _, line := range append(entryLines, textLines...) {
		if line.Line == nil || line.Line.FileName() == "" || line.Line.LineNumber() == 0 || line.Line.Line() == "" {
			t.Fatalf("BTF source record is incomplete: %#v", line)
		}
	}
	if _, err := localSpec.AnyTypeByName("task_struct"); err == nil {
		t.Fatal("BTF-only object unexpectedly contains task_struct")
	}
}

func TestCompileObjectCOREMetadataAndRelocation(t *testing.T) {
	if object, err := testCompileObject("testdata/objects.go", "CoreTaskPortability", ebpf.TracePoint, &internal.Options{
		License: "GPL",
	}); err == nil || object != nil ||
		!strings.Contains(err.Error(), "requires CompileObject with CompileOptions.EnableCORE") {
		t.Fatalf("CompileObject() without CO-RE = (%v, %v), want explicit CO-RE option error", object, err)
	}

	object, err := testCompileObject("testdata/objects.go", "CoreTaskPortability", ebpf.TracePoint, &internal.Options{
		License:    "GPL",
		EnableCORE: true,
	})
	if err != nil {
		t.Fatal(err)
	}
	localSpec, extInfo, err := btf.LoadSpecAndExtInfosFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("read BTF and CO-RE metadata: %v", err)
	}
	_, _, fields := extInfo.Section("tracepoint")
	_, _, registers := extInfo.Section(".text")
	if len(fields) != 2 || len(registers) != 1 {
		t.Fatalf("CO-RE relocations: entry=%d subprogram=%d, want PID and TGID in entry and instruction pointer in subprogram", len(fields), len(registers))
	}
	relos := append(append(btf.CORERelocationOffsets(nil), fields...), registers...)
	localTaskType, err := localSpec.AnyTypeByName("task_struct")
	if err != nil {
		t.Fatalf("find local task_struct BTF: %v", err)
	}

	targetTaskType := &btf.Struct{
		Name: "task_struct",
		Size: 16,
		Members: []btf.Member{
			{Name: "state", Type: &btf.Int{Name: "long", Size: 8, Encoding: btf.Signed}, Offset: 0},
			{Name: "tgid", Type: &btf.Int{Name: "int", Size: 4, Encoding: btf.Signed}, Offset: 64},
			{Name: "pid", Type: &btf.Int{Name: "int", Size: 4, Encoding: btf.Signed}, Offset: 96},
		},
	}
	targetRegisters := &btf.Struct{
		Name: "pt_regs",
		Size: 24,
		Members: []btf.Member{
			{Name: "sp", Type: &btf.Int{Name: "unsigned long", Size: 8}},
			{Name: "ip", Type: &btf.Int{Name: "unsigned long", Size: 8}, Offset: 128},
		},
	}
	targetBuilder, err := btf.NewBuilder([]btf.Type{targetTaskType, targetRegisters}, nil)
	if err != nil {
		t.Fatal(err)
	}
	targetSpec, err := targetBuilder.Spec()
	if err != nil {
		t.Fatal(err)
	}
	fixups, err := btf.CORERelocate(relocationTypes(relos), []*btf.Spec{targetSpec}, binary.LittleEndian, localSpec.TypeID)
	if err != nil {
		t.Fatalf("calculate CO-RE field offsets: %v", err)
	}
	if len(fixups) != 3 {
		t.Fatalf("CO-RE fixups = %d, want three", len(fixups))
	}
	file, err := elf.NewFile(bytes.NewReader(object))
	if err != nil {
		t.Fatal(err)
	}
	entry, err := file.Section("tracepoint").Data()
	if err != nil {
		t.Fatal(err)
	}
	text, err := file.Section(".text").Data()
	if err != nil {
		t.Fatal(err)
	}
	wantOffsets := []int16{12, 8, 16}
	for index, fixup := range fixups {
		var instruction asm.Instruction
		section := entry
		if index >= len(fields) {
			section = text
		}
		reader := bytes.NewReader(section[relos[index].Offset.Bytes():])
		if err := instruction.Unmarshal(reader, binary.LittleEndian, "linux"); err != nil {
			t.Fatal(err)
		}
		if err := fixup.Apply(&instruction); err != nil {
			t.Fatalf("apply CO-RE fixup %d: %v", index, err)
		}
		isAddImm := instruction.OpCode.Class() == asm.ALU64Class && instruction.OpCode.ALUOp() == asm.Add &&
			instruction.OpCode.Source() == asm.ImmSource && instruction.Constant == int64(wantOffsets[index])
		isLoadOff := instruction.OpCode.Class() == asm.LdXClass && instruction.Offset == wantOffsets[index]
		if !isAddImm && !isLoadOff {
			t.Errorf("CO-RE field %d instruction = %v, want an immediate add or load offset of %d (%v)", index, instruction, wantOffsets[index], fixup)
		}
	}
	if _, ok := localTaskType.(*btf.Struct); !ok {
		t.Fatalf("task_struct BTF type = %T, want struct", localTaskType)
	}
}

func TestCompileObjectCOREPortabilityMap(t *testing.T) {
	object, err := testCompileObject("testdata/objects.go", "CoreTaskPortability", ebpf.TracePoint, &internal.Options{
		License:    "GPL",
		EnableCORE: true,
	})
	if err != nil {
		t.Fatal(err)
	}
	spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("parse CO-RE portability object: %v", err)
	}
	if _, ok := spec.Programs["CoreTaskPortability"]; !ok {
		t.Fatalf("CO-RE portability program missing; got %v", spec.Programs)
	}
	mapSpec := spec.Maps["CoreTaskIDs"]
	if mapSpec == nil {
		t.Fatalf("CO-RE output map missing; got %v", spec.Maps)
	}
	if mapSpec.Type != ebpf.Array || mapSpec.KeySize != 4 || mapSpec.ValueSize != 4 || mapSpec.MaxEntries != 3 {
		t.Fatalf("CO-RE output map spec = %+v, want three-entry uint32 array", mapSpec)
	}
	localSpec, extInfo, err := btf.LoadSpecAndExtInfosFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("read CO-RE portability BTF: %v", err)
	}
	_, _, fields := extInfo.Section("tracepoint")
	_, _, registers := extInfo.Section(".text")
	if len(fields) != 2 || len(registers) != 1 {
		t.Fatalf("CO-RE portability relocations: entry=%d subprogram=%d, want 2 and 1", len(fields), len(registers))
	}
	if _, err := localSpec.AnyTypeByName("task_struct"); err != nil {
		t.Fatalf("CO-RE portability object has no local task_struct BTF: %v", err)
	}
	if _, err := localSpec.AnyTypeByName("pt_regs"); err != nil {
		t.Fatalf("CO-RE portability object has no local pt_regs BTF: %v", err)
	}
}

func TestCompileKernelFieldProvenance(t *testing.T) {
	const source = "testdata/objects.go"
	options := &internal.Options{License: "GPL", EnableCORE: true}
	for _, test := range []struct {
		entry string
		want  string
	}{
		{entry: "CoreTaskUncheckedNil", want: "requires a non-nil borrowed reference"},
		{entry: "CoreTaskMixedProvenance", want: "Phi value has no supported scalar representation"},
		{entry: "CoreTaskWrite", want: "kernel fields are read-only"},
		{entry: "CoreTaskFabricated", want: "requires a trusted, non-nil borrowed reference"},
		{entry: "CoreTaskUnsafe", want: "unsafe.Pointer conversion requires a proven local stack pointer"},
		{entry: "CoreTaskAddressEscape", want: "kernel fields are read-only and their addresses cannot escape"},
	} {
		t.Run(test.entry, func(t *testing.T) {
			object, err := testCompileObject(source, test.entry, ebpf.TracePoint, options)
			if object != nil || err == nil || !strings.Contains(err.Error(), test.want) {
				t.Fatalf("CompileObject(%s) = (%d bytes, %v), want error containing %q", test.entry, len(object), err, test.want)
			}
		})
	}
	for _, test := range []struct {
		entry       string
		relocations int
	}{
		{entry: "CoreTaskLocalMemory", relocations: 0},
		{entry: "CoreTaskBranch", relocations: 1},
	} {
		t.Run(test.entry, func(t *testing.T) {
			object, err := testCompileObject(source, test.entry, ebpf.TracePoint, options)
			if err != nil {
				t.Fatal(err)
			}
			_, extInfo, err := btf.LoadSpecAndExtInfosFromReader(bytes.NewReader(object))
			if err != nil {
				t.Fatal(err)
			}
			_, _, relocations := extInfo.Section("tracepoint")
			if len(relocations) != test.relocations {
				t.Fatalf("CO-RE relocations = %d, want %d", len(relocations), test.relocations)
			}
		})
	}
}

func TestCompileKernelFieldReferenceBTF(t *testing.T) {
	const source, entry = "testdata/objects.go", "CoreTaskBranch"
	for _, member := range []btf.Member{
		{Name: "pid", Type: &btf.Int{Name: "long", Size: 8, Encoding: btf.Signed}},
		{Name: "pid", Type: &btf.Int{Name: "unsigned int", Size: 4}},
		{Name: "pid", Type: &btf.Int{Name: "int", Size: 4, Encoding: btf.Signed}, BitfieldSize: 20},
	} {
		structure := &btf.Struct{Name: "task_struct", Size: 8, Members: []btf.Member{member}}
		builder, err := btf.NewBuilder([]btf.Type{structure}, nil)
		if err != nil {
			t.Fatal(err)
		}
		ref, err := builder.Spec()
		if err != nil {
			t.Fatal(err)
		}
		object, err := testCompileObject(source, entry, ebpf.TracePoint, &internal.Options{
			License: "GPL", EnableCORE: true, KernelBTF: ref,
		})
		if object != nil || err == nil || !strings.Contains(err.Error(), "incompatible width, signedness or encoding") {
			t.Errorf("CompileObject with %#v = (%d bytes, %v), want projection compatibility error", member, len(object), err)
		}
	}
	object, err := testCompileObject(source, entry, ebpf.TracePoint, &internal.Options{
		License: "Proprietary", EnableCORE: true,
	})
	if object != nil || err == nil || !strings.Contains(err.Error(), "requires a GPL-compatible BPF object license") {
		t.Errorf("CompileObject with incompatible license = (%d bytes, %v), want GPL error", len(object), err)
	}
}

func TestCompileNetfilterContextContract(t *testing.T) {
	const source = "testdata/network.go"
	options := &internal.Options{License: "GPL", EnableCORE: true}
	object, err := testCompileObject(source, "NetfilterPacketPolicy", ebpf.Netfilter, options)
	if err != nil {
		t.Fatal(err)
	}
	spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatal(err)
	}
	program := spec.Programs["NetfilterPacketPolicy"]
	if program == nil || program.Type != ebpf.Netfilter || program.AttachType != ebpf.AttachNetfilter || program.SectionName != "netfilter" {
		t.Fatalf("loaded Netfilter contract = %+v", program)
	}
	for _, name := range []string{"bpf_nf_ctx", "sk_buff"} {
		if _, err := spec.Types.AnyTypeByName(name); err != nil {
			t.Errorf("object does not contain BTF projection root %s: %v", name, err)
		}
	}
}

func relocationTypes(relocations btf.CORERelocationOffsets) []*btf.CORERelocation {
	types := make([]*btf.CORERelocation, len(relocations))
	for index, relocation := range relocations {
		types[index] = relocation.Relo
	}
	return types
}

func TestCompileObjectDeterministic(t *testing.T) {
	options := &internal.Options{License: "GPL"}
	first, err := testCompileObject("testdata/tracing.go", "TracepointRingbufEvent", ebpf.TracePoint, options)
	if err != nil {
		t.Fatal(err)
	}
	second, err := testCompileObject("testdata/tracing.go", "TracepointRingbufEvent", ebpf.TracePoint, options)
	if err != nil {
		t.Fatal(err)
	}
	if !bytes.Equal(first, second) {
		t.Fatal("repeated object compilation returned different bytes")
	}
}

func TestCompileObjectOptions(t *testing.T) {
	tests := []struct {
		name    string
		path    string
		entry   string
		options *internal.Options
		wantErr string
	}{
		{
			name:    "missing license",
			path:    "testdata/tracing.go",
			entry:   "TracepointRingbufEvent",
			options: &internal.Options{},
			wantErr: "requires an explicit license",
		},
		{
			name:    "big endian",
			path:    "testdata/tracing.go",
			entry:   "TracepointRingbufEvent",
			options: &internal.Options{License: "GPL", ByteOrder: binary.BigEndian},
			wantErr: "only little-endian",
		},
		{
			name:    "wrong section",
			path:    "testdata/tracing.go",
			entry:   "TracepointRingbufEvent",
			options: &internal.Options{License: "GPL", Section: "xdp"},
			wantErr: "incompatible with tracepoint",
		},
		{
			name:    "incomplete tracepoint attachment section",
			path:    "testdata/tracing.go",
			entry:   "TracepointRingbufEvent",
			options: &internal.Options{License: "GPL", Section: "tracepoint/sched"},
			wantErr: "incompatible with tracepoint",
		},
		{
			name:    "tracepoint section with empty event",
			path:    "testdata/tracing.go",
			entry:   "TracepointRingbufEvent",
			options: &internal.Options{License: "GPL", Section: "tracepoint/sched/"},
			wantErr: "incompatible with tracepoint",
		},
		{
			name:    "section containing NUL",
			path:    "testdata/tracing.go",
			entry:   "TracepointRingbufEvent",
			options: &internal.Options{License: "GPL", Section: "tracepoint\x00/sched/exec"},
			wantErr: "section contains a NUL byte",
		},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			object, err := testCompileObject(test.path, test.entry, ebpf.TracePoint, test.options)
			if err == nil || object != nil || !strings.Contains(err.Error(), test.wantErr) {
				t.Fatalf("CompileObject() = (%d bytes, %v), want error containing %q", len(object), err, test.wantErr)
			}
		})
	}
}

func marshalForTest(t *testing.T, instructions []asm.Instruction) []byte {
	t.Helper()
	encoded := append(asm.Instructions(nil), instructions...)
	var buffer bytes.Buffer
	if err := encoded.Marshal(&buffer, binary.LittleEndian); err != nil {
		t.Fatalf("marshal instructions: %v", err)
	}
	return buffer.Bytes()
}

func TestComm(t *testing.T) {
	for _, want := range []string{"", "abc", "0123456789abcdef"} {
		var c [16]byte
		copy(c[:], want)
		if len(want)+1 < len(c) {
			c[len(want)+1] = 'x'
		}
		trimmed, _, _ := bytes.Cut(c[:], []byte{0})
		if got := unix.ByteSliceToString(c[:]); got != want || string(trimmed) != want {
			t.Fatalf("Comm %x returned %q and %q, want %q", c[:], got, trimmed, want)
		}
	}
}

type dropEvent struct{ Protocol uint16 }

func inspect(pkt []byte, seen map[uint16]uint64, drops chan<- dropEvent) bool {
	if len(pkt) < 14 {
		return false
	}
	protocol := binary.BigEndian.Uint16(pkt[12:14])
	seen[protocol]++
	if protocol == 0x0800 {
		return true
	}
	select {
	case drops <- dropEvent{protocol}:
	default:
	}
	return false
}

func TestMapsInspect(t *testing.T) {
	seen := make(map[uint16]uint64, 64)
	drops := make(chan dropEvent, 1)
	pkt := make([]byte, 14)
	binary.BigEndian.PutUint16(pkt[12:], 0x0800)
	if !inspect(pkt, seen, drops) || len(drops) != 0 {
		t.Fatal("IPv4 packet dropped")
	}
	binary.BigEndian.PutUint16(pkt[12:], 0x86dd)
	firstDrop := inspect(pkt, seen, drops)
	secondDrop := inspect(pkt, seen, drops)
	if firstDrop || secondDrop || len(drops) != 1 || (<-drops).Protocol != 0x86dd || seen[0x86dd] != 2 {
		t.Fatal("unexpected IPv6 counters or event")
	}
	if inspect(pkt[:13], seen, drops) || len(seen) != 2 {
		t.Fatal("short packet affected counters")
	}
}

func TestKernel_ResolutionDiffAdd32(t *testing.T) {
	internal.Subject(t, internal.SubjectSubprogramABI)
	t.Parallel()
	internal.RequireKernelTests(t)
	prog := loadDiffXDP(t, "testdata/oracle.go", "ResolutionAdd32Parity")
	vectors := []struct {
		x, y, c uint32
	}{
		{0, 0, 0},
		{0xffffffff, 0, 1},
		{0xffffffff, 0xffffffff, 1},
		{0x7fffffff, 1, 0},
	}
	for _, v := range vectors {
		pkt := make([]byte, 16)
		binary.LittleEndian.PutUint32(pkt[0:4], v.x)
		binary.LittleEndian.PutUint32(pkt[4:8], v.y)
		binary.LittleEndian.PutUint32(pkt[8:12], v.c)
		diffRunXDP(t, prog, fixtures.ResolutionAdd32Parity, pkt)
	}
	// Deterministic PRNG fuzz vectors.
	rng := rand.New(rand.NewPCG(0x5275726171, 0x20261222))
	for range 16 {
		pkt := make([]byte, 16)
		binary.LittleEndian.PutUint32(pkt[0:4], rng.Uint32())
		binary.LittleEndian.PutUint32(pkt[4:8], rng.Uint32())
		binary.LittleEndian.PutUint32(pkt[8:12], rng.Uint32())
		diffRunXDP(t, prog, fixtures.ResolutionAdd32Parity, pkt)
	}
	// Short-packet boundary input (len < 16 -> XDPDrop).
	diffRunXDP(t, prog, fixtures.ResolutionAdd32Parity, make([]byte, minXDPPacketBytes))
}

func TestKernel_ResolutionDiffStrings(t *testing.T) {
	internal.Subject(t, internal.SubjectSubprogramABI)
	t.Parallel()
	internal.RequireKernelTests(t)
	prog := loadDiffXDP(t, "testdata/oracle.go", "ResolutionStringVectors")
	cases := []struct {
		name   string
		in     string
		prefix string
	}{
		{"empty_prefix", "hello", ""},
		{"exact_match", "rq:", "rq:"},
		{"prefix_match", "rq:ok123", "rq:"},
		{"mismatch", "no:ok123", "rq:"},
		{"longer_prefix", "rq", "rq:x"},
		{"utf8_multibyte", "ñandú", "ñ"},
		{"invalid_raw_bytes", "\xff\xfe\xfd\x01", "\xff\xfe"},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			pkt := make([]byte, 16)
			pkt[0] = byte(len(tc.in))
			pkt[1] = byte(len(tc.prefix))
			copy(pkt[2:10], tc.in)
			copy(pkt[10:14], tc.prefix)
			diffRunXDP(t, prog, fixtures.ResolutionStringVectors, pkt)
		})
	}
	// Short-packet boundary input (len < 16 -> XDPDrop).
	diffRunXDP(t, prog, fixtures.ResolutionStringVectors, make([]byte, minXDPPacketBytes))
}

func TestKernel_ResolutionDiffEffects(t *testing.T) {
	internal.Subject(t, internal.SubjectSubprogramABI)
	t.Parallel()
	internal.RequireKernelTests(t)
	prog := loadDiffXDP(t, "testdata/oracle.go", "ResolutionEffects")
	for _, size := range []int{minXDPPacketBytes, 16, 32, 64} {
		pkt := make([]byte, size)
		diffRunXDP(t, prog, fixtures.ResolutionEffects, pkt)
	}
}

func extractKernelTxtarModule(t *testing.T, archivePath string) string {
	t.Helper()
	repoRoot, err := testenv.RepositoryRoot()
	if err != nil {
		t.Fatalf("find repository root: %v", err)
	}
	ar, err := txtar.ParseFile(archivePath)
	if err != nil {
		t.Fatalf("parse %s: %v", archivePath, err)
	}
	root := t.TempDir()
	for _, f := range ar.Files {
		dst := filepath.Join(root, filepath.FromSlash(f.Name))
		if err := os.MkdirAll(filepath.Dir(dst), 0o700); err != nil {
			t.Fatalf("mkdir %s: %v", filepath.Dir(dst), err)
		}
		content := strings.ReplaceAll(string(f.Data), "__RURAQ_ROOT__", filepath.ToSlash(repoRoot))
		if err := os.WriteFile(dst, []byte(content), 0o600); err != nil {
			t.Fatalf("write %s: %v", dst, err)
		}
	}
	rootSum, err := os.ReadFile(filepath.Join(repoRoot, "go.sum"))
	if err != nil {
		t.Fatalf("read repository go.sum: %v", err)
	}
	if err := os.WriteFile(filepath.Join(root, "app", "go.sum"), rootSum, 0o600); err != nil {
		t.Fatalf("write app/go.sum: %v", err)
	}
	return filepath.Join(root, "app")
}

func TestKernel_InteropABI(t *testing.T) {
	internal.Subject(t, internal.SubjectSubprogramABI)
	t.Parallel()
	internal.RequireKernelTests(t)

	appDir := extractKernelTxtarModule(t, filepath.Join("obj", "testdata", "interop_abi.txtar"))

	t.Run("rodata_override", func(t *testing.T) {
		object, err := internal.CompileObject(filepath.Join(appDir, "rodataapp", "app.go"), "RodataOverride", ebpf.XDP, &internal.Options{
			License: "GPL",
		})
		if err != nil {
			t.Fatalf("compile rodata_override: %v", err)
		}
		testenv.RecordKernelObject(t, object, "RodataOverride")

		spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
		if err != nil {
			t.Fatalf("LoadCollectionSpecFromReader: %v", err)
		}
		testenv.RecordCollection(t, spec)

		maxBurst, ok := spec.Variables["MaxBurst"]
		if !ok || maxBurst == nil {
			t.Fatal("spec.Variables missing MaxBurst")
		}
		if maxBurst.SectionName != ".rodata" {
			t.Fatalf("MaxBurst section = %q, want .rodata", maxBurst.SectionName)
		}
		var defaultVal uint32
		if err := maxBurst.Get(&defaultVal); err != nil {
			t.Fatalf("MaxBurst.Get: %v", err)
		}
		if defaultVal != 32 {
			t.Fatalf("MaxBurst compile-time default = %d, want 32", defaultVal)
		}
		if err := maxBurst.Set(uint32(99)); err != nil {
			t.Fatalf("MaxBurst.Set(99): %v", err)
		}

		col, err := ebpf.NewCollectionWithOptions(spec, ebpf.CollectionOptions{
			Programs: ebpf.ProgramOptions{LogLevel: ebpf.LogLevelStats},
		})
		testenv.RecordVerifierOutcome(t, err)
		if internal.PermissionUnavailable(err) {
			t.Fatalf("kernel XDP loading unavailable in the enabled integration job: %v", err)
		}
		if err != nil {
			t.Fatalf("load rodata_override collection:\n%s", testenv.FormatKernelLoadError(err))
		}
		t.Cleanup(col.Close)

		prog := col.Programs["RodataOverride"]
		if prog == nil {
			t.Fatal("missing RodataOverride program in loaded collection")
		}
		testenv.RecordVerifierStats(t, "RodataOverride", prog)

		action, out, err := internal.KernelProgramTest(t, prog, internal.XDPPacketWords(0, 0, 0, 0))
		if err != nil {
			t.Fatalf("BPF_PROG_TEST_RUN: %v", err)
		}
		if action != testenv.XDPPass {
			t.Fatalf("XDP action = %d, want %d (XDP_PASS)", action, testenv.XDPPass)
		}
		if got := binary.LittleEndian.Uint32(out[:4]); got != 99 {
			t.Fatalf("datapath observed MaxBurst = %d, want overridden value 99 (default was 32)", got)
		}
	})

	t.Run("rodata_composite_override", func(t *testing.T) {
		object, err := internal.CompileObject(filepath.Join(appDir, "rodatacomposite", "app.go"), "RodataCompositeOverride", ebpf.XDP, &internal.Options{
			License: "GPL",
		})
		if err != nil {
			t.Fatalf("compile rodata_composite_override: %v", err)
		}
		testenv.RecordKernelObject(t, object, "RodataCompositeOverride")

		spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
		if err != nil {
			t.Fatalf("LoadCollectionSpecFromReader: %v", err)
		}
		testenv.RecordCollection(t, spec)

		portsVar := spec.Variables["AllowedPorts"]
		if portsVar == nil || portsVar.SectionName != ".rodata" {
			t.Fatalf("AllowedPorts variable = %+v, want .rodata variable", portsVar)
		}
		var defaultPorts [4]uint16
		if err := portsVar.Get(&defaultPorts); err != nil {
			t.Fatalf("AllowedPorts.Get: %v", err)
		}
		if defaultPorts != [4]uint16{80, 443, 8080, 8443} {
			t.Fatalf("AllowedPorts default = %v, want [80 443 8080 8443]", defaultPorts)
		}
		if err := portsVar.Set([4]uint16{9000, 9001, 9002, 9003}); err != nil {
			t.Fatalf("AllowedPorts.Set: %v", err)
		}

		type netConfig struct {
			Limit uint32
			Debug bool
			Pad   [3]byte
		}
		cfgVar := spec.Variables["Cfg"]
		if cfgVar == nil || cfgVar.SectionName != ".rodata" {
			t.Fatalf("Cfg variable = %+v, want .rodata variable", cfgVar)
		}
		var defaultCfg netConfig
		if err := cfgVar.Get(&defaultCfg); err != nil {
			t.Fatalf("Cfg.Get: %v", err)
		}
		if defaultCfg.Limit != 32 || defaultCfg.Debug {
			t.Fatalf("Cfg default = %+v, want {Limit:32 Debug:false}", defaultCfg)
		}
		if err := cfgVar.Set(netConfig{Limit: 77, Debug: true}); err != nil {
			t.Fatalf("Cfg.Set: %v", err)
		}

		col, err := ebpf.NewCollectionWithOptions(spec, ebpf.CollectionOptions{
			Programs: ebpf.ProgramOptions{LogLevel: ebpf.LogLevelStats},
		})
		testenv.RecordVerifierOutcome(t, err)
		if internal.PermissionUnavailable(err) {
			t.Fatalf("kernel XDP loading unavailable in the enabled integration job: %v", err)
		}
		if err != nil {
			t.Fatalf("load rodata_composite_override collection:\n%s", testenv.FormatKernelLoadError(err))
		}
		t.Cleanup(col.Close)

		prog := col.Programs["RodataCompositeOverride"]
		if prog == nil {
			t.Fatal("missing RodataCompositeOverride program in loaded collection")
		}
		testenv.RecordVerifierStats(t, "RodataCompositeOverride", prog)

		// Pass pkt[0] = 2 so dynamic index selects AllowedPorts[2] (overridden to 9002).
		action, out, err := internal.KernelProgramTest(t, prog, internal.XDPPacketWords(2, 0, 0, 0))
		if err != nil {
			t.Fatalf("BPF_PROG_TEST_RUN: %v", err)
		}
		if action != testenv.XDPPass {
			t.Fatalf("XDP action = %d, want %d (XDP_PASS)", action, testenv.XDPPass)
		}
		if got := binary.LittleEndian.Uint32(out[0:4]); got != 9001 {
			t.Errorf("AllowedPorts[1] = %d, want overridden 9001 (default 443)", got)
		}
		if got := binary.LittleEndian.Uint32(out[4:8]); got != 9002 {
			t.Errorf("AllowedPorts[2] = %d, want overridden 9002 (default 8080)", got)
		}
		if got := binary.LittleEndian.Uint32(out[8:12]); got != 77 {
			t.Errorf("Cfg.Limit = %d, want overridden 77 (default 32)", got)
		}
		if got := binary.LittleEndian.Uint32(out[12:16]); got != 1 {
			t.Errorf("Cfg.Debug = %d, want overridden 1 (default 0)", got)
		}
	})

	t.Run("pinned_lru_map", func(t *testing.T) {
		object, err := internal.CompileObject(filepath.Join(appDir, "pinapp", "app.go"), "PinnedLRU", ebpf.XDP, &internal.Options{
			License: "GPL",
		})
		if err != nil {
			t.Fatalf("compile pinned_lru_map: %v", err)
		}
		testenv.RecordKernelObject(t, object, "PinnedLRU")

		spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
		if err != nil {
			t.Fatalf("LoadCollectionSpecFromReader: %v", err)
		}
		flowsSpec := spec.Maps["Flows"]
		if flowsSpec == nil {
			t.Fatal("missing Flows map in compiled spec")
		}
		if flowsSpec.Type != ebpf.LRUHash || flowsSpec.Pinning != ebpf.PinByName {
			t.Fatalf("Flows spec = (type=%v, pinning=%v), want (LRUHash, PinByName)", flowsSpec.Type, flowsSpec.Pinning)
		}

		isolated := isa.IsolateSingleProgramSpec(spec, "PinnedLRU")
		if got := isolated.Maps["Flows"].Pinning; got != ebpf.PinNone {
			t.Fatalf("isolated Flows pinning = %v, want PinNone", got)
		}
		testenv.RecordCollection(t, isolated)

		col, err := ebpf.NewCollectionWithOptions(isolated, ebpf.CollectionOptions{
			Programs: ebpf.ProgramOptions{LogLevel: ebpf.LogLevelStats},
		})
		testenv.RecordVerifierOutcome(t, err)
		if internal.PermissionUnavailable(err) {
			t.Fatalf("kernel XDP loading unavailable in the enabled integration job: %v", err)
		}
		if err != nil {
			t.Fatalf("load pinned_lru_map collection:\n%s", testenv.FormatKernelLoadError(err))
		}
		t.Cleanup(col.Close)

		prog := col.Programs["PinnedLRU"]
		if prog == nil {
			t.Fatal("missing PinnedLRU program in loaded collection")
		}
		testenv.RecordVerifierStats(t, "PinnedLRU", prog)

		for wantCount := uint32(1); wantCount <= 2; wantCount++ {
			action, out, err := internal.KernelProgramTest(t, prog, internal.XDPPacketWords(7, 0, 0, 0))
			if err != nil {
				t.Fatalf("BPF_PROG_TEST_RUN #%d: %v", wantCount, err)
			}
			if action != testenv.XDPPass {
				t.Fatalf("run #%d XDP action = %d, want %d", wantCount, action, testenv.XDPPass)
			}
			if got := binary.LittleEndian.Uint32(out[4:8]); got != wantCount {
				t.Fatalf("run #%d packet count = %d, want %d", wantCount, got, wantCount)
			}
		}

		type flowRecord struct {
			Count uint64
			Tag   uint32
			Flags uint32
		}
		var rec flowRecord
		if err := col.Maps["Flows"].Lookup(uint32(7), &rec); err != nil {
			t.Fatalf("Flows.Lookup(7): %v", err)
		}
		if rec.Count != 2 || rec.Tag != 0x55aa {
			t.Fatalf("Flows[7] = %+v, want {Count:2 Tag:0x55aa Flags:0}", rec)
		}
	})

	t.Run("export_library_text", func(t *testing.T) {
		objs, err := internal.CompilePackageELFs(appDir, []string{"./lib1"}, "", &internal.Options{
			License: "GPL",
		})
		if err != nil {
			t.Fatalf("CompilePackageELFs(lib1): %v", err)
		}
		if len(objs) != 1 || !objs[0].Library {
			t.Fatalf("CompilePackageELFs(lib1) = %d objects (library=%v), want 1 library object", len(objs), len(objs) > 0 && objs[0].Library)
		}
		raw := objs[0].Object
		testenv.RecordKernelObject(t, raw, "EvalPacket")

		ef, err := elf.NewFile(bytes.NewReader(raw))
		if err != nil {
			t.Fatalf("elf.NewFile: %v", err)
		}
		t.Cleanup(func() { _ = ef.Close() })

		if ef.Section(".text") == nil {
			t.Fatal("missing .text section in export library ELF")
		}
		symtab := ef.Section(".symtab")
		if symtab == nil {
			t.Fatal("missing .symtab section in export library ELF")
		}
		shInfo := symtab.Info
		syms, err := ef.Symbols()
		if err != nil {
			t.Fatalf("ef.Symbols: %v", err)
		}
		var sawGlobalExport bool
		var localMixSym elf.Symbol
		var sawLocalMix bool
		for i, sym := range syms {
			idx := uint32(i + 1)
			bind := elf.ST_BIND(sym.Info)
			typ := elf.ST_TYPE(sym.Info)
			if bind == elf.STB_LOCAL && idx >= shInfo {
				t.Errorf("local symbol %q at index %d >= sh_info %d", sym.Name, idx, shInfo)
			}
			if bind != elf.STB_LOCAL && idx < shInfo {
				t.Errorf("non-local symbol %q at index %d < sh_info %d", sym.Name, idx, shInfo)
			}
			if sym.Name == "EvalPacket" && bind == elf.STB_GLOBAL && typ == elf.STT_FUNC && sym.Size > 0 && idx >= shInfo {
				sawGlobalExport = true
			}
			if strings.Contains(sym.Name, "mix") && bind == elf.STB_LOCAL && typ == elf.STT_FUNC && sym.Size > 0 && idx < shInfo {
				localMixSym = sym
				sawLocalMix = true
			}
		}
		if !sawGlobalExport {
			t.Fatal("missing STB_GLOBAL STT_FUNC EvalPacket >= sh_info")
		}
		if !sawLocalMix {
			t.Fatal("missing STB_LOCAL STT_FUNC mix helper < sh_info")
		}

		btfSpec, extInfo, err := btf.LoadSpecAndExtInfosFromReader(bytes.NewReader(raw))
		if err != nil {
			t.Fatalf("btf.LoadSpecAndExtInfosFromReader: %v", err)
		}
		var fnExport *btf.Func
		if err := btfSpec.TypeByName("EvalPacket", &fnExport); err != nil || fnExport.Linkage != btf.GlobalFunc {
			t.Fatalf("BTF EvalPacket = (%+v, %v), want GlobalFunc", fnExport, err)
		}
		textFuncs, textLines, _ := extInfo.Section(".text")
		if len(textFuncs) < 2 || len(textLines) == 0 {
			t.Fatalf(".BTF.ext .text records = (funcs=%d, lines=%d), want >=2 funcs and >=1 line", len(textFuncs), len(textLines))
		}
		var fnMix *btf.Func
		for _, f := range textFuncs {
			if f.Offset.Bytes() == localMixSym.Value {
				fnMix = f.Func
				break
			}
		}
		if fnMix == nil || fnMix.Linkage != btf.StaticFunc {
			t.Fatalf("BTF func_info at .text+%d (%s) = %+v, want StaticFunc", localMixSym.Value, localMixSym.Name, fnMix)
		}

		collSpec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(raw))
		if err != nil {
			t.Fatalf("LoadCollectionSpecFromReader: %v", err)
		}
		if len(collSpec.Programs) != 0 {
			t.Fatalf("expected 0 hook programs in .text-only library, got %d", len(collSpec.Programs))
		}

		btfSec := ef.Section(".BTF")
		if btfSec == nil {
			t.Fatal("missing .BTF section in export library ELF")
		}
		btfBytes, err := btfSec.Data()
		if err != nil {
			t.Fatalf("read .BTF section: %v", err)
		}
		handle, err := btf.NewHandleFromRawBTF(btfBytes)
		if err != nil && !errors.Is(err, btf.ErrNotSupported) {
			if internal.PermissionUnavailable(err) {
				t.Fatalf("kernel BTF loading unavailable in the enabled integration job: %v", err)
			}
			t.Fatalf("kernel rejected export library .BTF via BPF_BTF_LOAD: %v", err)
		}
		if handle != nil {
			t.Cleanup(func() { _ = handle.Close() })
		}
	})
}

func TestKernel_IterNumLoops(t *testing.T) {
	internal.Subject(t, internal.SubjectControlFlow)
	t.Parallel()
	internal.RequireKernelTests(t)

	kernelBTF, err := testenv.KernelBTF()
	if err != nil {
		testenv.SkipUnavailable(t, "kernel BTF unavailable: %v", err)
	}
	if !check.HasIterNumBTF(kernelBTF, ebpf.XDP) {
		testenv.SkipUnsupported(t, "kfunc:bpf_iter_num", "kernel does not support bpf_iter_num")
	}

	srcPath := filepath.Join("testdata", "control.go")

	loadProg := func(t *testing.T, entry string) *ebpf.Program {
		t.Helper()
		raw, err := internal.CompileObject(srcPath, entry, ebpf.XDP, &internal.Options{
			License:   "GPL",
			KernelBTF: kernelBTF,
		})
		if err != nil {
			t.Fatalf("CompileObject(%s): %v", entry, err)
		}
		testenv.RecordKernelObject(t, raw, entry)
		spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(raw))
		if err != nil {
			t.Fatalf("LoadCollectionSpecFromReader(%s): %v", entry, err)
		}
		testenv.RecordCollection(t, spec)
		col, err := ebpf.NewCollectionWithOptions(spec, ebpf.CollectionOptions{
			Programs: ebpf.ProgramOptions{LogLevel: ebpf.LogLevelStats},
		})
		testenv.RecordVerifierOutcome(t, err)
		if internal.PermissionUnavailable(err) {
			t.Fatalf("kernel XDP loading unavailable in the enabled integration job: %v", err)
		}
		if err != nil {
			t.Fatalf("load %s:\n%s", entry, testenv.FormatKernelLoadError(err))
		}
		t.Cleanup(col.Close)
		prog := col.Programs[entry]
		if prog == nil {
			t.Fatalf("missing program %q in loaded collection", entry)
		}
		testenv.RecordVerifierStats(t, entry, prog)
		return prog
	}

	t.Run("sum_50k", func(t *testing.T) {
		prog := loadProg(t, "IterNumSum50K")
		action, out, err := internal.KernelProgramTest(t, prog, internal.XDPPacketWords(0, 0, 0, 0))
		if err != nil {
			t.Fatalf("BPF_PROG_TEST_RUN: %v", err)
		}
		if action != testenv.XDPPass {
			t.Fatalf("XDP action = %d, want %d (XDP_PASS)", action, testenv.XDPPass)
		}
		const want uint64 = 49_999 * 50_000 / 2
		if got := binary.LittleEndian.Uint64(out[0:8]); got != want {
			t.Fatalf("sum(0..49999) = %d, want %d", got, want)
		}
	})

	t.Run("break_and_defer", func(t *testing.T) {
		prog := loadProg(t, "IterNumBreakDefer")

		// Case 1: limit = 50_000 hits break at i == 10_000, destroys iterator, runs defer.
		action, out, err := internal.KernelProgramTest(t, prog, internal.XDPPacketWords(50_000, 0, 0, 0))
		if err != nil {
			t.Fatalf("BPF_PROG_TEST_RUN(50000): %v", err)
		}
		if action != testenv.XDPPass {
			t.Fatalf("XDP action(50000) = %d, want %d", action, testenv.XDPPass)
		}
		const wantBreak uint32 = 9_999 * 10_000 / 2
		if got := binary.LittleEndian.Uint32(out[4:8]); got != wantBreak {
			t.Fatalf("break sum = %d, want %d", got, wantBreak)
		}
		if got := binary.LittleEndian.Uint32(out[8:12]); got != 0xdeadbeef {
			t.Fatalf("defer sentinel = %#x, want 0xdeadbeef", got)
		}

		// Case 2: limit = 200 completes normally, destroys iterator, runs defer.
		action, out, err = internal.KernelProgramTest(t, prog, internal.XDPPacketWords(200, 0, 0, 0))
		if err != nil {
			t.Fatalf("BPF_PROG_TEST_RUN(200): %v", err)
		}
		if action != testenv.XDPPass {
			t.Fatalf("XDP action(200) = %d, want %d", action, testenv.XDPPass)
		}
		const wantFull uint32 = 199 * 200 / 2
		if got := binary.LittleEndian.Uint32(out[4:8]); got != wantFull {
			t.Fatalf("full sum = %d, want %d", got, wantFull)
		}
		if got := binary.LittleEndian.Uint32(out[8:12]); got != 0xdeadbeef {
			t.Fatalf("defer sentinel = %#x, want 0xdeadbeef", got)
		}
	})
}

func TestKernel_IterNumHybrid(t *testing.T) {
	internal.Subject(t, internal.SubjectControlFlow)
	t.Parallel()
	internal.RequireKernelTests(t)

	srcPath := filepath.Join("testdata", "control.go")

	loadProg := func(t *testing.T, entry string, kbtf *btf.Spec) *ebpf.Program {
		t.Helper()
		raw, err := internal.CompileObject(srcPath, entry, ebpf.XDP, &internal.Options{
			License:   "GPL",
			KernelBTF: kbtf,
		})
		if err != nil {
			t.Fatalf("CompileObject(%s): %v", entry, err)
		}
		testenv.RecordKernelObject(t, raw, entry)
		spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(raw))
		if err != nil {
			t.Fatalf("LoadCollectionSpecFromReader(%s): %v", entry, err)
		}
		testenv.RecordCollection(t, spec)
		col, err := ebpf.NewCollectionWithOptions(spec, ebpf.CollectionOptions{
			Programs: ebpf.ProgramOptions{LogLevel: ebpf.LogLevelStats},
		})
		testenv.RecordVerifierOutcome(t, err)
		if internal.PermissionUnavailable(err) {
			t.Fatalf("kernel XDP loading unavailable in the enabled integration job: %v", err)
		}
		if err != nil {
			t.Fatalf("load %s:\n%s", entry, testenv.FormatKernelLoadError(err))
		}
		t.Cleanup(col.Close)
		prog := col.Programs[entry]
		if prog == nil {
			t.Fatalf("missing program %q in loaded collection", entry)
		}
		testenv.RecordVerifierStats(t, entry, prog)
		return prog
	}

	t.Run("classic_fallback_5_15", func(t *testing.T) {
		prog := loadProg(t, "HybridClassicSmall", nil)
		action, out, err := internal.KernelProgramTest(t, prog, internal.XDPPacketWords(0, 0, 0, 0))
		if err != nil {
			t.Fatalf("BPF_PROG_TEST_RUN: %v", err)
		}
		if action != testenv.XDPPass {
			t.Fatalf("XDP action = %d, want %d", action, testenv.XDPPass)
		}
		const want uint64 = 31 * 32 / 2
		if got := binary.LittleEndian.Uint64(out[0:8]); got != want {
			t.Fatalf("sum(0..31) = %d, want %d", got, want)
		}
	})

	t.Run("iternum_6_4_plus", func(t *testing.T) {
		kernelBTF, err := testenv.KernelBTF()
		if err != nil {
			testenv.SkipUnavailable(t, "kernel BTF unavailable: %v", err)
		}
		if !check.HasIterNumBTF(kernelBTF, ebpf.XDP) {
			testenv.SkipUnsupported(t, "kfunc:bpf_iter_num", "kernel does not support bpf_iter_num")
		}

		largeProg := loadProg(t, "HybridLargeIterNum", kernelBTF)
		action, out, err := internal.KernelProgramTest(t, largeProg, internal.XDPPacketWords(0, 0, 0, 0))
		if err != nil {
			t.Fatalf("BPF_PROG_TEST_RUN(large): %v", err)
		}
		if action != testenv.XDPPass {
			t.Fatalf("XDP action(large) = %d, want %d", action, testenv.XDPPass)
		}
		const wantLarge uint64 = 49_999 * 50_000 / 2
		if got := binary.LittleEndian.Uint64(out[0:8]); got != wantLarge {
			t.Fatalf("sum(0..49999) = %d, want %d", got, wantLarge)
		}

		dynProg := loadProg(t, "HybridDynamicBreakDefer", kernelBTF)
		action, out, err = internal.KernelProgramTest(t, dynProg, internal.XDPPacketWords(40_000, 0, 0, 0))
		if err != nil {
			t.Fatalf("BPF_PROG_TEST_RUN(dynamic): %v", err)
		}
		if action != testenv.XDPPass {
			t.Fatalf("XDP action(dynamic) = %d, want %d", action, testenv.XDPPass)
		}
		const wantBreak uint32 = 7_999 * 8_000 / 2
		if got := binary.LittleEndian.Uint32(out[4:8]); got != wantBreak {
			t.Fatalf("break sum = %d, want %d", got, wantBreak)
		}
		if got := binary.LittleEndian.Uint32(out[8:12]); got != 0xcafebabe {
			t.Fatalf("defer sentinel = %#x, want 0xcafebabe", got)
		}
	})
}

func TestKernel_PortableHelperBaseline(t *testing.T) {
	internal.Subject(t, internal.SubjectControlFlow)
	t.Parallel()
	internal.RequireKernelTests(t)

	kernelBTF, err := testenv.KernelBTF()
	if err != nil {
		testenv.SkipUnavailable(t, "kernel BTF unavailable: %v", err)
	}

	ar, err := txtar.ParseFile(filepath.Join("testdata", "packages.txtar"))
	if err != nil {
		t.Fatalf("parse packages.txtar: %v", err)
	}
	var portableSrc []byte
	for _, f := range ar.Files {
		if f.Name == "portable/portable.go" {
			portableSrc = f.Data
			break
		}
	}
	if len(portableSrc) == 0 {
		t.Fatal("packages.txtar missing portable/portable.go")
	}
	absDir, err := filepath.Abs("testdata")
	if err != nil {
		t.Fatalf("abs testdata: %v", err)
	}
	dirEntries, err := os.ReadDir(absDir)
	if err != nil {
		t.Fatalf("readdir testdata: %v", err)
	}
	ov := make(map[string][]byte, len(dirEntries))
	for _, e := range dirEntries {
		if filepath.Ext(e.Name()) == ".go" {
			ov[filepath.Join(absDir, e.Name())] = []byte("package portable\n")
		}
	}
	ov[filepath.Join(absDir, "async.go")] = portableSrc

	c := internal.NewCompiler("ruraq.dev")
	pkgs, err := c.CompilePackages(absDir, []string{"."}, "", false, &internal.Options{
		License:    "GPL",
		KernelBTF:  kernelBTF,
		EnableCORE: true,
		Overlay:    ov,
	})
	if err != nil {
		t.Fatalf("CompilePackages(portable): %v", err)
	}
	if len(pkgs) != 1 || len(pkgs[0].Objects) != 1 {
		t.Fatalf("unexpected compiled object count: %d", len(pkgs))
	}
	raw := pkgs[0].Objects[0].Object
	testenv.RecordKernelObject(t, raw, "KprobeCookieAndIP")
	spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(raw))
	if err != nil {
		t.Fatalf("LoadCollectionSpecFromReader: %v", err)
	}
	testenv.RecordCollection(t, spec)
	col, err := ebpf.NewCollectionWithOptions(spec, ebpf.CollectionOptions{
		Programs: ebpf.ProgramOptions{LogLevel: ebpf.LogLevelStats},
	})
	testenv.RecordVerifierOutcome(t, err)
	if internal.PermissionUnavailable(err) {
		t.Fatalf("kernel loading unavailable: %v", err)
	}
	if err != nil {
		t.Fatalf("load Linux 5.15 baseline collection:\n%s", testenv.FormatKernelLoadError(err))
	}
	defer col.Close()
	for _, name := range []string{
		"KprobeCookieAndIP",
		"TracepointCookieAndTaskRegs",
		"PerfEventCookie",
		"CgroupNetnsCookie",
		"SockOpsNetnsAndOpt",
		"SockOptDelegate",
		"SKRedirectUnix",
		"TraceCharPrint",
	} {
		prog := col.Programs[name]
		if prog == nil {
			t.Fatalf("missing loaded program %q", name)
		}
		testenv.RecordVerifierStats(t, name, prog)
	}
}

func TestKernel_BPFLoopVprintkAndUserRingBuf(t *testing.T) {
	internal.Subject(t, internal.SubjectControlFlow)
	internal.RequireKernelTests(t)
	hostBTF, err := testenv.KernelBTF()
	if err != nil {
		testenv.SkipUnavailable(t, "kernel BTF unavailable: %v", err)
	}
	target := isa.TargetForBTF(hostBTF)
	if !target.HasBPFLoop || !target.HasUserRingBuf {
		testenv.SkipUnavailable(t, "host kernel lacks bpf_loop or USER_RINGBUF capabilities (HasBPFLoop=%v HasUserRingBuf=%v)", target.HasBPFLoop, target.HasUserRingBuf)
	}

	loadXDP := func(file, entry string) (*ebpf.Collection, *ebpf.Program) {
		t.Helper()
		elfBytes, err := testCompileObject(file, entry, ebpf.XDP, &internal.Options{
			License:   "GPL",
			EnableBTF: true,
			KernelBTF: hostBTF,
		})
		if err != nil {
			t.Fatalf("CompileObject(%s:%s): %v", file, entry, err)
		}
		spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(elfBytes))
		if err != nil {
			t.Fatalf("LoadCollectionSpecFromReader(%s): %v", entry, err)
		}
		col, err := ebpf.NewCollection(spec)
		if err != nil {
			var ve *ebpf.VerifierError
			if errors.As(err, &ve) {
				t.Fatalf("verifier rejected %s:\n%+v", entry, ve)
			}
			t.Fatalf("ebpf.NewCollection(%s): %v", entry, err)
		}
		t.Cleanup(col.Close)
		prog := col.Programs[entry]
		if prog == nil {
			t.Fatalf("missing loaded program %q", entry)
		}
		testenv.RecordVerifierStats(t, entry, prog)
		return col, prog
	}

	// 1. Live BPF_PROG_TEST_RUN of bpf_loop (500-iter bound + early break).
	_, loopProg := loadXDP("testdata/control.go", "BPFLoopLargeSum")
	pkt := make([]byte, minXDPPacketBytes)
	binary.LittleEndian.PutUint32(pkt[0:4], 200)
	binary.LittleEndian.PutUint32(pkt[4:8], 10)
	ret, out, err := loopProg.Test(pkt)
	if err != nil {
		t.Fatalf("BPFLoopLargeSum.Test: %v", err)
	}
	if ret != 2 { // XDP_PASS
		t.Fatalf("BPFLoopLargeSum ret = %d, want 2", ret)
	}
	if got := binary.LittleEndian.Uint32(out[8:12]); got != 45 {
		t.Fatalf("BPFLoopLargeSum sum(0..9) = %d, want 45", got)
	}

	// 2. Live BPF_PROG_TEST_RUN of TAITime + bpf_trace_vprintk (>3 integer args).
	_, taiProg := loadXDP("testdata/tracing.go", "TraceTAITimeAndVprintk")
	taiPkt := make([]byte, minXDPPacketBytes)
	ret, out, err = taiProg.Test(taiPkt)
	if err != nil || ret != 2 {
		t.Fatalf("TraceTAITimeAndVprintk.Test = (%d, %v), want (2, nil)", ret, err)
	}
	if got := binary.LittleEndian.Uint64(out[0:8]); got == 0 {
		t.Fatalf("TraceTAITimeAndVprintk returned 0 TAI timestamp")
	}

	// 3. Live kernel verifier check for BPF_MAP_TYPE_USER_RINGBUF + bpf_user_ringbuf_drain.
	_, urbProg := loadXDP("testdata/maps.go", "DrainUserCommands")
	urbPkt := make([]byte, minXDPPacketBytes)
	ret, out, err = urbProg.Test(urbPkt)
	if err != nil || ret != 2 {
		t.Fatalf("DrainUserCommands.Test = (%d, %v), want (2, nil)", ret, err)
	}
	if got := binary.LittleEndian.Uint32(out[0:4]); got != 0 {
		t.Fatalf("DrainUserCommands empty ring sum = %d, want 0", got)
	}
}

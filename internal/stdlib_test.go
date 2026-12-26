// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package internal_test

import (
	"bytes"
	"crypto/sha256"
	"encoding/binary"
	"errors"
	"fmt"
	"go/importer"
	"go/types"
	"math"
	"os"
	"runtime"
	"sort"
	"strings"
	"sync"
	"sync/atomic"
	"testing"

	"github.com/cilium/ebpf"

	"ruraq.dev"
	"ruraq.dev/internal"
	"ruraq.dev/internal/isa"
	"ruraq.dev/internal/loader"
	fixtures "ruraq.dev/internal/testdata"
)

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
			fn:      fixtures.StdlibAuditSlicesReverse,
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

func stdlibFixtureFile(entry string) string {
	switch {
	case strings.HasPrefix(entry, "StdlibAuditCmp"),
		strings.HasPrefix(entry, "StdlibAuditBits"),
		strings.HasPrefix(entry, "StdlibAuditMathBits"),
		entry == "StdlibAuditByteSwapPeephole":
		return "stdlib_math.go"
	case strings.HasPrefix(entry, "StdlibAuditHashFNV"),
		strings.HasPrefix(entry, "StdlibAuditSubtle"),
		entry == "StdlibAuditFips140Enabled":
		return "stdlib_crypto.go"
	case strings.HasPrefix(entry, "StdlibAuditBinary"),
		strings.HasPrefix(entry, "StdlibAuditStrconv"),
		strings.HasPrefix(entry, "StdlibAuditHex"),
		strings.HasPrefix(entry, "StdlibAuditAscii85"):
		return "stdlib_encoding.go"
	case entry == "StdlibAuditNetipOps":
		return "stdlib_netip.go"
	case strings.HasPrefix(entry, "StdlibAuditUTF8"),
		strings.HasPrefix(entry, "StdlibAuditUtf8"),
		strings.HasPrefix(entry, "StdlibAuditUnicode"):
		return "stdlib_unicode.go"
	default:
		return "stdlib_bytes.go"
	}
}

var errMissingStdlibCache = errors.New("missing precompiled stdlib cache entry")

func stdlibCuratedCacheKey(file, entry string) string {
	sum := sha256.Sum256([]byte(runtime.Version() + "\x00" + file + "\x00" + entry))
	return fmt.Sprintf("stdlib-curated-%x", sum)
}

func stdlibProbeCacheKey(path, name string, fn *types.Func) string {
	sum := sha256.Sum256([]byte(runtime.Version() + "\x00" + path + "\x00" + name + "\x00" + fn.Type().String()))
	return fmt.Sprintf("stdlib-probe-%x", sum)
}

type curatedCompileCall struct {
	done     chan struct{}
	obj      []byte
	err      error
	cacheErr error
}

var curatedCompileCache sync.Map // map[string]*curatedCompileCall

func loadCuratedStdlibFixtureELF(file, entry string) ([]byte, error, error) {
	key := stdlibCuratedCacheKey(file, entry)
	inMemKey := os.Getenv("RURAQ_ELF_CACHE_DIR") + "\x00" + key
	if existing, ok := curatedCompileCache.Load(inMemKey); ok {
		call := existing.(*curatedCompileCall)
		<-call.done
		return call.obj, call.err, call.cacheErr
	}
	call := &curatedCompileCall{done: make(chan struct{})}
	if actual, loaded := curatedCompileCache.LoadOrStore(inMemKey, call); loaded {
		existing := actual.(*curatedCompileCall)
		<-existing.done
		return existing.obj, existing.err, existing.cacheErr
	}
	defer close(call.done)

	if cachedObj, hit := internal.ReadCachedStdlibELF(key); hit {
		call.obj = cachedObj
		return call.obj, nil, nil
	}
	if cachedErr, hit := internal.ReadCachedStdlibCompileError(key); hit {
		call.err = errors.New(cachedErr)
		return nil, call.err, nil
	}
	if internal.StdlibCacheOnly() {
		call.cacheErr = fmt.Errorf("%w for curated fixture %s/%s", errMissingStdlibCache, file, entry)
		curatedCompileCache.Delete(inMemKey)
		return nil, nil, call.cacheErr
	}

	obj, err := internal.CompileTestObject("testdata/"+file, entry, ebpf.XDP, &internal.Options{License: "GPL"})
	if err != nil {
		_ = internal.WriteCachedStdlibCompileError(key, err.Error())
		call.err = err
		return nil, err, nil
	}
	_ = internal.WriteCachedStdlibELF(key, obj)
	call.obj = obj
	return obj, nil, nil
}

func runCuratedStdlibAuditFixture(t *testing.T, fixture stdlibAuditFixture, sym, mode string, kernelEnabled bool) (outcome, reason string) {
	t.Helper()
	file := stdlibFixtureFile(fixture.entry)
	obj, err, cacheErr := loadCuratedStdlibFixtureELF(file, fixture.entry)
	if cacheErr != nil {
		t.Fatalf("%v", cacheErr)
	}
	if err != nil {
		internal.RecordStdlibAuditCompiler(t, "rejected", 0)
		internal.RecordStdlibAuditError(t, "compiler.error", err.Error())
		o, r := internal.ClassifyStdlibAuditError(err)
		internal.RecordStdlibAuditSymbol(t, fixture.pkg, sym, mode, o, r)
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
		internal.RecordStdlibAuditSymbol(t, fixture.pkg, sym, mode, "compiled_only", "no_kernel")
		return "compiled_only", "no_kernel"
	}
	prog, err := internal.LoadTestXDPProgramFromELF(t, fixture.entry, obj)
	if err != nil {
		internal.RecordStdlibAuditError(t, "verifier.error", err.Error())
		if errors.Is(err, ebpf.ErrNotSupported) {
			internal.RecordStdlibAuditSymbol(t, fixture.pkg, sym, mode, "compiled_only", "kernel_unsupported")
			return "compiled_only", "kernel_unsupported"
		}
		internal.RecordStdlibAuditSymbol(t, fixture.pkg, sym, mode, "compiled_only", "verifier_rejected")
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
			internal.RecordStdlibAuditSymbol(t, fixture.pkg, sym, mode, "diverged", "other")
			t.Fatalf("BPF_PROG_RUN(%s): %v", fixture.entry, runErr)
		}
		internal.RecordStdlibAuditRun(t, "returned")
		if gotRet != wantRet || len(opts.DataOut) < len(wantOut) || !bytes.Equal(opts.DataOut[:len(wantOut)], wantOut) {
			internal.RecordGoParity(t, false)
			internal.RecordStdlibAuditSymbol(t, fixture.pkg, sym, mode, "diverged", "other")
			t.Fatalf("differential parity divergence in %s/%s (%s): ruraq=(ret=%d, out=%x), gc=(ret=%d, out=%x)",
				fixture.pkg, sym, fixture.entry, gotRet, opts.DataOut[:min(len(opts.DataOut), len(wantOut))], wantRet, wantOut)
		}
	}
	internal.RecordGoParity(t, true)
	internal.RecordStdlibAuditSymbol(t, fixture.pkg, sym, mode, "verified", "")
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
			runCuratedStdlibAuditFixture(t, fixture, sym, "ssa", true)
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
			prog := loadDiffXDP(t, "internal/testdata/"+stdlibFixtureFile(tc.entry), tc.entry)
			for _, vec := range tc.vectors {
				diffRunXDP(t, prog, tc.fn, vec)
			}
		})
	}
}

func compileSyntheticStdlibProbe(path, name string, fn *types.Func) ([]byte, error, bool, error) {
	xdpSrc, ok := internal.BuildStdlibAuditProbeWithOptions(path, fn, internal.StdlibProbeOptions{
		ProgramType: ebpf.XDP,
	})
	if !ok {
		return nil, nil, false, nil
	}

	probeKey := stdlibProbeCacheKey(path, name, fn)
	if cachedObj, hit := internal.ReadCachedStdlibELF(probeKey); hit {
		return cachedObj, nil, true, nil
	}
	if cachedErr, hit := internal.ReadCachedStdlibCompileError(probeKey); hit {
		return nil, errors.New(cachedErr), true, nil
	}
	if internal.StdlibCacheOnly() {
		return nil, nil, true, fmt.Errorf("%w for %s.%s", errMissingStdlibCache, path, name)
	}

	compileWithRetry := func(progType ebpf.ProgramType, prebuilt []byte) ([]byte, error, bool) {
		src := prebuilt
		if src == nil {
			var builtOK bool
			src, builtOK = internal.BuildStdlibAuditProbeWithOptions(path, fn, internal.StdlibProbeOptions{
				ProgramType: progType,
			})
			if !builtOK {
				return nil, nil, false
			}
		}
		obj, err := internal.CompileStdlibAuditProbeForType(src, "Probe", progType, &internal.Options{License: "GPL"})
		if err == nil {
			return obj, nil, true
		}
		if strings.Contains(strings.ToLower(err.Error()), "constant") {
			for _, zeroInts := range []bool{false, true} {
				constSrc, constOK := internal.BuildStdlibAuditProbeWithOptions(path, fn, internal.StdlibProbeOptions{
					ProgramType:   progType,
					ConstArgs:     true,
					ConstZeroInts: zeroInts,
				})
				if !constOK {
					continue
				}
				constObj, constErr := internal.CompileStdlibAuditProbeForType(constSrc, "Probe", progType, &internal.Options{License: "GPL"})
				if constErr == nil {
					return constObj, nil, true
				}
				err = constErr
				if !strings.Contains(strings.ToLower(constErr.Error()), "constant 0") {
					break
				}
			}
		}
		return nil, err, true
	}

	hookOrder := []ebpf.ProgramType{ebpf.XDP, ebpf.TracePoint, ebpf.Syscall}
	var lastErr error
	built := false
	for i, progType := range hookOrder {
		var prebuilt []byte
		if progType == ebpf.XDP {
			prebuilt = xdpSrc
		}
		obj, err, probeOK := compileWithRetry(progType, prebuilt)
		if !probeOK {
			continue
		}
		built = true
		if err == nil {
			_ = internal.WriteCachedStdlibELF(probeKey, obj)
			return obj, nil, true, nil
		}
		lastErr = err
		if i+1 < len(hookOrder) && strings.Contains(err.Error(), "is not supported by the selected eBPF target") {
			continue
		}
		break
	}
	if built && lastErr != nil {
		_ = internal.WriteCachedStdlibCompileError(probeKey, lastErr.Error())
	}
	return nil, lastErr, built, nil
}

func runSyntheticStdlibAuditProbe(t *testing.T, path, name, mode string, fn *types.Func, kernelEnabled bool) (outcome, reason string) {
	t.Helper()
	obj, err, ok, cacheErr := compileSyntheticStdlibProbe(path, name, fn)
	if cacheErr != nil {
		t.Fatalf("%v", cacheErr)
	}
	if !ok {
		internal.RecordStdlibAuditSymbol(t, path, name, mode, "untested", "probe_unsupported")
		return "untested", "probe_unsupported"
	}
	if err != nil {
		internal.RecordStdlibAuditCompiler(t, "rejected", 0)
		internal.RecordStdlibAuditError(t, "compiler.error", err.Error())
		o, r := internal.ClassifyStdlibAuditError(err)
		internal.RecordStdlibAuditSymbol(t, path, name, mode, o, r)
		return o, r
	}
	spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(obj))
	if err != nil {
		internal.RecordStdlibAuditCompiler(t, "rejected", 0)
		internal.RecordStdlibAuditError(t, "compiler.error", err.Error())
		internal.RecordStdlibAuditSymbol(t, path, name, mode, "compiler_gap", "other")
		return "compiler_gap", "other"
	}
	insns := 0
	if progSpec := spec.Programs["Probe"]; progSpec != nil {
		insns = len(progSpec.Instructions)
	}
	internal.RecordStdlibAuditCompiler(t, "compiled", insns)

	if !kernelEnabled {
		internal.RecordStdlibAuditCapability(t)
		internal.RecordStdlibAuditSymbol(t, path, name, mode, "compiled_only", "no_kernel")
		return "compiled_only", "no_kernel"
	}
	if err := internal.VerifyTestXDPObject(t, obj, "Probe"); err != nil {
		internal.RecordStdlibAuditError(t, "verifier.error", err.Error())
		if errors.Is(err, ebpf.ErrNotSupported) {
			internal.RecordStdlibAuditSymbol(t, path, name, mode, "compiled_only", "kernel_unsupported")
			return "compiled_only", "kernel_unsupported"
		}
		internal.RecordStdlibAuditSymbol(t, path, name, mode, "compiled_only", "verifier_rejected")
		return "compiled_only", "verifier_rejected"
	}
	internal.RecordStdlibAuditSymbol(t, path, name, mode, "compiled_only", "probe_only")
	return "compiled_only", "probe_only"
}

func TestStdlibAudit(t *testing.T) {
	if os.Getenv("RURAQ_STDLIB_AUDIT") != "1" {
		internal.SkipOptIn(t, "set RURAQ_STDLIB_AUDIT=1 to run the full Go stdlib audit")
	}
	kernelEnabled := os.Getenv("RURAQ_KERNEL_TESTS") == "1"

	pkgs, err := loader.ListLoadedPackages(".", []string{"std"}, []string{"purego"}, nil, "ruraq.dev")
	if err != nil {
		t.Fatalf("loader.ListLoadedPackages(std): %v", err)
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
		kernelRelease := os.Getenv("RURAQ_KERNEL_RELEASE")
		if kernelRelease == "" && kernelEnabled {
			if rel, err := internal.KernelRelease(); err == nil {
				kernelRelease = rel
			}
		}
		internal.RecordStdlibAuditSummary(t, internal.StdlibAuditSummary{
			GoVersion:     runtime.Version(),
			KernelEnabled: kernelEnabled,
			KernelRelease: kernelRelease,
			BuildCommit:   os.Getenv("RURAQ_BUILD_COMMIT"),
			CIRunID:       os.Getenv("RURAQ_CI_RUN_ID"),
			CIRunURL:      os.Getenv("RURAQ_CI_RUN_URL"),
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
				mode := internal.StdlibAuditMode(path, obj)
				defer func() {
					if r := recover(); r != nil {
						panics.Add(1)
						internal.RecordStdlibAuditSymbol(t, path, name, mode, "panic", "other")
						t.Fatalf("compiler panic auditing %s: %v", key, r)
					}
				}()

				if isCurated {
					outcome, _ := runCuratedStdlibAuditFixture(t, fixture, name, mode, kernelEnabled)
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

				if !internal.ClassifyStdlibFunc(path, fn) {
					outOfScope.Add(1)
					internal.RecordStdlibAuditSymbol(t, path, name, mode, "out_of_scope", "signature")
					return
				}
				outcome, reason := runSyntheticStdlibAuditProbe(t, path, name, mode, fn, kernelEnabled)
				switch outcome {
				case "compiled_only":
					if reason == "probe_only" {
						verified.Add(1)
					} else {
						compiledOnly.Add(1)
					}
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

func TestStdlibAuditContractDiscovery(t *testing.T) {
	t.Parallel()
	cases := []struct {
		pkg      string
		sym      string
		wantMode string
	}{
		{"log/slog", "Debug", "contract"},
		{"log/slog", "Info", "contract"},
		{"log/slog", "Warn", "contract"},
		{"log/slog", "Error", "contract"},
		{"log/slog", "LogAttrs", "contract"},
		{"time", "Now", "contract"},
		{"time", "AfterFunc", "contract"},
		{"os", "Getpid", "contract"},
		{"os", "Getuid", "contract"},
		{"os", "Getgid", "contract"},
		{"os", "IsPathSeparator", "ssa"},
		{"context", "Background", "contract"},
		{"runtime", "Callers", "contract"},
		{"math", "Float32bits", "contract"},
		{"math", "Abs", "ssa"},
		{"math/cmplx", "Conj", "ssa"},
		{"strings", "HasPrefix", "ssa"},
	}

	pkgPaths := make([]string, 0, len(cases))
	seen := make(map[string]bool, len(cases))
	for _, tc := range cases {
		if !seen[tc.pkg] {
			seen[tc.pkg] = true
			pkgPaths = append(pkgPaths, tc.pkg)
		}
	}
	imp := importer.Default()
	byPath := make(map[string]*types.Package, len(pkgPaths))
	for _, pkgPath := range pkgPaths {
		pkg, err := imp.Import(pkgPath)
		if err != nil {
			t.Fatalf("importer.Default().Import(%q): %v", pkgPath, err)
		}
		byPath[pkgPath] = pkg
	}

	for _, tc := range cases {
		t.Run(tc.pkg+"/"+tc.sym, func(t *testing.T) {
			t.Parallel()
			pkg := byPath[tc.pkg]
			if pkg == nil {
				t.Fatalf("package %s not loaded", tc.pkg)
			}
			obj := pkg.Scope().Lookup(tc.sym)
			fn, ok := obj.(*types.Func)
			if !ok {
				t.Fatalf("%s.%s is not *types.Func", tc.pkg, tc.sym)
			}
			if got := internal.StdlibAuditMode(tc.pkg, obj); got != tc.wantMode {
				t.Errorf("StdlibAuditMode(%s.%s) = %q, want %q", tc.pkg, tc.sym, got, tc.wantMode)
			}
			if !internal.ClassifyStdlibFunc(tc.pkg, fn) {
				t.Fatalf("ClassifyStdlibFunc(%s.%s) = false, want true", tc.pkg, tc.sym)
			}
			compiledObj, compileErr, built, cacheErr := compileSyntheticStdlibProbe(tc.pkg, tc.sym, fn)
			if cacheErr != nil {
				t.Fatalf("compileSyntheticStdlibProbe(%s.%s): %v", tc.pkg, tc.sym, cacheErr)
			}
			if !built {
				t.Fatalf("compileSyntheticStdlibProbe(%s.%s): probe not built", tc.pkg, tc.sym)
			}
			if compileErr != nil {
				t.Fatalf("compileSyntheticStdlibProbe(%s.%s) failed: %v", tc.pkg, tc.sym, compileErr)
			}
			if len(compiledObj) == 0 {
				t.Fatalf("compileSyntheticStdlibProbe(%s.%s) produced empty ELF", tc.pkg, tc.sym)
			}
		})
	}
}

type diffOracleCase struct {
	name    string
	entry   string
	pktSize int
	fn      func(*ruraq.XDP) ruraq.Verdict
	usesMap bool
}

var (
	diffOracleCases = []diffOracleCase{
		{name: "int32_arith_bitwise", entry: "OracleInt32ArithBitwise", pktSize: 28, fn: fixtures.OracleInt32ArithBitwise},
		{name: "int64_arith_bitwise", entry: "OracleInt64ArithBitwise", pktSize: 48, fn: fixtures.OracleInt64ArithBitwise},
		{name: "float32_ieee754", entry: "OracleFloat32Ops", pktSize: 24, fn: fixtures.OracleFloat32Ops},
		{name: "float64_ieee754", entry: "OracleFloat64Ops", pktSize: 48, fn: fixtures.OracleFloat64Ops},
		{name: "complex64_128", entry: "OracleComplexOps", pktSize: 64, fn: oracleComplexOpsNoFMA},
		{name: "xdp_packet_mutate", entry: "OracleXDPPacketMutate", pktSize: 32, fn: fixtures.OracleXDPPacketMutate},
		{name: "strings_and_slices", entry: "OracleStringsAndSlices", pktSize: 32, fn: fixtures.OracleStringsAndSlices},
		{name: "structs", entry: "OracleStructs", pktSize: 24, fn: fixtures.OracleStructs},
		{name: "simulated_bpf_maps", entry: "OracleSimulatedBPFMaps", pktSize: 32, fn: fixtures.OracleSimulatedBPFMaps, usesMap: true},
		{name: "iter_seq_early_break", entry: "OracleIterSeqEarlyBreak", pktSize: 32, fn: fixtures.OracleIterSeqEarlyBreak},
		{name: "defer_bounded_loop", entry: "OracleDeferBoundedLoop", pktSize: 24, fn: fixtures.OracleDeferBoundedLoop},
		{name: "defer_named_return", entry: "OracleDeferNamedReturn", pktSize: 24, fn: fixtures.OracleDeferNamedReturn},
	}

	diffOracleELFCache sync.Map // map[string]*oracleCompileEntry
	diffOracleMapsMu   sync.Mutex
)

type oracleCompileEntry struct {
	done chan struct{}
	obj  []byte
	err  error
}

func compileOracleELF(t testing.TB, entry string) []byte {
	t.Helper()
	if existing, ok := diffOracleELFCache.Load(entry); ok {
		ce := existing.(*oracleCompileEntry)
		<-ce.done
		if ce.err != nil {
			t.Fatalf("CompileTestObject(testdata/oracle.go, %s): %v", entry, ce.err)
		}
		return ce.obj
	}
	ce := &oracleCompileEntry{done: make(chan struct{})}
	if actual, loaded := diffOracleELFCache.LoadOrStore(entry, ce); loaded {
		existing := actual.(*oracleCompileEntry)
		<-existing.done
		if existing.err != nil {
			t.Fatalf("CompileTestObject(testdata/oracle.go, %s): %v", entry, existing.err)
		}
		return existing.obj
	}
	ce.obj, ce.err = internal.CompileTestObject("testdata/oracle.go", entry, ebpf.XDP, &internal.Options{License: "GPL"})
	close(ce.done)
	if ce.err != nil {
		t.Fatalf("CompileTestObject(testdata/oracle.go, %s): %v", entry, ce.err)
	}
	return ce.obj
}

func canonicalizeOracleNaN(entry string, b []byte) []byte {
	out := bytes.Clone(b)
	switch entry {
	case "OracleFloat32Ops":
		for off := 0; off < 20 && off+4 <= len(out); off += 4 {
			if math.IsNaN(float64(math.Float32frombits(binary.LittleEndian.Uint32(out[off : off+4])))) {
				binary.LittleEndian.PutUint32(out[off:off+4], 0x7fc00000)
			}
		}
	case "OracleFloat64Ops":
		for off := 0; off < 40 && off+8 <= len(out); off += 8 {
			if math.IsNaN(math.Float64frombits(binary.LittleEndian.Uint64(out[off : off+8]))) {
				binary.LittleEndian.PutUint64(out[off:off+8], 0x7ff8000000000000)
			}
		}
	case "OracleComplexOps":
		for off := 0; off < 16 && off+4 <= len(out); off += 4 {
			if math.IsNaN(float64(math.Float32frombits(binary.LittleEndian.Uint32(out[off : off+4])))) {
				binary.LittleEndian.PutUint32(out[off:off+4], 0x7fc00000)
			}
		}
		for off := 16; off < 48 && off+8 <= len(out); off += 8 {
			if math.IsNaN(math.Float64frombits(binary.LittleEndian.Uint64(out[off : off+8]))) {
				binary.LittleEndian.PutUint64(out[off:off+8], 0x7ff8000000000000)
			}
		}
	}
	return out
}

// oracleComplexOpsNoFMA computes the non-FMA IEEE-754 reference for
// fixtures.OracleComplexOps using explicit float32/float64 conversions per Go
// Spec to prevent host-CPU FMA contraction on c1*c2 and z1*z2.
func oracleComplexOpsNoFMA(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 64 {
		return ruraq.Drop
	}
	ar := math.Float32frombits(binary.LittleEndian.Uint32(pkt[0:4]))
	ai := math.Float32frombits(binary.LittleEndian.Uint32(pkt[4:8]))
	br := math.Float32frombits(binary.LittleEndian.Uint32(pkt[8:12]))
	bi := math.Float32frombits(binary.LittleEndian.Uint32(pkt[12:16]))
	zr1 := math.Float64frombits(binary.LittleEndian.Uint64(pkt[16:24]))
	zi1 := math.Float64frombits(binary.LittleEndian.Uint64(pkt[24:32]))
	zr2 := math.Float64frombits(binary.LittleEndian.Uint64(pkt[32:40]))
	zi2 := math.Float64frombits(binary.LittleEndian.Uint64(pkt[40:48]))

	binary.LittleEndian.PutUint32(pkt[0:4], math.Float32bits(ar+br))
	binary.LittleEndian.PutUint32(pkt[4:8], math.Float32bits(ai+bi))
	binary.LittleEndian.PutUint32(pkt[8:12], math.Float32bits(float32(ar*br)-float32(ai*bi)))
	binary.LittleEndian.PutUint32(pkt[12:16], math.Float32bits(float32(ar*bi)+float32(ai*br)))
	binary.LittleEndian.PutUint64(pkt[16:24], math.Float64bits(zr1-zr2))
	binary.LittleEndian.PutUint64(pkt[24:32], math.Float64bits(zi1-zi2))
	binary.LittleEndian.PutUint64(pkt[32:40], math.Float64bits(float64(zr1*zr2)-float64(zi1*zi2)))
	binary.LittleEndian.PutUint64(pkt[40:48], math.Float64bits(float64(zr1*zi2)+float64(zi1*zr2)))
	return ruraq.Pass
}

func runDiffOracleVector(t testing.TB, tc diffOracleCase, obj, vec []byte, vmMaps map[string]*isa.VMMap) {
	t.Helper()
	gcBuf := bytes.Clone(vec)
	var x ruraq.XDP
	x.Data = gcBuf
	wantRet := uint64(xdpVerdictABI(tc.fn(&x)))
	wantOut := canonicalizeOracleNaN(tc.entry, x.Data)

	vmBuf := bytes.Clone(vec)
	vmCtx := &isa.VMContext{
		Data:     vmBuf,
		Maps:     vmMaps,
		MaxSteps: 500000,
	}
	gotRet, err := isa.InterpretObject(obj, tc.entry, vmCtx)
	if err != nil {
		t.Fatalf("InterpretObject(%s) on input %x: %v", tc.entry, vec, err)
	}
	gotOut := canonicalizeOracleNaN(tc.entry, vmBuf)
	if gotRet != wantRet || !bytes.Equal(gotOut, wantOut) {
		t.Fatalf("differential divergence in %s:\n  input: %x\n  vm:    ret=%d out=%x\n  gc:    ret=%d out=%x",
			tc.entry, vec, gotRet, gotOut, wantRet, wantOut)
	}
}

func TestDifferentialGoSpecOracle(t *testing.T) {
	makePkt := func(n int, fill func([]byte)) []byte {
		b := make([]byte, n)
		fill(b)
		return b
	}

	vectors := map[string][][]byte{
		"OracleInt32ArithBitwise": {
			makePkt(28, func(b []byte) {
				binary.LittleEndian.PutUint32(b[0:4], 0)
				binary.LittleEndian.PutUint32(b[4:8], 0)
				b[8] = 0
			}),
			makePkt(28, func(b []byte) {
				binary.LittleEndian.PutUint32(b[0:4], 0xdeadbeef)
				binary.LittleEndian.PutUint32(b[4:8], 0x12345679)
				b[8] = 7
			}),
			makePkt(28, func(b []byte) {
				binary.LittleEndian.PutUint32(b[0:4], 0x80000000)
				binary.LittleEndian.PutUint32(b[4:8], 0xffffffff)
				b[8] = 31
			}),
			makePkt(28, func(b []byte) {
				binary.LittleEndian.PutUint32(b[0:4], 0xfffffff0)
				binary.LittleEndian.PutUint32(b[4:8], 3)
				b[8] = 13
			}),
		},
		"OracleInt64ArithBitwise": {
			makePkt(48, func(b []byte) {
				binary.LittleEndian.PutUint64(b[0:8], 0)
				binary.LittleEndian.PutUint64(b[8:16], 0)
				b[16] = 0
			}),
			makePkt(48, func(b []byte) {
				binary.LittleEndian.PutUint64(b[0:8], 0xfedcba9876543210)
				binary.LittleEndian.PutUint64(b[8:16], 0x0123456789abcdef)
				b[16] = 19
			}),
			makePkt(48, func(b []byte) {
				binary.LittleEndian.PutUint64(b[0:8], 1<<63)
				binary.LittleEndian.PutUint64(b[8:16], 7)
				b[16] = 63
			}),
		},
		"OracleFloat32Ops": {
			makePkt(24, func(b []byte) {
				binary.LittleEndian.PutUint32(b[0:4], math.Float32bits(1.5))
				binary.LittleEndian.PutUint32(b[4:8], math.Float32bits(-2.25))
			}),
			makePkt(24, func(b []byte) {
				binary.LittleEndian.PutUint32(b[0:4], math.Float32bits(0.0))
				binary.LittleEndian.PutUint32(b[4:8], math.Float32bits(float32(math.Copysign(0, -1))))
			}),
			makePkt(24, func(b []byte) {
				binary.LittleEndian.PutUint32(b[0:4], math.Float32bits(math.MaxFloat32))
				binary.LittleEndian.PutUint32(b[4:8], math.Float32bits(0.5))
			}),
			makePkt(24, func(b []byte) {
				binary.LittleEndian.PutUint32(b[0:4], math.Float32bits(float32(math.Inf(1))))
				binary.LittleEndian.PutUint32(b[4:8], math.Float32bits(3.0))
			}),
		},
		"OracleFloat64Ops": {
			makePkt(48, func(b []byte) {
				binary.LittleEndian.PutUint64(b[0:8], math.Float64bits(3.141592653589793))
				binary.LittleEndian.PutUint64(b[8:16], math.Float64bits(-2.718281828459045))
			}),
			makePkt(48, func(b []byte) {
				binary.LittleEndian.PutUint64(b[0:8], math.Float64bits(0.0))
				binary.LittleEndian.PutUint64(b[8:16], math.Float64bits(math.Copysign(0, -1)))
			}),
			makePkt(48, func(b []byte) {
				binary.LittleEndian.PutUint64(b[0:8], math.Float64bits(math.SmallestNonzeroFloat64))
				binary.LittleEndian.PutUint64(b[8:16], math.Float64bits(2.0))
			}),
		},
		"OracleComplexOps": {
			makePkt(64, func(b []byte) {
				binary.LittleEndian.PutUint32(b[0:4], math.Float32bits(1.5))
				binary.LittleEndian.PutUint32(b[4:8], math.Float32bits(-2.0))
				binary.LittleEndian.PutUint32(b[8:12], math.Float32bits(3.25))
				binary.LittleEndian.PutUint32(b[12:16], math.Float32bits(4.5))
				binary.LittleEndian.PutUint64(b[16:24], math.Float64bits(1.25))
				binary.LittleEndian.PutUint64(b[24:32], math.Float64bits(-0.5))
				binary.LittleEndian.PutUint64(b[32:40], math.Float64bits(-3.75))
				binary.LittleEndian.PutUint64(b[40:48], math.Float64bits(2.5))
			}),
		},
		"OracleXDPPacketMutate": {
			makePkt(32, func(b []byte) {
				for i := range b {
					b[i] = byte(i * 11)
				}
				b[14] = 0x01
			}),
			makePkt(32, func(b []byte) {
				for i := range b {
					b[i] = byte(0xff - i*7)
				}
				b[14] = 0x85
			}),
		},
		"OracleStringsAndSlices": {
			makePkt(32, func(b []byte) { copy(b, "GET /index.html ") }),
			makePkt(32, func(b []byte) { copy(b, "POST/api/v1/test") }),
			makePkt(32, func(b []byte) { copy(b, "HTTP/1.1 200 OK!") }),
			makePkt(32, func(b []byte) { copy(b, "PING0123456789ab") }),
		},
		"OracleStructs": {
			makePkt(24, func(b []byte) {
				binary.LittleEndian.PutUint16(b[0:2], 0x0800)
				b[2] = 0x33
				b[3] = 0x01
				binary.LittleEndian.PutUint32(b[4:8], 42)
				binary.LittleEndian.PutUint64(b[8:16], 0x1122334455667788)
				binary.LittleEndian.PutUint32(b[16:20], 0xaabbccdd)
				binary.LittleEndian.PutUint32(b[20:24], 99)
			}),
		},
		"OracleIterSeqEarlyBreak": {
			makePkt(32, func(b []byte) {
				binary.LittleEndian.PutUint32(b[0:4], 10)
				binary.LittleEndian.PutUint32(b[4:8], 7)
				binary.LittleEndian.PutUint32(b[8:12], 50)
				binary.LittleEndian.PutUint32(b[12:16], 3)
			}),
			makePkt(32, func(b []byte) {
				binary.LittleEndian.PutUint32(b[0:4], 100)
				binary.LittleEndian.PutUint32(b[4:8], 13)
				binary.LittleEndian.PutUint32(b[8:12], 100000)
				binary.LittleEndian.PutUint32(b[12:16], 0)
			}),
			makePkt(32, func(b []byte) {
				binary.LittleEndian.PutUint32(b[0:4], 5)
				binary.LittleEndian.PutUint32(b[4:8], 19)
				binary.LittleEndian.PutUint32(b[8:12], 1)
				binary.LittleEndian.PutUint32(b[12:16], 7)
			}),
		},
		"OracleDeferBoundedLoop": {
			makePkt(24, func(b []byte) {
				binary.LittleEndian.PutUint32(b[0:4], 17)
				binary.LittleEndian.PutUint32(b[4:8], 5)
				binary.LittleEndian.PutUint32(b[8:12], 4)
			}),
			makePkt(24, func(b []byte) {
				binary.LittleEndian.PutUint32(b[0:4], 0x1234)
				binary.LittleEndian.PutUint32(b[4:8], 11)
				binary.LittleEndian.PutUint32(b[8:12], 0)
			}),
			makePkt(24, func(b []byte) {
				binary.LittleEndian.PutUint32(b[0:4], 99)
				binary.LittleEndian.PutUint32(b[4:8], 3)
				binary.LittleEndian.PutUint32(b[8:12], 7)
			}),
		},
		"OracleDeferNamedReturn": {
			makePkt(24, func(b []byte) {
				binary.LittleEndian.PutUint32(b[0:4], 13)
				binary.LittleEndian.PutUint32(b[4:8], 29)
				binary.LittleEndian.PutUint32(b[8:12], 0)
			}),
			makePkt(24, func(b []byte) {
				binary.LittleEndian.PutUint32(b[0:4], 42)
				binary.LittleEndian.PutUint32(b[4:8], 7)
				binary.LittleEndian.PutUint32(b[8:12], 1)
			}),
			makePkt(24, func(b []byte) {
				binary.LittleEndian.PutUint32(b[0:4], 0xdeadbeef)
				binary.LittleEndian.PutUint32(b[4:8], 0x10203040)
				binary.LittleEndian.PutUint32(b[8:12], 3)
			}),
		},
	}

	for _, tc := range diffOracleCases {
		t.Run(tc.name, func(t *testing.T) {
			obj := compileOracleELF(t, tc.entry)
			if tc.usesMap {
				diffOracleMapsMu.Lock()
				defer diffOracleMapsMu.Unlock()
				fixtures.OracleArray = [8]uint64{}
				fixtures.OracleHash = make(map[uint32]uint64, 16)
				vmMaps := map[string]*isa.VMMap{}

				// Step 1: cold insert on key=7, idx=3, delta=100.
				v1 := makePkt(32, func(b []byte) {
					binary.LittleEndian.PutUint32(b[0:4], 7)
					binary.LittleEndian.PutUint32(b[4:8], 3)
					binary.LittleEndian.PutUint64(b[8:16], 100)
				})
				runDiffOracleVector(t, tc, obj, v1, vmMaps)

				// Step 2: warm update on same key=7, idx=3, delta=250.
				v2 := makePkt(32, func(b []byte) {
					binary.LittleEndian.PutUint32(b[0:4], 7)
					binary.LittleEndian.PutUint32(b[4:8], 3)
					binary.LittleEndian.PutUint64(b[8:16], 250)
				})
				runDiffOracleVector(t, tc, obj, v2, vmMaps)

				// Step 3: second key=42, idx=5, delta=999.
				v3 := makePkt(32, func(b []byte) {
					binary.LittleEndian.PutUint32(b[0:4], 42)
					binary.LittleEndian.PutUint32(b[4:8], 5)
					binary.LittleEndian.PutUint64(b[8:16], 999)
				})
				runDiffOracleVector(t, tc, obj, v3, vmMaps)
				return
			}
			for _, vec := range vectors[tc.entry] {
				runDiffOracleVector(t, tc, obj, vec, nil)
			}
		})
	}
}

func FuzzDifferentialGoSpec(f *testing.F) {
	f.Add(uint8(0), []byte{1, 2, 3, 4, 5, 6, 7, 8, 9})
	f.Add(uint8(1), []byte{0xff, 0xff, 0xff, 0x7f, 0, 0, 0, 0x80, 0x03, 0, 0, 0, 0, 0, 0, 0, 17})
	f.Add(uint8(2), []byte{0, 0, 0xc0, 0x3f, 0, 0, 0x10, 0xc0})
	f.Add(uint8(3), []byte{0x18, 0x2d, 0x44, 0x54, 0xfb, 0x21, 0x09, 0x40, 0, 0, 0, 0, 0, 0, 0xf0, 0x3f})
	f.Add(uint8(4), []byte{0, 0, 0x80, 0x3f, 0, 0, 0, 0xc0, 0, 0, 0x40, 0x40, 0, 0, 0x80, 0xbf})
	f.Add(uint8(5), []byte("0123456789abcdef0123456789abcdef"))
	f.Add(uint8(6), []byte("GET /hello/world0123456789abcdef"))
	f.Add(uint8(7), []byte{0x00, 0x08, 0x0f, 0x01, 0x2a, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16})
	f.Add(uint8(8), []byte{7, 0, 0, 0, 3, 0, 0, 0, 100, 0, 0, 0, 0, 0, 0, 0})

	f.Fuzz(func(t *testing.T, sel uint8, raw []byte) {
		idx := int(sel) % len(diffOracleCases)
		tc := diffOracleCases[idx]
		obj := compileOracleELF(t, tc.entry)
		pkt := make([]byte, tc.pktSize)
		copy(pkt, raw)

		// Normalize non-canonical NaN payloads in float/complex fuzz inputs so
		// IEEE-754 quiet NaN payload differences between host CPU and softfloat
		// do not cause spurious mismatches; all finite, zero, subnormal, Inf,
		// and canonical NaN values are compared bit-for-bit.
		switch tc.entry {
		case "OracleFloat32Ops":
			for off := 0; off < 8; off += 4 {
				u := binary.LittleEndian.Uint32(pkt[off : off+4])
				if math.IsNaN(float64(math.Float32frombits(u))) {
					binary.LittleEndian.PutUint32(pkt[off:off+4], 0x7fc00000)
				}
			}
		case "OracleFloat64Ops":
			for off := 0; off < 16; off += 8 {
				u := binary.LittleEndian.Uint64(pkt[off : off+8])
				if math.IsNaN(math.Float64frombits(u)) {
					binary.LittleEndian.PutUint64(pkt[off:off+8], 0x7ff8000000000000)
				}
			}
		case "OracleComplexOps":
			for off := 0; off < 16; off += 4 {
				u := binary.LittleEndian.Uint32(pkt[off : off+4])
				if math.IsNaN(float64(math.Float32frombits(u))) {
					binary.LittleEndian.PutUint32(pkt[off:off+4], 0x7fc00000)
				}
			}
			for off := 16; off < 48; off += 8 {
				u := binary.LittleEndian.Uint64(pkt[off : off+8])
				if math.IsNaN(math.Float64frombits(u)) {
					binary.LittleEndian.PutUint64(pkt[off:off+8], 0x7ff8000000000000)
				}
			}
		}

		if tc.usesMap {
			diffOracleMapsMu.Lock()
			defer diffOracleMapsMu.Unlock()
			fixtures.OracleArray = [8]uint64{}
			fixtures.OracleHash = make(map[uint32]uint64, 16)
			vmMaps := map[string]*isa.VMMap{}
			runDiffOracleVector(t, tc, obj, pkt, vmMaps)
			return
		}
		runDiffOracleVector(t, tc, obj, pkt, nil)
	})
}

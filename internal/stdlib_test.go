// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package internal_test

import (
	"bytes"
	"crypto/sha256"
	"encoding/binary"
	"encoding/json"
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
	"testing"

	"github.com/cilium/ebpf"
	"golang.org/x/tools/go/packages"

	"ruraq.dev"
	"ruraq.dev/internal"
	"ruraq.dev/internal/diag"
	"ruraq.dev/internal/isa"
	"ruraq.dev/internal/loader"
	fixtures "ruraq.dev/internal/testdata"
	"ruraq.dev/internal/testenv"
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

func stdlibFixtureFile(_ string) string {
	return "stdlib.go"
}

var errMissingStdlibCache = errors.New("missing precompiled stdlib cache entry")

func stdlibCuratedCacheKey(file, entry string) string {
	sum := sha256.Sum256([]byte(runtime.Version() + "\x00" + file + "\x00" + entry))
	return fmt.Sprintf("stdlib-curated-%x", sum)
}

func stdlibProbeCacheKey(path, name string, fn *types.Func, src []byte) string {
	sum := sha256.Sum256([]byte(runtime.Version() + "\x00" + path + "\x00" + name + "\x00" + fn.Type().String() + "\x00" + string(src)))
	return fmt.Sprintf("stdlib-probe-%x", sum)
}

// A rendered error loses the diagnostic code and includes unrelated call
// sites. Preserve the two inputs to ClassifyStdlibAuditError alongside the
// full text that is displayed in the audit.
type cachedStdlibError struct {
	Text    string
	Code    string
	Message string
}

func (e *cachedStdlibError) Error() string { return e.Text }

func (e *cachedStdlibError) Unwrap() error {
	if e.Code == "" && e.Message == "" {
		return nil
	}
	return &diag.Error{Code: e.Code, Message: e.Message}
}

func writeStdlibCompileError(key string, err error) error {
	cached := cachedStdlibError{Text: err.Error()}
	var d *diag.Error
	if errors.As(err, &d) {
		cached.Code, cached.Message = d.Code, d.Message
	}
	data, marshalErr := json.Marshal(cached)
	if marshalErr != nil {
		return marshalErr
	}
	return testenv.WriteCachedCompileError(key, string(data))
}

func readStdlibCompileError(key string) (error, bool) {
	data, ok := testenv.ReadCachedCompileError(key)
	var cached cachedStdlibError
	if !ok || json.Unmarshal([]byte(data), &cached) != nil || cached.Text == "" {
		return nil, false
	}
	return &cached, true
}

func TestStdlibAuditCachedDiagnostic(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectStdlibAudit)
	t.Setenv(testenv.KernelELFCacheEnv, t.TempDir())
	const key = "diagnostic"
	if err := testenv.WriteCachedCompileError(key, "legacy error text"); err != nil {
		t.Fatal(err)
	}
	if _, hit := readStdlibCompileError(key); hit {
		t.Fatal("unstructured error reused as a diagnostic")
	}
	for _, err := range []error{
		&diag.Error{Code: "runtime-semantics", Message: "defer requires a statically ordered normal-return path"},
		fmt.Errorf("slice call: %w", &diag.Error{Code: "safety-unproven", Message: "write through a non-local pointer"}),
		errors.New("cannot prove loop termination"),
	} {
		if writeErr := writeStdlibCompileError(key, err); writeErr != nil {
			t.Fatal(writeErr)
		}
		cached, hit := readStdlibCompileError(key)
		if !hit || cached.Error() != err.Error() {
			t.Fatalf("cached diagnostic = %v, want %v", cached, err)
		}
		got, reason := internal.ClassifyStdlibAuditError(cached)
		if want, wantReason := internal.ClassifyStdlibAuditError(err); got != want || reason != wantReason {
			t.Errorf("cached %v = %s/%s, want %s/%s", err, got, reason, want, wantReason)
		}
	}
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

	if cachedObj, hit := testenv.ReadCachedELF(key); hit {
		call.obj = cachedObj
		return call.obj, nil, nil
	}
	if cachedErr, hit := readStdlibCompileError(key); hit {
		call.err = cachedErr
		return nil, call.err, nil
	}
	if testenv.StdlibCacheOnly() {
		call.cacheErr = fmt.Errorf("%w for curated fixture %s/%s", errMissingStdlibCache, file, entry)
		curatedCompileCache.Delete(inMemKey)
		return nil, nil, call.cacheErr
	}

	obj, err := internal.CompileTestObject("testdata/"+file, entry, ebpf.XDP, &internal.Options{License: "GPL"})
	if err != nil {
		_ = writeStdlibCompileError(key, err)
		call.err = err
		return nil, err, nil
	}
	_ = testenv.WriteCachedELF(key, obj)
	call.obj = obj
	return obj, nil, nil
}

func runCuratedStdlibAuditFixture(t *testing.T, fixture stdlibAuditFixture, sym string, kernelEnabled bool) (outcome, reason string) {
	t.Helper()
	if len(fixture.vectors) == 0 {
		t.Fatalf("curated stdlib fixture %s has no parity vectors", fixture.entry)
	}
	file := stdlibFixtureFile(fixture.entry)
	obj, err, cacheErr := loadCuratedStdlibFixtureELF(file, fixture.entry)
	if cacheErr != nil {
		t.Fatalf("%v", cacheErr)
	}
	if err != nil {
		internal.RecordStdlibAuditCompiler(t, "rejected", 0)
		internal.RecordStdlibAuditError(t, "compiler.error", err.Error())
		if !fixture.compilerGap {
			t.Errorf("curated stdlib fixture %s/%s (%s) failed to compile: %v", fixture.pkg, sym, fixture.entry, err)
		}
		return internal.ClassifyStdlibAuditError(err)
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

	// Always verify gc == isa.VM on host and kernel runs.
	gcRets := make([]uint32, len(fixture.vectors))
	gcOuts := make([][]byte, len(fixture.vectors))
	for i, vec := range fixture.vectors {
		gcBuf := bytes.Clone(vec)
		var x ruraq.XDP
		x.Data = gcBuf
		gcRets[i] = xdpVerdictABI(fixture.fn(&x))
		gcOuts[i] = x.Data

		vmBuf := bytes.Clone(vec)
		vmCtx := &isa.VMContext{Data: vmBuf, MaxSteps: 500000}
		vmRet, vmErr := isa.InterpretObject(obj, fixture.entry, vmCtx)
		if vmErr != nil {
			testenv.RecordGoParity(t, false)
			t.Errorf("isa.InterpretObject(%s): %v", fixture.entry, vmErr)
			return "diverged", "other"
		}
		if uint32(vmRet) != gcRets[i] || len(vmCtx.Data) < len(gcOuts[i]) || !bytes.Equal(vmCtx.Data[:len(gcOuts[i])], gcOuts[i]) {
			testenv.RecordGoParity(t, false)
			t.Errorf("gc != isa.VM divergence in %s/%s (%s): vm=(ret=%d, out=%x), gc=(ret=%d, out=%x)",
				fixture.pkg, sym, fixture.entry, vmRet, vmCtx.Data[:min(len(vmCtx.Data), len(gcOuts[i]))], gcRets[i], gcOuts[i])
			return "diverged", "other"
		}
	}

	if !kernelEnabled {
		testenv.RecordGoParity(t, true)
		internal.RecordStdlibAuditCapability(t)
		return "compiled_only", "no_kernel"
	}
	collection, err := testenv.LoadCollectionFromELF(t, fixture.entry, obj, ebpf.ProgramOptions{})
	if err != nil {
		internal.RecordStdlibAuditError(t, "verifier.error", err.Error())
		if errors.Is(err, ebpf.ErrNotSupported) {
			return "compiled_only", "kernel_unsupported"
		}
		t.Errorf("curated stdlib fixture %s/%s (%s) rejected by kernel verifier: %v", fixture.pkg, sym, fixture.entry, err)
		return "compiled_only", "verifier_rejected"
	}
	prog := collection.Programs[fixture.entry]
	if prog == nil {
		t.Fatalf("compiled collection missing XDP program %q", fixture.entry)
	}

	for i, vec := range fixture.vectors {
		wantRet := gcRets[i]
		wantOut := gcOuts[i]

		bpfOut := make([]byte, max(len(vec), len(wantOut)))
		opts := &ebpf.RunOptions{
			Data:    bytes.Clone(vec),
			DataOut: bpfOut,
		}
		gotRet, runErr := testenv.ProgramRun(t, prog, opts)
		if runErr != nil {
			internal.RecordStdlibAuditRun(t, "error")
			t.Errorf("BPF_PROG_RUN(%s): %v", fixture.entry, runErr)
			return "diverged", "other"
		}
		internal.RecordStdlibAuditRun(t, "returned")
		if gotRet != wantRet || len(opts.DataOut) < len(wantOut) || !bytes.Equal(opts.DataOut[:len(wantOut)], wantOut) {
			testenv.RecordGoParity(t, false)
			t.Errorf("differential parity divergence in %s/%s (%s): ruraq=(ret=%d, out=%x), gc=(ret=%d, out=%x)",
				fixture.pkg, sym, fixture.entry, gotRet, opts.DataOut[:min(len(opts.DataOut), len(wantOut))], wantRet, wantOut)
			return "diverged", "other"
		}
	}
	testenv.RecordGoParity(t, true)
	return "verified", ""
}

func TestStdlibAuditParity(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectStdlibAudit)
	t.Parallel()
	kernelEnabled := testenv.KernelEnabled()

	for _, fixture := range curatedStdlibAuditFixtures() {
		if fixture.compilerGap {
			continue
		}
		sym := strings.Join(fixture.symbols, ",")
		t.Run(fixture.pkg+"/"+sym, func(t *testing.T) {
			t.Parallel()
			outcome, reason := runCuratedStdlibAuditFixture(t, fixture, sym, kernelEnabled)
			testenv.RecordStdlibAuditSymbol(t, fixture.pkg, sym, "ssa", outcome, reason)
		})
	}
}

func TestRodataTables(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectStdlibAudit)
	t.Parallel()

	wordPacket := func(words ...uint32) []byte {
		buf := make([]byte, max(24, len(words)*4))
		for i, w := range words {
			binary.LittleEndian.PutUint32(buf[i*4:i*4+4], w)
		}
		return buf
	}

	runCases(t, []testCase{
		{
			name:    "RodataHex16FastAndGeneral",
			subject: testenv.SubjectStdlibAudit,
			source:  "testdata/" + stdlibFixtureFile("RodataHex16FastAndGeneral"),
			entry:   "RodataHex16FastAndGeneral",
			fn:      fixtures.RodataHex16FastAndGeneral,
			inputs: []any{
				wordPacket(0x00, 0),
				wordPacket(0x0f, 15),
				wordPacket(0xab, uint32(0xffffffff)), // -1 OOB
				wordPacket(0x12, 16),                 // >= len OOB
			},
		},
		{
			name:    "RodataNonPow2SignedIndex",
			subject: testenv.SubjectStdlibAudit,
			source:  "testdata/" + stdlibFixtureFile("RodataNonPow2SignedIndex"),
			entry:   "RodataNonPow2SignedIndex",
			fn:      fixtures.RodataNonPow2SignedIndex,
			inputs: []any{
				wordPacket(uint32(0xffffffff)), // -1
				wordPacket(0),                  // lower bound
				wordPacket(199),                // upper bound
				wordPacket(200),                // OOB
			},
		},
		{
			name:    "RodataUint32AndSignedArrays",
			subject: testenv.SubjectStdlibAudit,
			source:  "testdata/" + stdlibFixtureFile("RodataUint32AndSignedArrays"),
			entry:   "RodataUint32AndSignedArrays",
			fn:      fixtures.RodataUint32AndSignedArrays,
			inputs: []any{
				[]byte{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0},
				[]byte{1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0},
				[]byte{15, 31, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0},
				[]byte{255, 63, 31, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0},
			},
		},
		{
			name:    "RodataUint64Array",
			subject: testenv.SubjectStdlibAudit,
			source:  "testdata/" + stdlibFixtureFile("RodataUint64Array"),
			entry:   "RodataUint64Array",
			fn:      fixtures.RodataUint64Array,
			inputs: []any{
				wordPacket(0),
				wordPacket(1),
				wordPacket(7),
				wordPacket(15),
			},
		},
		{
			name:    "RodataLocalConstArray",
			subject: testenv.SubjectStdlibAudit,
			source:  "testdata/" + stdlibFixtureFile("RodataLocalConstArray"),
			entry:   "RodataLocalConstArray",
			fn:      fixtures.RodataLocalConstArray,
			inputs: []any{
				wordPacket(0),
				wordPacket(1),
				wordPacket(3),
				wordPacket(15),
			},
		},
		{
			name:    "RodataReadOnlySliceAndSentinel",
			subject: testenv.SubjectStdlibAudit,
			source:  "testdata/" + stdlibFixtureFile("RodataReadOnlySliceAndSentinel"),
			entry:   "RodataReadOnlySliceAndSentinel",
			fn:      fixtures.RodataReadOnlySliceAndSentinel,
			inputs: []any{
				[]byte{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0},
				[]byte{5, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0},
				[]byte{15, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0},
			},
		},
		{
			name:    "StdlibAuditSubtleConstantTime",
			subject: testenv.SubjectStdlibAudit,
			source:  "testdata/" + stdlibFixtureFile("StdlibAuditSubtleConstantTime"),
			entry:   "StdlibAuditSubtleConstantTime",
			fn:      fixtures.StdlibAuditSubtleConstantTime,
			inputs: []any{
				[]byte{1, 2, 3, 4, 1, 2, 3, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0},
				[]byte{1, 2, 3, 4, 1, 2, 3, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0},
				[]byte{0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0},
			},
		},
		{
			name:    "StdlibAuditUnicodeCase",
			subject: testenv.SubjectStdlibAudit,
			source:  "testdata/" + stdlibFixtureFile("StdlibAuditUnicodeCase"),
			entry:   "StdlibAuditUnicodeCase",
			fn:      fixtures.StdlibAuditUnicodeCase,
			inputs: []any{
				[]byte{'A', 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0},
				[]byte{'z', 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0},
				[]byte{0xc9, 0x00, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0},
				[]byte{0x2a, 0x21, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0},
			},
		},
		{
			name:    "StdlibAuditBinaryAppendVarint",
			subject: testenv.SubjectStdlibAudit,
			source:  "testdata/" + stdlibFixtureFile("StdlibAuditBinaryAppendVarint"),
			entry:   "StdlibAuditBinaryAppendVarint",
			fn:      fixtures.StdlibAuditBinaryAppendVarint,
			inputs: []any{
				[]byte{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0},
				[]byte{0x80, 0x01, 0, 0, 0, 0, 0, 0, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0, 0, 0, 0, 0, 0, 0, 0},
				[]byte{0xff, 0xff, 0x01, 0, 0, 0, 0, 0, 0x42, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0},
			},
		},
		{
			name:    "StdlibAuditStringsCut",
			subject: testenv.SubjectStdlibAudit,
			source:  "testdata/" + stdlibFixtureFile("StdlibAuditStringsCut"),
			entry:   "StdlibAuditStringsCut",
			fn:      fixtures.StdlibAuditStringsCut,
			inputs: []any{
				[]byte{'a', 'b', ':', ':', 'c', 'd', ':', ':', ':', ':', 0, 0, 0, 0, 0, 0, 0, 0, 0, 0},
				[]byte{'h', 'e', 'l', 'l', 'o', '!', '!', '!', 'x', 'y', 0, 0, 0, 0, 0, 0, 0, 0, 0, 0},
			},
		},
		{
			name:    "StdlibAuditUtf8DecodeLastRune",
			subject: testenv.SubjectStdlibAudit,
			source:  "testdata/" + stdlibFixtureFile("StdlibAuditUtf8DecodeLastRune"),
			entry:   "StdlibAuditUtf8DecodeLastRune",
			fn:      fixtures.StdlibAuditUtf8DecodeLastRune,
			inputs: []any{
				[]byte{'a', 'b', 'c', 'd', 'e', 'f', 'g', 'h', 0, 0, 0, 0, 0, 0, 0, 0},
				[]byte{'h', 'e', 'l', 'l', 'o', '!', 0xc3, 0xa9, 0, 0, 0, 0, 0, 0, 0, 0},
			},
		},
		{
			name:    "StdlibAuditBytesCutAndLastIndex",
			subject: testenv.SubjectStdlibAudit,
			source:  "testdata/" + stdlibFixtureFile("StdlibAuditBytesCutAndLastIndex"),
			entry:   "StdlibAuditBytesCutAndLastIndex",
			fn:      fixtures.StdlibAuditBytesCutAndLastIndex,
			inputs: []any{
				[]byte{'a', 'b', ':', ':', 'c', 'd', ':', ':', ':', ':', 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0},
				[]byte{'h', 'e', 'l', 'l', 'o', '!', '!', '!', 'x', 'y', 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0},
			},
		},
		{
			name:    "StdlibAuditStrconvAppendBool",
			subject: testenv.SubjectStdlibAudit,
			source:  "testdata/" + stdlibFixtureFile("StdlibAuditStrconvAppendBool"),
			entry:   "StdlibAuditStrconvAppendBool",
			fn:      fixtures.StdlibAuditStrconvAppendBool,
			inputs: []any{
				[]byte{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0},
				[]byte{1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0},
			},
		},
		{
			name:    "StdlibAuditPathBase",
			subject: testenv.SubjectStdlibAudit,
			source:  "testdata/" + stdlibFixtureFile("StdlibAuditPathBase"),
			entry:   "StdlibAuditPathBase",
			fn:      fixtures.StdlibAuditPathBase,
			inputs: []any{
				[]byte{'/', 'a', '/', 'b', '/', 'c', 'd', 'e', 0, 0, 0, 0, 0, 0, 0, 0},
				[]byte{'/', '/', '/', '/', '/', '/', '/', '/', 0, 0, 0, 0, 0, 0, 0, 0},
				[]byte{'f', 'o', 'o', 'b', 'a', 'r', 'b', 'z', 0, 0, 0, 0, 0, 0, 0, 0},
			},
		},
		{
			name:    "StdlibAuditImagePtRect",
			subject: testenv.SubjectStdlibAudit,
			source:  "testdata/" + stdlibFixtureFile("StdlibAuditImagePtRect"),
			entry:   "StdlibAuditImagePtRect",
			fn:      fixtures.StdlibAuditImagePtRect,
			inputs: []any{
				[]byte{10, 0, 0, 0, 20, 0, 0, 0, 30, 0, 0, 0, 40, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0},
				[]byte{50, 0, 0, 0, 60, 0, 0, 0, 10, 0, 0, 0, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0},
			},
		},
		{
			name:    "StdlibAuditBitsUint",
			subject: testenv.SubjectStdlibAudit,
			source:  "testdata/" + stdlibFixtureFile("StdlibAuditBitsUint"),
			entry:   "StdlibAuditBitsUint",
			fn:      fixtures.StdlibAuditBitsUint,
			inputs: []any{
				[]byte{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0},
				[]byte{0x80, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0},
				[]byte{0x10, 0x20, 0x30, 0x40, 0x50, 0x60, 0x70, 0x80, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0},
			},
		},
	})
}

func compileSyntheticStdlibProbe(path, name string, fn *types.Func) ([]byte, error, bool, error) {
	xdpSrc, ok := internal.BuildStdlibAuditProbeWithOptions(path, fn, internal.StdlibProbeOptions{
		ProgramType: ebpf.XDP,
	})
	if !ok {
		return nil, nil, false, nil
	}

	probeKey := stdlibProbeCacheKey(path, name, fn, xdpSrc)
	if cachedObj, hit := testenv.ReadCachedELF(probeKey); hit {
		return cachedObj, nil, true, nil
	}
	if cachedErr, hit := readStdlibCompileError(probeKey); hit {
		return nil, cachedErr, true, nil
	}
	if testenv.StdlibCacheOnly() {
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
			_ = testenv.WriteCachedELF(probeKey, obj)
			return obj, nil, true, nil
		}
		lastErr = err
		if i+1 < len(hookOrder) && diag.HasCode(err, diag.CodeCapability) {
			continue
		}
		break
	}
	if built && lastErr != nil {
		_ = writeStdlibCompileError(probeKey, lastErr)
	}
	return nil, lastErr, built, nil
}

func runSyntheticStdlibAuditProbe(t *testing.T, path, name string, fn *types.Func, kernelEnabled bool) (outcome, reason string) {
	t.Helper()
	obj, err, ok, cacheErr := compileSyntheticStdlibProbe(path, name, fn)
	if cacheErr != nil {
		t.Fatalf("%v", cacheErr)
	}
	if !ok {
		return "untested", "probe_unsupported"
	}
	if err != nil {
		internal.RecordStdlibAuditCompiler(t, "rejected", 0)
		internal.RecordStdlibAuditError(t, "compiler.error", err.Error())
		return internal.ClassifyStdlibAuditError(err)
	}
	spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(obj))
	if err == nil && spec.Programs["Probe"] == nil {
		err = errors.New("compiled ELF missing program Probe")
	}
	if err != nil {
		internal.RecordStdlibAuditCompiler(t, "rejected", 0)
		internal.RecordStdlibAuditError(t, "compiler.error", err.Error())
		return "compiler_gap", "other"
	}
	internal.RecordStdlibAuditCompiler(t, "compiled", len(spec.Programs["Probe"].Instructions))

	if !kernelEnabled {
		internal.RecordStdlibAuditCapability(t)
		return "compiled_only", "no_kernel"
	}
	if err := testenv.VerifyXDPObject(t, obj, "Probe"); err != nil {
		internal.RecordStdlibAuditError(t, "verifier.error", err.Error())
		if errors.Is(err, ebpf.ErrNotSupported) {
			return "compiled_only", "kernel_unsupported"
		}
		return "compiled_only", "verifier_rejected"
	}
	return "verifier_accepted", "probe_only"
}

// Only count subtests that actually run. A -run filter can select a subset of
// the symbols discovered in the package scopes.
type stdlibAuditCounts struct {
	mu       sync.Mutex
	packages map[string]bool
	summary  testenv.StdlibAuditSummary
}

func (c *stdlibAuditCounts) count(t *testing.T, pkg, outcome string) {
	t.Helper()
	c.mu.Lock()
	defer c.mu.Unlock()
	if c.packages == nil {
		c.packages = make(map[string]bool)
	}
	if !c.packages[pkg] {
		c.packages[pkg] = true
		c.summary.Packages++
	}
	c.summary.Symbols++
	switch outcome {
	case "verified":
		c.summary.Verified++
	case "verifier_accepted":
		c.summary.VerifierAccepted++
	case "compiled_only":
		c.summary.CompiledOnly++
	case "diverged":
		c.summary.Diverged++
	case "out_of_scope":
		c.summary.OutOfScope++
	case "compiler_gap":
		c.summary.CompilerGap++
	case "untested":
		c.summary.Untested++
	case "panic":
		c.summary.Panics++
	default:
		t.Errorf("unrecognized stdlib audit outcome %q", outcome)
	}
}

func TestStdlibAuditCounts(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectStdlibAudit)
	var counts stdlibAuditCounts
	counts.count(t, "cmp", "verified")
	counts.count(t, "net/netip", "verifier_accepted")
	counts.count(t, "net/netip", "verifier_accepted")
	counts.count(t, "net/netip", "compiled_only")
	for _, outcome := range []string{"compiler_gap", "out_of_scope", "diverged", "panic", "untested"} {
		counts.count(t, "bytes", outcome)
	}
	want := testenv.StdlibAuditSummary{
		Packages: 3, Symbols: 9, Verified: 1, VerifierAccepted: 2, CompiledOnly: 1,
		CompilerGap: 1, OutOfScope: 1, Diverged: 1, Panics: 1, Untested: 1,
	}
	if counts.summary != want {
		t.Errorf("stdlib summary = %+v, want %+v", counts.summary, want)
	}
}

func TestStdlibAudit(t *testing.T) {
	if os.Getenv("RURAQ_STDLIB_AUDIT") != "1" {
		testenv.SkipOptIn(t, "set RURAQ_STDLIB_AUDIT=1 to run the full Go stdlib audit")
	}
	kernelEnabled := os.Getenv("RURAQ_KERNEL_TESTS") == "1"

	// The BPF loader substitutes empty scopes for non-BPF roots. The audit
	// needs exported types from every standard library package.
	cfg := loader.PackageConfig(".", []string{"purego"}, nil)
	cfg.Mode = packages.NeedName | packages.NeedFiles | packages.NeedCompiledGoFiles | packages.NeedImports | packages.NeedDeps | packages.NeedTypes
	pkgs, err := packages.Load(cfg, "std")
	if err != nil {
		t.Fatalf("load std: %v", err)
	}
	if err := loader.CollectUnconditionalPackageErrors(pkgs); err != nil {
		t.Fatalf("load std: %v", err)
	}

	curatedByKey := make(map[string]stdlibAuditFixture)
	for _, f := range curatedStdlibAuditFixtures() {
		for _, s := range f.symbols {
			curatedByKey[f.pkg+"/"+s] = f
		}
	}

	var counts stdlibAuditCounts
	t.Cleanup(func() {
		kernelRelease := os.Getenv("RURAQ_KERNEL_RELEASE")
		if kernelRelease == "" && kernelEnabled {
			if rel, err := testenv.KernelRelease(); err == nil {
				kernelRelease = rel
			}
		}
		s := counts.summary
		s.GoVersion = runtime.Version()
		s.KernelEnabled = kernelEnabled
		s.KernelRelease = kernelRelease
		s.BuildCommit = os.Getenv("RURAQ_BUILD_COMMIT")
		s.CIRunID = os.Getenv("RURAQ_CI_RUN_ID")
		s.CIRunURL = os.Getenv("RURAQ_CI_RUN_URL")
		internal.RecordStdlibAuditSummary(t, s)
	})

	foundSymbols := false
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
			foundSymbols = true

			t.Run(key, func(t *testing.T) {
				t.Parallel()
				// A fatal harness error can stop a subtest before it returns
				// a result. Still emit exactly one row and count it as untested.
				mode, outcome, reason := "ssa", "untested", "other"
				defer func() {
					if r := recover(); r != nil {
						outcome, reason = "panic", "other"
						t.Errorf("compiler panic auditing %s: %v", key, r)
					}
					testenv.RecordStdlibAuditSymbol(t, path, name, mode, outcome, reason)
					counts.count(t, path, outcome)
				}()

				mode = internal.StdlibAuditMode(path, obj)
				switch {
				case isCurated:
					outcome, reason = runCuratedStdlibAuditFixture(t, fixture, name, kernelEnabled)
				case !internal.ClassifyStdlibFunc(path, fn):
					outcome, reason = "out_of_scope", "signature"
				default:
					outcome, reason = runSyntheticStdlibAuditProbe(t, path, name, fn, kernelEnabled)
				}
			})
		}
	}
	if !foundSymbols {
		t.Fatalf("stdlib audit found no symbols in %d packages", len(pkgs))
	}
}

func TestStdlibAuditContractDiscovery(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectStdlibAudit)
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
		{"net/netip", "MustParseAddr", "contract"},
		{"net/netip", "MustParsePrefix", "contract"},
		{"net/netip", "MustParseAddrPort", "contract"},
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

func goSpecParityCases() []testCase {
	makePkt := func(n int, fill func([]byte)) []byte {
		b := make([]byte, n)
		fill(b)
		return b
	}
	return []testCase{
		{
			name:        "int32_arith_bitwise",
			subject:     testenv.SubjectIntegers,
			source:      "testdata/numeric.go",
			entry:       "Int32ArithBitwise",
			fn:          fixtures.Int32ArithBitwise,
			randomWords: 7,
			inputs: []any{
				makePkt(28, func(b []byte) {}),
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
			},
		},
		{
			name:        "int64_arith_bitwise",
			subject:     testenv.SubjectIntegers,
			source:      "testdata/numeric.go",
			entry:       "Int64ArithBitwise",
			fn:          fixtures.Int64ArithBitwise,
			randomWords: 12,
			inputs: []any{
				makePkt(48, func(b []byte) {
					binary.LittleEndian.PutUint64(b[0:8], 0x0123456789abcdef)
					binary.LittleEndian.PutUint64(b[8:16], 0x0000000000000007)
					b[16] = 19
				}),
			},
		},
		{
			name:        "float32_ieee754",
			subject:     testenv.SubjectFloat,
			source:      "testdata/numeric.go",
			entry:       "Float32IEEE754Ops",
			fn:          fixtures.Float32IEEE754Ops,
			randomWords: 6,
			floats:      []floatSpan{{offset: 0, count: 5, bits: 32, maxULP: 0}},
			inputs: []any{
				makePkt(24, func(b []byte) {
					binary.LittleEndian.PutUint32(b[0:4], math.Float32bits(1.5))
					binary.LittleEndian.PutUint32(b[4:8], math.Float32bits(-2.25))
				}),
				makePkt(24, func(b []byte) {
					binary.LittleEndian.PutUint32(b[0:4], math.Float32bits(0))
					binary.LittleEndian.PutUint32(b[4:8], math.Float32bits(0))
				}),
			},
		},
		{
			name:        "float64_ieee754",
			subject:     testenv.SubjectFloat,
			source:      "testdata/numeric.go",
			entry:       "Float64IEEE754Ops",
			fn:          fixtures.Float64IEEE754Ops,
			randomWords: 12,
			floats:      []floatSpan{{offset: 0, count: 5, bits: 64, maxULP: 0}},
			inputs: []any{
				makePkt(48, func(b []byte) {
					binary.LittleEndian.PutUint64(b[0:8], math.Float64bits(math.Pi))
					binary.LittleEndian.PutUint64(b[8:16], math.Float64bits(math.E))
				}),
			},
		},
		{
			name:        "complex64_128",
			subject:     testenv.SubjectComplex,
			source:      "testdata/numeric.go",
			entry:       "ComplexArithOps",
			fn:          fixtures.ComplexArithOps,
			randomWords: 16,
			floats: []floatSpan{
				{offset: 0, count: 4, bits: 32, maxULP: 1},
				{offset: 16, count: 4, bits: 64, maxULP: 1},
			},
			inputs: []any{
				makePkt(64, func(b []byte) {
					binary.LittleEndian.PutUint32(b[0:4], math.Float32bits(1.0))
					binary.LittleEndian.PutUint32(b[4:8], math.Float32bits(-2.0))
					binary.LittleEndian.PutUint32(b[8:12], math.Float32bits(3.0))
					binary.LittleEndian.PutUint32(b[12:16], math.Float32bits(4.0))
					binary.LittleEndian.PutUint64(b[16:24], math.Float64bits(1.25))
					binary.LittleEndian.PutUint64(b[24:32], math.Float64bits(-0.5))
					binary.LittleEndian.PutUint64(b[32:40], math.Float64bits(2.5))
					binary.LittleEndian.PutUint64(b[40:48], math.Float64bits(3.75))
				}),
			},
		},
		{
			name:        "xdp_packet_mutate",
			subject:     testenv.SubjectProgramXDP,
			source:      "testdata/network.go",
			entry:       "XDPPacketMutate",
			fn:          fixtures.XDPPacketMutate,
			randomWords: 8,
			inputs: []any{
				[]byte("0123456789abcdef0123456789abcdef"),
			},
		},
		{
			name:        "strings_and_slices",
			subject:     testenv.SubjectStrings,
			source:      "testdata/slices.go",
			entry:       "StringsAndSlicesParity",
			fn:          fixtures.StringsAndSlicesParity,
			randomWords: 8,
			inputs: []any{
				[]byte("GET /hello/world0123456789abcdef"),
				[]byte("POST/submit/data0123456789abcdef"),
				[]byte("HTTP/1.1 200 OK 0123456789abcdef"),
			},
		},
		{
			name:        "structs",
			subject:     testenv.SubjectMemory,
			source:      "testdata/structs.go",
			entry:       "NestedRecordTransform",
			fn:          fixtures.NestedRecordTransform,
			randomWords: 6,
			inputs: []any{
				makePkt(24, func(b []byte) {
					binary.LittleEndian.PutUint16(b[0:2], 0x0800)
					b[2], b[3] = 0x0f, 0x01
					binary.LittleEndian.PutUint32(b[4:8], 42)
					binary.LittleEndian.PutUint64(b[8:16], 1000)
					binary.LittleEndian.PutUint32(b[16:20], 0x12345678)
					binary.LittleEndian.PutUint32(b[20:24], 7)
				}),
			},
		},
		{
			name:    "simulated_bpf_maps",
			subject: testenv.SubjectMapHash,
			source:  "testdata/maps.go",
			entry:   "SimulatedBPFMapsParity",
			fn:      fixtures.SimulatedBPFMapsParity,
			state: &parityState{
				reset: func() {
					fixtures.ParityArray = [8]uint64{}
					fixtures.ParityHash = make(map[uint32]uint64, 16)
				},
				bind: map[string]any{
					"ParityArray": &fixtures.ParityArray,
					"ParityHash":  &fixtures.ParityHash,
				},
			},
			inputs: []any{
				makePkt(32, func(b []byte) {
					binary.LittleEndian.PutUint32(b[0:4], 7)
					binary.LittleEndian.PutUint32(b[4:8], 3)
					binary.LittleEndian.PutUint64(b[8:16], 100)
				}),
				makePkt(32, func(b []byte) {
					binary.LittleEndian.PutUint32(b[0:4], 7)
					binary.LittleEndian.PutUint32(b[4:8], 3)
					binary.LittleEndian.PutUint64(b[8:16], 250)
				}),
				makePkt(32, func(b []byte) {
					binary.LittleEndian.PutUint32(b[0:4], 42)
					binary.LittleEndian.PutUint32(b[4:8], 5)
					binary.LittleEndian.PutUint64(b[8:16], 999)
				}),
			},
		},
		{
			name:        "iter_seq_early_break",
			subject:     testenv.SubjectControlFlow,
			source:      "testdata/control.go",
			entry:       "IterSeqEarlyBreak",
			fn:          fixtures.IterSeqEarlyBreak,
			randomWords: 8,
			inputs: []any{
				makePkt(32, func(b []byte) {
					binary.LittleEndian.PutUint32(b[0:4], 5)
					binary.LittleEndian.PutUint32(b[4:8], 3)
					binary.LittleEndian.PutUint32(b[8:12], 25)
					binary.LittleEndian.PutUint32(b[12:16], 4)
				}),
			},
		},
		{
			name:        "defer_bounded_loop",
			subject:     testenv.SubjectDefer,
			source:      "testdata/async.go",
			entry:       "DeferBoundedLoopAcc",
			fn:          fixtures.DeferBoundedLoopAcc,
			randomWords: 6,
			inputs: []any{
				makePkt(24, func(b []byte) {
					binary.LittleEndian.PutUint32(b[0:4], 11)
					binary.LittleEndian.PutUint32(b[4:8], 5)
					binary.LittleEndian.PutUint32(b[8:12], 3)
				}),
			},
		},
		{
			name:        "defer_named_return",
			subject:     testenv.SubjectDefer,
			source:      "testdata/async.go",
			entry:       "DeferNamedReturnMode",
			fn:          fixtures.DeferNamedReturnMode,
			randomWords: 6,
			inputs: []any{
				makePkt(24, func(b []byte) {
					binary.LittleEndian.PutUint32(b[0:4], 17)
					binary.LittleEndian.PutUint32(b[4:8], 29)
					binary.LittleEndian.PutUint32(b[8:12], 1)
				}),
				makePkt(24, func(b []byte) {
					binary.LittleEndian.PutUint32(b[0:4], 17)
					binary.LittleEndian.PutUint32(b[4:8], 29)
					binary.LittleEndian.PutUint32(b[8:12], 0)
				}),
			},
		},
	}
}

func TestGoSpecParity(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectIntegers)
	t.Parallel()
	runCases(t, goSpecParityCases())
}

func FuzzDifferentialGoSpec(f *testing.F) {
	cases := goSpecParityCases()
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
		tc := cases[int(sel)%len(cases)]
		adapter, err := resolveHookAdapter(tc.fn, tc.section)
		if err != nil {
			t.Fatalf("resolveHookAdapter(%s): %v", tc.entry, err)
		}
		elfBytes := compileParityELF(t, tc.source, tc.entry, adapter.kind, tc.options)
		pktLen := 64
		if len(tc.inputs) > 0 {
			if b, ok := tc.inputs[0].([]byte); ok && len(b) > 0 {
				pktLen = len(b)
			}
		}
		pkt := make([]byte, pktLen)
		copy(pkt, raw)

		var gcRet uint32
		var gcOut []byte
		if tc.state != nil {
			parityStateMu.Lock()
			if tc.state.reset != nil {
				tc.state.reset()
			}
			gcRet, gcOut, err = adapter.runGC(pkt)
			parityStateMu.Unlock()
		} else {
			gcRet, gcOut, err = adapter.runGC(pkt)
		}
		if err != nil {
			t.Fatalf("gc(%s): %v", tc.entry, err)
		}

		vmCtx, err := adapter.makeVMCtx(pkt, map[string]*isa.VMMap{})
		if err != nil {
			t.Fatalf("makeVMCtx(%s): %v", tc.entry, err)
		}
		vmRet, err := isa.InterpretObject(elfBytes, tc.entry, vmCtx)
		if err != nil {
			t.Fatalf("InterpretObject(%s): %v", tc.entry, err)
		}
		if uint32(vmRet) != gcRet {
			t.Fatalf("fuzz %s return divergence: vm=%d, gc=%d (input %x)", tc.entry, vmRet, gcRet, pkt)
		}
		if ok, diff := equalOutput(adapter.extractVMOut(vmCtx), gcOut, tc.floats); !ok {
			t.Fatalf("fuzz %s output divergence: %s (input %x)", tc.entry, diff, pkt)
		}
	})
}

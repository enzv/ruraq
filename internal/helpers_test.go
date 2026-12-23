// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package internal

import (
	"fmt"
	"os"
	"path/filepath"
	"sort"
	"strings"
	"sync"
	"testing"
	"time"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/btf"
	"github.com/cilium/ebpf/ringbuf"

	"ruraq.dev/internal/testenv"
)

type (
	testSubject        = testenv.Subject
	TestSubject        = testenv.Subject
	compileOutcome     = testenv.CompileOutcome
	kernelTraceEvent   = testenv.KernelTraceEvent
	StdlibAuditSummary = testenv.StdlibAuditSummary
)

const (
	subjectGenerics           = testenv.SubjectGenerics
	subjectDefer              = testenv.SubjectDefer
	subjectError              = testenv.SubjectError
	subjectInterface          = testenv.SubjectInterface
	subjectCalls              = testenv.SubjectCalls
	subjectControlFlow        = testenv.SubjectControlFlow
	subjectIntegers           = testenv.SubjectIntegers
	subjectFloat              = testenv.SubjectFloat
	subjectComplex            = testenv.SubjectComplex
	subjectStrings            = testenv.SubjectStrings
	subjectAtomics            = testenv.SubjectAtomics
	subjectChannels           = testenv.SubjectChannels
	subjectGoMaps             = testenv.SubjectGoMaps
	subjectRecursion          = testenv.SubjectRecursion
	subjectGlobals            = testenv.SubjectGlobals
	subjectMemory             = testenv.SubjectMemory
	subjectVariadic           = testenv.SubjectVariadic
	subjectMultipleReturns    = testenv.SubjectMultipleReturns
	subjectAsync              = testenv.SubjectAsync
	subjectPackages           = testenv.SubjectPackages
	subjectStdlibBinary       = testenv.SubjectStdlibBinary
	subjectStdlibBytes        = testenv.SubjectStdlibBytes
	subjectStdlibIO           = testenv.SubjectStdlibIO
	subjectStdlibMathBits     = testenv.SubjectStdlibMathBits
	subjectStdlibAudit        = testenv.SubjectStdlibAudit
	subjectProgramXDP         = testenv.SubjectProgramXDP
	subjectProgramTC          = testenv.SubjectProgramTC
	subjectProgramTracepoint  = testenv.SubjectProgramTracepoint
	subjectProgramLSM         = testenv.SubjectProgramLSM
	subjectProgramKprobe      = testenv.SubjectProgramKprobe
	subjectProgramPerfEvent   = testenv.SubjectProgramPerfEvent
	subjectProgramCgroup      = testenv.SubjectProgramCgroup
	subjectProgramSocket      = testenv.SubjectProgramSocket
	subjectProgramNetfilter   = testenv.SubjectProgramNetfilter
	subjectProgramLWT         = testenv.SubjectProgramLWT
	subjectProgramLIRC        = testenv.SubjectProgramLIRC
	subjectProgramTracing     = testenv.SubjectProgramTracing
	subjectProgramStructOps   = testenv.SubjectProgramStructOps
	subjectMapHash            = testenv.SubjectMapHash
	subjectMapArray           = testenv.SubjectMapArray
	subjectMapRingBuffer      = testenv.SubjectMapRingBuffer
	subjectMapLPMTrie         = testenv.SubjectMapLPMTrie
	subjectMapQueueStackBloom = testenv.SubjectMapQueueStackBloom
	subjectKptr               = testenv.SubjectKptr
	subjectKernelSocket       = testenv.SubjectKernelSocket
	subjectFile               = testenv.SubjectFile
	subjectArena              = testenv.SubjectArena
	subjectOwnership          = testenv.SubjectOwnership
	subjectBounds             = testenv.SubjectBounds
	subjectCORE               = testenv.SubjectCORE
	subjectSubprogramABI      = testenv.SubjectSubprogramABI
	subjectTarget             = testenv.SubjectTarget

	SubjectGenerics         = testenv.SubjectGenerics
	SubjectDefer            = testenv.SubjectDefer
	SubjectError            = testenv.SubjectError
	SubjectInterface        = testenv.SubjectInterface
	SubjectCalls            = testenv.SubjectCalls
	SubjectControlFlow      = testenv.SubjectControlFlow
	SubjectIntegers         = testenv.SubjectIntegers
	SubjectFloat            = testenv.SubjectFloat
	SubjectComplex          = testenv.SubjectComplex
	SubjectStrings          = testenv.SubjectStrings
	SubjectAtomics          = testenv.SubjectAtomics
	SubjectChannels         = testenv.SubjectChannels
	SubjectGoMaps           = testenv.SubjectGoMaps
	SubjectRecursion        = testenv.SubjectRecursion
	SubjectGlobals          = testenv.SubjectGlobals
	SubjectMemory           = testenv.SubjectMemory
	SubjectVariadic         = testenv.SubjectVariadic
	SubjectMultipleReturns  = testenv.SubjectMultipleReturns
	SubjectAsync            = testenv.SubjectAsync
	SubjectPackages         = testenv.SubjectPackages
	SubjectStdlibBinary     = testenv.SubjectStdlibBinary
	SubjectStdlibBytes      = testenv.SubjectStdlibBytes
	SubjectStdlibIO         = testenv.SubjectStdlibIO
	SubjectStdlibMathBits   = testenv.SubjectStdlibMathBits
	SubjectStdlibAudit      = testenv.SubjectStdlibAudit
	SubjectProgramXDP       = testenv.SubjectProgramXDP
	SubjectProgramTC        = testenv.SubjectProgramTC
	SubjectMapHash          = testenv.SubjectMapHash
	SubjectMapArray         = testenv.SubjectMapArray
	SubjectMapRingBuffer    = testenv.SubjectMapRingBuffer
	SubjectOwnership        = testenv.SubjectOwnership
	SubjectBounds           = testenv.SubjectBounds
	SubjectCORE             = testenv.SubjectCORE
	SubjectSubprogramABI    = testenv.SubjectSubprogramABI
	SubjectTarget           = testenv.SubjectTarget

	compileOutcomeAccepted = testenv.CompileOutcomeAccepted
	compileOutcomeRejected = testenv.CompileOutcomeRejected
	compileOutcomeError    = testenv.CompileOutcomeError
	kernelVMProfilesEnv    = testenv.KernelVMProfilesEnv

	testXDPDrop    = testenv.XDPDrop
	testXDPPass    = testenv.XDPPass
	testTCOK       = testenv.TCOK
	testTCShot     = testenv.TCShot
	testTCRedirect = testenv.TCRedirect
)

func subject(t *testing.T, s testSubject)                              { testenv.SetSubject(t, s) }
func Subject(t *testing.T, s TestSubject)                              { testenv.SetSubject(t, s) }
func skipUnsupported(t testing.TB, capability, f string, args ...any)  { testenv.SkipUnsupported(t, capability, f, args...) }
func skipUnavailable(t testing.TB, f string, args ...any)              { testenv.SkipUnavailable(t, f, args...) }
func skipDisabled(t testing.TB, f string, args ...any)                 { testenv.SkipDisabled(t, f, args...) }
func skipPermissionDenied(t testing.TB, f string, args ...any)         { testenv.SkipPermissionDenied(t, f, args...) }
func requireKernelTests(t testing.TB)                                  { testenv.RequireKernel(t) }
func RequireKernelTests(t *testing.T)                                  { testenv.RequireKernel(t) }
func recordCompileOutcome(t *testing.T, outcome compileOutcome)        { testenv.RecordCompileOutcome(t, outcome) }
func requireCompileRejection(t *testing.T, err error, want string)     { testenv.RequireCompileRejection(t, err, want) }
func recordKernelObjectRoute(t *testing.T, route string)               { testenv.RecordKernelObjectRoute(t, route) }
func recordKernelObjectSource(t *testing.T, source string)             { testenv.RecordKernelObjectSource(t, source) }
func recordKernelObjectFixture(t *testing.T, fixture string)           { testenv.RecordKernelObjectFixture(t, fixture) }
func recordKernelEnvironment(t *testing.T, rel, arch, goVer string)    { testenv.RecordKernelEnvironment(t, rel, arch, goVer) }
func recordKernelLSMActive(t *testing.T, active string)                { testenv.RecordKernelLSMActive(t, active) }
func recordFlowDissectorEncoding(t *testing.T, encoding string)        { testenv.RecordFlowDissectorEncoding(t, encoding) }
func recordCollection(t *testing.T, spec *ebpf.CollectionSpec)         { testenv.RecordCollection(t, spec) }
func RecordGoParity(t *testing.T, matched bool)                        { testenv.RecordGoParity(t, matched) }
func recordKernelObject(t *testing.T, obj []byte, entries ...string)   { testenv.RecordKernelObject(t, obj, entries...) }
func recordKernelVerifierOutcome(t *testing.T, err error)              { testenv.RecordVerifierOutcome(t, err) }
func recordKernelVerifierStats(t *testing.T, entry string, p *ebpf.Program) {
	testenv.RecordVerifierStats(t, entry, p)
}
func permissionUnavailable(err error) bool                 { return testenv.PermissionUnavailable(err) }
func networkTestRunPacket(data []byte) []byte              { return testenv.NetworkTestRunPacket(data) }
func xdpPacketWords(words ...uint32) []byte                { return testenv.XDPPacketWords(words...) }
func logKernelPhase(t *testing.T, p, e string, d time.Duration) { testenv.LogKernelPhase(t, p, e, d) }
func kernelProgramTest(t *testing.T, p *ebpf.Program, pkt []byte) (uint32, []byte, error) {
	return testenv.ProgramTest(t, p, pkt)
}
func kernelProgramResult(t *testing.T, p *ebpf.Program, pkt []byte) (uint32, error) {
	return testenv.ProgramResult(t, p, pkt)
}
func kernelProgramRun(t *testing.T, p *ebpf.Program, o *ebpf.RunOptions) (uint32, error) {
	return testenv.ProgramRun(t, p, o)
}
func readSingleKernelTraceEvent(t *testing.T, r *ringbuf.Reader, want kernelTraceEvent) {
	testenv.ReadSingleKernelTraceEvent(t, r, want)
}
func kernelCompilePath(source string) string { return testenv.KernelCompilePath(source) }
func kernelRepositoryRoot() (string, error)  { return testenv.RepositoryRoot() }
func testKernelBTF() (*btf.Spec, error)      { return testenv.KernelBTF() }
func PermissionUnavailable(err error) bool   { return testenv.PermissionUnavailable(err) }
func SkipDisabled(t *testing.T, reason string) {
	t.Helper()
	testenv.SkipDisabled(t, "%s", reason)
}
func SkipOptIn(t *testing.T, reason string) {
	t.Helper()
	testenv.SkipOptIn(t, "%s", reason)
}
func XDPPacketWords(words ...uint32) []byte        { return testenv.XDPPacketWords(words...) }
func NetworkTestRunPacket(payload []byte) []byte   { return testenv.NetworkTestRunPacket(payload) }
func VerifyTestXDPObject(t *testing.T, obj []byte, entry string) error {
	t.Helper()
	return testenv.VerifyXDPObject(t, obj, entry)
}
func KernelProgramTest(t *testing.T, p *ebpf.Program, pkt []byte) (uint32, []byte, error) {
	return testenv.ProgramTest(t, p, pkt)
}
func KernelProgramResult(t *testing.T, p *ebpf.Program, pkt []byte) (uint32, error) {
	return testenv.ProgramResult(t, p, pkt)
}
func KernelProgramRun(t *testing.T, p *ebpf.Program, o *ebpf.RunOptions) (uint32, error) {
	return testenv.ProgramRun(t, p, o)
}

func mapKeys[V any](values map[string]V) []string {
	keys := make([]string, 0, len(values))
	for key := range values {
		keys = append(keys, key)
	}
	sort.Strings(keys)
	return keys
}

func RecordStdlibAuditSymbol(t *testing.T, pkg, sym, outcome, reason string) {
	testenv.RecordStdlibAuditSymbol(t, pkg, sym, outcome, reason)
}
func RecordStdlibAuditCompiler(t *testing.T, outcome string, insns int) {
	testenv.RecordStdlibAuditCompiler(t, outcome, insns)
}
func RecordStdlibAuditError(t *testing.T, key, msg string) {
	testenv.RecordStdlibAuditError(t, key, msg)
}
func RecordStdlibAuditCapability(t *testing.T) {
	testenv.RecordStdlibAuditCapability(t)
}
func RecordStdlibAuditRun(t *testing.T, outcome string) {
	testenv.RecordStdlibAuditRun(t, outcome)
}
func RecordStdlibAuditSummary(t *testing.T, s StdlibAuditSummary) {
	testenv.RecordStdlibAuditSummary(t, s)
}

func compileTestProgram(t *testing.T, path, entry string, kind ebpf.ProgramType) (*ebpf.ProgramSpec, error) {
	t.Helper()
	return testCompileFile(path, entry, kind)
}

const testCompilerCacheLimit = 32

var sharedTestCompiler struct {
	mu       sync.Mutex
	compiler *Compiler
}

func cachedTestCompiler() *Compiler {
	sharedTestCompiler.mu.Lock()
	defer sharedTestCompiler.mu.Unlock()
	if sharedTestCompiler.compiler == nil || sharedTestCompiler.compiler.CachedPackageCount() >= testCompilerCacheLimit {
		sharedTestCompiler.compiler = newCompiler()
	}
	return sharedTestCompiler.compiler
}

func testCompilerFor(path string) *Compiler {
	if filepath.IsAbs(path) {
		if root, err := testenv.RepositoryRoot(); err == nil {
			rel, relErr := filepath.Rel(root, path)
			if relErr != nil || rel == ".." || strings.HasPrefix(rel, ".."+string(filepath.Separator)) {
				return newCompiler()
			}
		} else {
			return newCompiler()
		}
	}
	return cachedTestCompiler()
}

func testCompileFile(path, entry string, kind ebpf.ProgramType) (*ebpf.ProgramSpec, error) {
	return testCompilerFor(path).CompileFile(path, entry, kind)
}

func testCompileCollection(path, entry string, kind ebpf.ProgramType) (*ebpf.CollectionSpec, error) {
	return testCompilerFor(path).CompileCollection(path, entry, kind)
}

func testCompileObject(path, entry string, kind ebpf.ProgramType, options *Options) ([]byte, error) {
	return testCompilerFor(path).CompileObject(path, entry, kind, options)
}

func CompileTestObject(path, entry string, kind ebpf.ProgramType, opts *Options) ([]byte, error) {
	return testCompileObject(path, entry, kind, opts)
}

type kernelProgramArtifact struct {
	source string
	entry  string
	kind   ebpf.ProgramType
}

func artifactNeedsNativeKernelBTF(artifact kernelProgramArtifact, options *Options) bool {
	var section string
	var hasBTF bool
	if options != nil {
		section = options.Section
		hasBTF = options.KernelBTF != nil
	}
	return testenv.ArtifactNeedsNativeKernelBTF(artifact.source, artifact.kind, section, hasBTF)
}

func kernelELFCacheKey(artifact kernelProgramArtifact, options *Options) string {
	var license, section string
	var enableBTF, enableCORE bool
	if options != nil {
		license = options.License
		section = options.Section
		enableBTF = options.EnableBTF
		enableCORE = options.EnableCORE
	}
	return testenv.ELFCacheKey(artifact.source, artifact.entry, artifact.kind, license, section, enableBTF, enableCORE)
}

func kernelTestObject(t *testing.T, artifact kernelProgramArtifact, options *Options) ([]byte, error) {
	t.Helper()
	effectiveOptions := Options{License: "GPL"}
	if options != nil {
		effectiveOptions = *options
		if effectiveOptions.License == "" {
			effectiveOptions.License = "GPL"
		}
	}
	if effectiveOptions.KernelBTF == nil && artifactNeedsNativeKernelBTF(artifact, &effectiveOptions) {
		if kernelBTF, err := testenv.KernelBTF(); err == nil {
			effectiveOptions.KernelBTF = kernelBTF
		}
	}
	if !testenv.VMProfilesEnabled() {
		key := kernelELFCacheKey(artifact, &effectiveOptions)
		if cached, ok := testenv.ReadCachedELF(key); ok {
			recordKernelObjectRoute(t, "object")
			recordKernelObjectSource(t, artifact.source)
			recordKernelObject(t, cached, artifact.entry)
			return cached, nil
		}
	}
	start := time.Now()
	object, _, err := compileKernelObject(artifact, &effectiveOptions, false)
	logKernelPhase(t, "compile", artifact.entry, time.Since(start))
	if err != nil {
		return nil, err
	}
	if !testenv.VMProfilesEnabled() {
		_ = testenv.WriteCachedELF(kernelELFCacheKey(artifact, &effectiveOptions), object)
	}
	recordKernelObjectRoute(t, "object")
	recordKernelObjectSource(t, artifact.source)
	recordKernelObject(t, object, artifact.entry)
	logKernelObjectFootprint(t, artifact.entry, object)
	return object, nil
}

func compileKernelObject(artifact kernelProgramArtifact, options *Options, metrics bool) ([]byte, []backendMetrics, error) {
	path := kernelCompilePath(artifact.source)
	return testCompilerFor(path).compileObjectInternal(path, artifact.entry, artifact.kind, options, metrics)
}

func packageObjectEntries(obj PackageObject) []string {
	entries := make([]string, 0, len(obj.Programs))
	for _, program := range obj.Programs {
		if program.Entry != "" {
			entries = append(entries, program.Entry)
		}
	}
	return entries
}

func loadKernelTestCollection(t *testing.T, artifact kernelProgramArtifact, compilation *Options, loading ebpf.ProgramOptions, cleanupOwner ...*testing.T) (*ebpf.Collection, error) {
	t.Helper()
	object, err := kernelTestObject(t, artifact, compilation)
	if err != nil {
		return nil, err
	}
	return testenv.LoadCollectionFromELF(t, artifact.entry, object, loading, cleanupOwner...)
}

func kernelTestProgram(t *testing.T, source, entry string, kind ebpf.ProgramType, options ebpf.ProgramOptions) (*ebpf.Program, error) {
	t.Helper()
	collection, err := loadKernelTestCollection(t, kernelProgramArtifact{source: source, entry: entry, kind: kind}, nil, options)
	if err != nil {
		return nil, err
	}
	program := collection.Programs[entry]
	if program == nil {
		return nil, fmt.Errorf("compiled collection is missing program %q", entry)
	}
	return program, nil
}

func kernelTestCollection(t *testing.T, source, entry string, kind ebpf.ProgramType, compilationOptions ...*Options) (*ebpf.Collection, error) {
	t.Helper()
	var options *Options
	if len(compilationOptions) > 0 {
		options = compilationOptions[0]
	}
	return loadKernelTestCollection(t, kernelProgramArtifact{source: source, entry: entry, kind: kind}, options, ebpf.ProgramOptions{})
}

func KernelTestCollection(t *testing.T, source, entry string, kind ebpf.ProgramType, opts ...*Options) (*ebpf.Collection, error) {
	t.Helper()
	return kernelTestCollection(t, source, entry, kind, opts...)
}

func kernelTestXDPProgram(t *testing.T, source, entry string, cleanupOwner ...*testing.T) (*ebpf.Program, error) {
	t.Helper()
	collection, err := loadKernelTestCollection(t, kernelProgramArtifact{source: source, entry: entry, kind: ebpf.XDP}, nil, ebpf.ProgramOptions{}, cleanupOwner...)
	if err != nil {
		return nil, err
	}
	program := collection.Programs[entry]
	if program == nil {
		return nil, fmt.Errorf("compiled collection is missing XDP program %q", entry)
	}
	return program, nil
}

func KernelTestXDPProgram(t *testing.T, source, entry string, cleanupOwner ...*testing.T) (*ebpf.Program, error) {
	t.Helper()
	return kernelTestXDPProgram(t, source, entry, cleanupOwner...)
}

func logKernelObjectFootprint(t *testing.T, entry string, object []byte) {
	t.Helper()
	if os.Getenv(testenv.KernelVMProfilesEnv) == "" {
		return
	}
	inspection, err := InspectELF(object)
	if err != nil {
		t.Logf("kernel_footprint entry=%s inspect_error=%v", entry, err)
		return
	}
	t.Logf("kernel_footprint entry=%s object_bytes=%d btf_bytes=%d btf_ext_bytes=%d maps=%d",
		entry, len(object), inspectedSectionSize(inspection.Sections, ".BTF"),
		inspectedSectionSize(inspection.Sections, ".BTF.ext"), len(inspection.Maps))
}

func inspectedSectionSize(sections []ELFSectionInfo, name string) uint64 {
	for _, section := range sections {
		if section.Name == name {
			return section.Size
		}
	}
	return 0
}

type FloatPairInput struct {
	Name        string
	Left, Right uint64
}

func Float32ArithmeticInputs() []FloatPairInput {
	out := make([]FloatPairInput, len(float32ArithmeticInputs))
	for i, v := range float32ArithmeticInputs {
		out[i] = FloatPairInput{Name: v.name, Left: v.left, Right: v.right}
	}
	return out
}

func Float64ArithmeticInputs() []FloatPairInput {
	out := make([]FloatPairInput, len(float64ArithmeticInputs))
	for i, v := range float64ArithmeticInputs {
		out[i] = FloatPairInput{Name: v.name, Left: v.left, Right: v.right}
	}
	return out
}

type Complex64PairInput struct {
	Name                                     string
	LeftReal, LeftImag, RightReal, RightImag uint32
}

type Complex128PairInput struct {
	Name                                     string
	LeftReal, LeftImag, RightReal, RightImag uint64
}

func Complex64Inputs(includeDivision bool) []Complex64PairInput {
	src := append([]complex64Input(nil), complex64Inputs[:]...)
	if includeDivision {
		src = append(src, complex64DivisionInputs[:]...)
	}
	out := make([]Complex64PairInput, len(src))
	for i, v := range src {
		out[i] = Complex64PairInput{Name: v.name, LeftReal: v.leftReal, LeftImag: v.leftImag, RightReal: v.rightReal, RightImag: v.rightImag}
	}
	return out
}

func Complex128Inputs(includeDivision bool) []Complex128PairInput {
	src := append([]complex128Input(nil), complex128Inputs[:]...)
	if includeDivision {
		src = append(src, complex128DivisionInputs[:]...)
	}
	out := make([]Complex128PairInput, len(src))
	for i, v := range src {
		out[i] = Complex128PairInput{Name: v.name, LeftReal: v.leftReal, LeftImag: v.leftImag, RightReal: v.rightReal, RightImag: v.rightImag}
	}
	return out
}

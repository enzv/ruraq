// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package internal

import (
	"encoding/binary"
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"math/big"
	"os"
	"path/filepath"
	"sort"
	"strings"
	"sync"
	"testing"
	"time"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/asm"
	"github.com/cilium/ebpf/btf"
	"github.com/cilium/ebpf/ringbuf"

	"ruraq.dev/internal/bpf"
	"ruraq.dev/internal/check"
	"ruraq.dev/internal/isa"
	"ruraq.dev/internal/loader"
	"ruraq.dev/internal/mir"
	"ruraq.dev/internal/obj"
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

	SubjectGenerics        = testenv.SubjectGenerics
	SubjectDefer           = testenv.SubjectDefer
	SubjectError           = testenv.SubjectError
	SubjectInterface       = testenv.SubjectInterface
	SubjectCalls           = testenv.SubjectCalls
	SubjectControlFlow     = testenv.SubjectControlFlow
	SubjectIntegers        = testenv.SubjectIntegers
	SubjectFloat           = testenv.SubjectFloat
	SubjectComplex         = testenv.SubjectComplex
	SubjectStrings         = testenv.SubjectStrings
	SubjectAtomics         = testenv.SubjectAtomics
	SubjectChannels        = testenv.SubjectChannels
	SubjectGoMaps          = testenv.SubjectGoMaps
	SubjectRecursion       = testenv.SubjectRecursion
	SubjectGlobals         = testenv.SubjectGlobals
	SubjectMemory          = testenv.SubjectMemory
	SubjectVariadic        = testenv.SubjectVariadic
	SubjectMultipleReturns = testenv.SubjectMultipleReturns
	SubjectAsync           = testenv.SubjectAsync
	SubjectPackages        = testenv.SubjectPackages
	SubjectStdlibBinary    = testenv.SubjectStdlibBinary
	SubjectStdlibBytes     = testenv.SubjectStdlibBytes
	SubjectStdlibIO        = testenv.SubjectStdlibIO
	SubjectStdlibMathBits  = testenv.SubjectStdlibMathBits
	SubjectStdlibAudit     = testenv.SubjectStdlibAudit
	SubjectProgramXDP      = testenv.SubjectProgramXDP
	SubjectProgramTC       = testenv.SubjectProgramTC
	SubjectMapHash         = testenv.SubjectMapHash
	SubjectMapArray        = testenv.SubjectMapArray
	SubjectMapRingBuffer   = testenv.SubjectMapRingBuffer
	SubjectOwnership       = testenv.SubjectOwnership
	SubjectBounds          = testenv.SubjectBounds
	SubjectCORE            = testenv.SubjectCORE
	SubjectSubprogramABI   = testenv.SubjectSubprogramABI
	SubjectTarget          = testenv.SubjectTarget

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

func subject(t *testing.T, s testSubject) { testenv.SetSubject(t, s) }
func Subject(t *testing.T, s TestSubject) { testenv.SetSubject(t, s) }
func skipUnsupported(t testing.TB, capability, f string, args ...any) {
	testenv.SkipUnsupported(t, capability, f, args...)
}
func skipUnavailable(t testing.TB, f string, args ...any) { testenv.SkipUnavailable(t, f, args...) }
func skipDisabled(t testing.TB, f string, args ...any)    { testenv.SkipDisabled(t, f, args...) }
func skipPermissionDenied(t testing.TB, f string, args ...any) {
	testenv.SkipPermissionDenied(t, f, args...)
}
func requireKernelTests(t testing.TB) { testenv.RequireKernel(t) }
func RequireKernelTests(t *testing.T) { testenv.RequireKernel(t) }
func recordCompileOutcome(t *testing.T, outcome compileOutcome) {
	testenv.RecordCompileOutcome(t, outcome)
}
func requireCompileRejection(t *testing.T, err error, want string) {
	testenv.RequireCompileRejection(t, err, want)
}
func recordKernelObjectRoute(t *testing.T, route string) { testenv.RecordKernelObjectRoute(t, route) }
func recordKernelObjectSource(t *testing.T, source string) {
	testenv.RecordKernelObjectSource(t, source)
}
func recordKernelObjectFixture(t *testing.T, fixture string) {
	testenv.RecordKernelObjectFixture(t, fixture)
}
func recordKernelEnvironment(t *testing.T, rel, arch, goVer string) {
	testenv.RecordKernelEnvironment(t, rel, arch, goVer)
}
func recordKernelLSMActive(t *testing.T, active string) { testenv.RecordKernelLSMActive(t, active) }
func recordFlowDissectorEncoding(t *testing.T, encoding string) {
	testenv.RecordFlowDissectorEncoding(t, encoding)
}
func recordCollection(t *testing.T, spec *ebpf.CollectionSpec) { testenv.RecordCollection(t, spec) }
func RecordGoParity(t *testing.T, matched bool)                { testenv.RecordGoParity(t, matched) }
func recordKernelObject(t *testing.T, obj []byte, entries ...string) {
	testenv.RecordKernelObject(t, obj, entries...)
}
func recordKernelVerifierOutcome(t *testing.T, err error) { testenv.RecordVerifierOutcome(t, err) }
func recordKernelVerifierStats(t *testing.T, entry string, p *ebpf.Program) {
	testenv.RecordVerifierStats(t, entry, p)
}
func permissionUnavailable(err error) bool                      { return testenv.PermissionUnavailable(err) }
func networkTestRunPacket(data []byte) []byte                   { return testenv.NetworkTestRunPacket(data) }
func xdpPacketWords(words ...uint32) []byte                     { return testenv.XDPPacketWords(words...) }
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
func XDPPacketWords(words ...uint32) []byte      { return testenv.XDPPacketWords(words...) }
func NetworkTestRunPacket(payload []byte) []byte { return testenv.NetworkTestRunPacket(payload) }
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

// Test-only aliases and wrappers retired from foundation.go.

type insnAttr = isa.InsnAttr

func regMaskBit(r asm.Register) uint16 { return isa.RegMaskBit(r) }

func verifyEmittedInstructions(insns asm.Instructions, frameUsed int16) error {
	return isa.VerifyEmitted(insns, frameUsed)
}

func analyzeAndVerifyInstructions(insns asm.Instructions, frameUsed int16, entry bool) ([]insnAttr, error) {
	return isa.AnalyzeAndVerify(insns, frameUsed, entry)
}

type ELFSectionInfo = obj.SectionInfo

type ELFProgramInfo = obj.ProgramInfo

type objectFunction = obj.Function

type objectRelocation = obj.Relocation

const coreFieldByteOffset = obj.COREFieldByteOffset

const coreTypeIDLocal = obj.CORETypeIDLocal

const structOpsMapName = obj.StructOpsMapName

func marshalObjectFunction(function objectFunction, functionIndexes map[string]uint32, functionValues map[string]uint64, mapSymbols, dataSymbols, kfuncSymbols map[string]uint32, entrySymbol string, sectionOffset uint64, byteOrder binary.ByteOrder) ([]byte, []objectRelocation, error) {
	return obj.MarshalObjectFunction(function, functionIndexes, functionValues, mapSymbols, dataSymbols, kfuncSymbols, entrySymbol, sectionOffset, byteOrder)
}

func restoreArenaAddressSpaceCasts(code asm.Instructions, encoded []byte, byteOrder binary.ByteOrder) error {
	return obj.RestoreArenaAddressSpaceCasts(code, encoded, byteOrder)
}

func kernelProjectionFieldAccessor(projection *kernelProjection, fieldPath string) (string, error) {
	return obj.KernelProjectionFieldAccessor(projection, fieldPath)
}

func serializeRodataScalarArray(elemType types.Type, values []int64, byteOrder binary.ByteOrder) ([]byte, uint8, bool) {
	return obj.SerializeRodataScalarArray(elemType, values, byteOrder)
}

type memoryRegionResolver = mir.RegionResolver

const callResolveOrdinaryBody = mir.CallResolveOrdinaryBody

const exactContractNone = mir.ExactContractNone

const regionPacketRW = mir.RegionPacketRW

func memoryRefsMayAlias(l, r MemoryRef) bool { return mir.MemoryRefsMayAlias(l, r) }

type globalAddress = mir.GlobalAddress

type sourceLoopPlan = check.LoopPlan

const largeLocalStackThreshold = check.LargeLocalStackThreshold

const scratchFrameBudget = check.ScratchFrameBudget

const reentrancySharedState = check.ReentrancySharedState

func embedFileLess(x, y string) bool { return loader.EmbedFileLess(x, y) }

func newGlobalLayout() *globalLayout { return mir.NewGlobalLayout() }

func modifiedPackageGlobalsIR(functions []*FunctionIR) map[*GlobalIR]bool {
	return loader.ModifiedPackageGlobalsIR(functions)
}

func planFunctionValueParametersIR(module *ModuleIR) (map[*ValueIR]FunctionParameterPlanIR, error) {
	return loader.PlanFunctionValueParametersIR(module)
}

func callbackPlanningReachableFunctions(module *ModuleIR) map[*FunctionIR]bool {
	return loader.CallbackPlanningReachableFunctions(module)
}

func rangeFuncIteratorStopsOnFalseIR(plan FunctionParameterPlanIR) bool {
	return mir.RangeFuncIteratorStopsOnFalse(plan)
}

func planSourceLoop(loop *ast.ForStmt, info *types.Info, functionBody *ast.BlockStmt) (sourceLoopPlan, bool) {
	return check.PlanSourceLoop(loop, info, functionBody)
}

func containsProof(proofs []ProofWitness, candidate ProofWitness) bool {
	return check.ContainsProof(proofs, candidate)
}

func newEffectSummary() EffectSummary { return check.NewEffectSummary() }

func newEscapeSummary() EscapeSummary { return check.NewEscapeSummary() }

type flowStateIR = check.FlowStateIR

type pointerFactIR = check.PointerFactIR

type integerRange = check.IntegerRange

type rejectionReason = check.RejectionReason

type arenaFunctionPlan = check.ArenaFunctionPlan

type arenaOperation = check.ArenaOperation

type localChannelResource = check.LocalChannelResource

type asyncKfuncIDs = check.AsyncKfuncIDs

const pointerStack = check.PointerStack

const pointerMapValue = check.PointerMapValue

const rejectProof = check.RejectProof

const taskReleaseKfunc = check.TaskReleaseKfunc

const arenaAllocatePages = check.ArenaAllocatePages

const asyncStateOffset = check.AsyncStateOffset

const asyncStateUninitialized = check.AsyncStateUninitialized

const asyncStateIdle = check.AsyncStateIdle

const asyncStateBusy = check.AsyncStateBusy

const bpfResLockKfunc = check.BPFResLockKfunc

const bpfResUnlockKfunc = check.BPFResUnlockKfunc

const bpfWQInitKfunc = check.BPFWQInitKfunc

const bpfWQSetCallbackKfunc = check.BPFWQSetCallbackKfunc

const bpfWQSetCallbackImpl = check.BPFWQSetCallbackImpl

const bpfWQStartKfunc = check.BPFWQStartKfunc

const channelSlotsOffset = check.ChannelSlotsOffset

func exactRange(value *big.Int) integerRange { return check.ExactRange(value) }

func workqueueKfuncMetadata() []*btf.Func { return check.WorkqueueKfuncMetadata() }

func resolveAsyncKfuncIDs(kernelTypes *btf.Spec) (asyncKfuncIDs, error) {
	return check.ResolveAsyncKfuncIDs(kernelTypes)
}

type memoryLocationIR = check.MemoryLocationIR

const bpfFlagNoPrealloc = check.BPFFlagNoPrealloc

const bpfFlagMMapable = check.BPFFlagMMapable

const taskAcquireKfunc = check.TaskAcquireKfunc

const objectLifeNil = check.ObjectLifeNil

const objectLifeOwned = check.ObjectLifeOwned

const maxChannelDiagnostics = check.MaxChannelDiagnostics

const channelDiagnosticsMap = check.ChannelDiagnosticsMap

const channelMapReadOnlyUser = check.ChannelMapReadOnlyUser

const bpfResSpinLockTypeName = check.BPFResSpinLockTypeName

const asyncMapNamePrefix = check.AsyncMapNamePrefix

const asyncPayloadOffset = check.AsyncPayloadOffset

func fullRange(typ types.Type) integerRange { return check.FullRange(typ) }

func convertRange(valueRange integerRange, destination types.Type) integerRange {
	return check.ConvertRange(valueRange, destination)
}

func equalRange(left, right integerRange) bool { return check.EqualRange(left, right) }

func rangeString(value integerRange) string { return check.RangeString(value) }

func joinRange(left, right integerRange, typ types.Type, widen bool) integerRange {
	return check.JoinRange(left, right, typ, widen)
}

func addRanges(left, right integerRange, typ types.Type) integerRange {
	return check.AddRanges(left, right, typ)
}

func refineIntervals(left, right integerRange, operator token.Token) (integerRange, integerRange) {
	return check.RefineIntervals(left, right, operator)
}

func invalidatePointerMemoryIR(state *flowStateIR, pointer pointerFactIR) {
	check.InvalidatePointerMemoryIR(state, pointer)
}

func invalidateMapPointersForCallIR(state *flowStateIR, call *CallCommonIR, packagePath string, summaries map[*FunctionIR]EffectSummary) {
	check.InvalidateMapPointersForCallIR(state, call, packagePath, summaries)
}

func wrapSemanticError(fset *token.FileSet, pos token.Pos, reason rejectionReason, err error) error {
	return check.WrapSemanticError(fset, pos, reason, err)
}

func reachableBlocksIR(function *FunctionIR) []*BlockIR { return check.ReachableBlocksIR(function) }

func arenaPageCount(function *FunctionIR, value ValueID, maxPages uint32) (uint32, error) {
	return check.ArenaPageCount(function, value, maxPages)
}

func arenaAllocationOrigin(function *FunctionIR, value ValueID, plan *arenaFunctionPlan) *InstructionIR {
	return check.ArenaAllocationOrigin(function, value, plan)
}

func arenaValueHasOrigin(function *FunctionIR, value ValueID, allocation ValueID, seen map[ValueID]bool) bool {
	return check.ArenaValueHasOrigin(function, value, allocation, seen)
}

func splitArenaLife(function *FunctionIR, state check.ObjectLifeState, condition, allocation ValueID) (check.ObjectLifeState, check.ObjectLifeState) {
	return check.SplitArenaLife(function, state, condition, allocation)
}

func arenaIsNilComparison(function *FunctionIR, instruction *InstructionIR, allocation ValueID) bool {
	return check.ArenaIsNilComparison(function, instruction, allocation)
}

func asyncQualifiedFunction(function *FunctionIR) string {
	return check.AsyncQualifiedFunction(function)
}

func asyncLaunchTargetIR(parent *FunctionIR, call *CallCommonIR) (*FunctionIR, *InstructionIR, error) {
	return check.AsyncLaunchTargetIR(parent, call)
}

func asyncClosureBindings(closure *InstructionIR) []ValueID {
	return check.AsyncClosureBindings(closure)
}

func supportedAsyncClosureIR(parent *FunctionIR, closure *InstructionIR, target *FunctionIR) bool {
	return check.SupportedAsyncClosureIR(parent, closure, target)
}

func asyncStaticFunctionArgument(parent *FunctionIR, id ValueID) (*FunctionIR, *InstructionIR, bool) {
	return check.AsyncStaticFunctionArgument(parent, id)
}

func isTimeAfterFuncCallIR(function *FunctionIR, call *CallCommonIR) bool {
	return check.IsTimeAfterFuncCallIR(function, call)
}

func resolveTimeOperationExternal(function *ExternalFunc) (string, bool) {
	return check.ResolveTimeOperationExternal(function)
}

func isTimeAfterFuncExternal(function *ExternalFunc) bool {
	return check.IsTimeAfterFuncExternal(function)
}

const maxStackBytes = bpf.MaxStackBytes

var calleeSavedRegisters = bpf.CalleeSavedRegisters()

func canKeepNonEscapingAllocationOnStackIR(allocation *InstructionIR, analysis *functionAnalysis) bool {
	return bpf.CanKeepNonEscapingAllocationOnStackIR(allocation, analysis)
}

func staticSliceLayoutOfIR(function *FunctionIR, value *ValueIR, visiting map[ValueID]bool) (mir.StaticSliceLayout, bool) {
	return bpf.StaticSliceLayoutOfIR(function, value, visiting)
}

func isArenaAddressSpaceCast(instruction asm.Instruction) bool {
	return bpf.IsArenaAddressSpaceCast(instruction)
}

func arenaAddressSpaceCast(register asm.Register) asm.Instruction {
	return bpf.ArenaAddressSpaceCast(register)
}

func asyncCompareAndSwapInstruction(dst, src asm.Register, size asm.Size, offset int16) asm.Instruction {
	return bpf.AsyncCompareAndSwapInstruction(dst, src, size, offset)
}

func kfuncCall(symbol string) asm.Instruction { return bpf.KfuncCall(symbol) }

func alignTo(value, align int) int { return bpf.AlignTo(value, align) }

func atomicAddressAligned(pointer pointerFactIR, storageType types.Type, sizes types.Sizes) bool {
	return bpf.AtomicAddressAligned(pointer, storageType, sizes)
}

func scalarWidth(typ types.Type) int { return bpf.ScalarWidth(typ) }

func hasControlFlowCycleIR(blocks []*BlockIR) bool { return bpf.HasControlFlowCycleIR(blocks) }

func tupleResultsHaveSameBlockExtractsIR(fn *FunctionIR, instruction *InstructionIR) bool {
	return bpf.TupleResultsHaveSameBlockExtractsIR(fn, instruction)
}

func normalizeIntegerConstant(value int64, typ types.Type) int64 {
	return bpf.NormalizeIntegerConstant(value, typ)
}

func packetDataCallIR(call *CallCommonIR, packagePath string) bool {
	return bpf.PacketDataCallIR(call, packagePath)
}

func packetGuardForFunctionIR(branch *InstructionIR, function *FunctionIR, views map[ValueID]mir.PacketView) (mir.PacketGuard, bool) {
	return bpf.PacketGuardForFunctionIR(branch, function, views)
}

func memoryCopyValueRegister(source, destination asm.Register) (asm.Register, bool) {
	return bpf.MemoryCopyValueRegister(source, destination)
}

func validateKernelContractCatalog() error { return bpf.ValidateKernelContractCatalog() }

func validateKernelHelperLicense(insns asm.Instructions, relocs []coreRelocation, license string) error {
	return bpf.ValidateKernelHelperLicense(insns, relocs, license)
}

func boundedStringLengthIR(value *ValueIR, analysis *functionAnalysis, seen map[*ValueIR]bool) (int64, bool) {
	return bpf.BoundedStringLengthIR(value, analysis, seen)
}

func slogConstantStringIR(value *ValueIR) (string, bool) { return bpf.SlogConstantStringIR(value) }

func slogConstantIntIR(value *ValueIR) (int64, bool) { return bpf.SlogConstantIntIR(value) }

func isSlogAttrConstructorIR(function *ExternalFunc) bool {
	return bpf.IsSlogAttrConstructorIR(function)
}

func parseNetipConstantIR(instruction *InstructionIR) (any, error) {
	return bpf.ParseNetipConstantIR(instruction)
}

func validateStringSequenceCallIR(call *InstructionIR, analysis *functionAnalysis) error {
	return bpf.ValidateStringSequenceCallIR(call, analysis)
}

// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package internal

import (
	"bytes"
	"encoding/binary"
	"errors"
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"os"
	"path/filepath"
	"sort"
	"strconv"
	"strings"
	"sync"
	"testing"
	"time"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/asm"
	"github.com/cilium/ebpf/btf"
	"github.com/cilium/ebpf/ringbuf"
	"golang.org/x/sys/unix"
)

const (
	kernelVMProfilesEnv = "RURAQ_VM_PROFILES"
)

// testSubject classifies the primary behavior verified by a test case.
// Wire values use short dot-separated lower_snake_case identifiers.
type testSubject uint8

const (
	subjectInvalid testSubject = iota
	subjectGenerics
	subjectDefer
	subjectError
	subjectInterface
	subjectCalls
	subjectControlFlow
	subjectIntegers
	subjectFloat
	subjectComplex
	subjectStrings
	subjectAtomics
	subjectChannels
	subjectGoMaps
	subjectRecursion
	subjectGlobals
	subjectMemory
	subjectVariadic
	subjectMultipleReturns
	subjectAsync
	subjectPackages
	subjectStdlibBinary
	subjectStdlibBytes
	subjectStdlibIO
	subjectStdlibMathBits
	subjectStdlibAudit
	subjectProgramXDP
	subjectProgramTC
	subjectProgramTracepoint
	subjectProgramLSM
	subjectProgramKprobe
	subjectProgramPerfEvent
	subjectProgramCgroup
	subjectProgramSocket
	subjectProgramNetfilter
	subjectProgramLWT
	subjectProgramLIRC
	subjectProgramTracing
	subjectProgramStructOps
	subjectMapHash
	subjectMapArray
	subjectMapRingBuffer
	subjectMapLPMTrie
	subjectMapQueueStackBloom
	subjectKptr
	subjectKernelSocket
	subjectFile
	subjectArena
	subjectOwnership
	subjectBounds
	subjectCORE
	subjectSubprogramABI
	subjectTarget
	subjectCount
)

var testSubjectNames = [subjectCount]string{
	subjectGenerics:           "go.generics",
	subjectDefer:              "go.defer",
	subjectError:              "go.error",
	subjectInterface:          "go.interface",
	subjectCalls:              "go.calls",
	subjectControlFlow:        "go.control_flow",
	subjectIntegers:           "go.integers",
	subjectFloat:              "go.float",
	subjectComplex:            "go.complex",
	subjectStrings:            "go.strings",
	subjectAtomics:            "go.atomics",
	subjectChannels:           "go.channels",
	subjectGoMaps:             "go.go_maps",
	subjectRecursion:          "go.recursion",
	subjectGlobals:            "go.globals",
	subjectMemory:             "go.memory",
	subjectVariadic:           "go.variadic",
	subjectMultipleReturns:    "go.multiple_returns",
	subjectAsync:              "go.async",
	subjectPackages:           "go.packages",
	subjectStdlibBinary:       "stdlib.encoding_binary",
	subjectStdlibBytes:        "stdlib.bytes",
	subjectStdlibIO:           "stdlib.io",
	subjectStdlibMathBits:     "stdlib.math_bits",
	subjectStdlibAudit:        "stdlib.audit",
	subjectProgramXDP:         "program.xdp",
	subjectProgramTC:          "program.tc",
	subjectProgramTracepoint:  "program.tracepoint",
	subjectProgramLSM:         "program.lsm",
	subjectProgramKprobe:      "program.kprobe",
	subjectProgramPerfEvent:   "program.perf_event",
	subjectProgramCgroup:      "program.cgroup",
	subjectProgramSocket:      "program.socket",
	subjectProgramNetfilter:   "program.netfilter",
	subjectProgramLWT:         "program.lwt",
	subjectProgramLIRC:        "program.lirc",
	subjectProgramTracing:     "program.tracing",
	subjectProgramStructOps:   "program.struct_ops",
	subjectMapHash:            "map.hash",
	subjectMapArray:           "map.array",
	subjectMapRingBuffer:      "map.ring_buffer",
	subjectMapLPMTrie:         "map.lpm_trie",
	subjectMapQueueStackBloom: "map.queue_stack_bloom",
	subjectKptr:               "resource.kptr",
	subjectKernelSocket:       "resource.kernel_socket",
	subjectFile:               "resource.file",
	subjectArena:              "resource.arena",
	subjectOwnership:          "safety.ownership",
	subjectBounds:             "safety.bounds",
	subjectCORE:               "object.core",
	subjectSubprogramABI:      "object.subprogram_abi",
	subjectTarget:             "toolchain.target",
}

func subjectName(s testSubject) (string, bool) {
	if s <= subjectInvalid || int(s) >= len(testSubjectNames) {
		return "", false
	}
	name := testSubjectNames[s]
	return name, name != ""
}

// subject declares the primary behavior under test before any skip or failure path.
func subject(t *testing.T, s testSubject) {
	t.Helper()
	name, ok := subjectName(s)
	if !ok {
		t.Fatalf("invalid test subject %d", s)
	}
	t.Attr("test.subject", name)
}

// skipKind classifies why a test was skipped without altering Go's skip verdict.
type skipKind uint8

const (
	skipKindInvalid skipKind = iota
	skipKindCapability
	skipKindEnvironment
	skipKindDisabled
	skipKindPermission
	skipKindOptIn
	skipKindCount
)

var skipKindNames = [skipKindCount]string{
	skipKindCapability:  "capability",
	skipKindEnvironment: "environment",
	skipKindDisabled:    "disabled",
	skipKindPermission:  "permission",
	skipKindOptIn:       "opt_in",
}

func skipWithKind(t testing.TB, kind skipKind, capability, format string, args ...any) {
	t.Helper()
	if kind <= skipKindInvalid || int(kind) >= len(skipKindNames) || skipKindNames[kind] == "" {
		t.Fatalf("invalid skip kind %d", kind)
	}
	t.Attr("skip.kind", skipKindNames[kind])
	if kind == skipKindCapability && capability != "" {
		t.Attr("skip.capability", capability)
	}
	t.Skipf(format, args...)
}

func skipUnsupported(t testing.TB, capability, format string, args ...any) {
	t.Helper()
	skipWithKind(t, skipKindCapability, capability, format, args...)
}

func skipUnavailable(t testing.TB, format string, args ...any) {
	t.Helper()
	skipWithKind(t, skipKindEnvironment, "", format, args...)
}

func skipDisabled(t testing.TB, format string, args ...any) {
	t.Helper()
	skipWithKind(t, skipKindDisabled, "", format, args...)
}

func skipPermissionDenied(t testing.TB, format string, args ...any) {
	t.Helper()
	skipWithKind(t, skipKindPermission, "", format, args...)
}

func requireKernelTests(t testing.TB) {
	t.Helper()
	if os.Getenv("RURAQ_KERNEL_TESTS") != "1" {
		skipDisabled(t, "set RURAQ_KERNEL_TESTS=1 to run Linux BPF kernel verification tests")
	}
}

// compileOutcome records what a compilation boundary returned without conflating
// compilation acceptance with loading, verification, or test pass/fail.
type compileOutcome uint8

const (
	compileOutcomeInvalid compileOutcome = iota
	compileOutcomeAccepted
	compileOutcomeRejected
	compileOutcomeError
	compileOutcomeCount
)

var compileOutcomeNames = [compileOutcomeCount]string{
	compileOutcomeAccepted: "accepted",
	compileOutcomeRejected: "rejected",
	compileOutcomeError:    "error",
}

func recordCompileOutcome(t *testing.T, outcome compileOutcome) {
	t.Helper()
	if outcome <= compileOutcomeInvalid || int(outcome) >= len(compileOutcomeNames) || compileOutcomeNames[outcome] == "" {
		t.Fatalf("invalid compile outcome %d", outcome)
	}
	t.Attr("compiler.outcome", compileOutcomeNames[outcome])
}

// requireCompileRejection checks that compilation failed with the expected
// semantic diagnostic before recording a semantic rejection.
func requireCompileRejection(t *testing.T, err error, want string) {
	t.Helper()
	if err == nil {
		recordCompileOutcome(t, compileOutcomeAccepted)
		t.Fatalf("compilation succeeded, want rejection %q", want)
	}
	if !strings.Contains(err.Error(), want) {
		recordCompileOutcome(t, compileOutcomeError)
		t.Fatalf("compile error = %v, want %q", err, want)
	}
	recordCompileOutcome(t, compileOutcomeRejected)
}

func recordKernelObjectRoute(t *testing.T, route string) {
	t.Helper()
	if route != "object" && route != "cli" {
		t.Fatalf("invalid object route %q", route)
	}
	t.Attr("object.route", route)
}

func recordKernelObjectSource(t *testing.T, source string) {
	t.Helper()
	if source == "" {
		return
	}
	t.Attr("object.source", filepath.ToSlash(source))
}

func recordKernelObjectFixture(t *testing.T, fixture string) {
	t.Helper()
	if fixture == "" {
		return
	}
	t.Attr("object.fixture", filepath.ToSlash(fixture))
}

func normalizedKernelArch(machine string) string {
	switch strings.TrimSpace(strings.ToLower(machine)) {
	case "x86_64", "amd64":
		return "amd64"
	case "aarch64", "arm64":
		return "arm64"
	case "riscv64":
		return "riscv64"
	default:
		return strings.TrimSpace(strings.ToLower(machine))
	}
}

func recordKernelEnvironment(t *testing.T, release, arch, goVersion string) {
	t.Helper()
	if release != "" {
		t.Attr("kernel.release", release)
	}
	if arch != "" {
		t.Attr("kernel.arch", normalizedKernelArch(arch))
	}
	if goVersion != "" {
		t.Attr("go.version", goVersion)
	}
	if commit := strings.TrimSpace(os.Getenv("RURAQ_BUILD_COMMIT")); commit != "" {
		t.Attr("build.commit", commit)
	}
	if runID := strings.TrimSpace(os.Getenv("RURAQ_CI_RUN_ID")); runID != "" {
		t.Attr("ci.run.id", runID)
	}
	if attempt := strings.TrimSpace(os.Getenv("RURAQ_CI_RUN_ATTEMPT")); attempt != "" {
		t.Attr("ci.run.attempt", attempt)
	}
	if runURL := strings.TrimSpace(os.Getenv("RURAQ_CI_RUN_URL")); runURL != "" {
		t.Attr("ci.run.url", runURL)
	}
	if imgRef := strings.TrimSpace(os.Getenv("RURAQ_KERNEL_IMAGE_REF")); imgRef != "" {
		t.Attr("kernel.image.reference", imgRef)
	}
}

func recordKernelLSMActive(t *testing.T, active string) {
	t.Helper()
	if trimmed := strings.TrimSpace(active); trimmed != "" {
		t.Attr("kernel.lsm.active", trimmed)
	}
}

func recordFlowDissectorEncoding(t *testing.T, encoding string) {
	t.Helper()
	if encoding != "boolean" && encoding != "bpf_verdict" {
		t.Fatalf("invalid flow dissector encoding %q", encoding)
	}
	t.Attr("flow_dissector.result_encoding", encoding)
}

// recordCollection records canonical program, attach, map, helper, and kfunc
// facts observed in an already-parsed ebpf.CollectionSpec.
func recordCollection(t *testing.T, spec *ebpf.CollectionSpec) {
	t.Helper()
	if spec == nil {
		return
	}
	progTypes := make(map[string]struct{})
	attachTypes := make(map[string]struct{})
	targets := make(map[string]struct{})
	progInsns := make(map[string]struct{})
	mapTypes := make(map[string]struct{})
	helpers := make(map[string]struct{})
	kfuncs := make(map[string]struct{})
	uapiTypes := make(map[string]struct{})

	for _, prog := range spec.Programs {
		if prog == nil {
			continue
		}
		if prog.Type != ebpf.UnspecifiedProgram {
			if name := prog.Type.String(); name != "" && !strings.HasPrefix(name, "ProgramType(") {
				progTypes[name] = struct{}{}
			}
		}
		if prog.AttachType != ebpf.AttachNone {
			if name := prog.AttachType.String(); name != "" && name != "AttachNone" && !strings.HasPrefix(name, "AttachType(") {
				attachTypes[name] = struct{}{}
			}
		}
		if prog.AttachTo != "" {
			targets[prog.AttachTo] = struct{}{}
		}
		if n := len(prog.Instructions); n > 0 {
			progInsns[strconv.Itoa(n)] = struct{}{}
		}
		if ctxType := uapiContextTypeForProgram(prog.Type); ctxType != "" {
			uapiTypes[ctxType] = struct{}{}
		}
		for _, ins := range prog.Instructions {
			if relo := btf.CORERelocationMetadata(&ins); relo != nil {
				if name := coreRelocationTypeName(relo); name != "" {
					uapiTypes[name] = struct{}{}
				}
			}
			switch {
			case ins.IsBuiltinCall():
				fn := asm.BuiltinFunc(ins.Constant)
				if name := fn.String(); name != "" && !strings.HasPrefix(name, "BuiltinFunc(") {
					helpers[name] = struct{}{}
				}
			case ins.IsKfuncCall():
				if ref := ins.Reference(); ref != "" {
					kfuncs[ref] = struct{}{}
				}
			}
		}
	}
	for _, m := range spec.Maps {
		if m == nil || m.Type == ebpf.UnspecifiedMap {
			continue
		}
		if name := m.Type.String(); name != "" && !strings.HasPrefix(name, "MapType(") {
			mapTypes[name] = struct{}{}
		}
	}

	for _, v := range mapKeys(progTypes) {
		t.Attr("program.type", v)
	}
	for _, v := range mapKeys(attachTypes) {
		t.Attr("program.attach", v)
	}
	for _, v := range mapKeys(targets) {
		t.Attr("program.target", v)
	}
	for _, v := range mapKeys(progInsns) {
		t.Attr("program.insns", v)
	}
	for _, v := range mapKeys(mapTypes) {
		t.Attr("map.type", v)
	}
	for _, v := range mapKeys(helpers) {
		t.Attr("helper.name", v)
	}
	for _, v := range mapKeys(kfuncs) {
		t.Attr("kfunc.name", v)
	}
	for _, v := range mapKeys(uapiTypes) {
		t.Attr("uapi.type", v)
	}
}

func uapiContextTypeForProgram(kind ebpf.ProgramType) string {
	switch kind {
	case ebpf.XDP:
		return "xdp_md"
	case ebpf.SchedCLS, ebpf.SchedACT, ebpf.SocketFilter, ebpf.CGroupSKB, ebpf.LWTIn, ebpf.LWTOut, ebpf.LWTXmit, ebpf.LWTSeg6Local, ebpf.SkSKB, ebpf.FlowDissector:
		return "__sk_buff"
	case ebpf.CGroupSock:
		return "bpf_sock"
	case ebpf.CGroupSockAddr:
		return "bpf_sock_addr"
	case ebpf.CGroupSockopt:
		return "bpf_sockopt"
	case ebpf.SockOps:
		return "bpf_sock_ops"
	case ebpf.SkMsg:
		return "sk_msg_md"
	case ebpf.SkLookup:
		return "bpf_sk_lookup"
	case ebpf.SkReuseport:
		return "sk_reuseport_md"
	case ebpf.CGroupDevice:
		return "bpf_cgroup_dev_ctx"
	case ebpf.CGroupSysctl:
		return "bpf_sysctl"
	case ebpf.Netfilter:
		return "bpf_nf_ctx"
	case ebpf.PerfEvent:
		return "bpf_perf_event_data"
	case ebpf.Kprobe:
		return "bpf_user_pt_regs_t"
	default:
		return ""
	}
}

func coreRelocationTypeName(relo *btf.CORERelocation) string {
	if relo == nil {
		return ""
	}
	// CORERelocation.String() formats as:
	//   CORERelocation(<kind>, <GoTypeName>:"<TypeName>"[<accessor>], local_id=<id>)
	s := relo.String()
	_, afterKind, ok := strings.Cut(s, ", ")
	if !ok {
		return ""
	}
	typePart, _, ok := strings.Cut(afterKind, "[")
	if !ok {
		return ""
	}
	_, quoted, ok := strings.Cut(typePart, ":")
	if !ok {
		return ""
	}
	name, err := strconv.Unquote(quoted)
	if err != nil {
		return ""
	}
	return name
}

func recordGoParity(t *testing.T, matched bool) {
	t.Helper()
	if matched {
		t.Attr("go.parity", "matched")
		return
	}
	t.Attr("go.parity", "diverged")
}

func compileTestProgram(t *testing.T, path, entry string, kind ebpf.ProgramType) (*ebpf.ProgramSpec, error) {
	t.Helper()
	collection, err := testCompileCollection(path, entry, kind)
	if err != nil {
		return nil, err
	}
	return collection.Programs[entry], nil
}

const (
	kernelELFCacheEnv      = "RURAQ_ELF_CACHE_DIR"
	testCompilerCacheLimit = 48
)

var sharedTestCompiler struct {
	sync.Mutex
	compiler *Compiler
}

// cachedTestCompiler serializes cache selection only. Compiler package loads
// and lazy SSA builds synchronize their own state, so test compilations can run
// concurrently after obtaining the shared compiler.
func cachedTestCompiler() *Compiler {
	sharedTestCompiler.Lock()
	defer sharedTestCompiler.Unlock()
	c := sharedTestCompiler.compiler
	if c == nil || c.CachedPackageCount() >= testCompilerCacheLimit {
		c = newCompiler()
		sharedTestCompiler.compiler = c
	}
	return c
}

// artifactNeedsNativeKernelBTF reports whether the compiled ELF layout or BTF
// relocations depend on the running kernel's /sys/kernel/btf/vmlinux.
func artifactNeedsNativeKernelBTF(artifact kernelProgramArtifact, options *Options) bool {
	if options != nil && options.KernelBTF != nil {
		return true
	}
	switch artifact.kind {
	case ebpf.Tracing, ebpf.LSM, ebpf.StructOps, ebpf.Extension:
		return true
	}
	cleanSrc := filepath.ToSlash(filepath.Clean(artifact.source))
	for _, btfDep := range []string{"channels.go", "async.go", "objects.go"} {
		if strings.HasSuffix(cleanSrc, "/"+btfDep) || cleanSrc == btfDep {
			return true
		}
	}
	if options != nil && options.Section != "" {
		for _, prefix := range []string{
			"fentry", "fexit", "fmod_ret", "freplace", "lsm", "struct_ops", "iter/", "tp_btf/",
		} {
			if strings.HasPrefix(options.Section, prefix) {
				return true
			}
		}
	}
	return false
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
	payload := fmt.Sprintf("v1\x00%s\x00%s\x00%d\x00%s\x00%s\x00%t\x00%t",
		filepath.ToSlash(filepath.Clean(artifact.source)),
		artifact.entry,
		artifact.kind,
		license,
		section,
		enableBTF,
		enableCORE,
	)
	return sha256Hex([]byte(payload))
}

func readCachedKernelELF(artifact kernelProgramArtifact, options *Options) ([]byte, bool) {
	cacheDir := os.Getenv(kernelELFCacheEnv)
	if cacheDir == "" || artifactNeedsNativeKernelBTF(artifact, options) {
		return nil, false
	}
	path := filepath.Join(cacheDir, kernelELFCacheKey(artifact, options)+".o")
	data, err := os.ReadFile(path)
	if err != nil {
		return nil, false
	}
	return data, true
}

func writeCachedKernelELF(artifact kernelProgramArtifact, options *Options, object []byte) error {
	cacheDir := os.Getenv(kernelELFCacheEnv)
	if cacheDir == "" || artifactNeedsNativeKernelBTF(artifact, options) {
		return nil
	}
	path := filepath.Join(cacheDir, kernelELFCacheKey(artifact, options)+".o")
	return writeContentAddressedFile(path, object)
}

func testCompilerFor(path string) *Compiler {
	absPath, err := filepath.Abs(path)
	if err != nil {
		return newCompiler()
	}
	fixtureRoot, err := filepath.Abs("testdata")
	if err != nil {
		return newCompiler()
	}
	relative, err := filepath.Rel(fixtureRoot, absPath)
	if err != nil || relative == "." || relative == ".." || strings.HasPrefix(relative, ".."+string(filepath.Separator)) {
		return newCompiler()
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

const (
	testXDPDrop    = 1
	testXDPPass    = 2
	testTCOK       = 0
	testTCShot     = 2
	testTCRedirect = 7
)

func networkTestRunPacket(data []byte) []byte {
	const minFrameLength = 14
	if len(data) >= minFrameLength {
		return data
	}
	packet := make([]byte, minFrameLength)
	copy(packet, data)
	return packet
}

func xdpPacketWords(words ...uint32) []byte {
	packet := make([]byte, len(words)*4)
	for index, word := range words {
		binary.LittleEndian.PutUint32(packet[index*4:], word)
	}
	return networkTestRunPacket(packet)
}

func permissionUnavailable(err error) bool {
	var verifierError *ebpf.VerifierError
	if errors.As(err, &verifierError) {
		return false
	}
	return errors.Is(err, unix.EPERM) || errors.Is(err, unix.EACCES)
}

func TestNetworkTestRunPacket(t *testing.T) {
	short := []byte{1, 2, 3}
	got := networkTestRunPacket(short)
	if len(got) != 14 {
		t.Fatalf("padded packet length = %d, want 14", len(got))
	}
	if !bytes.Equal(got[:len(short)], short) {
		t.Fatalf("padded packet prefix = %v, want %v", got[:len(short)], short)
	}
	if !bytes.Equal(got[len(short):], make([]byte, 14-len(short))) {
		t.Fatalf("padded packet suffix = %v, want zeroes", got[len(short):])
	}

	frame := make([]byte, 14)
	if got := networkTestRunPacket(frame); &got[0] != &frame[0] {
		t.Fatal("packet at minimum frame length was unexpectedly copied")
	}
}

type kernelTraceEvent struct {
	PID   uint32
	Kind  uint32
	Value uint64
}

func readSingleKernelTraceEvent(t *testing.T, reader *ringbuf.Reader, want kernelTraceEvent) {
	t.Helper()

	reader.SetDeadline(time.Now().Add(3 * time.Second))
	matched := 0
	for {
		record, err := reader.Read()
		if err != nil {
			if errors.Is(err, os.ErrDeadlineExceeded) {
				break
			}
			t.Fatalf("read tracepoint event: %v", err)
		}
		if len(record.RawSample) != 16 {
			t.Fatalf("tracepoint event size = %d, want 16", len(record.RawSample))
		}
		got := kernelTraceEvent{
			PID:   binary.NativeEndian.Uint32(record.RawSample[:4]),
			Kind:  binary.NativeEndian.Uint32(record.RawSample[4:8]),
			Value: binary.NativeEndian.Uint64(record.RawSample[8:16]),
		}
		if got.PID != want.PID {
			continue
		}
		matched++
		if got != want {
			t.Fatalf("tracepoint event = %+v, want %+v", got, want)
		}
		if matched > 1 {
			t.Fatalf("tracepoint emitted multiple events for pid %d; want exactly one", want.PID)
		}
		reader.SetDeadline(time.Now().Add(50 * time.Millisecond))
	}
	if matched != 1 {
		t.Fatalf("matching tracepoint event count = %d, want exactly one event %+v", matched, want)
	}
}

func kernelTestProgram(t *testing.T, source, entry string, kind ebpf.ProgramType, options ebpf.ProgramOptions) (*ebpf.Program, error) {
	t.Helper()
	artifact := kernelProgramArtifact{source: source, entry: entry, kind: kind}
	collection, err := loadKernelTestCollection(t, artifact, &Options{License: "GPL"}, options)
	if err != nil {
		return nil, err
	}
	program := collection.Programs[entry]
	if program == nil {
		return nil, FormatError("kernel collection has no program %q", entry)
	}
	return program, nil
}

func kernelTestCollection(t *testing.T, source, entry string, kind ebpf.ProgramType, compilationOptions ...*Options) (*ebpf.Collection, error) {
	t.Helper()
	options := &Options{License: "GPL"}
	switch len(compilationOptions) {
	case 0:
	case 1:
		if compilationOptions[0] != nil {
			options = compilationOptions[0]
		}
	default:
		return nil, FormatError("expected at most one set of compiler options for %s", entry)
	}
	artifact := kernelProgramArtifact{source: source, entry: entry, kind: kind}
	return loadKernelTestCollection(t, artifact, options, ebpf.ProgramOptions{})
}

type kernelProgramArtifact struct {
	source string
	entry  string
	kind   ebpf.ProgramType
}

var testKernelBTF = sync.OnceValues(btf.LoadKernelSpec)

func kernelTestObject(t *testing.T, artifact kernelProgramArtifact, options *Options) ([]byte, error) {
	t.Helper()
	profile := os.Getenv(kernelVMProfilesEnv) == "1"

	if !profile {
		if cached, ok := readCachedKernelELF(artifact, options); ok {
			recordCompileOutcome(t, compileOutcomeAccepted)
			logKernelObjectFootprint(t, artifact.entry, cached)
			recordKernelObject(t, cached, artifact.entry)
			recordKernelObjectRoute(t, "object")
			recordKernelObjectSource(t, artifact.source)
			return cached, nil
		}
	}

	// These fixtures target the test kernel. Supply its reference explicitly
	// for contracts whose ELF symbols vary with the native ABI.
	if options != nil && options.KernelBTF == nil && artifactNeedsNativeKernelBTF(artifact, options) {
		reference, err := testKernelBTF()
		if err != nil {
			return nil, WrapError("read reference BTF for kernel test object", err)
		}
		resolved := *options
		resolved.KernelBTF = reference
		options = &resolved
	}
	started := time.Now()
	object, metrics, err := compileKernelObject(artifact, options, profile)
	if err != nil {
		recordCompileOutcome(t, compileOutcomeError)
		return nil, WrapError(fmt.Sprintf("compile %s ELF", artifact.entry), err)
	}
	recordCompileOutcome(t, compileOutcomeAccepted)
	for _, function := range metrics {
		t.Logf("profile phase=backend entry=%s function=%s slots=%d instructions=%d normalize-requests=%d normalize-insns=%d normalize-insns-elided=%d reg-moves=%d stack-loads=%d stack-stores=%d stack=%d stack-values=%d scalar-spill-values=%d scalar-spill-slots=%d",
			artifact.entry, function.function, function.instructionSlots, function.instructionCount,
			function.normalizationRequests, function.normalizationInstructions, function.normalizationElided,
			function.registerMoves, function.stackLoads, function.stackStores, function.stackBytes,
			function.ssaStackValues, function.scalarSpillValues, function.scalarSpillSlots)
	}
	logKernelPhase(t, "compile", artifact.entry, time.Since(started))
	logKernelObjectFootprint(t, artifact.entry, object)

	if !profile {
		_ = writeCachedKernelELF(artifact, options, object)
	}

	recordKernelObject(t, object, artifact.entry)
	recordKernelObjectRoute(t, "object")
	recordKernelObjectSource(t, artifact.source)
	return object, nil
}

func compileKernelObject(artifact kernelProgramArtifact, options *Options, metrics bool) ([]byte, []backendMetrics, error) {
	path := kernelCompilePath(artifact.source)
	return testCompilerFor(path).compileObjectInternal(path, artifact.entry, artifact.kind, options, metrics)
}

func kernelCompilePath(source string) string {
	if filepath.IsAbs(source) {
		return source
	}
	clean := filepath.ToSlash(filepath.Clean(source))
	if strings.HasPrefix(clean, "internal/testdata/") {
		return filepath.Join("..", filepath.FromSlash(clean))
	}
	return source
}

func kernelRepositoryRoot() (string, error) {
	directory, err := os.Getwd()
	if err != nil {
		return "", WrapError("get working directory", err)
	}
	for {
		if info, err := os.Stat(filepath.Join(directory, "go.mod")); err == nil && !info.IsDir() {
			return directory, nil
		} else if err != nil && !errors.Is(err, os.ErrNotExist) {
			return "", WrapError(fmt.Sprintf("inspect module file in %q", directory), err)
		}
		parent := filepath.Dir(directory)
		if parent == directory {
			break
		}
		directory = parent
	}
	return "", errors.New("could not find repository go.mod")
}

func packageObjectEntries(obj PackageObject) []string {
	if len(obj.Programs) > 0 {
		entries := make([]string, 0, len(obj.Programs))
		for _, p := range obj.Programs {
			if p.Entry != "" {
				entries = append(entries, p.Entry)
			}
		}
		if len(entries) > 0 {
			return entries
		}
	}
	if obj.Entry != "" {
		return []string{obj.Entry}
	}
	return nil
}

func recordKernelObject(t *testing.T, object []byte, entries ...string) {
	t.Helper()
	digest := sha256Hex(object)
	dir := os.Getenv("RURAQ_ARTIFACT_DIR")
	if dir == "" {
		dir = t.ArtifactDir()
	}
	if err := writeContentAddressedFile(filepath.Join(dir, digest+".o"), object); err != nil {
		t.Fatalf("save kernel ELF (%s): %v", strings.Join(entries, ","), err)
	}
	recordKernelRelease(t)
	seen := make(map[string]struct{}, len(entries))
	for _, entry := range entries {
		if entry == "" {
			continue
		}
		seen[entry] = struct{}{}
	}
	for _, entry := range mapKeys(seen) {
		t.Attr("object.entry", entry)
	}
	t.Attr("object.sha256", digest)
}

func recordKernelRelease(t *testing.T) {
	t.Helper()
	var uts unix.Utsname
	if err := unix.Uname(&uts); err != nil {
		t.Fatalf("read kernel release for artifact: %v", err)
	}
	t.Attr("kernel.release", unix.ByteSliceToString(uts.Release[:]))
}

func writeContentAddressedFile(path string, contents []byte) error {
	file, err := os.CreateTemp(filepath.Dir(path), ".artifact-*")
	if err != nil {
		return WrapError(fmt.Sprintf("create temporary file for content-addressed object %q", path), err)
	}
	defer os.Remove(file.Name())
	if _, err := file.Write(contents); err != nil {
		_ = file.Close()
		return WrapError(fmt.Sprintf("write content-addressed object %q", path), err)
	}
	if err := file.Close(); err != nil {
		return WrapError(fmt.Sprintf("close content-addressed object %q", path), err)
	}

	// Publish the complete file without replacing a concurrent writer's file.
	if err := os.Link(file.Name(), path); err == nil {
		return nil
	} else if !errors.Is(err, os.ErrExist) {
		return WrapError(fmt.Sprintf("publish content-addressed object %q", path), err)
	}
	info, err := os.Lstat(path)
	if err != nil {
		return WrapError(fmt.Sprintf("stat existing content-addressed object %q", path), err)
	}
	if !info.Mode().IsRegular() {
		return FormatError("existing content-addressed object %q is not a regular file", path)
	}
	existing, err := os.ReadFile(path)
	if err != nil {
		return WrapError(fmt.Sprintf("read existing content-addressed object %q", path), err)
	}
	if !bytes.Equal(existing, contents) {
		return FormatError("existing content-addressed object %q does not match its digest", path)
	}
	return nil
}

func TestKernelArtifactContentAddressing(t *testing.T) {
	t.Setenv("RURAQ_ARTIFACT_DIR", "")
	firstObject := []byte("first serialized ELF")
	secondObject := []byte("second serialized ELF")
	recordKernelObject(t, firstObject, "first")
	recordKernelObject(t, firstObject, "first")
	recordKernelObject(t, secondObject, "second")

	dir := t.ArtifactDir()
	for _, object := range [][]byte{firstObject, secondObject} {
		path := filepath.Join(dir, sha256Hex(object)+".o")
		got, err := os.ReadFile(path)
		if err != nil {
			t.Fatalf("read content-addressed object %s: %v", path, err)
		}
		if !bytes.Equal(got, object) {
			t.Errorf("object %s = %q, want %q", path, got, object)
		}
	}
	entries, err := os.ReadDir(dir)
	if err != nil {
		t.Fatal(err)
	}
	if len(entries) != 2 {
		t.Errorf("artifact files = %d, want two objects", len(entries))
	}
	path := filepath.Join(dir, sha256Hex(firstObject)+".o")
	if err := writeContentAddressedFile(path, secondObject); err == nil {
		t.Error("overwriting the first object's content-addressed path succeeded")
	}
}

func TestKernelArtifactConcurrentPublication(t *testing.T) {
	dir := t.TempDir()
	t.Setenv("RURAQ_ARTIFACT_DIR", dir)
	object := bytes.Repeat([]byte("serialized ELF"), 1<<16)
	path := filepath.Join(dir, sha256Hex(object)+".o")

	const writers = 8
	start := make(chan struct{})
	results := make(chan error, writers)
	for range writers {
		go func() {
			<-start
			results <- writeContentAddressedFile(path, object)
		}()
	}
	close(start)
	for range writers {
		if err := <-results; err != nil {
			t.Errorf("publish identical object: %v", err)
		}
	}
	recordKernelObject(t, object, "entry")

	entries, err := os.ReadDir(dir)
	if err != nil {
		t.Fatal(err)
	}
	if len(entries) != 1 || entries[0].Name() != filepath.Base(path) {
		t.Errorf("artifact directory contains %v, want only %s", entries, filepath.Base(path))
	}
}

func loadKernelTestCollection(t *testing.T, artifact kernelProgramArtifact, compilation *Options, loading ebpf.ProgramOptions, cleanupOwner ...*testing.T) (*ebpf.Collection, error) {
	t.Helper()
	object, err := kernelTestObject(t, artifact, compilation)
	if err != nil {
		return nil, err
	}
	spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		return nil, WrapError(fmt.Sprintf("parse %s ELF through Cilium", artifact.entry), err)
	}
	recordCollection(t, spec)
	loading.LogLevel |= ebpf.LogLevelStats
	loadStarted := time.Now()
	collection, err := ebpf.NewCollectionWithOptions(spec, ebpf.CollectionOptions{Programs: loading})
	logKernelPhase(t, "load", artifact.entry, time.Since(loadStarted))
	recordKernelVerifierOutcome(t, err)
	if err != nil {
		return nil, WrapError(fmt.Sprintf("load kernel collection for %s:\n%s", artifact.entry, formatKernelLoadError(err)), err)
	}
	owner := t
	if len(cleanupOwner) != 0 && cleanupOwner[0] != nil {
		owner = cleanupOwner[0]
	}
	owner.Cleanup(collection.Close)
	recordKernelVerifierStats(t, artifact.entry, collection.Programs[artifact.entry])
	return collection, nil
}

func recordKernelVerifierOutcome(t *testing.T, err error) {
	t.Helper()
	if err == nil {
		t.Attr("verifier.outcome", "accepted")
		return
	}
	var verifier *ebpf.VerifierError
	if errors.As(err, &verifier) {
		t.Attr("verifier.outcome", "rejected")
	}
}

func kernelTestXDPProgram(t *testing.T, source, entry string, cleanupOwner ...*testing.T) (*ebpf.Program, error) {
	t.Helper()
	artifact := kernelProgramArtifact{source: source, entry: entry, kind: ebpf.XDP}
	collection, err := loadKernelTestCollection(t, artifact, &Options{License: "GPL"}, ebpf.ProgramOptions{}, cleanupOwner...)
	if err != nil {
		return nil, err
	}
	program := collection.Programs[entry]
	if program == nil {
		return nil, FormatError("loaded collection has no XDP program %q", entry)
	}
	return program, nil
}

type verifierStats struct {
	processedInsns int
	totalStates    int
}

func parseVerifierStats(log string) (verifierStats, bool) {
	var stats verifierStats
	var found bool
	for line := range strings.SplitSeq(log, "\n") {
		if after, ok := strings.CutPrefix(strings.TrimSpace(line), "processed "); ok {
			if _, err := fmt.Sscanf(after, "%d insns", &stats.processedInsns); err == nil {
				found = true
			}
		}
		if _, after, ok := strings.Cut(line, "total_states "); ok {
			_, _ = fmt.Sscanf(after, "%d", &stats.totalStates)
		}
	}
	return stats, found
}

func recordKernelVerifierStats(t *testing.T, entry string, program *ebpf.Program) {
	t.Helper()
	if program == nil {
		return
	}
	if stats, ok := parseVerifierStats(program.VerifierLog); ok {
		t.Attr("verifier.insns", strconv.Itoa(stats.processedInsns))
		t.Attr("verifier.states", strconv.Itoa(stats.totalStates))
	}
	if os.Getenv(kernelVMProfilesEnv) == "1" {
		t.Logf("profile phase=verifier entry=%s stats=%s", entry, strings.TrimSpace(program.VerifierLog))
	}
}

func TestParseVerifierStats(t *testing.T) {
	log := "processed 142 insns (limit 1000000) max_states_per_insn 1 total_states 9 peak_states 9 mark_read 3\n"
	stats, ok := parseVerifierStats(log)
	if !ok || stats.processedInsns != 142 || stats.totalStates != 9 {
		t.Fatalf("parseVerifierStats() = (%+v, %v), want ({142 9}, true)", stats, ok)
	}
	if _, ok := parseVerifierStats("no stats here"); ok {
		t.Fatal("parseVerifierStats() unexpectedly matched unrelated log")
	}
}

func logKernelPhase(t *testing.T, phase, entry string, elapsed time.Duration) {
	t.Helper()
	if os.Getenv(kernelVMProfilesEnv) == "1" {
		t.Logf("profile phase=%s entry=%s elapsed=%s", phase, entry, elapsed)
	}
}

func kernelProgramTest(t *testing.T, program *ebpf.Program, packet []byte) (uint32, []byte, error) {
	t.Helper()
	started := time.Now()
	result, output, err := program.Test(packet)
	logKernelPhase(t, "run", t.Name(), time.Since(started))
	recordKernelRunCall(t, err)
	return result, output, err
}

func kernelProgramResult(t *testing.T, program *ebpf.Program, packet []byte) (uint32, error) {
	t.Helper()
	if len(packet) < 4 {
		return 0, FormatError("XDP result packet length = %d, want at least 4", len(packet))
	}
	input := bytes.Clone(packet)
	action, output, err := kernelProgramTest(t, program, packet)
	if err != nil {
		return 0, err
	}
	if action != uint32(testXDPPass) {
		return 0, FormatError("XDP action = %d, want pass (%d)", action, testXDPPass)
	}
	if len(output) != len(input) {
		return 0, FormatError("XDP output packet length = %d, want %d", len(output), len(input))
	}
	result := binary.NativeEndian.Uint32(output[:4])
	want := bytes.Clone(input)
	binary.NativeEndian.PutUint32(want[:4], result)
	if !bytes.Equal(output, want) {
		return 0, FormatError("XDP output packet = %x, want input packet with result at bytes [0:4] = %x", output, want)
	}
	return result, nil
}

func kernelProgramRun(t *testing.T, program *ebpf.Program, options *ebpf.RunOptions) (uint32, error) {
	t.Helper()
	started := time.Now()
	result, err := program.Run(options)
	logKernelPhase(t, "run", t.Name(), time.Since(started))
	recordKernelRunCall(t, err)
	return result, err
}

// A returned call says execution was observed; the test's assertions decide
// whether that execution produced the expected result.
func recordKernelRunCall(t *testing.T, err error) {
	t.Helper()
	if err != nil {
		t.Attr("run.outcome", "error")
		return
	}
	t.Attr("run.outcome", "returned")
}

func logKernelObjectFootprint(t *testing.T, entry string, object []byte) {
	t.Helper()
	if os.Getenv(kernelVMProfilesEnv) != "1" {
		return
	}
	inspection, err := InspectELF(object)
	if err != nil {
		t.Fatalf("read ELF footprint for %s: %v", entry, err)
	}
	var instructions, slots, mapValueBytes uint64
	for _, program := range inspection.Programs {
		instructions += uint64(program.Instructions)
		slots += program.InstructionSlots
	}
	for _, mapSpec := range inspection.Maps {
		mapValueBytes += uint64(mapSpec.ValueSize) * uint64(mapSpec.MaxEntries)
	}
	t.Logf("profile phase=object-footprint entry=%q elf_bytes=%d btf_bytes=%d btf_ext_bytes=%d instructions=%d instruction_slots=%d instruction_scope=sum_of_linked_programs map_value_bytes_lower_bound=%d",
		entry, len(object), inspectedSectionSize(inspection.Sections, ".BTF"), inspectedSectionSize(inspection.Sections, ".BTF.ext"), instructions, slots, mapValueBytes)
}

func inspectedSectionSize(sections []ELFSectionInfo, name string) uint64 {
	for _, section := range sections {
		if section.Name == name {
			return section.Size
		}
	}
	return 0
}

func mapKeys[V any](values map[string]V) []string {
	keys := make([]string, 0, len(values))
	for key := range values {
		keys = append(keys, key)
	}
	sort.Strings(keys)
	return keys
}

func isValidSemanticIdentifier(s string) bool {
	if s == "" {
		return false
	}
	parts := strings.Split(s, ".")
	if len(parts) < 2 {
		return false
	}
	for _, part := range parts {
		if part == "" {
			return false
		}
		for i := 0; i < len(part); i++ {
			c := part[i]
			if !((c >= 'a' && c <= 'z') || (c >= '0' && c <= '9') || c == '_') {
				return false
			}
		}
	}
	return true
}

func TestEvidenceSubjectVocabulary(t *testing.T) {
	if name, ok := subjectName(subjectInvalid); ok || name != "" {
		t.Fatalf("subjectName(subjectInvalid) = (%q, %v), want empty/false", name, ok)
	}
	if name, ok := subjectName(subjectCount); ok || name != "" {
		t.Fatalf("subjectName(subjectCount) = (%q, %v), want empty/false", name, ok)
	}
	if name, ok := subjectName(testSubject(255)); ok || name != "" {
		t.Fatalf("subjectName(255) = (%q, %v), want empty/false", name, ok)
	}

	seen := make(map[string]testSubject, subjectCount)
	for s := subjectInvalid + 1; s < subjectCount; s++ {
		name, ok := subjectName(s)
		if !ok || name == "" {
			t.Fatalf("subject %d has no wire name", s)
		}
		if !isValidSemanticIdentifier(name) {
			t.Fatalf("subject %d wire name %q is not a valid dot-separated lower_snake_case identifier", s, name)
		}
		if strings.HasPrefix(name, "ruraq.") {
			t.Fatalf("subject %d wire name %q must not repeat ruraq prefix", s, name)
		}
		if prev, dup := seen[name]; dup {
			t.Fatalf("duplicate subject wire name %q for %d and %d", name, prev, s)
		}
		seen[name] = s
	}
}

func TestEvidenceSkipClassification(t *testing.T) {
	for k := skipKindInvalid + 1; k < skipKindCount; k++ {
		if skipKindNames[k] == "" {
			t.Fatalf("skipKind %d has empty wire name", k)
		}
	}
	if skipKindNames[skipKindInvalid] != "" {
		t.Fatalf("skipKindInvalid must have empty wire name, got %q", skipKindNames[skipKindInvalid])
	}

	t.Run("capability", func(t *testing.T) {
		skipUnsupported(t, "test_capability", "simulated unsupported capability")
		t.Fatal("skipUnsupported returned unexpectedly")
	})
	t.Run("environment", func(t *testing.T) {
		skipUnavailable(t, "simulated unavailable environment")
		t.Fatal("skipUnavailable returned unexpectedly")
	})
	t.Run("disabled", func(t *testing.T) {
		skipDisabled(t, "simulated disabled test")
		t.Fatal("skipDisabled returned unexpectedly")
	})
	t.Run("permission", func(t *testing.T) {
		skipPermissionDenied(t, "simulated permission denial")
		t.Fatal("skipPermissionDenied returned unexpectedly")
	})
}

func TestEvidenceCompileOutcome(t *testing.T) {
	for o := compileOutcomeInvalid + 1; o < compileOutcomeCount; o++ {
		if compileOutcomeNames[o] == "" {
			t.Fatalf("compileOutcome %d has empty wire name", o)
		}
	}
	if compileOutcomeNames[compileOutcomeInvalid] != "" {
		t.Fatalf("compileOutcomeInvalid must have empty wire name, got %q", compileOutcomeNames[compileOutcomeInvalid])
	}

	// Verify semantic rejection matches only the intended diagnostic.
	requireCompileRejection(t, errors.New("ruraq: kptr field cannot be written directly"), "kptr field cannot be written")
}

func TestEvidenceCollectionFacts(t *testing.T) {
	spec := &ebpf.CollectionSpec{
		Programs: map[string]*ebpf.ProgramSpec{
			"EntryA": {
				Type:       ebpf.XDP,
				AttachType: ebpf.AttachXDP,
				Instructions: asm.Instructions{
					asm.FnMapLookupElem.Call(),
					asm.Instruction{
						OpCode:   asm.OpCode(asm.JumpClass).SetJumpOp(asm.Call),
						Src:      asm.PseudoKfuncCall,
						Constant: 0,
					}.WithReference("bpf_ksock_create"),
					asm.Return(),
				},
			},
			"EntryB": {
				Type:       ebpf.LSM,
				AttachType: ebpf.AttachLSMMac,
				AttachTo:   "file_open",
				Instructions: asm.Instructions{
					asm.FnGetCurrentPidTgid.Call(),
					asm.Return(),
				},
			},
		},
		Maps: map[string]*ebpf.MapSpec{
			"events": {Type: ebpf.RingBuf},
			"state":  {Type: ebpf.Hash},
		},
	}
	recordCollection(t, spec)
	// Also verify CO-RE relocation UAPI type extraction and helper/instruction counts on a compiled object.
	if obj, err := testCompileObject("testdata/core_task_portability.go", "CoreTaskPortability", ebpf.TracePoint, &Options{License: "GPL", EnableBTF: true, EnableCORE: true}); err != nil {
		t.Fatalf("compile core_task_portability: %v", err)
	} else if coreSpec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(obj)); err != nil {
		t.Fatalf("parse core_task_portability ELF: %v", err)
	} else {
		recordCollection(t, coreSpec)
		prog := coreSpec.Programs["CoreTaskPortability"]
		if prog == nil || len(prog.Instructions) == 0 {
			t.Fatalf("missing CoreTaskPortability program instructions")
		}
		foundTask := false
		for _, ins := range prog.Instructions {
			if relo := btf.CORERelocationMetadata(&ins); relo != nil && coreRelocationTypeName(relo) == "task_struct" {
				foundTask = true
				break
			}
		}
		if !foundTask {
			t.Fatalf("CoreTaskPortability did not expose task_struct CO-RE relocation metadata")
		}
	}
	if got := uapiContextTypeForProgram(ebpf.XDP); got != "xdp_md" {
		t.Fatalf("uapiContextTypeForProgram(XDP) = %q, want xdp_md", got)
	}
	// Also verify nil spec is a safe no-op and verifier outcome distinguishes
	// verifier errors from ordinary loader errors.
	recordCollection(t, nil)
	recordKernelVerifierOutcome(t, nil)
	recordKernelVerifierOutcome(t, errors.New("ordinary loader error"))
	recordKernelVerifierOutcome(t, &ebpf.VerifierError{})
	recordGoParity(t, true)
}

func TestEvidenceConventions(t *testing.T) {
	authorizedAttrFuncs := map[string]bool{
		"subject":                     true,
		"skipWithKind":                true,
		"recordCompileOutcome":        true,
		"recordKernelObject":          true,
		"recordKernelObjectRoute":     true,
		"recordKernelObjectSource":    true,
		"recordKernelObjectFixture":   true,
		"recordKernelRelease":         true,
		"recordKernelEnvironment":     true,
		"recordKernelLSMActive":       true,
		"recordFlowDissectorEncoding": true,
		"recordCollection":            true,
		"recordKernelVerifierOutcome": true,
		"recordKernelVerifierStats":   true,
		"recordKernelRunCall":           true,
		"recordGoParity":                true,
		"RecordStdlibAuditSymbol":       true,
		"RecordStdlibAuditCompiler":     true,
		"RecordStdlibAuditError":        true,
		"RecordStdlibAuditCapability":   true,
		"RecordStdlibAuditRun":          true,
		"RecordStdlibAuditSummary":      true,
	}
	authorizedSkipFuncs := map[string]bool{
		"skipWithKind": true,
	}

	entries, err := os.ReadDir(".")
	if err != nil {
		t.Fatalf("read internal directory: %v", err)
	}

	fset := token.NewFileSet()
	referencedSubjects := make(map[string]bool)

	for _, entry := range entries {
		if entry.IsDir() || !strings.HasSuffix(entry.Name(), "_test.go") {
			continue
		}
		file, err := parser.ParseFile(fset, entry.Name(), nil, 0)
		if err != nil {
			t.Fatalf("parse %s: %v", entry.Name(), err)
		}

		for _, decl := range file.Decls {
			fn, ok := decl.(*ast.FuncDecl)
			if !ok || fn.Body == nil {
				continue
			}
			funcName := fn.Name.Name
			testingParams := collectTestingParamNames(fn.Type.Params)

			// Walk function body, tracking nested func literals that may also declare testing params.
			var inspectNode func(n ast.Node, params map[string]bool)
			inspectNode = func(n ast.Node, params map[string]bool) {
				if n == nil {
					return
				}
				switch node := n.(type) {
				case *ast.FuncLit:
					nested := make(map[string]bool, len(params))
					for k, v := range params {
						nested[k] = v
					}
					for k, v := range collectTestingParamNames(node.Type.Params) {
						nested[k] = v
					}
					inspectNode(node.Body, nested)
					return
				case *ast.CallExpr:
					if sel, ok := node.Fun.(*ast.SelectorExpr); ok {
						if ident, ok := sel.X.(*ast.Ident); ok && params[ident.Name] {
							pos := fset.Position(node.Pos())
							switch sel.Sel.Name {
							case "Attr":
								if entry.Name() != "helpers_test.go" || !authorizedAttrFuncs[funcName] {
									t.Errorf("%s:%d: unauthorized direct %s.Attr call in %s", entry.Name(), pos.Line, ident.Name, funcName)
								}
								if len(node.Args) >= 1 {
									if lit, ok := node.Args[0].(*ast.BasicLit); ok && lit.Kind == token.STRING {
										val := strings.Trim(lit.Value, "\"`")
										if strings.HasPrefix(val, "ruraq.") {
											t.Errorf("%s:%d: legacy ruraq.* attribute key %q in %s", entry.Name(), pos.Line, val, funcName)
										}
									}
								}
							case "Skip", "Skipf", "SkipNow":
								if entry.Name() != "helpers_test.go" || !authorizedSkipFuncs[funcName] {
									t.Errorf("%s:%d: unauthorized direct %s.%s call in %s", entry.Name(), pos.Line, ident.Name, sel.Sel.Name, funcName)
								}
							}
						}
					}
					if isSubjectCallExpr(node) && len(node.Args) == 2 {
						switch arg := node.Args[1].(type) {
						case *ast.Ident:
							referencedSubjects[arg.Name] = true
						case *ast.SelectorExpr:
							if strings.HasPrefix(arg.Sel.Name, "Subject") {
								referencedSubjects["subject"+strings.TrimPrefix(arg.Sel.Name, "Subject")] = true
							}
						}
					}
				}
				ast.Inspect(n, func(child ast.Node) bool {
					if child == n {
						return true
					}
					if _, isLit := child.(*ast.FuncLit); isLit {
						inspectNode(child, params)
						return false
					}
					if _, isCall := child.(*ast.CallExpr); isCall {
						inspectNode(child, params)
						return false
					}
					return true
				})
			}
			inspectNode(fn.Body, testingParams)

			// Every TestKernel_* function must declare its subject at the top.
			if strings.HasPrefix(funcName, "TestKernel_") {
				if !hasLeadingSubjectCall(fn.Body) {
					pos := fset.Position(fn.Pos())
					t.Errorf("%s:%d: %s must call subject(t, ...) as its first statement before any skip or failure path", entry.Name(), pos.Line, funcName)
				}
			}
		}
	}

	// Verify no declared subject constant is unused.
	// Parse helpers_test.go const block to collect declared subject constant names.
	helpersFile, err := parser.ParseFile(fset, "helpers_test.go", nil, 0)
	if err != nil {
		t.Fatalf("parse helpers_test.go: %v", err)
	}
	for _, decl := range helpersFile.Decls {
		gen, ok := decl.(*ast.GenDecl)
		if !ok || gen.Tok != token.CONST {
			continue
		}
		for _, spec := range gen.Specs {
			vs, ok := spec.(*ast.ValueSpec)
			if !ok {
				continue
			}
			for _, name := range vs.Names {
				if strings.HasPrefix(name.Name, "subject") && name.Name != "subjectInvalid" && name.Name != "subjectCount" {
					if !referencedSubjects[name.Name] {
						t.Errorf("declared subject constant %s is unused in internal/*_test.go", name.Name)
					}
				}
			}
		}
	}
}

func collectTestingParamNames(params *ast.FieldList) map[string]bool {
	names := make(map[string]bool)
	if params == nil {
		return names
	}
	for _, field := range params.List {
		if !isTestingType(field.Type) {
			continue
		}
		for _, name := range field.Names {
			names[name.Name] = true
		}
	}
	return names
}

func isTestingType(expr ast.Expr) bool {
	if star, ok := expr.(*ast.StarExpr); ok {
		expr = star.X
	}
	sel, ok := expr.(*ast.SelectorExpr)
	if !ok {
		return false
	}
	pkg, ok := sel.X.(*ast.Ident)
	if !ok || pkg.Name != "testing" {
		return false
	}
	switch sel.Sel.Name {
	case "T", "B", "F", "TB":
		return true
	}
	return false
}

func isSubjectCallExpr(call *ast.CallExpr) bool {
	switch fun := call.Fun.(type) {
	case *ast.Ident:
		return fun.Name == "subject"
	case *ast.SelectorExpr:
		pkg, ok := fun.X.(*ast.Ident)
		return ok && pkg.Name == "internal" && fun.Sel.Name == "Subject"
	default:
		return false
	}
}

func hasLeadingSubjectCall(body *ast.BlockStmt) bool {
	if body == nil || len(body.List) == 0 {
		return false
	}
	exprStmt, ok := body.List[0].(*ast.ExprStmt)
	if !ok {
		return false
	}
	call, ok := exprStmt.X.(*ast.CallExpr)
	if !ok {
		return false
	}
	return isSubjectCallExpr(call)
}

// TestSubject exports testSubject for external differential kernel tests in
// package internal_test without expanding the non-test API.
type TestSubject = testSubject

const (
	SubjectGenerics        = subjectGenerics
	SubjectDefer           = subjectDefer
	SubjectInterface       = subjectInterface
	SubjectCalls           = subjectCalls
	SubjectControlFlow     = subjectControlFlow
	SubjectIntegers        = subjectIntegers
	SubjectFloat           = subjectFloat
	SubjectComplex         = subjectComplex
	SubjectStrings         = subjectStrings
	SubjectAtomics         = subjectAtomics
	SubjectGoMaps          = subjectGoMaps
	SubjectRecursion       = subjectRecursion
	SubjectMemory          = subjectMemory
	SubjectVariadic        = subjectVariadic
	SubjectMultipleReturns = subjectMultipleReturns
	SubjectStdlibBinary    = subjectStdlibBinary
	SubjectStdlibBytes     = subjectStdlibBytes
	SubjectStdlibMathBits  = subjectStdlibMathBits
	SubjectStdlibAudit     = subjectStdlibAudit
	SubjectSubprogramABI   = subjectSubprogramABI
)

func Subject(t *testing.T, s TestSubject) {
	t.Helper()
	subject(t, s)
}

func RequireKernelTests(t *testing.T) {
	t.Helper()
	requireKernelTests(t)
}

func RecordGoParity(t *testing.T, matched bool) {
	t.Helper()
	recordGoParity(t, matched)
}

func KernelTestCollection(t *testing.T, source, entry string, kind ebpf.ProgramType, opts ...*Options) (*ebpf.Collection, error) {
	t.Helper()
	return kernelTestCollection(t, source, entry, kind, opts...)
}

func KernelTestXDPProgram(t *testing.T, source, entry string, cleanupOwner ...*testing.T) (*ebpf.Program, error) {
	t.Helper()
	return kernelTestXDPProgram(t, source, entry, cleanupOwner...)
}

func KernelProgramRun(t *testing.T, program *ebpf.Program, options *ebpf.RunOptions) (uint32, error) {
	t.Helper()
	return kernelProgramRun(t, program, options)
}

func PermissionUnavailable(err error) bool { return permissionUnavailable(err) }

func SkipDisabled(t *testing.T, reason string) {
	t.Helper()
	skipDisabled(t, "%s", reason)
}

func SkipOptIn(t *testing.T, reason string) {
	t.Helper()
	skipWithKind(t, skipKindOptIn, "", "%s", reason)
}

func CompileTestObject(source, entry string, kind ebpf.ProgramType, opts *Options) ([]byte, error) {
	return testCompileObject(source, entry, kind, opts)
}

func RecordStdlibAuditSymbol(t *testing.T, pkg, sym, outcome, reason string) {
	t.Helper()
	t.Attr("stdlib.package", pkg)
	t.Attr("stdlib.symbol", sym)
	t.Attr("stdlib.outcome", outcome)
	if reason != "" {
		t.Attr("stdlib.reason", reason)
	}
}

func RecordStdlibAuditCompiler(t *testing.T, outcome string, insns int) {
	t.Helper()
	t.Attr("compiler.outcome", outcome)
	if insns > 0 {
		t.Attr("program.insns", strconv.Itoa(insns))
	}
}

func RecordStdlibAuditError(t *testing.T, key, errMsg string) {
	t.Helper()
	clean := strings.Join(strings.Fields(errMsg), " ")
	if runes := []rune(clean); len(runes) > 160 {
		if idx := strings.LastIndex(clean, "ruraq:"); idx > 0 {
			tail := strings.TrimSpace(clean[idx:])
			if tr := []rune(tail); len(tr) > 160 {
				clean = string(tr[:160])
			} else {
				clean = tail
			}
		} else {
			clean = string(runes[len(runes)-160:])
		}
	}
	if clean != "" {
		t.Attr(key, clean)
	}
}

func VerifyTestXDPObject(t *testing.T, obj []byte, entry string) error {
	t.Helper()
	spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(obj))
	if err != nil {
		return WrapError(fmt.Sprintf("parse %s ELF through Cilium", entry), err)
	}
	col, err := ebpf.NewCollectionWithOptions(spec, ebpf.CollectionOptions{
		Programs: ebpf.ProgramOptions{LogLevel: ebpf.LogLevelStats},
	})
	recordKernelVerifierOutcome(t, err)
	if err != nil {
		return err
	}
	defer col.Close()
	recordKernelVerifierStats(t, entry, col.Programs[entry])
	return nil
}

func RecordStdlibAuditCapability(t *testing.T) {
	t.Helper()
	t.Attr("skip.kind", "capability")
}

func RecordStdlibAuditRun(t *testing.T, outcome string) {
	t.Helper()
	t.Attr("run.outcome", outcome)
}

type StdlibAuditSummary struct {
	GoVersion     string
	KernelRelease string
	Packages      int64
	Symbols       int64
	Verified      int64
	CompiledOnly  int64
	Diverged      int64
	OutOfScope    int64
	CompilerGap   int64
	Untested      int64
	Panics        int64
}

func RecordStdlibAuditSummary(t *testing.T, s StdlibAuditSummary) {
	t.Helper()
	if s.GoVersion != "" {
		t.Attr("go.version", s.GoVersion)
	}
	if s.KernelRelease != "" {
		t.Attr("kernel.release", s.KernelRelease)
	}
	t.Attr("stdlib.audit.packages", strconv.FormatInt(s.Packages, 10))
	t.Attr("stdlib.audit.symbols", strconv.FormatInt(s.Symbols, 10))
	t.Attr("stdlib.audit.verified", strconv.FormatInt(s.Verified, 10))
	t.Attr("stdlib.audit.compiled_only", strconv.FormatInt(s.CompiledOnly, 10))
	t.Attr("stdlib.audit.diverged", strconv.FormatInt(s.Diverged, 10))
	t.Attr("stdlib.audit.out_of_scope", strconv.FormatInt(s.OutOfScope, 10))
	t.Attr("stdlib.audit.compiler_gap", strconv.FormatInt(s.CompilerGap, 10))
	t.Attr("stdlib.audit.untested", strconv.FormatInt(s.Untested, 10))
	t.Attr("stdlib.audit.panics", strconv.FormatInt(s.Panics, 10))
}

func XDPPacketWords(words ...uint32) []byte { return xdpPacketWords(words...) }

func NetworkTestRunPacket(payload []byte) []byte { return networkTestRunPacket(payload) }

// FloatPairInput exports a named pair of float bit patterns for differential tests.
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

// Complex64PairInput exports a named pair of complex64 bit patterns.
type Complex64PairInput struct {
	Name                                     string
	LeftReal, LeftImag, RightReal, RightImag uint32
}

// Complex128PairInput exports a named pair of complex128 bit patterns.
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

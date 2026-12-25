// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package testenv

import (
	"errors"
	"os"
	"path/filepath"
	"sort"
	"strconv"
	"strings"
	"testing"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/asm"
	"github.com/cilium/ebpf/btf"
	"golang.org/x/sys/unix"
)

// Subject classifies the primary behavior verified by a test case.
// Wire values use short dot-separated lower_snake_case identifiers.
type Subject uint8

const (
	subjectInvalid Subject = iota
	SubjectGenerics
	SubjectDefer
	SubjectError
	SubjectInterface
	SubjectCalls
	SubjectControlFlow
	SubjectIntegers
	SubjectFloat
	SubjectComplex
	SubjectStrings
	SubjectAtomics
	SubjectChannels
	SubjectGoMaps
	SubjectRecursion
	SubjectGlobals
	SubjectMemory
	SubjectVariadic
	SubjectMultipleReturns
	SubjectAsync
	SubjectPackages
	SubjectStdlibBinary
	SubjectStdlibBytes
	SubjectStdlibIO
	SubjectStdlibMathBits
	SubjectStdlibAudit
	SubjectProgramXDP
	SubjectProgramTC
	SubjectProgramTracepoint
	SubjectProgramLSM
	SubjectProgramKprobe
	SubjectProgramPerfEvent
	SubjectProgramCgroup
	SubjectProgramSocket
	SubjectProgramNetfilter
	SubjectProgramLWT
	SubjectProgramLIRC
	SubjectProgramTracing
	SubjectProgramStructOps
	SubjectMapHash
	SubjectMapArray
	SubjectMapRingBuffer
	SubjectMapLPMTrie
	SubjectMapQueueStackBloom
	SubjectKptr
	SubjectKernelSocket
	SubjectFile
	SubjectArena
	SubjectOwnership
	SubjectBounds
	SubjectCORE
	SubjectSubprogramABI
	SubjectTarget
	subjectCount
)

var subjectNames = [subjectCount]string{
	SubjectGenerics:           "go.generics",
	SubjectDefer:              "go.defer",
	SubjectError:              "go.error",
	SubjectInterface:          "go.interface",
	SubjectCalls:              "go.calls",
	SubjectControlFlow:        "go.control_flow",
	SubjectIntegers:           "go.integers",
	SubjectFloat:              "go.float",
	SubjectComplex:            "go.complex",
	SubjectStrings:            "go.strings",
	SubjectAtomics:            "go.atomics",
	SubjectChannels:           "go.channels",
	SubjectGoMaps:             "go.go_maps",
	SubjectRecursion:          "go.recursion",
	SubjectGlobals:            "go.globals",
	SubjectMemory:             "go.memory",
	SubjectVariadic:           "go.variadic",
	SubjectMultipleReturns:    "go.multiple_returns",
	SubjectAsync:              "go.async",
	SubjectPackages:           "go.packages",
	SubjectStdlibBinary:       "stdlib.encoding_binary",
	SubjectStdlibBytes:        "stdlib.bytes",
	SubjectStdlibIO:           "stdlib.io",
	SubjectStdlibMathBits:     "stdlib.math_bits",
	SubjectStdlibAudit:        "stdlib.audit",
	SubjectProgramXDP:         "program.xdp",
	SubjectProgramTC:          "program.tc",
	SubjectProgramTracepoint:  "program.tracepoint",
	SubjectProgramLSM:         "program.lsm",
	SubjectProgramKprobe:      "program.kprobe",
	SubjectProgramPerfEvent:   "program.perf_event",
	SubjectProgramCgroup:      "program.cgroup",
	SubjectProgramSocket:      "program.socket",
	SubjectProgramNetfilter:   "program.netfilter",
	SubjectProgramLWT:         "program.lwt",
	SubjectProgramLIRC:        "program.lirc",
	SubjectProgramTracing:     "program.tracing",
	SubjectProgramStructOps:   "program.struct_ops",
	SubjectMapHash:            "map.hash",
	SubjectMapArray:           "map.array",
	SubjectMapRingBuffer:      "map.ring_buffer",
	SubjectMapLPMTrie:         "map.lpm_trie",
	SubjectMapQueueStackBloom: "map.queue_stack_bloom",
	SubjectKptr:               "resource.kptr",
	SubjectKernelSocket:       "resource.kernel_socket",
	SubjectFile:               "resource.file",
	SubjectArena:              "resource.arena",
	SubjectOwnership:          "safety.ownership",
	SubjectBounds:             "safety.bounds",
	SubjectCORE:               "object.core",
	SubjectSubprogramABI:      "object.subprogram_abi",
	SubjectTarget:             "toolchain.target",
}

// SubjectName returns the canonical wire name for s.
func SubjectName(s Subject) (string, bool) {
	if s <= subjectInvalid || int(s) >= len(subjectNames) {
		return "", false
	}
	name := subjectNames[s]
	return name, name != ""
}

// String returns the wire name for s, or empty string if invalid.
func (s Subject) String() string {
	name, _ := SubjectName(s)
	return name
}

// SetSubject declares the primary behavior under test before any skip or failure path.
func SetSubject(t *testing.T, s Subject) {
	t.Helper()
	name, ok := SubjectName(s)
	if !ok {
		t.Fatalf("invalid test subject %d", s)
	}
	t.Attr("test.subject", name)
}

// SkipKind classifies why a test was skipped without altering Go's skip verdict.
type SkipKind uint8

const (
	skipKindInvalid SkipKind = iota
	SkipKindCapability
	SkipKindEnvironment
	SkipKindDisabled
	SkipKindPermission
	SkipKindOptIn
	skipKindCount
)

var skipKindNames = [skipKindCount]string{
	SkipKindCapability:  "capability",
	SkipKindEnvironment: "environment",
	SkipKindDisabled:    "disabled",
	SkipKindPermission:  "permission",
	SkipKindOptIn:       "opt_in",
}

func skipWithKind(t testing.TB, kind SkipKind, capability, format string, args ...any) {
	t.Helper()
	if kind <= skipKindInvalid || int(kind) >= len(skipKindNames) || skipKindNames[kind] == "" {
		t.Fatalf("invalid skip kind %d", kind)
	}
	t.Attr("skip.kind", skipKindNames[kind])
	if kind == SkipKindCapability && capability != "" {
		t.Attr("skip.capability", capability)
	}
	t.Skipf(format, args...)
}

// SkipUnsupported skips a test because the host kernel lacks capability.
func SkipUnsupported(t testing.TB, capability, format string, args ...any) {
	t.Helper()
	skipWithKind(t, SkipKindCapability, capability, format, args...)
}

// SkipUnavailable skips a test because an external environment dependency is unavailable.
func SkipUnavailable(t testing.TB, format string, args ...any) {
	t.Helper()
	skipWithKind(t, SkipKindEnvironment, "", format, args...)
}

// SkipDisabled skips a test that is gated behind an environment toggle.
func SkipDisabled(t testing.TB, format string, args ...any) {
	t.Helper()
	skipWithKind(t, SkipKindDisabled, "", format, args...)
}

// SkipPermissionDenied skips a test that lacks kernel privileges (EPERM/EACCES).
func SkipPermissionDenied(t testing.TB, format string, args ...any) {
	t.Helper()
	skipWithKind(t, SkipKindPermission, "", format, args...)
}

// SkipOptIn skips an opt-in test.
func SkipOptIn(t testing.TB, format string, args ...any) {
	t.Helper()
	skipWithKind(t, SkipKindOptIn, "", format, args...)
}

// PermissionUnavailable reports whether err indicates missing kernel privileges
// rather than a BPF verifier rejection.
func PermissionUnavailable(err error) bool {
	var verifierError *ebpf.VerifierError
	if errors.As(err, &verifierError) {
		return false
	}
	return errors.Is(err, unix.EPERM) || errors.Is(err, unix.EACCES)
}

// CompileOutcome records what a compilation boundary returned without conflating
// compilation acceptance with loading, verification, or test pass/fail.
type CompileOutcome uint8

const (
	compileOutcomeInvalid CompileOutcome = iota
	CompileOutcomeAccepted
	CompileOutcomeRejected
	CompileOutcomeError
	compileOutcomeCount
)

var compileOutcomeNames = [compileOutcomeCount]string{
	CompileOutcomeAccepted: "accepted",
	CompileOutcomeRejected: "rejected",
	CompileOutcomeError:    "error",
}

// RecordCompileOutcome records the outcome of a compilation step.
func RecordCompileOutcome(t *testing.T, outcome CompileOutcome) {
	t.Helper()
	if outcome <= compileOutcomeInvalid || int(outcome) >= len(compileOutcomeNames) || compileOutcomeNames[outcome] == "" {
		t.Fatalf("invalid compile outcome %d", outcome)
	}
	t.Attr("compiler.outcome", compileOutcomeNames[outcome])
}

// RequireCompileRejection checks that compilation failed with the expected
// semantic diagnostic before recording a semantic rejection.
func RequireCompileRejection(t *testing.T, err error, want string) {
	t.Helper()
	if err == nil {
		RecordCompileOutcome(t, CompileOutcomeAccepted)
		t.Fatalf("compilation succeeded, want rejection %q", want)
	}
	if !strings.Contains(err.Error(), want) {
		RecordCompileOutcome(t, CompileOutcomeError)
		t.Fatalf("compile error = %v, want %q", err, want)
	}
	RecordCompileOutcome(t, CompileOutcomeRejected)
}

// RecordKernelObjectRoute records whether an ELF object was produced via the object API or CLI.
func RecordKernelObjectRoute(t *testing.T, route string) {
	t.Helper()
	if route != "object" && route != "cli" {
		t.Fatalf("invalid object route %q", route)
	}
	t.Attr("object.route", route)
}

// RecordKernelObjectSource records the Go source path for a compiled ELF object.
func RecordKernelObjectSource(t *testing.T, source string) {
	t.Helper()
	if source == "" {
		return
	}
	t.Attr("object.source", filepath.ToSlash(source))
}

// RecordKernelObjectFixture records the fixture path for a compiled ELF object.
func RecordKernelObjectFixture(t *testing.T, fixture string) {
	t.Helper()
	if fixture == "" {
		return
	}
	t.Attr("object.fixture", filepath.ToSlash(fixture))
}

// NormalizedKernelArch normalizes uname machine strings to Go architecture names.
func NormalizedKernelArch(machine string) string {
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

// RecordKernelEnvironment records kernel, Go, build, and CI metadata attributes.
func RecordKernelEnvironment(t *testing.T, release, arch, goVersion string) {
	t.Helper()
	if release != "" {
		t.Attr("kernel.release", release)
	}
	if arch != "" {
		t.Attr("kernel.arch", NormalizedKernelArch(arch))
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

// RecordKernelLSMActive records the active Linux Security Modules list.
func RecordKernelLSMActive(t *testing.T, active string) {
	t.Helper()
	if trimmed := strings.TrimSpace(active); trimmed != "" {
		t.Attr("kernel.lsm.active", trimmed)
	}
}

// RecordFlowDissectorEncoding records the flow dissector result encoding mode.
func RecordFlowDissectorEncoding(t *testing.T, encoding string) {
	t.Helper()
	if encoding != "boolean" && encoding != "bpf_verdict" {
		t.Fatalf("invalid flow dissector encoding %q", encoding)
	}
	t.Attr("flow_dissector.result_encoding", encoding)
}

// RecordCollection records canonical program, attach, map, helper, and kfunc
// facts observed in an already-parsed ebpf.CollectionSpec.
func RecordCollection(t *testing.T, spec *ebpf.CollectionSpec) {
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
		if ctxType := UAPIContextTypeForProgram(prog.Type); ctxType != "" {
			uapiTypes[ctxType] = struct{}{}
		}
		for _, ins := range prog.Instructions {
			if relo := btf.CORERelocationMetadata(&ins); relo != nil {
				if name := CORERelocationTypeName(relo); name != "" {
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

// UAPIContextTypeForProgram returns the canonical Linux UAPI context struct name
// for kind, or empty string if none applies.
func UAPIContextTypeForProgram(kind ebpf.ProgramType) string {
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

// CORERelocationTypeName extracts the target C type name from relo.
func CORERelocationTypeName(relo *btf.CORERelocation) string {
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

// RecordGoParity records whether eBPF execution matched Go reference execution.
func RecordGoParity(t *testing.T, matched bool) {
	t.Helper()
	if matched {
		t.Attr("go.parity", "matched")
		return
	}
	t.Attr("go.parity", "diverged")
}

// RecordKernelObject saves object as a content-addressed artifact and records
// its SHA-256 digest, entry names, and the running kernel release.
func RecordKernelObject(t *testing.T, object []byte, entries ...string) {
	t.Helper()
	digest := SHA256Hex(object)
	dir := os.Getenv(ArtifactDirEnv)
	if dir == "" {
		dir = t.ArtifactDir()
	}
	if err := WriteContentAddressedFile(filepath.Join(dir, digest+".o"), object); err != nil {
		t.Fatalf("save kernel ELF (%s): %v", strings.Join(entries, ","), err)
	}
	RecordKernelRelease(t)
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

// RecordKernelRelease records the running kernel's uname release string.
func RecordKernelRelease(t *testing.T) {
	t.Helper()
	release, err := KernelRelease()
	if err != nil {
		t.Fatalf("read kernel release for artifact: %v", err)
	}
	t.Attr("kernel.release", release)
}

// RecordVerifierOutcome records whether the kernel BPF verifier accepted or rejected a program.
func RecordVerifierOutcome(t *testing.T, err error) {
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

// RecordVerifierStats records verifier instruction and state counts from program.VerifierLog.
func RecordVerifierStats(t *testing.T, entry string, program *ebpf.Program) {
	t.Helper()
	if program == nil {
		return
	}
	if stats, ok := ParseVerifierStats(program.VerifierLog); ok {
		t.Attr("verifier.insns", strconv.Itoa(stats.ProcessedInsns))
		t.Attr("verifier.states", strconv.Itoa(stats.TotalStates))
	}
	if VMProfilesEnabled() {
		t.Logf("profile phase=verifier entry=%s stats=%s", entry, strings.TrimSpace(program.VerifierLog))
	}
}

// RecordRunCall records whether a BPF_PROG_RUN invocation returned or errored.
// A returned call says execution was observed; the test's assertions decide
// whether that execution produced the expected result.
func RecordRunCall(t *testing.T, err error) {
	t.Helper()
	if err != nil {
		t.Attr("run.outcome", "error")
		return
	}
	t.Attr("run.outcome", "returned")
}

// RecordStdlibAuditSymbol records a stdlib audit symbol outcome.
func RecordStdlibAuditSymbol(t *testing.T, pkg, sym, outcome, reason string) {
	t.Helper()
	t.Attr("stdlib.package", pkg)
	t.Attr("stdlib.pkg", pkg)
	t.Attr("stdlib.symbol", sym)
	t.Attr("stdlib.mode", stdlibAuditMode(pkg))
	t.Attr("stdlib.outcome", outcome)
	t.Attr("stdlib.status", stdlibAuditStatus(outcome, reason))
	if reason != "" {
		clean := strings.Join(strings.Fields(reason), " ")
		if runes := []rune(clean); len(runes) > 160 {
			clean = string(runes[:160])
		}
		if clean != "" {
			t.Attr("stdlib.reason", clean)
		}
	}
}

func stdlibAuditMode(pkg string) string {
	switch pkg {
	case "time",
		"log/slog",
		"math/rand/v2",
		"sync/atomic",
		"sync",
		"net/netip",
		"os",
		"io",
		"context",
		"runtime",
		"hash/fnv",
		"errors",
		"net",
		"math":
		return "contract"
	default:
		return "ssa"
	}
}

func stdlibAuditStatus(outcome, reason string) string {
	switch outcome {
	case "verified":
		return "verified"
	case "compiled_only":
		switch reason {
		case "probe_only":
			return "verified"
		case "verifier_rejected":
			return "gap"
		default:
			return "compiled"
		}
	case "compiler_gap", "diverged", "panic", "untested":
		return "gap"
	default:
		// Includes "out_of_scope".
		return "unsupported"
	}
}

// RecordStdlibAuditCompiler records a stdlib audit compiler outcome and instruction count.
func RecordStdlibAuditCompiler(t *testing.T, outcome string, insns int) {
	t.Helper()
	t.Attr("compiler.outcome", outcome)
	if insns > 0 {
		n := strconv.Itoa(insns)
		t.Attr("program.insns", n)
		t.Attr("stdlib.insns", n)
	}
}

// RecordStdlibAuditError records a normalized, bounded error message for a stdlib audit case.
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

// RecordStdlibAuditCapability marks a stdlib audit case as skipped due to host capability.
func RecordStdlibAuditCapability(t *testing.T) {
	t.Helper()
	t.Attr("skip.kind", "capability")
}

// RecordStdlibAuditRun records the runtime execution outcome for a stdlib audit case.
func RecordStdlibAuditRun(t *testing.T, outcome string) {
	t.Helper()
	t.Attr("run.outcome", outcome)
}

// StdlibAuditSummary aggregates counts for a stdlib audit sweep.
type StdlibAuditSummary struct {
	GoVersion     string
	KernelEnabled bool
	KernelRelease string
	BuildCommit   string
	CIRunID       string
	CIRunURL      string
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

// RecordStdlibAuditSummary records summary counts for a stdlib audit sweep.
func RecordStdlibAuditSummary(t *testing.T, s StdlibAuditSummary) {
	t.Helper()
	if goVersion := strings.TrimSpace(s.GoVersion); goVersion != "" {
		t.Attr("go.version", goVersion)
		t.Attr("stdlib.go_version", goVersion)
	}
	t.Attr("stdlib.kernel_enabled", strconv.FormatBool(s.KernelEnabled))
	if kernelRelease := strings.TrimSpace(s.KernelRelease); kernelRelease != "" {
		t.Attr("kernel.release", kernelRelease)
		t.Attr("stdlib.kernel_release", kernelRelease)
	}
	if commit := strings.TrimSpace(s.BuildCommit); commit != "" {
		t.Attr("build.commit", commit)
	}
	if runID := strings.TrimSpace(s.CIRunID); runID != "" {
		t.Attr("ci.run.id", runID)
	}
	if runURL := strings.TrimSpace(s.CIRunURL); runURL != "" {
		t.Attr("ci.run.url", runURL)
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

func mapKeys[V any](values map[string]V) []string {
	keys := make([]string, 0, len(values))
	for key := range values {
		keys = append(keys, key)
	}
	sort.Strings(keys)
	return keys
}

// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package internal

import (
	"bytes"
	"context"
	"debug/elf"
	"encoding/binary"
	"encoding/json"
	"errors"
	"fmt"
	"go/ast"
	"go/constant"
	"go/format"
	"go/importer"
	"go/parser"
	"go/token"
	"go/types"
	goversion "go/version"
	"hash/fnv"
	"io"
	"io/fs"
	"log/slog"
	"math"
	"math/bits"
	"net/netip"
	"os"
	"os/exec"
	"path/filepath"
	"reflect"
	"runtime"
	"slices"
	"sort"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
	"testing"
	"time"
	"unsafe"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/asm"
	"github.com/cilium/ebpf/btf"
	"golang.org/x/sys/unix"
	"golang.org/x/tools/go/analysis/analysistest"
	"golang.org/x/tools/go/packages"
	"golang.org/x/tools/go/ssa"
	"golang.org/x/tools/txtar"

	"ruraq.dev/internal/bpf"
	"ruraq.dev/internal/check"
	"ruraq.dev/internal/diag"
	"ruraq.dev/internal/isa"
	"ruraq.dev/internal/loader"
	"ruraq.dev/internal/mir"
	"ruraq.dev/internal/obj"
	"ruraq.dev/internal/testenv"
)

func TestResolveProgram(t *testing.T) {
	for _, test := range []struct {
		name    string
		section string
		want    programContract
	}{
		{
			name: "tracepoint default",
			want: programContract{kind: ebpf.TracePoint, name: "tracepoint", context: "Tracepoint", result: types.Int32, section: "tracepoint"},
		},
		{
			name: "tracepoint target", section: "tracepoint/sched/sched_process_exec",
			want: programContract{kind: ebpf.TracePoint, name: "tracepoint", context: "Tracepoint", result: types.Int32, section: "tracepoint/sched/sched_process_exec", attachTo: "sched/sched_process_exec"},
		},
		{
			name: "raw tracepoint default",
			want: programContract{kind: ebpf.RawTracepoint, name: "raw_tracepoint", context: "RawTracepoint", result: types.Int32, section: "raw_tp"},
		},
		{
			name: "raw tracepoint target", section: "raw_tp/sys_enter",
			want: programContract{kind: ebpf.RawTracepoint, name: "raw_tracepoint", context: "RawTracepoint", result: types.Int32, section: "raw_tp/sys_enter", attachTo: "sys_enter"},
		},
		{
			name: "XDP",
			want: programContract{kind: ebpf.XDP, name: "xdp", context: "XDP", result: types.Uint32, section: "xdp"},
		},
		{
			name: "TC default",
			want: programContract{kind: ebpf.SchedCLS, name: "tc", context: "TC", result: types.Int32, section: "classifier"},
		},
		{
			name: "syscall",
			want: programContract{kind: ebpf.Syscall, name: "syscall", context: "Syscall", result: types.Uint32, section: "syscall", flags: unix.BPF_F_SLEEPABLE},
		},
	} {
		t.Run(test.name, func(t *testing.T) {
			want := test.want
			got, err := resolveProgram(want.kind, test.section)
			if err != nil {
				t.Fatal(err)
			}
			if got.kind != want.kind || got.name != want.name || got.context != want.context || got.result != want.result ||
				got.section != want.section || got.attachTo != want.attachTo || got.flags != want.flags {
				t.Errorf("resolveProgram(%v, %q) = %+v, want contract metadata %+v", want.kind, test.section, got, want)
			}
		})
	}
	for _, section := range []string{"classifier", "tc", "tcx/ingress", "tcx/egress"} {
		t.Run(section, func(t *testing.T) {
			got, err := resolveProgram(ebpf.SchedCLS, section)
			if err != nil || got.kind != ebpf.SchedCLS || got.section != section {
				t.Errorf("resolveProgram(%v, %q) = (%+v, %v), want TC with section %q", ebpf.SchedCLS, section, got, err, section)
			}
		})
	}
}

func TestResolveProgramRejectsInvalidSelection(t *testing.T) {
	for _, test := range []struct {
		name    string
		kind    ebpf.ProgramType
		section string
		want    string
	}{
		{"unsupported kind", ebpf.ProgramType(1 << 31), "", "ruraq: object program type ProgramType(2147483648) is not supported"},
		{"NUL", ebpf.RawTracepoint, "raw_tp/sys_exit\x00", "ruraq: section contains a NUL byte"},
		{"legacy raw tracepoint section", ebpf.RawTracepoint, "raw_tracepoint/sys_enter", `ruraq: section "raw_tracepoint/sys_enter" is incompatible with raw_tracepoint programs`},
		{"unsupported variant", ebpf.RawTracepoint, "raw_tp.x/sys_enter", `ruraq: section "raw_tp.x/sys_enter" is incompatible with raw_tracepoint programs`},
		{"missing category", ebpf.TracePoint, "tracepoint//sched_switch", `ruraq: section "tracepoint//sched_switch" is incompatible with tracepoint programs`},
		{"missing event", ebpf.TracePoint, "tracepoint/sched/", `ruraq: section "tracepoint/sched/" is incompatible with tracepoint programs`},
		{"wrong kind", ebpf.XDP, "tcx/ingress", `ruraq: section "tcx/ingress" is incompatible with xdp programs`},
	} {
		t.Run(test.name, func(t *testing.T) {
			if _, err := resolveProgram(test.kind, test.section); err == nil || err.Error() != test.want {
				t.Errorf("resolveProgram(%v, %q) error = %v, want %q", test.kind, test.section, err, test.want)
			}
		})
	}
}

func TestSelectProgramContractRequiresUniqueSection(t *testing.T) {
	enter, err := resolveProgram(ebpf.RawTracepoint, "")
	if err != nil {
		t.Fatal(err)
	}
	exit := enter
	exit.section = "raw_tp/sys_exit"
	exit.attachTo = "sys_exit"
	contracts := []programContract{enter, exit}
	for _, section := range []string{"", "raw_tp/sched_switch"} {
		if got, ok := selectProgramContract(contracts, section); ok {
			t.Errorf("selectProgramContract(%q) selected %+v without a unique match", section, got)
		}
	}
	if got, ok := selectProgramContract(contracts, "raw_tp/sys_exit"); !ok || !reflect.DeepEqual(got, exit) { //nolint:govet // programContract contains no error value; comparing struct fields
		t.Errorf("selectProgramContract(raw_tp/sys_exit) = (%+v, %t), want (%+v, true)", got, ok, exit)
	}
	if got, ok := selectProgramContract([]programContract{enter, enter}, enter.section); ok {
		t.Errorf("selectProgramContract(%q) selected %+v from two matches", enter.section, got)
	}
}

func TestResolveAttachmentMetadata(t *testing.T) {
	for _, test := range []struct {
		kind       ebpf.ProgramType
		section    string
		attachType ebpf.AttachType
		hasAttach  bool
		target     string
		flags      uint32
	}{
		{ebpf.SchedCLS, "tc", ebpf.AttachNone, false, "", 0},
		{ebpf.SchedCLS, "tcx/ingress", ebpf.AttachTCXIngress, true, "", 0},
		{ebpf.SchedCLS, "tcx/egress", ebpf.AttachTCXEgress, true, "", 0},
		{ebpf.CGroupSKB, "cgroup_skb/ingress", ebpf.AttachCGroupInetIngress, true, "", 0},
		{ebpf.CGroupSKB, "cgroup_skb/egress", ebpf.AttachCGroupInetEgress, true, "", 0},
		{ebpf.Tracing, "fexit.s/close_fd", ebpf.AttachTraceFExit, true, "close_fd", unix.BPF_F_SLEEPABLE},
	} {
		t.Run(test.section, func(t *testing.T) {
			contract, err := resolveProgram(test.kind, test.section)
			if err != nil {
				t.Fatal(err)
			}
			if contract.attachType != test.attachType || contract.hasAttachType != test.hasAttach || contract.attachTo != test.target || contract.flags != test.flags {
				t.Errorf("resolved %+v, want attach type %v (present %t), target %q, flags %#x", contract, test.attachType, test.hasAttach, test.target, test.flags)
			}
		})
	}
	if contract, err := inferProgram("TC", ""); err != nil || contract.kind != ebpf.SchedCLS {
		t.Fatalf("default TC contract = (%v, %v), want classifier", contract.kind, err)
	}
	if contract, err := inferProgram("TC", "action"); err != nil || contract.kind != ebpf.SchedACT {
		t.Fatalf("explicit action contract = (%v, %v), want action", contract.kind, err)
	}
	if contract, err := resolveProgram(ebpf.CGroupSKB, ""); err != nil || contract.section != "cgroup_skb/ingress" {
		t.Fatalf("default cgroup skb contract = (%+v, %v), want ingress", contract, err)
	}
}

func TestCompileTracingBTFEntry(t *testing.T) {
	target := &btf.Func{
		Name: "bpf_fentry_test2", Linkage: btf.GlobalFunc,
		Type: &btf.FuncProto{
			Params: []btf.FuncParam{
				{Name: "a", Type: &btf.Int{Name: "int", Size: 4, Encoding: btf.Signed}},
				{Name: "b", Type: &btf.Int{Name: "u64", Size: 8, Encoding: btf.Unsigned}},
			},
			Return: &btf.Int{Name: "int", Size: 4, Encoding: btf.Signed},
		},
	}
	builder, err := btf.NewBuilder([]btf.Type{target}, nil)
	if err != nil {
		t.Fatal(err)
	}
	encoded, err := builder.Marshal(nil, nil)
	if err != nil {
		t.Fatal(err)
	}
	reference, err := btf.LoadSpecFromReader(bytes.NewReader(encoded))
	if err != nil {
		t.Fatal(err)
	}
	const source = "testdata/tracing.go"
	for _, test := range []struct {
		entry      string
		section    string
		attachType ebpf.AttachType
	}{
		{"TraceFEntry", "fentry/bpf_fentry_test2", ebpf.AttachTraceFEntry},
		{"TraceFExit", "fexit/bpf_fentry_test2", ebpf.AttachTraceFExit},
	} {
		t.Run(test.entry, func(t *testing.T) {
			opts := &Options{Section: test.section, License: "GPL", KernelBTF: reference}
			object, err := testCompileObject(source, test.entry, ebpf.Tracing, opts)
			if err != nil {
				t.Fatal(err)
			}
			spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
			if err != nil {
				t.Fatal(err)
			}
			program := spec.Programs[test.entry]
			if program == nil || program.Type != ebpf.Tracing || program.AttachType != test.attachType || program.AttachTo != "bpf_fentry_test2" {
				t.Fatalf("loader metadata = %+v", program)
			}
		})
	}
	origHostBTF := mir.HostKernelBTFPath
	mir.HostKernelBTFPath = filepath.Join(t.TempDir(), "missing-vmlinux")
	t.Cleanup(func() { mir.HostKernelBTFPath = origHostBTF })
	for _, test := range []struct {
		section string
		btf     *btf.Spec
		want    string
	}{
		{"fexit/bpf_fentry_test2", nil, "default kernel BTF"},
		{"fexit/missing", reference, "resolve BTF tracing target missing"},
		{"fentry/bpf_fentry_test2", reference, "accepts at most 2 BTF arguments"},
	} {
		_, err := testCompileObject(source, "TraceFExit", ebpf.Tracing, &Options{Section: test.section, License: "GPL", KernelBTF: test.btf})
		if err == nil || !strings.Contains(err.Error(), test.want) {
			t.Errorf("compile section %q = %v, want %q", test.section, err, test.want)
		}
	}
}

func TestCompileTCPrograms(t *testing.T) {
	for _, test := range []struct {
		source string
		entry  string
	}{
		{source: "testdata/network.go", entry: "TCPolicy"},
		{source: "testdata/network.go", entry: "TCDNAT"},
		{source: "testdata/network.go", entry: "TCReverseNAT"},
		{source: "testdata/calls.go", entry: "TCTailCallee"},
	} {
		t.Run(test.entry, func(t *testing.T) {
			program, err := testCompileFile(test.source, test.entry, ebpf.SchedCLS)
			if err != nil {
				t.Fatal(err)
			}
			if program.Type != ebpf.SchedCLS || len(program.Instructions) == 0 {
				t.Fatalf("TC program spec = %#v", program)
			}
		})
	}

	collection, err := testCompileCollection("testdata/calls.go", "TCTailCaller", ebpf.SchedCLS)
	if err != nil {
		t.Fatal(err)
	}
	mapSpec := collection.Maps["TCProgramArray"]
	if mapSpec == nil || mapSpec.Type != ebpf.ProgramArray || mapSpec.KeySize != 4 || mapSpec.ValueSize != 4 || mapSpec.MaxEntries != 4 {
		t.Fatalf("tail call map spec = %#v", mapSpec)
	}
	var tailCall bool
	var mapLookup bool
	for _, instruction := range collection.Programs["TCTailCaller"].Instructions {
		tailCall = tailCall || instruction.IsBuiltinCall() && instruction.Constant == int64(asm.FnTailCall)
		mapLookup = mapLookup || instruction.IsBuiltinCall() && instruction.Constant == int64(asm.FnMapLookupElem)
	}
	if !tailCall {
		t.Fatal("TC tail caller has no tail-call helper")
	}
	if mapLookup {
		t.Fatalf("TC tail caller emitted bpf_map_lookup_elem for its ProgramArray:\n%s", collection.Programs["TCTailCaller"].Instructions)
	}
	hook, err := testCompileCollection("testdata/network.go", "TCHook", ebpf.SchedCLS)
	if err != nil {
		t.Fatal(err)
	}
	if hook.Maps["TCHookHits"] == nil || hook.Maps["TCHookHits"].Type != ebpf.Array {
		t.Fatalf("TC hook map = %#v", hook.Maps)
	}
}

func TestCompileFileIsDeterministic(t *testing.T) {
	first, err := CompileFile("testdata/control.go", "ParallelAssignmentCycle", ebpf.XDP)
	if err != nil {
		t.Fatal(err)
	}
	second, err := CompileFile("testdata/control.go", "ParallelAssignmentCycle", ebpf.XDP)
	if err != nil {
		t.Fatal(err)
	}
	if len(first.Instructions) != len(second.Instructions) {
		t.Fatalf("instruction counts differ: %d != %d", len(first.Instructions), len(second.Instructions))
	}
	for index := range first.Instructions {
		if !reflect.DeepEqual(first.Instructions[index], second.Instructions[index]) {
			t.Fatalf("instruction %d differs: %#v != %#v", index, first.Instructions[index], second.Instructions[index])
		}
	}
}

func TestCompileCollectionIsDeterministic(t *testing.T) {
	first, err := CompileCollection("testdata/maps.go", "EmitEvent", ebpf.TracePoint)
	if err != nil {
		t.Fatal(err)
	}
	second, err := CompileCollection("testdata/maps.go", "EmitEvent", ebpf.TracePoint)
	if err != nil {
		t.Fatal(err)
	}
	if !reflect.DeepEqual(first.Programs, second.Programs) || !reflect.DeepEqual(first.Maps, second.Maps) {
		t.Fatal("repeated collection compilation returned different programs or maps")
	}
}

func TestCompileCollectionConcurrentCalls(t *testing.T) {
	const workers = 4
	errors := make(chan error, workers)
	var wait sync.WaitGroup
	for range workers {
		wait.Add(1)
		go func() {
			defer wait.Done()
			_, err := CompileCollection("testdata/tracing.go", "TracepointRingbufEvent", ebpf.TracePoint)
			errors <- err
		}()
	}
	wait.Wait()
	close(errors)
	for err := range errors {
		if err != nil {
			t.Fatal(err)
		}
	}
}

func TestCompileFileRejectsUnsupportedOperations(t *testing.T) {
	tests := []struct {
		source string
		entry  string
		want   string
	}{
		{source: "testdata/calls.go", entry: "ContextDereference", want: "pointer dereferences are not supported"},
		{source: "testdata/calls.go", entry: "DynamicPrintk", want: "print requires a constant string"},
		{source: "testdata/control.go", entry: "RecursiveCall", want: "recursive calls are not supported"},
	}
	for _, test := range tests {
		t.Run(test.entry, func(t *testing.T) {
			spec, err := testCompileFile(test.source, test.entry, ebpf.TracePoint)
			if err == nil || spec != nil || !strings.Contains(err.Error(), test.want) {
				t.Fatalf("CompileFile() = (%v, %v), want %q error", spec, err, test.want)
			}
		})
	}
}

func TestCompileXDP(t *testing.T) {
	first, err := testCompileFile("testdata/network.go", "XDPFilterMarker", ebpf.XDP)
	if err != nil {
		t.Fatal(err)
	}
	second, err := testCompileFile("testdata/network.go", "XDPFilterMarker", ebpf.XDP)
	if err != nil {
		t.Fatal(err)
	}
	if first.Type != ebpf.XDP || first.Name != "XDPFilterMarker" || !reflect.DeepEqual(first.Instructions, second.Instructions) {
		t.Fatalf("XDP compilation returned type %s, name %q, or nondeterministic instructions", first.Type, first.Name)
	}
	if first.SectionName != "" || first.AttachTo != "" || first.Flags != 0 {
		t.Errorf("in-memory XDP section, target, flags = %q, %q, %#x, want empty section and target and zero flags", first.SectionName, first.AttachTo, first.Flags)
	}
	var packetLoads, boundsBranches bool
	for _, instruction := range first.Instructions {
		if instruction.OpCode == asm.LoadMemOp(asm.Word) && instruction.Src == asm.R2 {
			packetLoads = true
		}
		if instruction.OpCode.JumpOp() == asm.JGT || instruction.OpCode.JumpOp() == asm.JLT {
			boundsBranches = true
		}
	}
	if !packetLoads || !boundsBranches {
		t.Fatalf("XDP instructions lack a packet load or bounds checks: load=%v bounds=%v", packetLoads, boundsBranches)
	}
}

func TestCompileXDPRejectsTracepointSignature(t *testing.T) {
	program, err := testCompileFile("testdata/tracing.go", "TracepointRingbufEvent", ebpf.XDP)
	if err == nil || program != nil || !strings.Contains(err.Error(), "not requested program type XDP") {
		t.Fatalf("CompileFile() = (%v, %v), want XDP signature error", program, err)
	}
}

func TestCompileFileRequiresEntryInNamedFile(t *testing.T) {
	spec, err := testCompileFile("testdata/tracing.go", "XDPFilterMarker", ebpf.XDP)
	if err == nil || spec != nil || !strings.Contains(err.Error(), "not declared") {
		t.Fatalf("CompileFile() = (%v, %v), want missing-entry error", spec, err)
	}
}

func TestResolvedDependenciesDoNotRaiseGoMinimum(t *testing.T) {
	ctx, cancel := context.WithTimeout(context.Background(), time.Minute)
	defer cancel()
	cmd := exec.CommandContext(ctx, "go", "list", "-m", "-json", "all")
	repoRoot, err := filepath.Abs(".")
	if err != nil {
		t.Fatal(err)
	}
	cmd.Dir = repoRoot
	cmd.Env = envWithValue(os.Environ(), "GOTOOLCHAIN", "local")
	output, err := cmd.Output()
	if err != nil {
		var exitError *exec.ExitError
		if errors.As(err, &exitError) {
			t.Fatalf("go list -m -json all: %v\n%s", err, exitError.Stderr)
		}
		t.Fatal(err)
	}
	type moduleInfo struct {
		Path      string
		Main      bool
		GoVersion string
	}
	decoder := json.NewDecoder(bytes.NewReader(output))
	var modules []moduleInfo
	for {
		var module moduleInfo
		err := decoder.Decode(&module)
		if err == io.EOF {
			break
		}
		if err != nil {
			t.Fatalf("decode go list module graph: %v", err)
		}
		modules = append(modules, module)
	}
	var mainVersion string
	for _, module := range modules {
		if module.Main {
			mainVersion = "go" + module.GoVersion
			break
		}
	}
	if !goversion.IsValid(mainVersion) {
		t.Fatalf("main module Go version = %q, want a valid go directive", mainVersion)
	}
	for _, module := range modules {
		if module.Main || module.GoVersion == "" {
			continue
		}
		dependencyVersion := "go" + module.GoVersion
		if !goversion.IsValid(dependencyVersion) {
			t.Errorf("dependency %s has invalid GoVersion %q", module.Path, module.GoVersion)
			continue
		}
		if goversion.Compare(dependencyVersion, mainVersion) > 0 {
			t.Errorf("dependency %s requires %s, newer than main module minimum %s", module.Path, dependencyVersion, mainVersion)
		}
	}
}

func envWithValue(env []string, key, value string) []string {
	prefix := key + "="
	result := make([]string, 0, len(env)+1)
	for _, entry := range env {
		if !strings.HasPrefix(entry, prefix) {
			result = append(result, entry)
		}
	}
	return append(result, prefix+value)
}

func TestCompileFileHonorsBuildContextForRequestedFile(t *testing.T) {
	moduleRoot := materializeModule(t, "module_build_context")
	entryPath := filepath.Join(moduleRoot, "app", "entry.go")

	_, err := testCompileFile(entryPath, "TaggedEntry", ebpf.TracePoint)
	if err == nil || !strings.Contains(err.Error(), "entry.go:1:1:") ||
		!strings.Contains(err.Error(), "excluded by the current build context") {
		t.Fatalf("CompileFile() error = %v, want a located build-context exclusion error", err)
	}

	object, err := testCompileObject(entryPath, "TaggedEntry", ebpf.TracePoint, &Options{
		License:   "GPL",
		BuildTags: []string{"ruraq_selected"},
	})
	if err != nil {
		t.Fatalf("CompileObject() with selected build tag: %v", err)
	}
	collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("load selected build-tagged object: %v", err)
	}
	program := collection.Programs["TaggedEntry"]
	if program == nil || len(program.Instructions) == 0 {
		t.Fatalf("selected build-tagged program = %#v, want nonempty program", program)
	}
}

func TestCompilerBatchMatchesFreshCompilations(t *testing.T) {
	moduleRoot := materializeModule(t, "module_import_external")
	buildRoot := materializeModule(t, "module_build_context")
	requests := []struct {
		name  string
		path  string
		entry string
		kind  ebpf.ProgramType
		opts  *Options
	}{
		{
			name:  "tracepoint",
			path:  "testdata/tracing.go",
			entry: "TracepointRingbufEvent",
			kind:  ebpf.TracePoint,
			opts:  &Options{License: "GPL"},
		},
		{
			name:  "XDP",
			path:  "testdata/network.go",
			entry: "XDPFilterMarker",
			kind:  ebpf.XDP,
			opts:  &Options{License: "GPL"},
		},
		{
			name:  "TC",
			path:  "testdata/network.go",
			entry: "TCPolicy",
			kind:  ebpf.SchedCLS,
			opts:  &Options{License: "GPL"},
		},
		{
			name:  "implicit map BTF",
			path:  "testdata/maps.go",
			entry: "ArrayUpdate",
			kind:  ebpf.TracePoint,
			opts:  &Options{License: "GPL"},
		},
		{
			name:  "CO-RE map output",
			path:  "testdata/objects.go",
			entry: "CoreTaskPortability",
			kind:  ebpf.TracePoint,
			opts:  &Options{License: "GPL", EnableCORE: true},
		},
		{
			name:  "generic signed instance",
			path:  "testdata/structs.go",
			entry: "GenericMaxSigned",
			kind:  ebpf.XDP,
			opts:  &Options{License: "GPL"},
		},
		{
			name:  "generic unsigned instance",
			path:  "testdata/structs.go",
			entry: "GenericMaxUnsigned",
			kind:  ebpf.XDP,
			opts:  &Options{License: "GPL"},
		},
		{
			name:  "external imports",
			path:  filepath.Join(moduleRoot, "app", "kernel", "entry.go"),
			entry: "ImportedEntry",
			kind:  ebpf.TracePoint,
			opts:  &Options{License: "GPL"},
		},
	}

	compiler := newCompiler()
	freshCompiler := newCompiler()
	first, err := compiler.CompileObject(requests[0].path, requests[0].entry, requests[0].kind, requests[0].opts)
	if err != nil {
		t.Fatalf("compile first batch entry: %v", err)
	}
	freshFirst, err := CompileObject(requests[0].path, requests[0].entry, requests[0].kind, requests[0].opts)
	if err != nil {
		t.Fatalf("compile first entry with fresh compiler: %v", err)
	}
	if !bytes.Equal(first, freshFirst) {
		t.Fatal("first batch object differs from a fresh compilation")
	}

	if _, err := compiler.CompileObject("testdata/tracing.go", "XDPFilterMarker", ebpf.XDP, &Options{License: "GPL"}); err == nil || !strings.Contains(err.Error(), "not declared") {
		t.Fatalf("wrong-file entry error = %v, want source-file ownership error", err)
	}

	for _, request := range requests[1:] {
		t.Run(request.name, func(t *testing.T) {
			got, err := compiler.CompileObject(request.path, request.entry, request.kind, request.opts)
			if err != nil {
				t.Fatalf("compile with reused frontend: %v", err)
			}
			want, err := freshCompiler.CompileObject(request.path, request.entry, request.kind, request.opts)
			if err != nil {
				t.Fatalf("compile with fresh frontend: %v", err)
			}
			if !bytes.Equal(got, want) {
				t.Fatal("batch object differs byte-for-byte from a fresh compilation")
			}
		})
	}

	buildPath := filepath.Join(buildRoot, "app", "entry.go")
	if _, err := compiler.CompileObject(buildPath, "TaggedEntry", ebpf.TracePoint, &Options{License: "GPL"}); err == nil || !strings.Contains(err.Error(), "excluded by the current build context") {
		t.Fatalf("untagged entry error = %v, want build-context exclusion", err)
	}
	taggedOptions := &Options{License: "GPL", BuildTags: []string{"ruraq_selected", "ruraq_extra"}}
	got, err := compiler.CompileObject(buildPath, "TaggedEntry", ebpf.TracePoint, taggedOptions)
	if err != nil {
		t.Fatalf("compile tagged entry with reused frontend: %v", err)
	}
	want, err := freshCompiler.CompileObject(buildPath, "TaggedEntry", ebpf.TracePoint, taggedOptions)
	if err != nil {
		t.Fatalf("compile tagged entry with fresh frontend: %v", err)
	}
	if !bytes.Equal(got, want) {
		t.Fatal("tagged batch object differs byte-for-byte from a fresh compilation")
	}
	reorderedTags := &Options{License: "GPL", BuildTags: []string{"ruraq_extra", "ruraq_selected"}}
	reordered, err := compiler.CompileObject(buildPath, "TaggedEntry", ebpf.TracePoint, reorderedTags)
	if err != nil {
		t.Fatalf("compile tagged entry with reordered tags: %v", err)
	}
	if !bytes.Equal(reordered, got) {
		t.Fatal("reordered build tags changed the compiled object")
	}

	brokenModuleRoot := materializeModule(t, "module_import_external")
	useModuleVariant(t, brokenModuleRoot, "variants/common_unsupported.go", "rules/common/bounds.go")
	brokenEntry := filepath.Join(brokenModuleRoot, "app", "kernel", "entry.go")
	_, err = compiler.CompileObject(brokenEntry, "ImportedEntry", ebpf.TracePoint, &Options{License: "GPL"})
	wantCallPath := "call chain kernel.ImportedEntry -> example.org/rules/policy.Allowed -> example.org/rules/low.AtLeast -> example.org/rules/common.Minimum"
	if err == nil || !strings.Contains(err.Error(), wantCallPath) || !strings.Contains(err.Error(), "make chan") {
		t.Fatalf("transitive diagnostic = %v, want call path and unsupported operation", err)
	}
	if !strings.Contains(err.Error(), filepath.Join("rules", "common", "bounds.go")+":") {
		t.Fatalf("transitive diagnostic %q lost its imported source location", err)
	}

	last, err := compiler.CompileObject(requests[0].path, requests[0].entry, requests[0].kind, requests[0].opts)
	if err != nil {
		t.Fatalf("compile first entry again after other requests: %v", err)
	}
	if !bytes.Equal(last, first) {
		t.Fatal("repeated batch object changed after interleaved requests")
	}
	if compiler.PackageLoadCount() != 5 {
		t.Fatalf("package loads = %d, want testdata, two external modules, and two build-tag contexts", compiler.PackageLoadCount())
	}
	if got := compiler.CachedPackageCount(); got != 5 {
		t.Fatalf("cached package contexts = %d, want 5", got)
	}
}

func TestCompileObjectReloadsSourceBetweenCalls(t *testing.T) {
	moduleRoot := materializeModule(t, "module_import_local")
	entry := filepath.Join(moduleRoot, "app", "kernel", "entry.go")
	options := &Options{License: "GPL"}
	first, err := CompileObject(entry, "ImportedEntry", ebpf.TracePoint, options)
	if err != nil {
		t.Fatalf("compile initial source: %v", err)
	}

	policy := filepath.Join(moduleRoot, "app", "policy", "policy.go")
	source, err := os.ReadFile(policy)
	if err != nil {
		t.Fatalf("read policy source: %v", err)
	}
	updated := bytes.Replace(source, []byte("threshold uint32 = 42"), []byte("threshold uint32 = 43"), 1)
	if bytes.Equal(updated, source) {
		t.Fatal("policy source did not contain the expected threshold")
	}
	if err := os.WriteFile(policy, updated, 0o600); err != nil {
		t.Fatalf("update policy source: %v", err)
	}

	second, err := CompileObject(entry, "ImportedEntry", ebpf.TracePoint, options)
	if err != nil {
		t.Fatalf("compile updated source with a new public call: %v", err)
	}
	if bytes.Equal(first, second) {
		t.Fatal("public CompileObject call reused stale package contents after a source edit")
	}
}

func TestCompileObjectDeterministicWithImportedSubprogramsAndMaps(t *testing.T) {
	moduleRoot := materializeModule(t, "module_import_external")
	imported := filepath.Join(moduleRoot, "app", "kernel", "entry.go")
	for _, test := range []struct {
		name    string
		source  string
		entry   string
		program ebpf.ProgramType
	}{
		{name: "imported subprograms", source: imported, entry: "ImportedEntry", program: ebpf.TracePoint},
		{name: "BTF map relocations", source: "testdata/maps.go", entry: "ArrayUpdate", program: ebpf.TracePoint},
		{name: "TC program array", source: "testdata/calls.go", entry: "TCTailCaller", program: ebpf.SchedCLS},
	} {
		t.Run(test.name, func(t *testing.T) {
			options := &Options{License: "GPL"}
			first, err := testCompileObject(test.source, test.entry, test.program, options)
			if err != nil {
				t.Fatal(err)
			}
			second, err := testCompileObject(test.source, test.entry, test.program, options)
			if err != nil {
				t.Fatal(err)
			}
			if !bytes.Equal(first, second) {
				t.Fatal("repeated object compilation returned different bytes")
			}
		})
	}

	t.Run("codegen", func(t *testing.T) {
		firstCompiler, secondCompiler := newCompiler(), newCompiler()
		for _, item := range compileBenchmarkRequests(t) {
			t.Run(item.entry, func(t *testing.T) {
				first, firstFunctions, err := firstCompiler.compileObjectWithMetrics(item.path, item.entry, item.kind, item.opts)
				if err != nil {
					t.Fatalf("compile first codegen object: %v", err)
				}
				second, secondFunctions, err := secondCompiler.compileObjectWithMetrics(item.path, item.entry, item.kind, item.opts)
				if err != nil {
					t.Fatalf("compile second codegen object: %v", err)
				}
				firstMetrics := addBackendMetrics(backendMetrics{}, firstFunctions)
				secondMetrics := addBackendMetrics(backendMetrics{}, secondFunctions)
				if firstMetrics != secondMetrics {
					t.Errorf("repeated backend metrics = %+v, first = %+v", secondMetrics, firstMetrics)
				}
				firstELF, firstProgram := inspectBenchmarkObject(t, first, item.entry, firstMetrics)
				secondELF, secondProgram := inspectBenchmarkObject(t, second, item.entry, secondMetrics)
				if !reflect.DeepEqual(firstProgram, secondProgram) {
					t.Errorf("repeated ELF program measurements = %+v, first = %+v", secondProgram, firstProgram)
				}
				if len(first) != len(second) {
					t.Errorf("repeated ELF size = %d, first = %d", len(second), len(first))
				}
				for _, section := range []string{".BTF", ".BTF.ext"} {
					want := inspectedSectionSize(firstELF.Sections, section)
					if got := inspectedSectionSize(secondELF.Sections, section); got != want {
						t.Errorf("repeated %s size = %d, first = %d", section, got, want)
					}
				}
			})
		}
	})
}

func TestCompileObjectBuildTags(t *testing.T) {
	moduleRoot := materializeModule(t, "module_build_context")
	path := filepath.Join(moduleRoot, "app", "artifact.go")
	object, err := testCompileObject(path, "TaggedHello", ebpf.TracePoint, &Options{
		License:   "GPL",
		BuildTags: []string{"ruraq"},
	})
	if err != nil {
		t.Fatal(err)
	}
	collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatal(err)
	}
	if collection.Programs["TaggedHello"] == nil {
		t.Fatalf("program names = %v, want TaggedHello", collection.Programs)
	}
}

var compileObjectBenchmarkSink []byte

type compileBenchmarkRequest struct {
	path  string
	entry string
	kind  ebpf.ProgramType
	opts  *Options
}

func compileBenchmarkRequests(t testing.TB) []compileBenchmarkRequest {
	t.Helper()
	moduleRoot := materializeModule(t, "module_import_external")
	return []compileBenchmarkRequest{
		{path: "testdata/tracing.go", entry: "TracepointRingbufEvent", kind: ebpf.TracePoint, opts: &Options{License: "GPL"}},
		{path: "testdata/network.go", entry: "XDPFilterMarker", kind: ebpf.XDP, opts: &Options{License: "GPL"}},
		{path: "testdata/control.go", entry: "DynamicBoundedLoop", kind: ebpf.XDP, opts: &Options{License: "GPL"}},
		{path: "testdata/control.go", entry: "DynamicForLoopBoundCompileOnly", kind: ebpf.XDP, opts: &Options{License: "GPL"}},
		{path: "testdata/maps.go", entry: "ArrayUpdate", kind: ebpf.TracePoint, opts: &Options{License: "GPL"}},
		{path: "testdata/objects.go", entry: "CoreTaskPortability", kind: ebpf.TracePoint, opts: &Options{License: "GPL", EnableCORE: true}},
		{path: filepath.Join(moduleRoot, "app", "kernel", "entry.go"), entry: "ImportedEntry", kind: ebpf.TracePoint, opts: &Options{License: "GPL"}},
	}
}

func BenchmarkCompileObjects(b *testing.B) {
	requests := compileBenchmarkRequests(b)
	compile := func(b *testing.B, compiler *Compiler, request int) {
		item := requests[request]
		object, err := compiler.compileObject(item.path, item.entry, item.kind, item.opts)
		if err != nil {
			b.Fatalf("compile %s: %v", item.entry, err)
		}
		compileObjectBenchmarkSink = object
	}
	measureBatch := func(b *testing.B) backendMetrics {
		compiler := newCompiler()
		var metrics backendMetrics
		for _, item := range requests {
			_, functions, err := compiler.compileObjectWithMetrics(item.path, item.entry, item.kind, item.opts)
			if err != nil {
				b.Fatalf("measure %s: %v", item.entry, err)
			}
			metrics = addBackendMetrics(metrics, functions)
		}
		return metrics
	}

	b.Run("fresh-compiler-per-entry", func(b *testing.B) {
		b.ReportAllocs()
		var packageLoads int
		b.ResetTimer()
		for range b.N {
			for request := range requests {
				compiler := newCompiler()
				compile(b, compiler, request)
				packageLoads += compiler.PackageLoadCount()
			}
		}
		b.StopTimer()
		b.ReportMetric(float64(len(requests)), "objects/batch")
		b.ReportMetric(float64(packageLoads)/float64(b.N), "package-loads/batch")
		reportBackendMetrics(b, measureBatch(b), 1)
	})

	b.Run("new-compiler-per-batch", func(b *testing.B) {
		b.ReportAllocs()
		var packageLoads int
		b.ResetTimer()
		for range b.N {
			compiler := newCompiler()
			for request := range requests {
				compile(b, compiler, request)
			}
			packageLoads += compiler.PackageLoadCount()
		}
		b.StopTimer()
		b.ReportMetric(float64(len(requests)), "objects/batch")
		b.ReportMetric(float64(packageLoads)/float64(b.N), "package-loads/batch")
		reportBackendMetrics(b, measureBatch(b), 1)
	})

	b.Run("prepared-frontend", func(b *testing.B) {
		compiler := newCompiler()
		for request := range requests {
			compile(b, compiler, request)
		}
		b.ReportAllocs()
		b.ResetTimer()
		for range b.N {
			for request := range requests {
				compile(b, compiler, request)
			}
		}
		b.StopTimer()
		b.ReportMetric(float64(len(requests)), "objects/batch")
		b.ReportMetric(0, "package-loads/batch")
		reportBackendMetrics(b, measureBatch(b), 1)
	})

	b.Run("codegen", func(b *testing.B) {
		compiler := newCompiler()
		for _, item := range requests {
			b.Run(item.entry, func(b *testing.B) {
				var object []byte
				var functions []backendMetrics
				for range b.N {
					var err error
					object, functions, err = compiler.compileObjectWithMetrics(item.path, item.entry, item.kind, item.opts)
					if err != nil {
						b.Fatalf("compile %s: %v", item.entry, err)
					}
				}
				b.StopTimer()
				metrics := addBackendMetrics(backendMetrics{}, functions)
				inspection, program := inspectBenchmarkObject(b, object, item.entry, metrics)
				b.ReportMetric(float64(program.Instructions), "instructions/prog")
				b.ReportMetric(float64(program.InstructionSlots), "bpf-slots/prog")
				b.ReportMetric(float64(program.InstructionSlots*asm.InstructionSize), "code-B/prog")
				b.ReportMetric(float64(len(object)), "elf-B/object")
				b.ReportMetric(float64(inspectedSectionSize(inspection.Sections, ".BTF")), "btf-B/object")
				b.ReportMetric(float64(inspectedSectionSize(inspection.Sections, ".BTF.ext")), "btf-ext-B/object")
				b.ReportMetric(float64(program.RegisterMoves), "reg-moves/prog")
				b.ReportMetric(float64(program.FramePointerLoads), "fp-loads/prog")
				b.ReportMetric(float64(program.FramePointerStores), "fp-stores/prog")
				reportBackendDiagnostics(b, metrics, "/prog", 1)
				b.ReportMetric(0, "ns/op")
			})
		}
	})
}

func inspectBenchmarkObject(t testing.TB, object []byte, entry string, metrics backendMetrics) (ELFInspection, ELFProgramInfo) {
	t.Helper()
	inspection, err := InspectELF(object)
	if err != nil {
		t.Fatalf("inspect %s ELF: %v", entry, err)
	}
	for _, program := range inspection.Programs {
		if program.Name != entry {
			continue
		}
		if program.Instructions == 0 || program.Instructions != metrics.InstructionCount || program.InstructionSlots != uint64(metrics.InstructionSlots) {
			t.Fatalf("%s ELF has %d instructions and %d slots, backend reports %d instructions and %d slots",
				entry, program.Instructions, program.InstructionSlots, metrics.InstructionCount, metrics.InstructionSlots)
		}
		return inspection, program
	}
	t.Fatalf("compiled ELF has no entry named %q", entry)
	return ELFInspection{}, ELFProgramInfo{}
}

func addBackendMetrics(total backendMetrics, functions []backendMetrics) backendMetrics {
	for _, metrics := range functions {
		total.InstructionCount += metrics.InstructionCount
		total.InstructionSlots += metrics.InstructionSlots
		total.NormalizationRequests += metrics.NormalizationRequests
		total.Normalizations += metrics.Normalizations
		total.NormalizationInstructions += metrics.NormalizationInstructions
		total.NormalizationElided += metrics.NormalizationElided
		total.RegisterMoves += metrics.RegisterMoves
		total.StackLoads += metrics.StackLoads
		total.StackStores += metrics.StackStores
		total.StackBytes += metrics.StackBytes
		if metrics.MaxStackBytes > total.MaxStackBytes {
			total.MaxStackBytes = metrics.MaxStackBytes
		}
		total.SSAStackValues += metrics.SSAStackValues
		total.ScalarSpillValues += metrics.ScalarSpillValues
		total.ScalarSpillSlots += metrics.ScalarSpillSlots
		total.SuperoptRulesApplied += metrics.SuperoptRulesApplied
	}
	return total
}

func reportBackendMetrics(b *testing.B, metrics backendMetrics, iterations int) {
	if iterations == 0 {
		return
	}
	batches := float64(iterations)
	b.ReportMetric(float64(metrics.InstructionCount)/batches, "instructions/batch")
	b.ReportMetric(float64(metrics.InstructionSlots)/batches, "bpf-slots/batch")
	b.ReportMetric(float64(metrics.RegisterMoves)/batches, "reg-moves/batch")
	b.ReportMetric(float64(metrics.StackLoads)/batches, "stack-loads/batch")
	b.ReportMetric(float64(metrics.StackStores)/batches, "stack-stores/batch")
	reportBackendDiagnostics(b, metrics, "/batch", batches)
}

func reportBackendDiagnostics(b *testing.B, metrics backendMetrics, scope string, count float64) {
	b.ReportMetric(float64(metrics.NormalizationRequests)/count, "normalize-requests"+scope)
	b.ReportMetric(float64(metrics.Normalizations)/count, "normalizations"+scope)
	b.ReportMetric(float64(metrics.NormalizationInstructions)/count, "normalize-insns"+scope)
	b.ReportMetric(float64(metrics.NormalizationElided)/count, "normalize-insns-elided"+scope)
	stackUnit, maxStackUnit := "stack-frame-B/prog", "max-frame-B/prog"
	if scope == "/batch" {
		stackUnit, maxStackUnit = "stack-bytes/batch", "max-function-stack/batch"
	}
	b.ReportMetric(float64(metrics.StackBytes)/count, stackUnit)
	b.ReportMetric(float64(metrics.MaxStackBytes)/count, maxStackUnit)
	b.ReportMetric(float64(metrics.SSAStackValues)/count, "ssa-stack-values"+scope)
	b.ReportMetric(float64(metrics.ScalarSpillValues)/count, "scalar-spill-values"+scope)
	b.ReportMetric(float64(metrics.ScalarSpillSlots)/count, "scalar-spill-slots"+scope)
	b.ReportMetric(float64(metrics.SuperoptRulesApplied)/count, "superopt-rules"+scope)
}

func TestCompileRawTracepointSyscallNumber(t *testing.T) {
	const source = "testdata/tracing.go"
	const entry = "TracepointSyscallNumber"
	const section = "raw_tp/sys_enter"

	inMemory, err := testCompileCollection(source, entry, ebpf.RawTracepoint)
	if err != nil {
		t.Fatalf("compile raw tracepoint collection: %v", err)
	}
	if program := inMemory.Programs[entry]; program == nil || program.Type != ebpf.RawTracepoint ||
		program.SectionName != section || program.AttachTo != "sys_enter" || program.Flags != 0 {
		t.Fatalf("in-memory program = %#v, want non-sleepable raw tracepoint in %q", program, section)
	}

	object, err := testCompileObject(source, entry, ebpf.RawTracepoint, &Options{License: "GPL"})
	if err != nil {
		t.Fatalf("compile raw tracepoint object: %v", err)
	}
	decoded, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("decode raw tracepoint ELF: %v", err)
	}
	if program := decoded.Programs[entry]; program == nil || program.Type != ebpf.RawTracepoint ||
		program.SectionName != section || program.AttachTo != "sys_enter" || program.Flags != 0 {
		t.Fatalf("ELF program = %#v, want non-sleepable raw tracepoint in %q", program, section)
	}
}

func TestCompileProgramContractELF(t *testing.T) {
	const source = "testdata/tracing.go"
	compiler := newCompiler()
	for _, test := range []struct {
		entry    string
		kind     ebpf.ProgramType
		section  string
		attachTo string
	}{
		{"TracepointSyscallNumber", ebpf.RawTracepoint, "raw_tp/sys_enter", "sys_enter"},
		{"TracepointProcessEvent", ebpf.TracePoint, "tracepoint/sched/sched_process_exec", "sched/sched_process_exec"},
	} {
		t.Run(test.entry, func(t *testing.T) {
			options := &Options{License: "GPL", Section: test.section}
			object, err := compiler.CompileObject(source, test.entry, test.kind, options)
			if err != nil {
				t.Fatalf("CompileObject: %v", err)
			}
			packages, err := compiler.CompilePackageELFs(".", []string{source}, test.entry, options)
			if err != nil {
				t.Fatalf("CompilePackageELFs: %v", err)
			}
			if len(packages) != 1 {
				t.Fatalf("CompilePackageELFs returned %d packages, want 1", len(packages))
			}
			for _, compiled := range []struct {
				name   string
				object []byte
			}{
				{"CompileObject", object},
				{"CompilePackageELFs", packages[0].Object},
			} {
				collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(compiled.object))
				if err != nil {
					t.Fatalf("decode %s ELF: %v", compiled.name, err)
				}
				program := collection.Programs[test.entry]
				if program == nil || program.Type != test.kind || program.SectionName != test.section || program.AttachTo != test.attachTo || program.Flags != 0 {
					t.Errorf("%s program = %#v, want non-sleepable %s in section %q, attached to %q", compiled.name, program, test.kind, test.section, test.attachTo)
				}
			}
		})
	}
}

func TestCompileRawTracepointRejectsUnsupportedContracts(t *testing.T) {
	const source = "testdata/tracing.go"
	for _, test := range []struct {
		name    string
		entry   string
		section string
		want    string
	}{
		{
			name:    "unproven receiver",
			entry:   "TracepointUnprovenRawContext",
			section: "raw_tp/sys_enter",
			want:    "Arg requires the entry RawTracepoint",
		},
		{
			name:  "forwarded context",
			entry: "TracepointForwardsRawContext",
			want:  "pointer argument must reference proven non-nil local stack storage",
		},
		{
			name:  "tracepoint context",
			entry: "TracepointProcessEvent",
			want:  "not requested program type RawTracepoint",
		},
	} {
		t.Run(test.name, func(t *testing.T) {
			object, err := testCompileObject(source, test.entry, ebpf.RawTracepoint, &Options{
				License:   "GPL",
				Section:   test.section,
				EnableBTF: true,
			})
			if object != nil || err == nil || !strings.Contains(err.Error(), test.want) {
				t.Fatalf("compile raw tracepoint object = %d bytes, %v, want rejection containing %q", len(object), err, test.want)
			}
		})
	}
}

func TestRawTracepointCompilerManagedLocal(t *testing.T) {
	object, err := testCompileObject("testdata/tracing.go", "TracepointCompilerManagedLocal", ebpf.RawTracepoint, &Options{
		License:   "GPL",
		EnableBTF: true,
	})
	if err != nil {
		t.Fatalf("compile raw tracepoint local object: %v", err)
	}
	if len(object) == 0 {
		t.Fatal("raw tracepoint local object is empty")
	}
}

func TestCompileWritableRawTracepoint(t *testing.T) {
	const source, entry = "testdata/tracing.go", "TracepointTestFinish"
	for _, section := range []string{"raw_tp.w/bpf_test_finish", "raw_tp.w/sys_enter"} {
		object, err := testCompileObject(source, entry, ebpf.RawTracepointWritable, &Options{Section: section, License: "GPL"})
		if err != nil {
			t.Fatalf("compile %s: %v", section, err)
		}
		collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
		if err != nil {
			t.Fatal(err)
		}
		program := collection.Programs[entry]
		if program == nil || program.Type != ebpf.RawTracepointWritable ||
			program.SectionName != section || program.AttachTo != strings.TrimPrefix(section, "raw_tp.w/") {
			t.Errorf("unexpected metadata for %s: %#v", section, program)
		}
	}
	for _, section := range []string{"raw_tp/bpf_test_finish", "raw_tracepoint.w/bpf_test_finish"} {
		_, err := testCompileObject(source, entry, ebpf.RawTracepointWritable, &Options{Section: section, License: "GPL"})
		if err == nil || !strings.Contains(err.Error(), "incompatible with raw_tracepoint_writable programs") {
			t.Errorf("compile %s: got %v, want incompatible section", section, err)
		}
	}
}

func xdpFilterPackets() (truncated, matching []byte) {
	truncated = testenv.NetworkTestRunPacket(make([]byte, 14))
	matching = make([]byte, 18)
	binary.LittleEndian.PutUint32(matching[14:], 0x12345678)
	return truncated, testenv.NetworkTestRunPacket(matching)
}

func BenchmarkKernel_Packets(b *testing.B) {
	testenv.RequireKernel(b)
	if want := os.Getenv("RURAQ_KERNEL_RELEASE"); want != "" {
		var uts unix.Utsname
		if err := unix.Uname(&uts); err != nil {
			b.Fatalf("read benchmark kernel release: %v", err)
		}
		if release := unix.ByteSliceToString(uts.Release[:]); release != want {
			b.Fatalf("benchmark kernel release = %q, want %q", release, want)
		}
	}

	artifact := kernelProgramArtifact{
		source: "internal/testdata/network.go",
		entry:  "XDPFilterMarker",
		kind:   ebpf.XDP,
	}
	object, _, err := compileKernelObject(artifact, &Options{License: "GPL"}, false)
	if err != nil {
		b.Fatalf("compile %s: %v", artifact.entry, err)
	}
	spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		b.Fatalf("read %s ELF: %v", artifact.entry, err)
	}
	collection, err := ebpf.NewCollection(spec)
	if err != nil {
		b.Fatalf("load %s: %v", artifact.entry, err)
	}
	b.Cleanup(collection.Close)
	program := collection.Programs[artifact.entry]
	if program == nil {
		b.Fatalf("loaded ELF has no %s program", artifact.entry)
	}
	info, err := program.Info()
	if err != nil {
		b.Fatalf("read %s program information: %v", artifact.entry, err)
	}

	truncated, matching := xdpFilterPackets()
	b.Run(artifact.entry, func(b *testing.B) {
		for _, test := range []struct {
			name   string
			packet []byte
			want   uint32
		}{
			{name: "truncated", packet: truncated, want: testenv.XDPDrop},
			{name: "matching", packet: matching, want: testenv.XDPPass},
		} {
			b.Run(test.name, func(b *testing.B) {
				input := bytes.Clone(test.packet)
				check := func(stage string) {
					b.Helper()
					action, output, err := program.Test(input)
					if err != nil {
						b.Fatalf("test %s measurement: %v", stage, err)
					}
					if action != test.want || !bytes.Equal(output, test.packet) {
						b.Fatalf("%s measurement got action %d and packet %x, want action %d and unchanged packet %x",
							stage, action, output, test.want, test.packet)
					}
				}
				check("before")
				b.ResetTimer()
				action, duration, err := program.Benchmark(input, b.N, b.ResetTimer)
				b.StopTimer()
				if err != nil {
					b.Fatalf("measure XDP packet execution: %v", err)
				}
				if action != test.want {
					b.Fatalf("measured action = %d, want %d", action, test.want)
				}
				check("after")

				b.ReportMetric(float64(duration.Nanoseconds()), "kernel-ns/op")
				b.ReportMetric(0, "ns/op")
				if size, err := info.TranslatedSize(); err == nil {
					b.ReportMetric(float64(size), "xlated-B/prog")
				} else if !errors.Is(err, ebpf.ErrNotSupported) {
					b.Fatalf("read translated size: %v", err)
				}
				if size, err := info.JitedSize(); err == nil {
					b.ReportMetric(float64(size), "jited-B/prog")
				} else if !errors.Is(err, ebpf.ErrNotSupported) && !errors.Is(err, ebpf.ErrRestrictedKernel) {
					b.Fatalf("read JIT size: %v", err)
				}
				if count, ok := info.VerifiedInstructions(); ok {
					b.ReportMetric(float64(count), "verified-insns/prog")
				}
			})
		}
	})
}

func TestCompileRejectsSocketFilterByteAccess(t *testing.T) {
	_, err := testCompileObject("testdata/network.go", "SocketFilterByte", ebpf.SocketFilter, &Options{License: "GPL"})
	if err == nil || !strings.Contains(err.Error(), "SocketFilter supports packet length checks but not packet byte access") {
		t.Fatalf("CompileObject() error = %v, want a SocketFilter packet-access diagnostic", err)
	}
}

func TestCompileSocketTrimReadsOnlyContextLength(t *testing.T) {
	program, err := testCompileFile("testdata/network.go", "SocketTrim", ebpf.SocketFilter)
	if err != nil {
		t.Fatal(err)
	}
	var contextLength bool
	for _, instruction := range program.Instructions {
		if instruction.OpCode.Class() != asm.LdXClass {
			continue
		}
		if instruction.Offset == 76 || instruction.Offset == 80 {
			t.Fatalf("SocketTrim reads forbidden __sk_buff.data field: %s", instruction)
		}
		contextLength = contextLength || instruction.Offset == 0
	}
	if !contextLength {
		t.Fatal("SocketTrim did not read __sk_buff.len at offset 0")
	}
}

func TestCompileLIRCMode2(t *testing.T) {
	const entry = "ObserveIRPulse"
	object, err := testCompileObject("testdata/tracing.go", entry, ebpf.LircMode2, &Options{License: "GPL"})
	if err != nil {
		t.Fatal(err)
	}
	collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatal(err)
	}
	program := collection.Programs[entry]
	if program == nil || program.Type != ebpf.LircMode2 || program.AttachType != ebpf.AttachLircMode2 || program.SectionName != "lirc_mode2" {
		t.Fatalf("LIRC loader metadata = %+v", program)
	}
}

func TestCompileLWTPacketContracts(t *testing.T) {
	for _, test := range []struct {
		section string
		entry   string
		kind    ebpf.ProgramType
	}{
		{"lwt_in", "LWTIPv4Verdict", ebpf.LWTIn},
		{"lwt_out", "LWTIPv4Out", ebpf.LWTOut},
		{"lwt_xmit", "LWTIPv4Xmit", ebpf.LWTXmit},
		{"lwt_seg6local", "LWTIPv6SegmentVerdict", ebpf.LWTSeg6Local},
	} {
		t.Run(test.section, func(t *testing.T) {
			opts := &Options{License: "GPL", Section: test.section}
			object, err := testCompileObject("testdata/network.go", test.entry, test.kind, opts)
			if err != nil {
				t.Fatal(err)
			}
			spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
			if err != nil {
				t.Fatal(err)
			}
			got := spec.Programs[test.entry]
			if got == nil || got.Type != test.kind || got.SectionName != test.section ||
				got.AttachType != ebpf.AttachNone || got.AttachTo != "" || got.Flags != 0 {
				t.Fatalf("loader metadata = %+v, want %s in %q with route-based attachment", got, test.kind, test.section)
			}
			hook := "LWT"
			dir := writeTempRuraqModule(t, map[string]string{"bad.go": fmt.Sprintf("package testpkg\nimport \"ruraq.dev\"\nfunc Bad(p *ruraq.%s) ruraq.Verdict {pkt:=p.Bytes();if len(pkt)>0{pkt[0]=0};return ruraq.Pass}\n", hook)})
			if _, err := testCompileObject(filepath.Join(dir, "bad.go"), "Bad", test.kind, opts); err == nil || !strings.Contains(err.Error(), "read-only packet") {
				t.Fatalf("read-only packet write error = %v", err)
			}
			for _, verdict := range []string{"Next", "Tx", "Aborted", "Redirect"} {
				vdir := writeTempRuraqModule(t, map[string]string{"v.go": fmt.Sprintf("package testpkg\nimport \"ruraq.dev\"\nfunc Entry(_ *ruraq.LWT) ruraq.Verdict { return ruraq.%s }\n", verdict)})
				_, err := testCompileObject(filepath.Join(vdir, "v.go"), "Entry", test.kind, opts)
				if verdict == "Redirect" && test.kind == ebpf.LWTXmit {
					if err != nil {
						t.Fatalf("lwt_xmit rejected ruraq.Redirect: %v", err)
					}
				} else if err == nil {
					t.Fatalf("%s unexpectedly accepted ruraq.%s", test.section, verdict)
				}
			}
		})
	}
}

func writeTempRuraqModule(t *testing.T, files map[string]string) string {
	t.Helper()
	root, err := filepath.Abs("..")
	if err != nil {
		t.Fatalf("abs root: %v", err)
	}
	rootMod, err := os.ReadFile(filepath.Join(root, "go.mod"))
	if err != nil {
		t.Fatalf("read go.mod: %v", err)
	}
	var modLines []string
	for line := range strings.SplitSeq(string(rootMod), "\n") {
		trimmed := strings.TrimSpace(line)
		if strings.HasPrefix(trimmed, "module ") {
			modLines = append(modLines, "module example.com/testpkg")
			continue
		}
		if strings.HasPrefix(trimmed, "tool ") {
			continue
		}
		modLines = append(modLines, line)
	}
	modLines = append(modLines, "", "require ruraq.dev v0.0.0", "replace ruraq.dev => "+root, "")

	dir := t.TempDir()
	if err := os.WriteFile(filepath.Join(dir, "go.mod"), []byte(strings.Join(modLines, "\n")), 0o600); err != nil {
		t.Fatalf("write go.mod: %v", err)
	}
	if err := os.Symlink(filepath.Join(root, "go.sum"), filepath.Join(dir, "go.sum")); err != nil {
		t.Fatalf("symlink go.sum: %v", err)
	}
	for rel, content := range files {
		full := filepath.Join(dir, rel)
		if err := os.MkdirAll(filepath.Dir(full), 0o755); err != nil {
			t.Fatalf("mkdir %s: %v", rel, err)
		}
		if err := os.WriteFile(full, []byte(content), 0o600); err != nil {
			t.Fatalf("write %s: %v", rel, err)
		}
	}
	return dir
}

func TestCompileExplicitContextContracts(t *testing.T) {
	tests := []struct {
		source, entry string
		kind          ebpf.ProgramType
		section       string
		wantSection   string
	}{
		{"network.go", "XDPFilterMarker", ebpf.XDP, "", "xdp"},
		{"maps.go", "XDPFragsReaderAt", ebpf.XDP, "", "xdp.frags"},
		{"maps.go", "XDPDevMapRedirect", ebpf.XDP, "xdp/devmap", "xdp/devmap"},
		{"maps.go", "XDPCPUMapRedirect", ebpf.XDP, "xdp/cpumap", "xdp/cpumap"},
		{"network.go", "TCDatagramAction", ebpf.SchedCLS, "", "classifier"},
		{"network.go", "TCXIngressPolicy", ebpf.SchedCLS, "", "tcx/ingress"},
		{"network.go", "NetkitPrimaryPolicy", ebpf.SchedCLS, "", "netkit/primary"},
		{"network.go", "CgroupPacketPolicy", ebpf.CGroupSKB, "", "cgroup_skb/ingress"},
		{"network.go", "CgroupConnectPolicy", ebpf.CGroupSockAddr, "cgroup/connect4", "cgroup/connect4"},
		{"network.go", "CgroupSocketOptionPolicy", ebpf.CGroupSockopt, "cgroup/setsockopt", "cgroup/setsockopt"},
		{"network.go", "CgroupSocketPolicy", ebpf.CGroupSock, "cgroup/sock_create", "cgroup/sock_create"},
		{"network.go", "SocketFrameLength", ebpf.SkSKB, "", "sk_skb/stream_parser"},
		{"network.go", "SocketStreamVerdict", ebpf.SkSKB, "", "sk_skb/stream_verdict"},
		{"tracing.go", "TaskIteratorObservation", ebpf.Tracing, "", "iter/task"},
		{"tracing.go", "TracepointSyscallNumber", ebpf.RawTracepoint, "raw_tp/sys_enter", "raw_tp/sys_enter"},
		{"tracing.go", "TracepointSyscallResult", ebpf.RawTracepoint, "raw_tp/sys_exit", "raw_tp/sys_exit"},
		{"network.go", "LWTIPv4Xmit", ebpf.LWTXmit, "lwt_xmit", "lwt_xmit"},
	}
	for _, test := range tests {
		t.Run(test.entry, func(t *testing.T) {
			object, err := testCompileObject(filepath.Join("testdata", test.source), test.entry, test.kind,
				&Options{License: "GPL", Section: test.section, EnableBTF: true})
			if err != nil {
				t.Fatalf("CompileObject: %v", err)
			}
			spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
			if err != nil {
				t.Fatalf("LoadCollectionSpecFromReader: %v", err)
			}
			program := spec.Programs[test.entry]
			if program == nil || program.SectionName != test.wantSection {
				t.Fatalf("section for %s = %v, want %q", test.entry, program, test.wantSection)
			}
		})
	}
}

func TestCompileRejectsAttachSpecificWrites(t *testing.T) {
	for _, test := range []struct {
		entry   string
		kind    ebpf.ProgramType
		section string
		want    string
	}{
		{entry: "BadAddressWrite", kind: ebpf.CGroupSockAddr, section: "cgroup/getpeername4", want: "SetAddrPort is not writable in //ruraq:section cgroup/getpeername4"},
		{entry: "BadSockOptReturn", kind: ebpf.CGroupSockopt, section: "cgroup/setsockopt", want: "SetRetVal is only valid in //ruraq:section cgroup/getsockopt"},
	} {
		t.Run(test.entry, func(t *testing.T) {
			_, err := testCompileObject("testdata/network.go", test.entry, test.kind, &Options{License: "GPL", Section: test.section})
			if err == nil || !strings.Contains(err.Error(), test.want) {
				t.Fatalf("CompileObject() error = %v, want containing %q", err, test.want)
			}
		})
	}
}

func TestCompileContractReturnPolicies(t *testing.T) {
	tests := []struct {
		name string
		code string
		want string
	}{
		{
			name: "tcx rejects invalid verdict Tx",
			code: readTestdataCase(t, "rejections", "contract/tcx_rejects_invalid_verdict_tx.go"),
			want: "does not support ruraq.Verdict",
		},
		{
			name: "netkit rejects invalid verdict Aborted",
			code: readTestdataCase(t, "rejections", "contract/netkit_rejects_invalid_verdict_aborted.go"),
			want: "does not support ruraq.Verdict",
		},
		{
			name: "cgroup ingress rejects raw int32",
			code: readTestdataCase(t, "rejections", "contract/cgroup_ingress_rejects_raw_int32.go"),
			want: "func(*ruraq.CgroupSKB) bool or ruraq.Verdict",
		},
		{
			name: "cgroup egress rejects Next",
			code: readTestdataCase(t, "rejections", "contract/cgroup_egress_rejects_next.go"),
			want: "does not support ruraq.Verdict",
		},
		{
			name: "socket filter rejects negative return",
			code: readTestdataCase(t, "rejections", "contract/socket_filter_rejects_negative_return.go"),
			want: "must be proven non-negative",
		},
	}
	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			dir := writeTempRuraqModule(t, map[string]string{"bad.go": tc.code})
			_, err := CompilePackageELFs(dir, []string{"."}, "", &Options{License: "GPL"})
			if err == nil || !strings.Contains(err.Error(), tc.want) {
				t.Fatalf("CompilePackageELFs = %v, want substring %q", err, tc.want)
			}
		})
	}
}

func TestCompileEntryDirectivesAndList(t *testing.T) {
	i32 := &btf.Int{Name: "int", Size: 4, Encoding: btf.Signed}
	u64 := &btf.Int{Name: "u64", Size: 8, Encoding: btf.Unsigned}
	fnFentry := &btf.Func{Name: "bpf_fentry_test2", Type: &btf.FuncProto{
		Return: i32,
		Params: []btf.FuncParam{{Name: "a", Type: i32}, {Name: "b", Type: u64}},
	}}
	fnLSM := &btf.Func{Name: "bpf_lsm_mmap_addr", Type: &btf.FuncProto{
		Return: i32,
		Params: []btf.FuncParam{{Name: "addr", Type: u64}},
	}}
	fnTP := &btf.Typedef{Name: "btf_trace_sched_switch", Type: &btf.Pointer{Target: &btf.FuncProto{
		Return: &btf.Void{},
		Params: []btf.FuncParam{{Name: "__data", Type: &btf.Pointer{Target: &btf.Void{}}}, {Name: "preempt", Type: i32}},
	}}}
	builder, err := btf.NewBuilder([]btf.Type{fnFentry, fnLSM, fnTP}, nil)
	if err != nil {
		t.Fatal(err)
	}
	refBTF, err := builder.Spec()
	if err != nil {
		t.Fatal(err)
	}

	dir, ov := overlaySinglePackageCase(t, "entries", map[string]string{
		"entries.go": readTestdataCase(t, "packages", "entries/entries.go"),
	})

	// ListPackages must succeed without kernel BTF and report unresolved ABIStatus for BTF entries.
	listed, err := newCompiler().ListPackagesWithOverlay(dir, []string{"."}, nil, ov)
	if err != nil {
		t.Fatalf("ListPackages: %v", err)
	}
	if len(listed) != 1 || len(listed[0].Programs) != 9 {
		t.Fatalf("listed %d packages, %d programs; want 1 package with 9 programs", len(listed), len(listed[0].Programs))
	}
	byName := make(map[string]PackageProgram)
	for _, p := range listed[0].Programs {
		byName[p.Name] = p
	}
	if byName["Enter"].ABIStatus != "unresolved" || byName["Enter"].Target != "bpf_fentry_test2" || byName["Enter"].Contract != "fentry" {
		t.Errorf("unexpected Enter list metadata: %+v", byName["Enter"])
	}
	if !byName["SleepEnter"].Sleepable || byName["DynamicTP"].Binding != "runtime" || byName["StaticTP"].Binding != "static" {
		t.Errorf("unexpected list metadata: SleepEnter=%+v DynamicTP=%+v StaticTP=%+v", byName["SleepEnter"], byName["DynamicTP"], byName["StaticTP"])
	}

	objs, err := CompilePackageELFs(dir, []string{"."}, "", &Options{License: "GPL", EnableBTF: true, KernelBTF: refBTF, Overlay: ov})
	if err != nil {
		t.Fatalf("CompilePackageELFs: %v", err)
	}
	spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(objs[0].Object))
	if err != nil {
		t.Fatalf("LoadCollectionSpecFromReader: %v", err)
	}
	for _, want := range []struct {
		name    string
		section string
	}{
		{"Enter", "fentry/bpf_fentry_test2"},
		{"Exit", "fexit/bpf_fentry_test2"},
		{"SleepEnter", "fentry.s/bpf_fentry_test2"},
		{"ModRet", "fmod_ret/bpf_fentry_test2"},
		{"Guard", "lsm/mmap_addr"},
		{"CgroupGuard", "lsm_cgroup/mmap_addr"},
		{"OnSwitch", "tp_btf/sched_switch"},
		{"StaticTP", "tracepoint/syscalls/sys_enter_openat"},
		{"DynamicTP", "tracepoint"},
	} {
		prog := spec.Programs[want.name]
		if prog == nil || prog.SectionName != want.section {
			t.Errorf("program %s = %+v, want section %q", want.name, prog, want.section)
		}
	}
}

func TestCompileRejectsInvalidEntryDirectives(t *testing.T) {
	tests := []struct {
		name string
		code string
		want string
	}{
		{
			name: "unknown directive",
			code: "package testpkg\n//ruraq:fentery foo\nfunc Bad() {}\n",
			want: `unknown ruraq directive "fentery"`,
		},
		{
			name: "duplicate section directives",
			code: "package testpkg\n//ruraq:section fentry/foo\n//ruraq:section fentry/foo\nfunc Bad() {}\n",
			want: "multiple //ruraq:section directives",
		},
		{
			name: "misplaced directive",
			code: "package testpkg\n//ruraq:section fentry/foo\n\nfunc Bad() {}\n",
			want: "must immediately precede a package-level declaration",
		},
		{
			name: "wildcard on single symbol",
			code: "package testpkg\n//ruraq:section kprobe/sys_*\nfunc Bad() {}\n",
			want: "must not contain wildcards",
		},
		{
			name: "contradictory closed context and directive",
			code: "package testpkg\nimport \"ruraq.dev\"\n//ruraq:section fentry/foo\nfunc Bad(ctx *ruraq.XDP) ruraq.Verdict { return ruraq.Pass }\n",
			want: "incompatible context *ruraq.XDP",
		},
		{
			name: "escaping freplace reference path",
			code: "package testpkg\n//ruraq:section freplace/../outside.o\nfunc Bad() int32 { return 0 }\n",
			want: "unknown //ruraq:section prefix",
		},
	}
	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			dir := writeTempRuraqModule(t, map[string]string{"bad.go": tc.code})
			_, err := newCompiler().ListPackages(dir, []string{"."}, nil)
			if err == nil || !strings.Contains(err.Error(), tc.want) {
				t.Fatalf("ListPackages = %v, want substring %q", err, tc.want)
			}
		})
	}
}

func TestEntryReturnContracts(t *testing.T) {
	for _, tc := range []struct {
		name, entry, sourceCase string
		kind                    ebpf.ProgramType
		want                    string
	}{
		{"nonvoid observation", "", "nonvoid-tracepoint", ebpf.TracePoint, "no return value"},
		{"raw XDP result", "", "raw-xdp-result", ebpf.XDP, "ruraq.Verdict"},
		{"TC verdict on XDP", "", "tc-verdict-on-xdp", ebpf.XDP, "does not support ruraq.Verdict"},
		{"XDP verdict on TC", "", "xdp-verdict-on-tc", ebpf.SchedCLS, "does not support ruraq.Verdict"},
		{"raw redirect fallback", "", "raw-redirect-fallback", ebpf.XDP, "cannot use"},
		{"aggregate debug argument", "", "aggregate-debug-argument", ebpf.TracePoint, "print supports only constant strings and integers"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			var err error
			if tc.sourceCase == "" {
				_, err = testCompileFile("testdata/maps.go", tc.entry, tc.kind)
			} else {
				source := readCompilerSourceCase(t, tc.sourceCase)
				dir := writeTempRuraqModule(t, map[string]string{"bad.go": source})
				_, err = testCompileFile(filepath.Join(dir, "bad.go"), "Bad", tc.kind)
			}
			if err == nil || !strings.Contains(err.Error(), tc.want) {
				t.Fatalf("compile error = %v, want %q", err, tc.want)
			}
		})
	}
}

func readCompilerSourceCase(t *testing.T, name string) string {
	t.Helper()
	archive, err := txtar.ParseFile("check/testdata/compiler_rejections.txtar")
	if err != nil {
		t.Fatal(err)
	}
	want := name + ".go"
	for _, file := range archive.Files {
		if file.Name == want {
			return strings.TrimSpace(string(file.Data)) + "\n"
		}
	}
	t.Fatalf("source case %q is missing from testdata/compiler_rejections.txt", name)
	return ""
}

func TestPacketViews(t *testing.T) {
	for _, tc := range []struct{ name, entry, want string }{
		{"guarded", "PacketViewsGuarded", ""},
		{"index", "PacketViewsIndex", "packet index"},
		{"append", "PacketViewsAppend", "cannot grow"},
		{"escape", "PacketViewsEscape", "escape"},
		{"stale", "PacketViewsStale", "stale packet"},
		{"stale branch", "PacketViewsStaleBranch", "stale packet"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			_, err := testCompileFile("testdata/maps.go", tc.entry, ebpf.XDP)
			if err != nil && (tc.want == "" || !strings.Contains(err.Error(), tc.want)) || err == nil && tc.want != "" {
				t.Fatalf("got %v want %q", err, tc.want)
			}
		})
	}
	if _, err := testCompileFile("testdata/network.go", "PacketSliceReturnRejected", ebpf.XDP); err == nil ||
		!strings.Contains(err.Error(), "packet-backed slices cannot escape") || !strings.Contains(err.Error(), "network.go:") {
		t.Fatalf("returned packet view error = %v, want an explicit packet escape rejection", err)
	}
}

func TestXDPFragmentReader(t *testing.T) {
	obj, err := testCompileObject("testdata/maps.go", "XDPFragsReaderAt", ebpf.XDP, &Options{Section: "xdp.frags", License: "GPL"})
	if err != nil {
		t.Fatal(err)
	}
	spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(obj))
	if err != nil {
		t.Fatal(err)
	}
	var read, init bool
	for _, ins := range spec.Programs["XDPFragsReaderAt"].Instructions {
		if ins.IsBuiltinCall() && ins.Constant == int64(asm.FnDynptrRead) {
			read = true
		}
		if ins.Reference() == "bpf_dynptr_from_xdp" {
			init = true
		}
	}
	if !read || !init {
		t.Fatalf("missing fragment operations: init=%v read=%v", init, read)
	}
}

func TestXDPFragmentResizeHelpers(t *testing.T) {
	headTail := []asm.BuiltinFunc{asm.FnXdpAdjustHead, asm.FnXdpAdjustTail}
	headLenTail := []asm.BuiltinFunc{asm.FnXdpAdjustHead, asm.FnXdpGetBuffLen, asm.FnXdpAdjustTail}
	for _, tc := range []struct {
		entry, section string
		want           []asm.BuiltinFunc
	}{
		{"XDPDataPrefixSlice", "xdp", headTail},
		{"XDPDataPrefixSlice", "xdp.frags", headLenTail},
		{"XDPDataPrefixSlice", "xdp.frags/devmap", headLenTail},
		{"XDPDataPrefixSlice", "xdp.frags/cpumap", headLenTail},
		{"XDPShrinkData", "xdp.frags", headTail},
	} {
		t.Run(tc.entry+"/"+tc.section, func(t *testing.T) {
			obj, err := testCompileObject("testdata/network.go", tc.entry, ebpf.XDP, &Options{Section: tc.section, License: "GPL"})
			if err != nil {
				t.Fatal(err)
			}
			spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(obj))
			if err != nil {
				t.Fatal(err)
			}
			prog := spec.Programs[tc.entry]
			if prog.SectionName != tc.section || (prog.Flags&unix.BPF_F_XDP_HAS_FRAGS != 0) != (tc.section != "xdp") {
				t.Fatalf("unexpected section %q or flags %#x for %q", prog.SectionName, prog.Flags, tc.section)
			}
			var helpers []asm.BuiltinFunc
			for _, ins := range prog.Instructions {
				if ins.IsBuiltinCall() {
					helpers = append(helpers, asm.BuiltinFunc(ins.Constant))
				}
			}
			if !slices.Equal(helpers, tc.want) {
				t.Fatalf("resize helpers = %v, want %v", helpers, tc.want)
			}
		})
	}
}

func TestXDPFragmentResize(t *testing.T) {
	const entry = "XDPDataFirst64"
	obj, err := testCompileObject("testdata/network.go", entry, ebpf.XDP, &Options{Section: "xdp.frags", License: "GPL"})
	if err != nil {
		t.Fatal(err)
	}
	for _, tc := range []struct {
		linear    uint64
		wantRet   uint64
		wantDelta int32
	}{
		{128, testenv.XDPPass, -576},
		{64, testenv.XDPPass, -576},
		{63, testenv.XDPDrop, 0},
	} {
		// Direct accesses see only the linear head. XDP helpers use all of Data.
		ctx := &isa.VMContext{Data: make([]byte, 640), Ctx: make([]byte, 24)}
		isa.WriteLE(ctx.Ctx[0:4], isa.VMMemBase)
		isa.WriteLE(ctx.Ctx[4:8], isa.VMMemBase+tc.linear)
		isa.WriteLE(ctx.Ctx[8:12], isa.VMMemBase)
		var delta int32
		ctx.Helper = func(fn asm.BuiltinFunc, _, r2, _, _, _ uint64) (uint64, bool) {
			if fn == asm.FnXdpAdjustTail {
				delta = int32(r2)
			}
			return 0, false
		}
		ret, err := isa.InterpretObject(obj, entry, ctx)
		if err != nil {
			t.Fatal(err)
		}
		wantLen := 640 + int(tc.wantDelta)
		if ret != tc.wantRet || delta != tc.wantDelta || len(ctx.Data) != wantLen {
			t.Errorf("linear=%d: got verdict=%d delta=%d len=%d, want verdict=%d delta=%d len=%d",
				tc.linear, ret, delta, len(ctx.Data), tc.wantRet, tc.wantDelta, wantLen)
		}
	}
}

func TestPacketReadOnly(t *testing.T) {
	for _, tc := range []struct {
		entry, section string
		kind           ebpf.ProgramType
	}{
		{"ReadOnlySocketFilter", "socket", ebpf.SocketFilter},
		{"ReadOnlyCgroupSKBIngress", "cgroup_skb/ingress", ebpf.CGroupSKB},
		{"ReadOnlyFlowDissector", "flow_dissector", ebpf.FlowDissector},
	} {
		t.Run(tc.entry, func(t *testing.T) {
			_, err := testCompileObject("testdata/maps.go", tc.entry, tc.kind, &Options{License: "GPL", Section: tc.section, EnableCORE: true})
			want := "read-only packet"
			if tc.kind == ebpf.SocketFilter {
				want = "SocketFilter supports packet length checks but not packet byte access"
			}
			if err == nil || !strings.Contains(err.Error(), want) {
				t.Fatalf("write got %v", err)
			}
		})
	}
}

func TestAnalyzerContracts(t *testing.T) {
	root := materializeModule(t, "analyzer_contracts")
	analysistest.RunWithSuggestedFixes(t, filepath.Join(root, "app"), Analyzer, ".")
}

func TestAnalyzerReportsMissingRequiredSection(t *testing.T) {
	root := materializeModule(t, "analyzer_contracts")
	analysistest.Run(t, filepath.Join(root, "app"), Analyzer, "./missing_section")
}

func TestAnalyzerOnDemandSSAAndDirectiveOnly(t *testing.T) {
	if len(Analyzer.Requires) != 0 {
		t.Fatalf("len(Analyzer.Requires) = %d, want 0 (on-demand SSA)", len(Analyzer.Requires))
	}

	root := materializeModule(t, "analyzer_contracts")
	appDir := filepath.Join(root, "app")
	files := map[string]string{
		"multihook/clean.go":       readTestdataCase(t, "packages", "analyzer/multihook/clean.go"),
		"multihook_bad/bad.go":     readTestdataCase(t, "packages", "analyzer/multihook_bad/bad.go"),
		"exportonly/exportonly.go": readTestdataCase(t, "packages", "analyzer/exportonly/exportonly.go"),
		"plain/plain.go":           readTestdataCase(t, "packages", "analyzer/plain/plain.go"),
	}
	for rel, content := range files {
		full := filepath.Join(appDir, filepath.FromSlash(rel))
		if err := os.MkdirAll(filepath.Dir(full), 0o755); err != nil {
			t.Fatalf("mkdir %s: %v", full, err)
		}
		if err := os.WriteFile(full, []byte(content), 0o644); err != nil {
			t.Fatalf("write %s: %v", full, err)
		}
	}

	analysistest.Run(t, appDir, Analyzer, "./multihook", "./multihook_bad", "./exportonly", "./plain")
}

func TestTaskIdentityAndAddrPortDeadLoad(t *testing.T) {
	if _, err := testCompileObject("testdata/tracing.go", "TaskIdentityTracepoint", ebpf.TracePoint, &Options{License: "GPL"}); err != nil {
		t.Fatalf("TaskIdentityTracepoint compile error: %v", err)
	}
	if _, err := testCompileObject("testdata/tracing.go", "TaskIdentityXDPRejected", ebpf.XDP, &Options{License: "GPL"}); err == nil || !strings.Contains(err.Error(), "task context") {
		t.Fatalf("TaskIdentityXDPRejected error = %v, want task-context rejection", err)
	}

	apObj, err := testCompileObject("testdata/network.go", "Connect6PortOnly", ebpf.CGroupSockAddr, &Options{License: "GPL", Section: "cgroup/connect6"})
	if err != nil {
		t.Fatalf("Connect6PortOnly compile error: %v", err)
	}
	apSpec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(apObj))
	if err != nil {
		t.Fatalf("load Connect6PortOnly spec: %v", err)
	}
	for _, ins := range apSpec.Programs["Connect6PortOnly"].Instructions {
		if ins.OpCode.Class() == asm.LdXClass && ins.OpCode.Mode() == asm.MemMode && ins.OpCode.Size() == asm.Word &&
			ins.Src == asm.R1 && ins.Offset >= 8 && ins.Offset <= 20 {
			t.Errorf("Connect6PortOnly emitted dead IPv6 address load: %v", ins)
		}
	}
}

func TestVerdictAndCgroupModifiers(t *testing.T) {
	if _, err := testCompileObject("testdata/network.go", "VerdictXDPNextRejected", ebpf.XDP, &Options{License: "GPL"}); err == nil {
		t.Fatal("VerdictXDPNextRejected unexpectedly compiled")
	}
	if _, err := testCompileObject("testdata/network.go", "VerdictNetfilterTxRejected", ebpf.Netfilter, &Options{License: "GPL"}); err == nil {
		t.Fatal("VerdictNetfilterTxRejected unexpectedly compiled")
	}
	if _, err := testCompileObject("testdata/network.go", "VerdictTCNextRejected", ebpf.SchedCLS, &Options{License: "GPL"}); err == nil {
		t.Fatal("VerdictTCNextRejected unexpectedly compiled")
	}
	if _, err := testCompileObject("testdata/network.go", "CgroupEgressCongestion", ebpf.CGroupSKB, &Options{License: "GPL", Section: "cgroup_skb/egress"}); err != nil {
		t.Fatalf("CgroupEgressCongestion failed: %v", err)
	}
	if _, err := testCompileObject("testdata/network.go", "CgroupIngressCongestionRejected", ebpf.CGroupSKB, &Options{License: "GPL", Section: "cgroup_skb/ingress"}); err == nil {
		t.Fatal("CgroupIngressCongestionRejected unexpectedly compiled")
	}
	if _, err := testCompileObject("testdata/network.go", "CgroupBindBypass", ebpf.CGroupSockAddr, &Options{License: "GPL", Section: "cgroup/bind4"}); err != nil {
		t.Fatalf("CgroupBindBypass failed: %v", err)
	}
	if _, err := testCompileObject("testdata/network.go", "CgroupConnectBypassRejected", ebpf.CGroupSockAddr, &Options{License: "GPL", Section: "cgroup/connect4"}); err == nil {
		t.Fatal("CgroupConnectBypassRejected unexpectedly compiled")
	}
}

func mapKeys[V any](values map[string]V) []string {
	keys := make([]string, 0, len(values))
	for key := range values {
		keys = append(keys, key)
	}
	sort.Strings(keys)
	return keys
}

// StdlibAuditMode reports whether obj is lowered via an explicit compiler
// contract ("contract") or ordinary Go SSA ("ssa"), delegating directly to
// the compiler's call resolver.
func StdlibAuditMode(pkgPath string, obj types.Object) string {
	if obj == nil {
		return "ssa"
	}
	if fn, ok := obj.(*types.Func); ok {
		if isStdlibContractFunc(pkgPath, fn) {
			return "contract"
		}
		return "ssa"
	}
	if tn, ok := obj.(*types.TypeName); ok {
		for _, typ := range []types.Type{tn.Type(), types.NewPointer(tn.Type())} {
			ms := types.NewMethodSet(typ)
			for i := range ms.Len() {
				if m, ok := ms.At(i).Obj().(*types.Func); ok && m.Exported() && isStdlibContractFunc(pkgPath, m) {
					return "contract"
				}
			}
		}
	}
	return "ssa"
}

func isStdlibContractFunc(pkgPath string, fn *types.Func) bool {
	if fn == nil {
		return false
	}
	sig, _ := fn.Type().(*types.Signature)
	ext := &ExternalFunc{
		PkgPath:   pkgPath,
		Name:      fn.Name(),
		Signature: sig,
		Object:    fn,
	}
	res := resolveCallTarget(ext, "ruraq.dev", true)
	return res.Kind == callResolveMandatoryBoundary || res.Kind == callResolveNecessarySpecialization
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

func RecordStdlibAuditSummary(t *testing.T, s testenv.StdlibAuditSummary) {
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

func compileKernelObject(artifact kernelProgramArtifact, options *Options, metrics bool) ([]byte, []backendMetrics, error) {
	path := testenv.KernelCompilePath(artifact.source)
	return testCompilerFor(path).compileObjectInternal(path, artifact.entry, artifact.kind, options, metrics)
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

const bpfWQInitKfunc = check.BPFWQInitKfunc

const bpfWQSetCallbackKfunc = check.BPFWQSetCallbackKfunc

const bpfWQSetCallbackImpl = check.BPFWQSetCallbackImpl

const bpfWQStartKfunc = check.BPFWQStartKfunc

const channelSlotsOffset = check.ChannelSlotsOffset

func exactRange(value int64) integerRange { return check.ExactRange(value) }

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

func arenaAllocationOrigin(function *FunctionIR, value ValueID, plan *arenaFunctionPlan) *InstructionIR {
	return check.ArenaAllocationOrigin(function, value, plan)
}

func arenaValueHasOrigin(function *FunctionIR, value, allocation ValueID, seen map[ValueID]bool) bool {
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

func TestCompilePerfEventContextABI(t *testing.T) {
	const source, entry = "testdata/tracing.go", "MeasurePerfSample"
	origHostBTF := mir.HostKernelBTFPath
	mir.HostKernelBTFPath = filepath.Join(t.TempDir(), "missing-vmlinux")
	t.Cleanup(func() { mir.HostKernelBTFPath = origHostBTF })
	if _, err := testCompileObject(source, entry, ebpf.PerfEvent, &Options{License: "GPL"}); err == nil ||
		!strings.Contains(err.Error(), "default kernel BTF") || !strings.Contains(err.Error(), "-kernel-btf") {
		t.Fatalf("perf entry with missing default BTF = %v, want actionable missing-BTF diagnostic", err)
	}
	for _, test := range []struct {
		name   string
		offset int16
		size   uint32
		want   string
	}{
		{name: "reference layout", offset: 168, size: 8},
		{name: "reordered reference layout", offset: 192, size: 8},
		{name: "incompatible width", offset: 168, size: 4, want: "requires an unsigned 8-byte scalar"},
		{name: "unaligned field", offset: 172, size: 8, want: "outside the aligned BPF load range"},
	} {
		t.Run(test.name, func(t *testing.T) {
			typ := &btf.Struct{Name: "bpf_perf_event_data", Size: 216, Members: []btf.Member{{
				Name: "sample_period", Offset: btf.Bits(test.offset) * 8,
				Type: &btf.Int{Name: "sample_period_t", Size: test.size, Encoding: btf.Unsigned},
			}}}
			reference := entryABIReference(t, typ)
			options := &Options{License: "GPL", KernelBTF: reference}
			object, err := testCompileObject(source, entry, ebpf.PerfEvent, options)
			if test.want != "" {
				if err == nil || !strings.Contains(err.Error(), test.want) {
					t.Fatalf("compile perf entry with invalid BTF = %v, want %q", err, test.want)
				}
				return
			}
			if err != nil {
				t.Fatal(err)
			}
			if test.offset == 168 {
				_, err := testCompileObject(source, "PerfSampleFromFabricatedContext", ebpf.PerfEvent, options)
				if err == nil || !strings.Contains(err.Error(), "original entry context") {
					t.Fatalf("sample from Go allocation = %v, want context provenance diagnostic", err)
				}
			}
			specified, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
			if err != nil {
				t.Fatal(err)
			}
			program := specified.Programs[entry]
			if program == nil || program.Type != ebpf.PerfEvent || program.SectionName != "perf_event" || program.AttachType != ebpf.AttachNone {
				t.Fatalf("loaded metadata = %+v, want perf_event without expected attach type", program)
			}
			for _, instruction := range program.Instructions {
				if instruction.OpCode == asm.LoadMemOp(asm.DWord) && instruction.Src == asm.R1 && instruction.Offset == test.offset {
					return
				}
			}
			t.Errorf("perf entry has no sample period load at reference BTF offset %d", test.offset)
		})
	}
}

func TestCompileKprobeContextABI(t *testing.T) {
	alias := &btf.Typedef{Name: "bpf_user_pt_regs_t", Type: &btf.Struct{Name: "pt_regs", Size: 168, Members: []btf.Member{{
		Name: "ip", Offset: 128 * 8,
		Type: &btf.Int{Name: "unsigned long", Size: 8, Encoding: btf.Unsigned},
	}}}}
	reference := entryABIReference(t, alias)
	const source, entry = "testdata/tracing.go", "MeasureKprobeIP"
	valid := &Options{Section: "kprobe/__x64_sys_getpgid", License: "GPL", KernelBTF: reference}
	object, err := testCompileObject(source, entry, ebpf.Kprobe, valid)
	if err != nil {
		t.Fatal(err)
	}
	spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatal(err)
	}
	program := spec.Programs[entry]
	if program == nil || program.Type != ebpf.Kprobe || program.AttachType != ebpf.AttachNone ||
		program.SectionName != valid.Section || program.AttachTo != "__x64_sys_getpgid" {
		t.Fatalf("Cilium program = %+v, want kprobe of __x64_sys_getpgid", program)
	}
	for _, section := range []string{"kprobe", "kprobe.multi/__x64_sys_getpgid"} {
		if _, err := testCompileObject(source, entry, ebpf.Kprobe, &Options{Section: section, License: "GPL", KernelBTF: reference}); err == nil ||
			!strings.Contains(err.Error(), "is incompatible") {
			t.Errorf("compile %q = %v, want incompatible section error", section, err)
		}
	}
	for _, instruction := range program.Instructions {
		if instruction.OpCode == asm.LoadMemOp(asm.DWord) && instruction.Src == asm.R1 && instruction.Offset == 128 {
			return
		}
	}
	t.Errorf("kprobe entry has no unsigned register read at its reference BTF offset")
}

func entryABIReference(t *testing.T, typ btf.Type) *btf.Spec {
	t.Helper()
	builder, err := btf.NewBuilder([]btf.Type{typ}, nil)
	if err != nil {
		t.Fatal(err)
	}
	data, err := builder.Marshal(nil, nil)
	if err != nil {
		t.Fatal(err)
	}
	reference, err := btf.LoadSpecFromReader(bytes.NewReader(data))
	if err != nil {
		t.Fatal(err)
	}
	return reference
}

func TestCompileLSMMmapAddr(t *testing.T) {
	reference := entryABIReference(t, &btf.Func{
		Name: "bpf_lsm_mmap_addr", Linkage: btf.GlobalFunc,
		Type: &btf.FuncProto{
			Params: []btf.FuncParam{{Name: "addr", Type: &btf.Int{Name: "unsigned long", Size: 8, Encoding: btf.Unsigned}}},
			Return: &btf.Int{Name: "int", Size: 4, Encoding: btf.Signed},
		},
	})
	const source, section, entry = "testdata/tracing.go", "lsm/mmap_addr", "LSMMmapDeny"
	object, err := testCompileObject(source, entry, ebpf.LSM, &Options{Section: section, License: "GPL", KernelBTF: reference})
	if err != nil {
		t.Fatal(err)
	}
	spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatal(err)
	}
	program := spec.Programs[entry]
	if program == nil || program.Type != ebpf.LSM || program.AttachType != ebpf.AttachLSMMac ||
		program.SectionName != section || program.AttachTo != "mmap_addr" || program.Flags != 0 {
		t.Fatalf("Cilium program = %+v, want classic LSM MAC mmap_addr attachment", program)
	}
	for _, test := range []struct {
		entry   string
		section string
		license string
		want    string
	}{
		{entry, section, "Proprietary", "LSM programs require a GPL-compatible"},
		{entry, "lsm/file_mprotect", "GPL", "not found"},
		{"LSMMmapIgnoresPrevious", section, "GPL", "must preserve a nonzero previous decision"},
		{"LSMMmapBadErrno", section, "GPL", "entry error must be nil or syscall.Errno"},
		{"LSMMmapMissingPrevious", section, "GPL", "requires 2 BTF arguments"},
	} {
		t.Run(test.entry+"/"+test.section+"/"+test.license, func(t *testing.T) {
			opts := &Options{Section: test.section, License: test.license, KernelBTF: reference}
			if _, err := testCompileObject(source, test.entry, ebpf.LSM, opts); err == nil || !strings.Contains(err.Error(), test.want) {
				t.Errorf("compile %s = %v, want %q", test.entry, err, test.want)
			}
		})
	}
}

func TestCompileMultipleResultLayouts(t *testing.T) {
	for _, entry := range []string{
		"MultiResultScalarForward",
		"MultiResultAggregateLayout",
		"MultiResultNamedReturns",
		"MultiResultBoundedString",
		"MultiResultDeferredDiscard",
	} {
		t.Run(entry, func(t *testing.T) {
			collection, err := testCompileCollection("testdata/calls.go", entry, ebpf.XDP)
			if err != nil {
				t.Fatalf("compile multiple-result entry: %v", err)
			}
			program := collection.Programs[entry]
			if program == nil || program.Type != ebpf.XDP || len(program.Instructions) == 0 {
				t.Fatalf("program = %#v, want nonempty XDP program", program)
			}
		})
	}
}

func TestCompileObjectMultipleResultStringUsesTypedFrame(t *testing.T) {
	object, err := testCompileObject("testdata/calls.go", "MultiResultBoundedString", ebpf.XDP, &Options{License: "GPL", EnableBTF: true})
	if err != nil {
		t.Fatalf("CompileObject() error = %v", err)
	}
	collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("parse compiled object: %v", err)
	}
	if len(collection.Maps) != 2 {
		t.Fatalf("object maps = %v, want exactly DeferOut and .rodata", mapKeys(collection.Maps))
	}
	for _, name := range []string{"DeferOut", ".rodata"} {
		if collection.Maps[name] == nil {
			t.Fatalf("object maps = %v, want explicit map and referenced read-only data map %q", mapKeys(collection.Maps), name)
		}
	}
	if collection.Maps[".rodata"].Flags&(1<<7) == 0 {
		t.Fatalf(".rodata map flags = %#x, want BPF_F_RDONLY_PROG", collection.Maps[".rodata"].Flags)
	}
	typ, err := collection.Types.AnyTypeByName("ruraq_func_1")
	if err != nil {
		t.Fatalf("look up helper BTF function: %v", err)
	}
	function, ok := typ.(*btf.Func)
	if !ok {
		t.Fatalf("helper BTF type = %T, want *btf.Func", typ)
	}
	prototype, ok := function.Type.(*btf.FuncProto)
	if !ok || len(prototype.Params) != 2 {
		t.Fatalf("helper BTF prototype = %#v, want argument and result frame pointers", function.Type)
	}
	if prototype.Params[0].Name != "args" || prototype.Params[1].Name != "results" {
		t.Fatalf("helper BTF parameters = %#v, want typed argument and result frames", prototype.Params)
	}
	resultPointer, ok := prototype.Params[1].Type.(*btf.Pointer)
	if !ok {
		t.Fatalf("result frame parameter = %T, want pointer", prototype.Params[1].Type)
	}
	results, ok := resultPointer.Target.(*btf.Struct)
	if !ok || len(results.Members) != 2 {
		t.Fatalf("result frame = %#v, want scalar and string descriptor fields", resultPointer.Target)
	}
	if results.Members[0].Offset != 0 || results.Members[1].Offset != 64 {
		t.Fatalf("result field offsets = %d/%d, want 0/64 bits", results.Members[0].Offset, results.Members[1].Offset)
	}
	descriptor, ok := results.Members[1].Type.(*btf.Struct)
	if !ok || len(descriptor.Members) != 2 {
		t.Fatalf("string result descriptor = %#v, want data pointer and byte length", results.Members[1].Type)
	}
	if _, ok := descriptor.Members[0].Type.(*btf.Pointer); !ok || descriptor.Members[1].Name != "len" {
		t.Fatalf("string descriptor fields = %#v, want typed data pointer and len", descriptor.Members)
	}
}

func TestCompileObjectMultipleResultUsesPointerBTFABI(t *testing.T) {
	object, err := testCompileObject("testdata/calls.go", "MultiResultAggregateLayout", ebpf.XDP, &Options{License: "GPL", EnableBTF: true})
	if err != nil {
		t.Fatalf("CompileObject() error = %v", err)
	}
	collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("parse compiled BPF object: %v", err)
	}
	typ, err := collection.Types.AnyTypeByName("ruraq_func_1")
	if err != nil {
		t.Fatalf("look up helper BTF function: %v", err)
	}
	function, ok := typ.(*btf.Func)
	if !ok {
		t.Fatalf("helper BTF type = %T, want *btf.Func", typ)
	}
	prototype, ok := function.Type.(*btf.FuncProto)
	if !ok {
		t.Fatalf("helper BTF prototype = %T, want *btf.FuncProto", function.Type)
	}
	if _, ok := prototype.Return.(*btf.Void); !ok {
		t.Fatalf("helper BTF return = %T, want void for the pointer result ABI", prototype.Return)
	}
	if len(prototype.Params) != 2 || prototype.Params[0].Name != "result" || prototype.Params[1].Name != "value" {
		t.Fatalf("helper BTF parameters = %#v, want hidden result pointer followed by value", prototype.Params)
	}
	resultPointer, ok := prototype.Params[0].Type.(*btf.Pointer)
	if !ok {
		t.Fatalf("hidden result parameter = %T, want *btf.Pointer", prototype.Params[0].Type)
	}
	resultStruct, ok := resultPointer.Target.(*btf.Struct)
	if !ok || len(resultStruct.Members) != 3 {
		t.Fatalf("hidden result target = %#v, want a three-field result struct", resultPointer.Target)
	}
	for index, wantOffset := range []btf.Bits{0, 32, 96} {
		if resultStruct.Members[index].Offset != wantOffset {
			t.Errorf("result field %d BTF offset = %d bits, want %d", index, resultStruct.Members[index].Offset, wantOffset)
		}
	}
}

func TestCompileObjectFiveResultABIMatchesTypedLayout(t *testing.T) {
	object, err := testCompileObject("testdata/calls.go", "ABIFrameFiveResults", ebpf.XDP, &Options{License: "GPL", EnableBTF: true})
	if err != nil {
		t.Fatalf("CompileObject() error = %v", err)
	}
	collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("parse compiled object: %v", err)
	}
	typ, err := collection.Types.AnyTypeByName("ruraq_func_1")
	if err != nil {
		t.Fatalf("look up helper BTF function: %v", err)
	}
	function, ok := typ.(*btf.Func)
	if !ok {
		t.Fatalf("helper BTF type = %T, want *btf.Func", typ)
	}
	prototype, ok := function.Type.(*btf.FuncProto)
	if !ok || len(prototype.Params) != 2 {
		t.Fatalf("helper BTF prototype = %#v, want hidden result pointer and one source argument", function.Type)
	}
	if prototype.Params[0].Name != "result" || prototype.Params[1].Name != "seed" {
		t.Fatalf("helper BTF parameters = %#v, want result frame followed by seed", prototype.Params)
	}
	resultPointer, ok := prototype.Params[0].Type.(*btf.Pointer)
	if !ok {
		t.Fatalf("result parameter type = %T, want pointer", prototype.Params[0].Type)
	}
	results, ok := resultPointer.Target.(*btf.Struct)
	if !ok || len(results.Members) != 5 {
		t.Fatalf("result frame type = %#v, want five typed result fields", resultPointer.Target)
	}
	for index, wantOffset := range []btf.Bits{0, 64, 128, 192, 224} {
		if got := results.Members[index].Offset; got != wantOffset {
			t.Errorf("result field %d BTF offset = %d bits, want %d", index, got, wantOffset)
		}
	}
	pair, ok := btf.UnderlyingType(results.Members[2].Type).(*btf.Struct)
	if !ok || len(pair.Members) != 2 {
		t.Fatalf("third result type = %#v, want the padded two-field pair", results.Members[2].Type)
	}
	for index, wantOffset := range []btf.Bits{0, 32} {
		if got := pair.Members[index].Offset; got != wantOffset {
			t.Errorf("pair field %d BTF offset = %d bits, want %d", index, got, wantOffset)
		}
	}
}

func TestCompileObjectFrameABIUsesTypedFrames(t *testing.T) {
	tests := []struct {
		file            string
		entry           string
		kind            ebpf.ProgramType
		argumentOffsets []btf.Bits
		resultOffsets   []btf.Bits
		sliceDescriptor bool
		sliceField      int
		pointerArgument bool
	}{
		{
			file: "testdata/calls.go", entry: "CallABISixArguments", kind: ebpf.TracePoint,
			argumentOffsets: []btf.Bits{0, 32, 64, 96, 128, 160}, resultOffsets: []btf.Bits{0},
		},
		{
			file: "testdata/calls.go", entry: "MultipleResultsExceedArgumentRegisters", kind: ebpf.TracePoint,
			argumentOffsets: []btf.Bits{0, 32, 64, 96, 128}, resultOffsets: []btf.Bits{0, 32},
		},
		{
			file: "testdata/calls.go", entry: "ABIFrameTwelveArguments", kind: ebpf.XDP,
			argumentOffsets: []btf.Bits{0, 32, 64, 96, 128, 160, 192, 224, 256, 288, 320, 352}, resultOffsets: []btf.Bits{0},
		},
		{
			file: "testdata/calls.go", entry: "ABIFrameMixedTuple", kind: ebpf.XDP,
			argumentOffsets: []btf.Bits{0, 64, 128, 192, 224}, resultOffsets: []btf.Bits{0, 64},
		},
		{
			file: "testdata/calls.go", entry: "ABIFrameSixArguments", kind: ebpf.XDP,
			argumentOffsets: []btf.Bits{0, 32, 64, 96, 128, 160}, resultOffsets: []btf.Bits{0},
		},
		{
			file: "testdata/calls.go", entry: "VariadicPackedArguments", kind: ebpf.XDP,
			argumentOffsets: []btf.Bits{0}, resultOffsets: []btf.Bits{0}, sliceDescriptor: true,
		},
		{
			file: "testdata/calls.go", entry: "VariadicPrefixAndSpread", kind: ebpf.XDP,
			argumentOffsets: []btf.Bits{0, 64}, resultOffsets: []btf.Bits{0}, sliceDescriptor: true, sliceField: 1,
		},
		{
			file: "testdata/memory.go", entry: "NewExpressionEvaluatedOnce", kind: ebpf.XDP,
			argumentOffsets: []btf.Bits{0, 64}, resultOffsets: []btf.Bits{0}, pointerArgument: true,
		},
	}
	for _, test := range tests {
		t.Run(test.entry, func(t *testing.T) {
			object, err := testCompileObject(test.file, test.entry, test.kind, &Options{License: "GPL", EnableBTF: true})
			if err != nil {
				t.Fatalf("CompileObject() error = %v", err)
			}
			collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
			if err != nil {
				t.Fatalf("parse compiled object: %v", err)
			}
			typ, err := collection.Types.AnyTypeByName("ruraq_func_1")
			if err != nil {
				t.Fatalf("look up frame-ABI helper: %v", err)
			}
			function, ok := typ.(*btf.Func)
			if !ok {
				t.Fatalf("helper BTF type = %T, want *btf.Func", typ)
			}
			prototype, ok := function.Type.(*btf.FuncProto)
			if !ok || len(prototype.Params) != 2 {
				t.Fatalf("helper prototype = %#v, want args and results frame pointers", function.Type)
			}
			if _, ok := prototype.Return.(*btf.Void); !ok {
				t.Fatalf("helper BTF return = %T, want void for frame ABI", prototype.Return)
			}
			for index, wantOffsets := range [][]btf.Bits{test.argumentOffsets, test.resultOffsets} {
				pointer, ok := prototype.Params[index].Type.(*btf.Pointer)
				if !ok {
					t.Fatalf("frame parameter %d = %T, want pointer", index, prototype.Params[index].Type)
				}
				frame, ok := pointer.Target.(*btf.Struct)
				if !ok || len(frame.Members) != len(wantOffsets) {
					t.Fatalf("frame parameter %d target = %#v, want struct with %d fields", index, pointer.Target, len(wantOffsets))
				}
				for fieldIndex, field := range frame.Members {
					if field.Offset != wantOffsets[fieldIndex] {
						t.Errorf("frame %d field %d offset = %d, want %d bits", index, fieldIndex, field.Offset, wantOffsets[fieldIndex])
					}
				}
				if index == 0 && test.sliceDescriptor {
					descriptor, ok := frame.Members[test.sliceField].Type.(*btf.Struct)
					if !ok || len(descriptor.Members) != 3 {
						t.Fatalf("variadic slice field = %#v, want three-field descriptor", frame.Members[test.sliceField].Type)
					}
					for fieldIndex, offset := range []btf.Bits{0, 64, 128} {
						if descriptor.Members[fieldIndex].Offset != offset {
							t.Errorf("slice descriptor field %d offset = %d, want %d bits", fieldIndex, descriptor.Members[fieldIndex].Offset, offset)
						}
					}
				}
			}
			if test.pointerArgument {
				argumentFramePointer := prototype.Params[0].Type.(*btf.Pointer)
				argumentFrame := argumentFramePointer.Target.(*btf.Struct)
				pointer, ok := argumentFrame.Members[0].Type.(*btf.Pointer)
				if !ok {
					t.Fatalf("first argument field BTF type = %T, want a verifier-typed pointer", argumentFrame.Members[0].Type)
				}
				pointee, ok := pointer.Target.(*btf.Int)
				if !ok || pointee.Size != 4 {
					t.Fatalf("pointer argument target = %#v, want uint32 BTF type", pointer.Target)
				}
			}
		})
	}
}

func TestCompileTrampolineVariadicsAndPointers(t *testing.T) {
	u64 := &btf.Int{Name: "u64", Size: 8, Encoding: btf.Unsigned}
	i32 := &btf.Int{Name: "int", Size: 4, Encoding: btf.Signed}
	taskStruct := &btf.Struct{
		Name: "task_struct",
		Size: 16,
		Members: []btf.Member{
			{Name: "pid", Type: i32, Offset: 0},
			{Name: "tgid", Type: i32, Offset: 32},
		},
	}
	fnHomog := &btf.Func{Name: "process_values", Type: &btf.FuncProto{
		Return: i32,
		Params: []btf.FuncParam{{Name: "a", Type: u64}, {Name: "b", Type: u64}, {Name: "c", Type: u64}},
	}}
	fnHetero := &btf.Func{Name: "mixed_values", Type: &btf.FuncProto{
		Return: i32,
		Params: []btf.FuncParam{{Name: "a", Type: u64}, {Name: "b", Type: i32}},
	}}
	fnTask := &btf.Func{Name: "wake_task", Type: &btf.FuncProto{
		Return: i32,
		Params: []btf.FuncParam{{Name: "t", Type: &btf.Pointer{Target: taskStruct}}},
	}}
	builder, err := btf.NewBuilder([]btf.Type{fnHomog, fnHetero, fnTask}, nil)
	if err != nil {
		t.Fatal(err)
	}
	refBTF, err := builder.Spec()
	if err != nil {
		t.Fatal(err)
	}

	dir := writeTempRuraqModule(t, map[string]string{
		"trampoline.go": readTestdataCase(t, "packages", "trampoline/trampoline.go"),
	})
	objs, err := CompilePackageELFs(dir, []string{"."}, "", &Options{License: "GPL", EnableBTF: true, EnableCORE: true, KernelBTF: refBTF})
	if err != nil {
		t.Fatalf("CompilePackageELFs: %v", err)
	}
	if len(objs) != 1 || len(objs[0].Programs) != 3 {
		t.Fatalf("got %d objects, want 1 with 3 programs", len(objs))
	}

	// Negative: heterogeneous variadic tail must be rejected.
	badDir := writeTempRuraqModule(t, map[string]string{
		"bad.go": readTestdataCase(t, "rejections", "trampoline/bad.go"),
	})
	if _, err := CompilePackageELFs(badDir, []string{"."}, "", &Options{License: "GPL", EnableBTF: true, KernelBTF: refBTF}); err == nil || !strings.Contains(err.Error(), "homogeneous") {
		t.Fatalf("heterogeneous variadic = %v, want homogeneous error", err)
	}
}

func TestCompileBPFExportFreplaceAndPreflight(t *testing.T) {
	baseDir := writeTempRuraqModule(t, map[string]string{
		"base.go": readTestdataCase(t, "packages", "freplace/base.go"),
	})
	baseObjs, err := CompilePackageELFs(baseDir, []string{"."}, "", &Options{License: "GPL", EnableBTF: true})
	if err != nil {
		t.Fatalf("compile base: %v", err)
	}
	baseELF := baseObjs[0].Object

	// Verify packet_verdict is emitted with GlobalFunc linkage in base ELF BTF.
	baseBTF, err := btf.LoadSpecFromReader(bytes.NewReader(baseELF))
	if err != nil {
		t.Fatalf("load base BTF: %v", err)
	}
	var exportedFn *btf.Func
	if err := baseBTF.TypeByName("packet_verdict", &exportedFn); err != nil {
		t.Fatalf("exported packet_verdict missing from BTF: %v", err)
	}
	if exportedFn.Linkage != btf.GlobalFunc {
		t.Fatalf("packet_verdict linkage = %v, want GlobalFunc", exportedFn.Linkage)
	}

	// Compile extension package referencing base.bpf.o via //ruraq:section freplace/packet_verdict.
	extDir := writeTempRuraqModule(t, map[string]string{
		"ext.go": readTestdataCase(t, "packages", "freplace/ext.go"),
	})
	if err := os.WriteFile(filepath.Join(extDir, "base.bpf.o"), baseELF, 0o644); err != nil {
		t.Fatal(err)
	}
	extObjs, err := CompilePackageELFs(extDir, []string{"."}, "", &Options{License: "GPL", EnableBTF: true})
	if err != nil {
		t.Fatalf("compile freplace extension: %v", err)
	}
	extSpec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(extObjs[0].Object))
	if err != nil {
		t.Fatalf("load ext spec: %v", err)
	}
	if prog := extSpec.Programs["ReplaceVerdict"]; prog == nil || prog.SectionName != "freplace/packet_verdict" {
		t.Fatalf("ext program = %+v, want freplace/packet_verdict", prog)
	}

	// Bare //ruraq:export defaults the BTF GlobalFunc symbol to the Go function name.
	bareBaseDir := writeTempRuraqModule(t, map[string]string{
		"base.go": readTestdataCase(t, "packages", "freplace/base_2.go"),
	})
	bareBaseObjs, err := CompilePackageELFs(bareBaseDir, []string{"."}, "", &Options{License: "GPL", EnableBTF: true})
	if err != nil {
		t.Fatalf("compile bare export base: %v", err)
	}
	bareBaseELF := bareBaseObjs[0].Object
	bareBTF, err := btf.LoadSpecFromReader(bytes.NewReader(bareBaseELF))
	if err != nil {
		t.Fatalf("load bare export base BTF: %v", err)
	}
	var bareExportedFn *btf.Func
	if err := bareBTF.TypeByName("EvaluatePayload", &bareExportedFn); err != nil {
		t.Fatalf("exported EvaluatePayload missing from BTF: %v", err)
	}
	if bareExportedFn.Linkage != btf.GlobalFunc {
		t.Fatalf("EvaluatePayload linkage = %v, want GlobalFunc", bareExportedFn.Linkage)
	}
	bareExtDir := writeTempRuraqModule(t, map[string]string{
		"ext.go": readTestdataCase(t, "packages", "freplace/ext_2.go"),
	})
	if err := os.WriteFile(filepath.Join(bareExtDir, "base.bpf.o"), bareBaseELF, 0o644); err != nil {
		t.Fatal(err)
	}
	bareExtObjs, err := CompilePackageELFs(bareExtDir, []string{"."}, "", &Options{License: "GPL", EnableBTF: true})
	if err != nil {
		t.Fatalf("compile bare freplace extension: %v", err)
	}
	bareExtSpec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(bareExtObjs[0].Object))
	if err != nil {
		t.Fatalf("load bare ext spec: %v", err)
	}
	if prog := bareExtSpec.Programs["ReplacePayload"]; prog == nil || prog.SectionName != "freplace/EvaluatePayload" {
		t.Fatalf("bare ext program = %+v, want freplace/EvaluatePayload", prog)
	}

	// Directive validation rejections for //ruraq:export.
	for _, tc := range []struct {
		name string
		src  string
		want string
	}{
		{
			name: "too_many_args",
			src:  "package testpkg\nimport \"ruraq.dev\"\n//ruraq:export a b\nfunc Foo(x int32) int32 { return x }\nfunc Entry(_ *ruraq.XDP) ruraq.Verdict { _ = Foo(1); return ruraq.Pass }\n",
			want: "ruraq:export accepts at most one symbol name",
		},
		{
			name: "invalid_identifier",
			src:  "package testpkg\nimport \"ruraq.dev\"\n//ruraq:export 123bad\nfunc Foo(x int32) int32 { return x }\nfunc Entry(_ *ruraq.XDP) ruraq.Verdict { _ = Foo(1); return ruraq.Pass }\n",
			want: "not a valid BPF symbol identifier",
		},
		{
			name: "duplicate_resolved_symbol",
			src:  "package testpkg\nimport \"ruraq.dev\"\n//ruraq:export\nfunc Foo(x int32) int32 { return x }\n//ruraq:export Foo\nfunc Bar(x int32) int32 { return x }\nfunc Entry(_ *ruraq.XDP) ruraq.Verdict { _ = Foo(1) + Bar(1); return ruraq.Pass }\n",
			want: `duplicate exported BPF symbol "Foo"`,
		},
	} {
		t.Run("export_"+tc.name, func(t *testing.T) {
			badDir := writeTempRuraqModule(t, map[string]string{"bad.go": tc.src})
			_, err := CompilePackageELFs(badDir, []string{"."}, "", &Options{License: "GPL", EnableBTF: true})
			if err == nil || !strings.Contains(err.Error(), tc.want) {
				t.Fatalf("CompilePackageELFs error = %v, want substring %q", err, tc.want)
			}
		})
	}
}

func TestCompileExportOnlyLibraryPackage(t *testing.T) {
	ar, err := txtar.ParseFile(filepath.Join("obj", "testdata", "export_library.txtar"))
	if err != nil {
		t.Fatalf("parse obj/testdata/export_library.txtar: %v", err)
	}
	fixtures := make(map[string]string, len(ar.Files))
	for _, f := range ar.Files {
		fixtures[f.Name] = string(f.Data)
	}
	dir := writeTempRuraqModule(t, map[string]string{"lib.go": fixtures["combined/lib.go"]})

	t.Run("combined", func(t *testing.T) {
		pkgs, err := newCompiler().CompilePackages(dir, []string{"."}, "", false, &Options{License: "GPL", EnableBTF: true})
		if err != nil {
			t.Fatalf("CompilePackages(split=false): %v", err)
		}
		if len(pkgs) != 1 || !pkgs[0].Library || len(pkgs[0].Objects) != 1 {
			t.Fatalf("unexpected compiled packages: len=%d", len(pkgs))
		}
		objBytes := pkgs[0].Objects[0].Object

		ef, err := elf.NewFile(bytes.NewReader(objBytes))
		if err != nil {
			t.Fatalf("elf.NewFile: %v", err)
		}
		defer ef.Close()
		for _, sec := range []string{".text", ".maps", ".rodata", ".BTF", ".BTF.ext", ".symtab"} {
			if ef.Section(sec) == nil {
				t.Errorf("missing expected ELF section %q", sec)
			}
		}
		symSec := ef.Section(".symtab")
		shInfo := symSec.Info
		syms, err := ef.Symbols()
		if err != nil {
			t.Fatalf("ef.Symbols: %v", err)
		}
		var gotClassify, gotBump, gotLocalHelper bool
		for i, sym := range syms {
			idx := uint32(i + 1) // elf.File.Symbols skips STN_UNDEF at index 0
			bind := elf.ST_BIND(sym.Info)
			typ := elf.ST_TYPE(sym.Info)
			if bind == elf.STB_LOCAL && idx >= shInfo {
				t.Errorf("local symbol %q at index %d >= sh_info %d", sym.Name, idx, shInfo)
			}
			if bind == elf.STB_GLOBAL && idx < shInfo {
				t.Errorf("global symbol %q at index %d < sh_info %d", sym.Name, idx, shInfo)
			}
			switch sym.Name {
			case "classify_meta":
				if bind != elf.STB_GLOBAL || typ != elf.STT_FUNC || sym.Size == 0 {
					t.Errorf("classify_meta = (bind=%v, type=%v, size=%d), want STB_GLOBAL STT_FUNC size>0", bind, typ, sym.Size)
				}
				gotClassify = true
			case "BumpStats":
				if bind != elf.STB_GLOBAL || typ != elf.STT_FUNC || sym.Size == 0 {
					t.Errorf("BumpStats = (bind=%v, type=%v, size=%d), want STB_GLOBAL STT_FUNC size>0", bind, typ, sym.Size)
				}
				gotBump = true
			default:
				if bind == elf.STB_LOCAL && typ == elf.STT_FUNC && sym.Size > 0 && strings.Contains(sym.Name, "accumulate") {
					gotLocalHelper = true
				}
			}
		}
		if !gotClassify || !gotBump || !gotLocalHelper {
			t.Fatalf("missing expected .symtab funcs: classify_meta=%v BumpStats=%v localHelper=%v", gotClassify, gotBump, gotLocalHelper)
		}

		btfSpec, err := btf.LoadSpecFromReader(bytes.NewReader(objBytes))
		if err != nil {
			t.Fatalf("btf.LoadSpecFromReader: %v", err)
		}
		var btfClassify, btfBump *btf.Func
		if err := btfSpec.TypeByName("classify_meta", &btfClassify); err != nil || btfClassify.Linkage != btf.GlobalFunc {
			t.Fatalf("BTF classify_meta = (%+v, %v), want GlobalFunc", btfClassify, err)
		}
		if err := btfSpec.TypeByName("BumpStats", &btfBump); err != nil || btfBump.Linkage != btf.GlobalFunc {
			t.Fatalf("BTF BumpStats = (%+v, %v), want GlobalFunc", btfBump, err)
		}
		foundStaticBTF := false
		for typ, err := range btfSpec.All() {
			if err != nil {
				t.Fatalf("iterate BTF: %v", err)
			}
			if fn, ok := typ.(*btf.Func); ok && fn.Linkage == btf.StaticFunc {
				foundStaticBTF = true
			}
		}
		if !foundStaticBTF {
			t.Fatalf("expected at least one StaticFunc in BTF for private helper")
		}

		coll, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(objBytes))
		if err != nil {
			t.Fatalf("LoadCollectionSpecFromReader: %v", err)
		}
		if len(coll.Programs) != 0 {
			t.Fatalf("expected 0 hook programs, got %d", len(coll.Programs))
		}
		if statsMap := coll.Maps["stats"]; statsMap == nil || statsMap.Pinning != ebpf.PinByName {
			t.Fatalf("stats map = %+v, want PinByName", statsMap)
		}
		if coll.Maps[".rodata"] == nil {
			t.Fatalf("expected .rodata map for exported Threshold var")
		}
	})

	t.Run("split", func(t *testing.T) {
		pkgs, err := newCompiler().CompilePackages(dir, []string{"."}, "", true, &Options{License: "GPL", EnableBTF: true})
		if err != nil {
			t.Fatalf("CompilePackages(split=true): %v", err)
		}
		if len(pkgs) != 1 || !pkgs[0].Library || len(pkgs[0].Objects) != 2 {
			t.Fatalf("split objects = %d, want 2", len(pkgs[0].Objects))
		}
		seen := make(map[string]bool)
		for _, obj := range pkgs[0].Objects {
			seen[obj.Entry] = true
			btfSpec, err := btf.LoadSpecFromReader(bytes.NewReader(obj.Object))
			if err != nil {
				t.Fatalf("split BTF %s: %v", obj.Entry, err)
			}
			var fn *btf.Func
			if err := btfSpec.TypeByName(obj.Entry, &fn); err != nil || fn.Linkage != btf.GlobalFunc {
				t.Fatalf("split BTF %s = (%+v, %v), want GlobalFunc", obj.Entry, fn, err)
			}
		}
		if !seen["classify_meta"] || !seen["BumpStats"] {
			t.Fatalf("split entries = %v, want classify_meta and BumpStats", seen)
		}
	})

	t.Run("cross_export_call", func(t *testing.T) {
		crossDir := writeTempRuraqModule(t, map[string]string{"cross.go": fixtures["cross/cross.go"]})
		objs, err := CompilePackageELFs(crossDir, []string{"."}, "", &Options{License: "GPL", EnableBTF: true})
		if err != nil {
			t.Fatalf("CompilePackageELFs(cross_export_call): %v", err)
		}
		if len(objs) != 1 {
			t.Fatalf("got %d objects, want 1", len(objs))
		}
		btfSpec, err := btf.LoadSpecFromReader(bytes.NewReader(objs[0].Object))
		if err != nil {
			t.Fatalf("btf.LoadSpecFromReader: %v", err)
		}
		for _, name := range []string{"helper_add", "compute"} {
			var fn *btf.Func
			if err := btfSpec.TypeByName(name, &fn); err != nil || fn.Linkage != btf.GlobalFunc {
				t.Fatalf("BTF %s = (%+v, %v), want GlobalFunc", name, fn, err)
			}
		}
	})

	t.Run("abi_rejections", func(t *testing.T) {
		badCases := []struct {
			name string
			file string
			want string
		}{
			{name: "too_many_params", file: "bad/too_many_params.go", want: "at most 5 arguments"},
			{name: "string_param", file: "bad/string_param.go", want: "not a supported BPF global function argument"},
			{name: "struct_return", file: "bad/struct_return.go", want: "not a supported BPF scalar"},
			{name: "multi_return", file: "bad/multi_return.go", want: "at most one scalar value"},
			{name: "variadic_param", file: "bad/variadic_param.go", want: "variadic"},
		}
		for _, tc := range badCases {
			t.Run(tc.name, func(t *testing.T) {
				badDir := writeTempRuraqModule(t, map[string]string{"bad.go": fixtures[tc.file]})
				_, err := CompilePackageELFs(badDir, []string{"."}, "", &Options{License: "GPL", EnableBTF: true})
				if err == nil || !strings.Contains(err.Error(), tc.want) {
					t.Fatalf("CompilePackageELFs(%s) error = %v, want substring %q", tc.name, err, tc.want)
				}
			})
		}
	})
}

func isValidCIdent(name string) bool {
	if name == "" {
		return false
	}
	for i := range len(name) {
		c := name[i]
		isLetter := (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c == '_'
		isDigit := c >= '0' && c <= '9'
		if i == 0 && !isLetter {
			return false
		}
		if !isLetter && !isDigit {
			return false
		}
	}
	return true
}

func assertELFSymtabPartition(t *testing.T, raw []byte) (*elf.File, uint32, map[string]struct {
	index uint32
	sym   elf.Symbol
},
) {
	t.Helper()
	ef, err := elf.NewFile(bytes.NewReader(raw))
	if err != nil {
		t.Fatalf("elf.NewFile: %v", err)
	}
	t.Cleanup(func() { _ = ef.Close() })

	symtab := ef.Section(".symtab")
	if symtab == nil {
		t.Fatal("missing .symtab section")
	}
	shInfo := symtab.Info
	syms, err := ef.Symbols()
	if err != nil {
		t.Fatalf("ef.Symbols: %v", err)
	}
	byName := make(map[string]struct {
		index uint32
		sym   elf.Symbol
	}, len(syms))
	for i, sym := range syms {
		idx := uint32(i + 1)
		bind := elf.ST_BIND(sym.Info)
		if bind == elf.STB_LOCAL && idx >= shInfo {
			t.Errorf("STB_LOCAL symbol %q at index %d >= sh_info %d", sym.Name, idx, shInfo)
		}
		if bind != elf.STB_LOCAL && idx < shInfo {
			t.Errorf("non-local symbol %q at index %d < sh_info %d", sym.Name, idx, shInfo)
		}
		if elf.ST_TYPE(sym.Info) == elf.STT_FUNC && sym.Size == 0 {
			t.Errorf("STT_FUNC symbol %q has st_size == 0", sym.Name)
		}
		if sym.Name != "" {
			byName[sym.Name] = struct {
				index uint32
				sym   elf.Symbol
			}{index: idx, sym: sym}
		}
	}
	return ef, shInfo, byName
}

func TestLibbpfBpftoolInterop(t *testing.T) {
	root := materializeModule(t, "interop_abi")
	appDir := filepath.Join(root, "app")
	outDir := t.TempDir()

	compilePkg := func(pkgName string) (string, []byte) {
		t.Helper()
		objs, err := CompilePackageELFs(appDir, []string{"./" + pkgName}, "", &Options{License: "GPL"})
		if err != nil {
			t.Fatalf("CompilePackageELFs(%s): %v", pkgName, err)
		}
		if len(objs) != 1 || len(objs[0].Object) == 0 {
			t.Fatalf("CompilePackageELFs(%s) returned %d objects", pkgName, len(objs))
		}
		raw := objs[0].Object
		objPath := filepath.Join(outDir, pkgName+".o")
		if err := os.WriteFile(objPath, raw, 0o600); err != nil {
			t.Fatalf("write %s: %v", objPath, err)
		}
		return objPath, raw
	}

	appPath, appBytes := compilePkg("app")
	lib1Path, lib1Bytes := compilePkg("lib1")
	lib2Path, lib2Bytes := compilePkg("lib2")

	_, appShInfo, appSyms := assertELFSymtabPartition(t, appBytes)

	entrySym, ok := appSyms["HandleXDP"]
	if !ok {
		t.Fatal("app.o: missing HandleXDP symbol")
	}
	if entrySym.index < appShInfo || elf.ST_BIND(entrySym.sym.Info) != elf.STB_GLOBAL || elf.ST_TYPE(entrySym.sym.Info) != elf.STT_FUNC {
		t.Errorf("app.o: HandleXDP = (idx=%d, info=%v), want STB_GLOBAL STT_FUNC >= sh_info (%d)", entrySym.index, entrySym.sym.Info, appShInfo)
	}
	var clampSymName string
	for name, entry := range appSyms {
		if strings.Contains(name, "clamp") && elf.ST_TYPE(entry.sym.Info) == elf.STT_FUNC {
			clampSymName = name
			if entry.index >= appShInfo || elf.ST_BIND(entry.sym.Info) != elf.STB_LOCAL {
				t.Errorf("app.o: private helper %q = (idx=%d, bind=%v), want STB_LOCAL < sh_info (%d)", name, entry.index, elf.ST_BIND(entry.sym.Info), appShInfo)
			}
		}
	}
	if clampSymName == "" {
		t.Fatal("app.o: expected non-inlined private helper clamp in .symtab")
	}

	appSpec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(appBytes))
	if err != nil {
		t.Fatalf("app.o: LoadCollectionSpecFromReader: %v", err)
	}
	flowMap := appSpec.Maps["FlowTable"]
	if flowMap == nil {
		t.Fatal("app.o: missing FlowTable map")
	}
	if flowMap.Type != ebpf.LRUHash || flowMap.Pinning != ebpf.PinByName {
		t.Errorf("app.o: FlowTable = (type=%v, pinning=%v), want (LRUHash, PinByName)", flowMap.Type, flowMap.Pinning)
	}
	maxBurstVar := appSpec.Variables["MaxBurst"]
	if maxBurstVar == nil {
		t.Fatal("app.o: missing MaxBurst variable in CollectionSpec.Variables")
	}
	if maxBurstVar.SectionName != ".rodata" {
		t.Errorf("app.o: MaxBurst section = %q, want .rodata", maxBurstVar.SectionName)
	}
	var gotDefault uint32
	if err := maxBurstVar.Get(&gotDefault); err != nil {
		t.Fatalf("app.o: MaxBurst.Get: %v", err)
	}
	if gotDefault != 32 {
		t.Errorf("app.o: MaxBurst default = %d, want 32", gotDefault)
	}

	appBTF, appExt, err := btf.LoadSpecAndExtInfosFromReader(bytes.NewReader(appBytes))
	if err != nil {
		t.Fatalf("app.o: btf.LoadSpecAndExtInfosFromReader: %v", err)
	}
	var foundSanitizedBox bool
	for typ, err := range appBTF.All() {
		if err != nil {
			t.Fatalf("app.o: iterate BTF types: %v", err)
		}
		switch bt := typ.(type) {
		case *btf.Struct:
			if bt.Name != "" {
				if !isValidCIdent(bt.Name) {
					t.Errorf("app.o: BTF struct name %q is not a valid C identifier", bt.Name)
				}
				if bt.Name == "Box_uint32" {
					foundSanitizedBox = true
				}
			}
		case *btf.Typedef:
			if bt.Name != "" {
				if !isValidCIdent(bt.Name) {
					t.Errorf("app.o: BTF typedef name %q is not a valid C identifier", bt.Name)
				}
				if bt.Name == "Box_uint32" {
					foundSanitizedBox = true
				}
			}
		case *btf.Union:
			if bt.Name != "" && !isValidCIdent(bt.Name) {
				t.Errorf("app.o: BTF union name %q is not a valid C identifier", bt.Name)
			}
		case *btf.Enum:
			if bt.Name != "" && !isValidCIdent(bt.Name) {
				t.Errorf("app.o: BTF enum name %q is not a valid C identifier", bt.Name)
			}
		case *btf.Func:
			if !isValidCIdent(bt.Name) {
				t.Errorf("app.o: BTF func name %q is not a valid C identifier", bt.Name)
			}
		}
	}
	if !foundSanitizedBox {
		t.Error("app.o: expected sanitized generic type Box_uint32 in BTF")
	}

	findFuncAtOffset := func(ext *btf.ExtInfos, sec string, off uint64) *btf.Func {
		funcs, _, _ := ext.Section(sec)
		for _, f := range funcs {
			if f.Offset.Bytes() == off {
				return f.Func
			}
		}
		return nil
	}
	if btfEntry := findFuncAtOffset(appExt, "xdp", entrySym.sym.Value); btfEntry == nil || btfEntry.Linkage != btf.GlobalFunc {
		t.Errorf("app.o: BTF func_info at xdp+%d = %+v, want GlobalFunc", entrySym.sym.Value, btfEntry)
	}
	clampSym := appSyms[clampSymName].sym
	if btfClamp := findFuncAtOffset(appExt, ".text", clampSym.Value); btfClamp == nil || btfClamp.Linkage != btf.StaticFunc {
		t.Errorf("app.o: BTF func_info at .text+%d (%s) = %+v, want StaticFunc", clampSym.Value, clampSymName, btfClamp)
	}

	verifyLib := func(label string, raw []byte, exportName string) {
		t.Helper()
		ef, shInfo, syms := assertELFSymtabPartition(t, raw)
		if ef.Section(".text") == nil {
			t.Fatalf("%s: missing .text section", label)
		}
		expSym, ok := syms[exportName]
		if !ok {
			t.Fatalf("%s: missing exported symbol %q", label, exportName)
		}
		if expSym.index < shInfo || elf.ST_BIND(expSym.sym.Info) != elf.STB_GLOBAL || elf.ST_TYPE(expSym.sym.Info) != elf.STT_FUNC {
			t.Errorf("%s: %s = (idx=%d, sym=%+v), want STB_GLOBAL STT_FUNC >= sh_info (%d)", label, exportName, expSym.index, expSym.sym, shInfo)
		}
		var mixSymName string
		for name, entry := range syms {
			if strings.Contains(name, "mix") && elf.ST_TYPE(entry.sym.Info) == elf.STT_FUNC {
				mixSymName = name
				if entry.index >= shInfo || elf.ST_BIND(entry.sym.Info) != elf.STB_LOCAL {
					t.Errorf("%s: private helper %q = (idx=%d, sym=%+v), want STB_LOCAL STT_FUNC < sh_info (%d)", label, name, entry.index, entry.sym, shInfo)
				}
			}
		}
		if mixSymName == "" {
			t.Errorf("%s: expected non-inlined private helper mix in .symtab", label)
		}

		libBTF, libExt, err := btf.LoadSpecAndExtInfosFromReader(bytes.NewReader(raw))
		if err != nil {
			t.Fatalf("%s: btf.LoadSpecAndExtInfosFromReader: %v", label, err)
		}
		var btfExp *btf.Func
		if err := libBTF.TypeByName(exportName, &btfExp); err != nil || btfExp.Linkage != btf.GlobalFunc {
			t.Errorf("%s: BTF %s = (%+v, %v), want GlobalFunc", label, exportName, btfExp, err)
		}
		if mixSymName != "" {
			mixSym := syms[mixSymName].sym
			if btfMix := findFuncAtOffset(libExt, ".text", mixSym.Value); btfMix == nil || btfMix.Linkage != btf.StaticFunc {
				t.Errorf("%s: BTF func_info at .text+%d (%s) = %+v, want StaticFunc", label, mixSym.Value, mixSymName, btfMix)
			}
		}

		coll, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(raw))
		if err != nil {
			t.Fatalf("%s: LoadCollectionSpecFromReader: %v", label, err)
		}
		if len(coll.Programs) != 0 {
			t.Errorf("%s: expected 0 hook programs in .text-only library, got %d", label, len(coll.Programs))
		}
	}

	verifyLib("lib1.o", lib1Bytes, "EvalPacket")
	verifyLib("lib2.o", lib2Bytes, "ScorePacket")

	t.Run("bpftool", func(t *testing.T) {
		bpftoolPath, err := exec.LookPath("bpftool")
		if err != nil {
			testenv.SkipUnavailable(t, "bpftool not installed")
		}

		dumpCOut, err := exec.Command(bpftoolPath, "btf", "dump", "file", appPath, "format", "c").CombinedOutput()
		if err != nil {
			t.Fatalf("bpftool btf dump format c: %v\n%s", err, dumpCOut)
		}
		for _, want := range []string{"struct", "pinning", "FlowState", "Box_uint32"} {
			if !strings.Contains(string(dumpCOut), want) {
				t.Errorf("bpftool btf dump format c output missing %q:\n%s", want, dumpCOut)
			}
		}

		dumpRawOut, err := exec.Command(bpftoolPath, "btf", "dump", "file", appPath).CombinedOutput()
		if err != nil {
			t.Fatalf("bpftool btf dump raw: %v\n%s", err, dumpRawOut)
		}
		for _, want := range []string{"MaxBurst", ".rodata", "pinning"} {
			if !strings.Contains(string(dumpRawOut), want) {
				t.Errorf("bpftool btf dump output missing %q:\n%s", want, dumpRawOut)
			}
		}

		skelOut, err := exec.Command(bpftoolPath, "gen", "skeleton", appPath).CombinedOutput()
		if err != nil {
			t.Fatalf("bpftool gen skeleton: %v\n%s", err, skelOut)
		}
		for _, want := range []string{"rodata", "MaxBurst", "__open", "__load"} {
			if !strings.Contains(string(skelOut), want) {
				t.Errorf("bpftool gen skeleton output missing %q:\n%s", want, skelOut)
			}
		}

		linkedPath := filepath.Join(outDir, "linked.o")
		if linkOut, err := exec.Command(bpftoolPath, "gen", "object", linkedPath, lib1Path, lib2Path).CombinedOutput(); err != nil {
			t.Fatalf("bpftool gen object: %v\n%s", err, linkOut)
		}
		linkedBytes, err := os.ReadFile(linkedPath)
		if err != nil {
			t.Fatalf("read linked.o: %v", err)
		}
		linkedELF, err := elf.NewFile(bytes.NewReader(linkedBytes))
		if err != nil {
			t.Fatalf("linked.o: elf.NewFile: %v", err)
		}
		defer func() { _ = linkedELF.Close() }()
		// bpftool gen object (libbpf linker) may leave .symtab sh_info at 0, so
		// verify the linked global symbols directly rather than enforcing
		// ruraq's own sh_info partition check on bpftool's output.
		linkedRawSyms, err := linkedELF.Symbols()
		if err != nil {
			t.Fatalf("linked.o: Symbols: %v", err)
		}
		linkedSyms := make(map[string]elf.Symbol, len(linkedRawSyms))
		for _, sym := range linkedRawSyms {
			if sym.Name != "" {
				linkedSyms[sym.Name] = sym
			}
		}
		for _, wantSym := range []string{"EvalPacket", "ScorePacket"} {
			sym, ok := linkedSyms[wantSym]
			if !ok {
				t.Fatalf("linked.o: missing global function %q", wantSym)
			}
			if elf.ST_BIND(sym.Info) != elf.STB_GLOBAL || elf.ST_TYPE(sym.Info) != elf.STT_FUNC || sym.Size == 0 {
				t.Errorf("linked.o: %s = %+v, want non-empty STB_GLOBAL STT_FUNC", wantSym, sym)
			}
		}
		linkedBTF, err := btf.LoadSpecFromReader(bytes.NewReader(linkedBytes))
		if err != nil {
			t.Fatalf("linked.o: btf.LoadSpecFromReader: %v", err)
		}
		for _, wantSym := range []string{"EvalPacket", "ScorePacket"} {
			var fn *btf.Func
			if err := linkedBTF.TypeByName(wantSym, &fn); err != nil || fn.Linkage != btf.GlobalFunc {
				t.Errorf("linked.o: BTF %s = (%+v, %v), want GlobalFunc", wantSym, fn, err)
			}
		}
	})
}

func TestCompileTrampolineELFMetadata(t *testing.T) {
	// Verify standard ELF program attributes decoded by cilium/ebpf.
	i32 := &btf.Int{Name: "int", Size: 4, Encoding: btf.Signed}
	goodBuilder, _ := btf.NewBuilder([]btf.Type{
		&btf.Func{Name: "bpf_fentry_test1", Type: &btf.FuncProto{Return: i32, Params: []btf.FuncParam{{Name: "a", Type: i32}}}},
	}, nil)
	goodBTF, _ := goodBuilder.Spec()

	trampDir := writeTempRuraqModule(t, map[string]string{
		"t.go": "package testpkg\n//ruraq:section fentry/bpf_fentry_test1\nfunc Enter(a int32) {}\n",
	})
	trampObjs, err := CompilePackageELFs(trampDir, []string{"."}, "", &Options{License: "GPL", EnableBTF: true, KernelBTF: goodBTF})
	if err != nil {
		t.Fatalf("compile trampoline: %v", err)
	}
	trampSpec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(trampObjs[0].Object))
	if err != nil {
		t.Fatalf("LoadCollectionSpecFromReader: %v", err)
	}
	trampProg := trampSpec.Programs["Enter"]
	if trampProg == nil {
		t.Fatalf("missing Enter program in trampoline ELF")
	}
	if trampProg.Type != ebpf.Tracing || trampProg.AttachType != ebpf.AttachTraceFEntry || trampProg.AttachTo != "bpf_fentry_test1" || trampProg.Flags != 0 {
		t.Fatalf("trampoline program = (type=%v attach=%v to=%q flags=%#x)", trampProg.Type, trampProg.AttachType, trampProg.AttachTo, trampProg.Flags)
	}
}

func TestDefaultKernelBTFLazyAndOverride(t *testing.T) {
	i32 := &btf.Int{Name: "int", Size: 4, Encoding: btf.Signed}
	u32 := &btf.Int{Name: "u32", Size: 4, Encoding: btf.Unsigned}
	goodBuilder, err := btf.NewBuilder([]btf.Type{
		&btf.Func{Name: "bpf_fentry_test1", Type: &btf.FuncProto{Return: i32, Params: []btf.FuncParam{{Name: "a", Type: i32}}}},
	}, nil)
	if err != nil {
		t.Fatal(err)
	}
	goodBTFRaw, err := goodBuilder.Marshal(nil, nil)
	if err != nil {
		t.Fatal(err)
	}
	goodBTF, err := goodBuilder.Spec()
	if err != nil {
		t.Fatal(err)
	}
	badBuilder, err := btf.NewBuilder([]btf.Type{
		&btf.Func{Name: "bpf_fentry_test1", Type: &btf.FuncProto{Return: i32, Params: []btf.FuncParam{{Name: "a", Type: u32}}}},
	}, nil)
	if err != nil {
		t.Fatal(err)
	}
	badBTFRaw, err := badBuilder.Marshal(nil, nil)
	if err != nil {
		t.Fatal(err)
	}

	tmp := t.TempDir()
	missingPath := filepath.Join(tmp, "missing-vmlinux")
	corruptPath := filepath.Join(tmp, "corrupt-vmlinux")
	goodPath := filepath.Join(tmp, "good-vmlinux")
	badProtoPath := filepath.Join(tmp, "bad-proto-vmlinux")
	if err := os.WriteFile(corruptPath, []byte("not-btf"), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(goodPath, goodBTFRaw, 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(badProtoPath, badBTFRaw, 0o644); err != nil {
		t.Fatal(err)
	}

	xdpDir := writeTempRuraqModule(t, map[string]string{
		"xdp.go": "package testpkg\nimport \"ruraq.dev\"\nfunc Pass(ctx *ruraq.XDP) ruraq.Verdict { return ruraq.Pass }\n",
	})
	fentryDir := writeTempRuraqModule(t, map[string]string{
		"fentry.go": "package testpkg\n//ruraq:section fentry/bpf_fentry_test1\nfunc Enter(a int32) {}\n",
	})

	origHostBTF := mir.HostKernelBTFPath
	t.Cleanup(func() { mir.HostKernelBTFPath = origHostBTF })

	// Non-BTF program must compile lazily even when default BTF is missing or corrupt.
	for _, path := range []string{missingPath, corruptPath} {
		mir.HostKernelBTFPath = path
		if _, err := CompilePackageELFs(xdpDir, []string{"."}, "", &Options{License: "GPL", EnableBTF: true}); err != nil {
			t.Fatalf("XDP compile with default BTF %q = %v, want nil (lazy BTF)", path, err)
		}
	}

	// BTF-dependent program with missing default BTF produces actionable diagnostic.
	mir.HostKernelBTFPath = missingPath
	if _, err := CompilePackageELFs(fentryDir, []string{"."}, "", &Options{License: "GPL", EnableBTF: true}); err == nil ||
		!strings.Contains(err.Error(), "default kernel BTF") || !strings.Contains(err.Error(), "-kernel-btf") {
		t.Fatalf("fentry with missing default BTF = %v, want actionable diagnostic", err)
	}

	// BTF-dependent program with corrupt default BTF produces load diagnostic.
	mir.HostKernelBTFPath = corruptPath
	if _, err := CompilePackageELFs(fentryDir, []string{"."}, "", &Options{License: "GPL", EnableBTF: true}); err == nil ||
		!strings.Contains(err.Error(), "load kernel BTF") {
		t.Fatalf("fentry with corrupt default BTF = %v, want load diagnostic", err)
	}

	// BTF-dependent program succeeds with valid default BTF and no explicit -kernel-btf.
	mir.HostKernelBTFPath = goodPath
	if _, err := CompilePackageELFs(fentryDir, []string{"."}, "", &Options{License: "GPL", EnableBTF: true}); err != nil {
		t.Fatalf("fentry with valid default BTF = %v, want nil", err)
	}

	// Explicit KernelBTF override takes precedence over an incompatible default BTF.
	mir.HostKernelBTFPath = badProtoPath
	if _, err := CompilePackageELFs(fentryDir, []string{"."}, "", &Options{License: "GPL", EnableBTF: true, KernelBTF: goodBTF}); err != nil {
		t.Fatalf("fentry with explicit KernelBTF override = %v, want nil", err)
	}
}

func TestEntryErrnoABI(t *testing.T) {
	path := "testdata/calls.go"
	compiler := newCompiler()
	for _, tc := range []struct {
		name   string
		entry  string
		kind   ebpf.ProgramType
		reject bool
	}{
		{"Allow", "ErrnoABIAllow", ebpf.Syscall, false},
		{"Deny", "ErrnoABIDeny", ebpf.Syscall, false},
		{"Variable", "ErrnoABIVariable", ebpf.Syscall, false},
		{"Bad", "ErrnoABIBad", ebpf.Syscall, true},
		{"Mixed", "ErrnoABIMixed", ebpf.Syscall, true},
		{"Observe", "ErrnoABIObserve", ebpf.TracePoint, false},
	} {
		t.Run(tc.name, func(t *testing.T) {
			prog, err := compiler.CompileFile(path, tc.entry, tc.kind)
			if tc.reject {
				if err == nil || !(strings.Contains(err.Error(), "syscall.Errno") || strings.Contains(err.Error(), "errors.New")) {
					t.Fatalf("invalid entry error = %v", err)
				}
				return
			}
			if err != nil {
				t.Fatal(err)
			}
			exits := 0
			for i, ins := range prog.Instructions {
				if ins.OpCode != asm.Return().OpCode {
					continue
				}
				exits++
				if i == 0 {
					t.Fatal("exit without return value")
				}
				prev := prog.Instructions[i-1]
				want := asm.Neg.Imm(asm.R0, 0)
				if tc.name == "Observe" {
					want = asm.Mov.Imm(asm.R0, 0)
				}
				if prev.OpCode != want.OpCode || prev.Dst != want.Dst || prev.Constant != want.Constant {
					t.Fatalf("before exit: %v, want %v", prev, want)
				}
			}
			if exits == 0 {
				t.Fatal("no exit instruction")
			}
		})
	}
}

func TestCompileFrameABIScalarFreeVarWidth(t *testing.T) {
	object, err := testCompileObject("testdata/calls.go", "MethodValueSavedValueReceiver", ebpf.XDP, &Options{License: "GPL"})
	if err != nil {
		t.Fatal(err)
	}
	spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatal(err)
	}
	program := spec.Programs["MethodValueSavedValueReceiver"]
	if program == nil {
		t.Fatal("compiled object is missing MethodValueSavedValueReceiver")
	}
	sawAlignedWordLoad := false
	for i := 0; i+1 < len(program.Instructions); i++ {
		add := program.Instructions[i]
		load := program.Instructions[i+1]
		if add.OpCode == asm.Add.Op(asm.ImmSource) && add.Dst == asm.R1 && add.Constant == 4 &&
			load.Src == asm.R1 && load.Offset == 0 {
			if load.OpCode == asm.LoadMemOp(asm.DWord) {
				t.Fatalf("frame ABI capture at +4 loaded with DWord (misaligned): %v; %v", add, load)
			}
			if load.OpCode == asm.LoadMemOp(asm.Word) {
				sawAlignedWordLoad = true
			}
		}
	}
	if !sawAlignedWordLoad {
		t.Fatal("expected 4-byte Word load for 4-byte scalar FreeVar at argument frame offset +4")
	}
}

func TestCompileBoolReturnMaskAndZeroAggregateReturn(t *testing.T) {
	t.Run("bool_defer_return_masked_to_1", func(t *testing.T) {
		objs, err := CompilePackageELFs("../examples/steer", []string{"."}, "LookupSocket", &Options{License: "GPL"})
		if err != nil {
			t.Fatal(err)
		}
		if len(objs) != 1 {
			t.Fatalf("compiled %d objects, want 1", len(objs))
		}
		spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(objs[0].Object))
		if err != nil {
			t.Fatal(err)
		}
		prog := spec.Programs["LookupSocket"]
		if prog == nil {
			t.Fatal("missing LookupSocket program")
		}
		for _, ins := range prog.Instructions {
			if ins.OpCode == asm.And.Op32(asm.ImmSource) && ins.Dst == asm.R0 && ins.Constant == 0xff {
				t.Fatalf("bool return normalized with 0xff instead of 1: %v", ins)
			}
		}
	})

	t.Run("zero_aggregate_multi_return", func(t *testing.T) {
		object, err := testCompileObject("testdata/calls.go", "ZeroAggregateMultiReturn", ebpf.XDP, &Options{License: "GPL"})
		if err != nil {
			t.Fatal(err)
		}
		spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
		if err != nil {
			t.Fatal(err)
		}
		prog := spec.Programs["ZeroAggregateMultiReturn"]
		if prog == nil {
			t.Fatal("missing ZeroAggregateMultiReturn program")
		}
		for i := 0; i+2 < len(prog.Instructions); i++ {
			a := prog.Instructions[i]
			c := prog.Instructions[i+2]
			if a.OpCode == asm.Mov.Op(asm.ImmSource) && a.Dst == asm.R1 && a.Constant == 0 &&
				c.OpCode == asm.LoadMemOp(asm.DWord) && c.Src == asm.R1 {
				t.Fatalf("zero aggregate return dereferenced null R1: %v .. %v", a, c)
			}
		}
	})
}

func TestCompileGenericInstantiation(t *testing.T) {
	for _, entry := range []string{
		"GenericMethod",
		"GenericMethodDistinctTypeArgs",
		"GenericFunctionAssignment",
		"GenericAlias",
	} {
		t.Run(entry, func(t *testing.T) {
			const source = "testdata/structs.go"
			program, err := testCompileFile(source, entry, ebpf.XDP)
			if err != nil {
				t.Fatalf("compile %s: %v", entry, err)
			}
			if program == nil || program.Type != ebpf.XDP || len(program.Instructions) == 0 {
				t.Fatalf("program = %#v, want nonempty XDP program", program)
			}

			object, err := testCompileObject(source, entry, ebpf.XDP, &Options{License: "GPL", EnableBTF: true})
			if err != nil {
				t.Fatalf("compile %s to ELF: %v", entry, err)
			}
			collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
			if err != nil {
				t.Fatalf("parse %s ELF: %v", entry, err)
			}
			program = collection.Programs[entry]
			if program == nil || len(program.Instructions) == 0 {
				t.Fatalf("object program = %#v, want nonempty %s entry", program, entry)
			}
			if _, err := collection.Types.AnyTypeByName("ruraq_func_0"); err != nil {
				t.Fatalf("object has no BTF entry function: %v", err)
			}
		})
	}
}

type genericBoxReference[T ~uint32] struct {
	value T
}

func (box genericBoxReference[T]) Add[U ~uint32](value U) U {
	return value + U(box.value)
}

type genericNamedUint32Reference uint32

func genericIdentityReference[T any](value T) T {
	return value
}

type genericSliceAliasReference[T any] = []T

func TestGenericMethodsHostReference(t *testing.T) {
	box := genericBoxReference[uint32]{value: 7}
	if got, want := box.Add(uint32(5)), uint32(12); got != want {
		t.Errorf("generic method result = %d, want %d", got, want)
	}
	named := box.Add(genericNamedUint32Reference(6))
	if got, want := box.Add(uint32(5))+uint32(named), uint32(25); got != want {
		t.Errorf("sum across generic method instantiations = %d, want %d", got, want)
	}
}

func TestGenericFunctionAssignmentHostReference(t *testing.T) {
	var identity func(uint32) uint32 = genericIdentityReference
	if got, want := identity(0x12345678), uint32(0x12345678); got != want {
		t.Errorf("generic function assignment result = %#x, want %#x", got, want)
	}
}

func TestGenericAliasHostReference(t *testing.T) {
	var values genericSliceAliasReference[uint32] = []uint32{77}
	if got, want := values[0], uint32(77); got != want {
		t.Fatalf("generic alias host reference = %d, want %d", got, want)
	}
}

func TestIntegerRangeConversionsAndOverflow(t *testing.T) {
	uint8 := types.Typ[types.Uint8]
	uint32 := types.Typ[types.Uint32]
	full := convertRange(fullRange(uint32), uint8)
	if !equalRange(full, fullRange(uint8)) {
		t.Fatalf("uint32 to uint8 range = %s, want full uint8 range", rangeString(full))
	}

	bounded := mir.IntRange(2, 7)
	converted := convertRange(bounded, uint8)
	if !equalRange(converted, bounded) {
		t.Fatalf("nonwrapping conversion = %s, want %s", rangeString(converted), rangeString(bounded))
	}

	wrapped := addRanges(exactRange(255), exactRange(1), uint8)
	if !equalRange(wrapped, fullRange(uint8)) {
		t.Fatalf("overflowing addition range = %s, want full uint8 range", rangeString(wrapped))
	}
}

func TestIntegerRangeJoinAndWiden(t *testing.T) {
	uint32 := types.Typ[types.Uint32]
	left := mir.IntRange(0, 2)
	right := mir.IntRange(1, 5)
	joined := joinRange(left, right, uint32, false)
	wantJoin := mir.IntRange(0, 5)
	if !equalRange(joined, wantJoin) {
		t.Fatalf("joined range = %s, want %s", rangeString(joined), rangeString(wantJoin))
	}

	widened := joinRange(left, right, uint32, true)
	wantWidened := mir.IntRange(0, fullRange(uint32).Max)
	if !equalRange(widened, wantWidened) {
		t.Fatalf("widened range = %s, want %s", rangeString(widened), rangeString(wantWidened))
	}
}

func TestComparisonRangeRefinement(t *testing.T) {
	int32 := types.Typ[types.Int32]
	refined, _ := refineIntervals(fullRange(int32), exactRange(0), token.GEQ)
	want := mir.IntRange(0, fullRange(int32).Max)
	if !equalRange(refined, want) {
		t.Fatalf("nonnegative refinement = %s, want %s", rangeString(refined), rangeString(want))
	}

	index := mir.IntRange(0, 10)
	refined, _ = refineIntervals(index, exactRange(4), token.LSS)
	want = mir.IntRange(0, 3)
	if !equalRange(refined, want) {
		t.Fatalf("less-than refinement = %s, want %s", rangeString(refined), rangeString(want))
	}
}

func TestIRMapWritesInvalidateOnlyAliasingFacts(t *testing.T) {
	mapGlobal := &GlobalIR{Name: "Flows"}
	callee := &FunctionIR{Effects: EffectSummary{WriteRegions: map[MemoryRegion]struct{}{
		{Kind: RegionMapValue, GlobalIR: mapGlobal}: {},
	}}}
	location := memoryLocationIR{Allocation: 2, Offset: 0, Size: 4, Typ: types.Typ[types.Uint32]}
	state := flowStateIR{
		Function: &FunctionIR{},
		Pointers: map[ValueID]pointerFactIR{
			1: {Kind: pointerMapValue, MapGlobal: mapGlobal, Origin: 1},
		},
		NonNil:        map[ValueID]bool{1: true},
		Memory:        map[memoryLocationIR]integerRange{location: exactRange(7)},
		InvalidMemory: make(map[ValueID]bool),
	}

	invalidateMapPointersForCallIR(&state, &CallCommonIR{StaticCallee: callee}, "", nil)
	if state.NonNil[1] || !state.Pointers[1].Invalidated {
		t.Fatal("map write preserved a nonnull fact for an aliased map value")
	}
	if got := state.Memory[location]; !equalRange(got, exactRange(7)) {
		t.Fatalf("map write changed unrelated stack fact to %s", rangeString(got))
	}
}

func TestIRStackMemoryInvalidationPreservesPointerProvenance(t *testing.T) {
	fact := pointerFactIR{
		Kind: pointerStack, Allocation: 1, AllocationExtent: 16,
		Offset: exactRange(0), Extent: 4, Alignment: 4,
	}
	location := memoryLocationIR{Allocation: 1, Offset: 0, Size: 4, Typ: types.Typ[types.Uint32]}
	state := flowStateIR{
		Function:      &FunctionIR{},
		Pointers:      map[ValueID]pointerFactIR{1: fact, 2: fact},
		Ranges:        map[ValueID]integerRange{3: exactRange(7)},
		Memory:        map[memoryLocationIR]integerRange{location: exactRange(7)},
		InvalidMemory: make(map[ValueID]bool),
	}

	invalidatePointerMemoryIR(&state, fact)

	if got, ok := state.Pointers[2]; !ok || got.Kind != pointerStack || got.Allocation != 1 {
		t.Fatalf("stack pointer provenance = (%+v, %t), want allocation-backed stack pointer", got, ok)
	}
	if !state.InvalidMemory[1] {
		t.Fatal("stack memory invalidation did not mark the allocation unknown")
	}
	if len(state.Memory) != 0 || len(state.Ranges) != 1 {
		t.Fatalf("stack memory invalidation changed unrelated facts: memory=%v ranges=%v", state.Memory, state.Ranges)
	}
}

func TestMemoryRegionResolverTracksBuiltinNewAsStackStorage(t *testing.T) {
	module := buildIRFixtureFrom(t, "testdata/memory.go", "NewExpressionSnapshot")
	function := module.Entry
	var allocation ValueID
	for _, block := range function.Blocks {
		for _, instruction := range block.Instructions {
			if instruction.Operation != IROpAlloc {
				continue
			}
			pointer, ok := types.Unalias(instruction.Type).Underlying().(*types.Pointer)
			if ok && types.Identical(types.Unalias(pointer.Elem()), types.Typ[types.Uint32]) {
				allocation = instruction.ID
				break
			}
		}
		if allocation != NoValue {
			break
		}
	}
	if allocation == NoValue {
		t.Fatal("IR entry has no new(uint32) allocation")
	}
	resolver := memoryRegionResolver{Module: module, Sizes: function.Source.TypesSizes}
	ref := resolver.Reference(function, allocation)
	if ref.Unknown || len(ref.Regions) != 1 || ref.Regions[0].Kind != RegionStack ||
		ref.Regions[0].FunctionIR != function || ref.Regions[0].OwnerID != allocation {
		t.Fatalf("new(expr) memory region = %+v, want its own stack region", ref)
	}
	if ref.PointerClass != VerifierStackPointer {
		t.Errorf("new(expr) pointer class = %v, want verifier stack pointer", ref.PointerClass)
	}
	if ref.Alignment != 4 || ref.Lifetime.Kind != LifetimeFunction || ref.Lifetime.FunctionIR != function ||
		ref.Lifetime.OwnerID != allocation || !ref.Mutable || ref.Nullable {
		t.Errorf("new(expr) storage metadata = alignment %d, lifetime %+v, mutable %t, nullable %t; want aligned, function-local, mutable, non-nil storage", ref.Alignment, ref.Lifetime, ref.Mutable, ref.Nullable)
	}
}

func TestRepeatedDeferPlanProvesBoundAndArgumentStorage(t *testing.T) {
	for _, test := range []struct {
		function string
		maxCalls int
		total    int64
	}{
		{function: "DeferInLoop", maxCalls: 2, total: 24},
		{function: "DeferEightCalls", maxCalls: 8, total: 72},
	} {
		module := buildIRFixtureFrom(t, "testdata/async.go", test.function)
		functionIR := module.Entry
		if functionIR == nil || functionIR.Name != test.function {
			t.Fatalf("module IR has no %s entry", test.function)
		}
		source := functionIR.Source
		plans := bpf.PlanRepeatedDeferArgsIR(functionIR, source.TypesInfo, functionIR.Blocks, source.TypesSizes, module.SourcePackagePath)
		if len(plans) != 1 {
			t.Fatalf("%s repeated defer plans = %d, want one", test.function, len(plans))
		}
		for _, plan := range plans {
			if plan.MaxCalls != test.maxCalls {
				t.Errorf("%s maximum repeated calls = %d, want %d", test.function, plan.MaxCalls, test.maxCalls)
			}
			if len(plan.Arguments) != 1 || plan.ArgumentTypes != 1 || plan.RecordSize != 8 || plan.TotalSize != test.total {
				t.Errorf("%s defer record layout = args %d, types %d, record %d, total %d; want one changing scalar argument, 8-byte records, %d total bytes", test.function, len(plan.Arguments), plan.ArgumentTypes, plan.RecordSize, plan.TotalSize, test.total)
			}
		}
	}
}

func TestNonEscapingAllocationMayCrossAliasedFrameArguments(t *testing.T) {
	module := buildIRFixtureFrom(t, "testdata/calls.go", "ABIFramePointerAlias")
	var allocationIR *InstructionIR
	for _, block := range module.Entry.Blocks {
		for _, instruction := range block.Instructions {
			if instruction.Operation == IROpAlloc {
				allocationIR = instruction
			}
		}
	}
	if allocationIR == nil {
		t.Fatal("pointer alias fixture has no heap-marked IR allocation")
	}
	if !canKeepNonEscapingAllocationOnStackIR(allocationIR, nil) {
		t.Fatalf("allocation %d does not have a complete non-escape proof across both aliased parameters", allocationIR.ID)
	}
}

func TestIRTracksInterproceduralPointerWritesAndClosureCaptures(t *testing.T) {
	buildIR := func(entryName string) (*ModuleIR, map[*FunctionIR]EffectSummary) {
		module := buildIRFixtureFrom(t, "testdata/memory.go", entryName)
		effects, err := ComputeEffectSummaries(module)
		if err != nil {
			t.Fatalf("compute %s fixture effects: %v", entryName, err)
		}
		return module, effects
	}

	module, effects := buildIR("IRRegionEntry")

	var writerIR, forwarderIR *FunctionIR
	for _, function := range module.Functions {
		switch function.Name {
		case "irWritePointer":
			writerIR = function
		case "irForwardPointer":
			forwarderIR = function
		}
	}
	for name, function := range map[string]*FunctionIR{"writer": writerIR, "forwarder": forwarderIR} {
		if function == nil {
			t.Fatalf("reachable IR does not include the %s function", name)
		}
		if _, writes := effects[function].WriteParameters[0]; !writes {
			t.Errorf("%s effect summary does not report a write through parameter 0", name)
		}
	}
	parameterRef := (memoryRegionResolver{Module: module, Sizes: module.Entry.Source.TypesSizes}).Reference(writerIR, writerIR.Params[0])
	if parameterRef.Lifetime.Kind != LifetimeBorrowed || !parameterRef.Mutable || !parameterRef.Nullable || parameterRef.Alignment != 4 {
		t.Errorf("pointer parameter metadata = %+v, want borrowed, mutable, nullable, 4-byte aligned storage", parameterRef)
	}

	closureModule, closureEffects := buildIR("IRClosureEntry")
	var closureIR *FunctionIR
	for _, function := range closureModule.Functions {
		if len(function.FreeVars) == 0 || function == closureModule.Entry {
			continue
		}
		if len(function.FreeVars) == 1 {
			closureIR = function
			break
		}
	}
	if closureIR == nil {
		var functions []string
		for _, function := range closureModule.Functions {
			functions = append(functions, fmt.Sprintf("%s(freevars=%d)", function.Name, len(function.FreeVars)))
		}
		t.Fatalf("reachable IR does not include the captured closure: %s", strings.Join(functions, ", "))
	}
	if _, writes := closureEffects[closureIR].WriteCaptures[0]; !writes {
		t.Fatal("closure effect summary does not report a write through capture 0")
	}

	sliceModule, sliceEffects := buildIR("IRSliceMutationEntry")
	var clearerIR, clearForwarderIR *FunctionIR
	for _, function := range sliceModule.Functions {
		switch function.Name {
		case "irClearTail":
			clearerIR = function
		case "irForwardClear":
			clearForwarderIR = function
		}
	}
	for name, function := range map[string]*FunctionIR{"slice clearer": clearerIR, "slice forwarder": clearForwarderIR} {
		if function == nil {
			t.Fatalf("reachable IR does not include the %s", name)
		}
		found := false
		for access := range sliceEffects[function].WriteAccesses {
			if access.Region.Kind == RegionBorrowed && access.Region.ParameterIndex == 0 &&
				access.Range.OffsetKnown && access.Range.Offset == 4 && access.Range.ToEnd {
				found = true
			}
		}
		if !found {
			t.Errorf("%s effects do not retain the write interval [4, end): %+v", name, sliceEffects[function].WriteAccesses)
		}
	}

	entryIR := sliceModule.Entry
	var launch *CallEdgeIR
	for _, edge := range entryIR.Calls {
		if edge.Callee == clearForwarderIR {
			launch = edge
			break
		}
	}
	if launch == nil || len(launch.Arguments) != 1 {
		t.Fatalf("entry IR lacks the forwarded slice call: %v", launch)
	}
	resolver := memoryRegionResolver{Module: sliceModule, Sizes: entryIR.Source.TypesSizes}
	argumentRef := resolver.Reference(entryIR, launch.Arguments[0])
	var backing ValueID
	for _, region := range argumentRef.Regions {
		if region.Kind == RegionStack && region.FunctionIR == entryIR {
			backing = region.OwnerID
			break
		}
	}
	backingValue := entryIR.Value(backing)
	if backingValue == nil {
		t.Fatalf("forwarded slice argument has no fixed array backing: %+v", argumentRef)
	}
	pointer, ok := types.Unalias(backingValue.Type).Underlying().(*types.Pointer)
	if !ok {
		t.Fatalf("forwarded slice backing type = %v, want pointer to [3]uint32", backingValue.Type)
	}
	array, ok := types.Unalias(pointer.Elem()).Underlying().(*types.Array)
	if !ok || array.Len() != 3 || !types.Identical(types.Unalias(array.Elem()), types.Typ[types.Uint32]) {
		t.Fatalf("forwarded slice backing type = %v, want pointer to [3]uint32", backingValue.Type)
	}
	foundStackRange := false
	for access := range sliceEffects[entryIR].WriteAccesses {
		if access.Region.Kind == RegionStack && access.Region.FunctionIR == entryIR && access.Region.OwnerID == backing && access.Range.OffsetKnown &&
			access.Range.Offset == 4 && access.Range.SizeKnown && access.Range.Size == 8 && !access.Range.ToEnd {
			foundStackRange = true
		}
	}
	if !foundStackRange {
		t.Fatalf("caller effects do not map the callee interval to backing bytes [4, 12): %+v", sliceEffects[entryIR].WriteAccesses)
	}
	foundRangeWitness := false
	for _, proof := range sliceModule.Proofs {
		if proof.Rule == ProofMemoryRange && proof.HasMemoryAccess && proof.Function == qualifiedFunctionIR(entryIR) && proof.Origin != nil &&
			proof.MemoryAccess.Region.FunctionIR == entryIR && proof.MemoryAccess.Region.OwnerID == backing &&
			proof.MemoryAccess.Range.Offset == 4 && proof.MemoryAccess.Range.Size == 8 &&
			proof.Target == "BPF verifier memory model" {
			foundRangeWitness = true
		}
	}
	if !foundRangeWitness {
		t.Fatal("IR does not retain a source-linked witness for the caller's [4, 12) write interval")
	}
	withoutRangeWitness := *sliceModule
	withoutRangeWitness.Proofs = make([]ProofWitness, 0, len(sliceModule.Proofs)-1)
	removed := false
	for _, proof := range sliceModule.Proofs {
		if !removed && proof.Rule == ProofMemoryRange && proof.HasMemoryAccess && proof.Function == qualifiedFunctionIR(entryIR) &&
			proof.Position == entryIR.Pos && proof.MemoryAccess.Region.FunctionIR == entryIR &&
			proof.MemoryAccess.Region.OwnerID == backing && proof.MemoryAccess.Range.Offset == 4 && proof.MemoryAccess.Range.Size == 8 {
			removed = true
			continue
		}
		withoutRangeWitness.Proofs = append(withoutRangeWitness.Proofs, proof)
	}
	if !removed {
		t.Fatal("test did not find the memory range witness it intended to remove")
	}
	if err := VerifyModuleIR(&withoutRangeWitness); err == nil || !strings.Contains(err.Error(), "witness") {
		t.Fatalf("IR verification without a memory range witness = %v, want a missing-witness error", err)
	}

	if len(launch.Arguments) != 1 {
		t.Fatalf("forwarded slice call has %d IR arguments, want one", len(launch.Arguments))
	}
	argument := entryIR.Value(launch.Arguments[0])
	layout, ok := staticSliceLayoutOfIR(entryIR, argument, make(map[ValueID]bool))
	if !ok {
		t.Fatalf("forwarded slice argument has no fixed IR backing: value=%v", argument)
	}
	if layout.Backing != backing {
		t.Fatalf("forwarded slice IR backing = %d, want caller allocation %d", layout.Backing, backing)
	}
	var hasCallerTailWrite bool
	for access := range sliceEffects[entryIR].WriteAccesses {
		if access.Region.Kind != RegionStack || access.Region.FunctionIR != entryIR || access.Region.OwnerID != backing {
			continue
		}
		if access.Range.OffsetKnown && access.Range.Offset == 4 && access.Range.SizeKnown && access.Range.Size == 8 && !access.Range.ToEnd {
			hasCallerTailWrite = true
		}
	}
	if !hasCallerTailWrite {
		t.Fatalf("caller effects do not retain the exact tail interval [4, 12) for IR backing %d", backing)
	}
}

func TestCompileRangeForms(t *testing.T) {
	for _, entry := range []string{
		"RangeArray",
		"RangeArrayValueCopies",
		"RangeArrayIndexOnlyExpressionEvaluatedOnce",
		"RangeArrayIndexOnlyConstantLengthSkipsExpression",
		"RangeArrayExpressionEvaluatedOnce",
		"RangePointerArray",
		"RangeIntegerMax",
		"RangeIntegerTooLarge",
		"RangeIntegerDynamic",
		"DynamicIntegerRange",
	} {
		t.Run(entry, func(t *testing.T) {
			program, err := compileTestProgram(t, "testdata/control.go", entry, ebpf.XDP)
			if err != nil {
				t.Fatalf("CompileFile(%s) error = %v", entry, err)
			}
			if program == nil || len(program.Instructions) == 0 {
				t.Fatalf("CompileFile(%s) = %#v, want nonempty program", entry, program)
			}
		})
	}

	program, err := testCompileFile("testdata/control.go", "RangeNilPointerArrayValues", ebpf.XDP)
	if err == nil || program != nil || !strings.Contains(err.Error(), "stack pointer dereference has no valid allocation and bounds proof (cannot be proven safe)") {
		t.Fatalf("CompileFile(RangeNilPointerArrayValues) = (%v, %v), want unproved pointer rejection", program, err)
	}
}

func TestCompileArrayAndStructValues(t *testing.T) {
	for _, test := range []struct {
		file  string
		entry string
	}{
		{file: "testdata/structs.go", entry: "StructCopy"},
		{file: "testdata/structs.go", entry: "StructArgument"},
		{file: "testdata/structs.go", entry: "StructResult"},
		{file: "testdata/slices.go", entry: "ArrayCopy"},
		{file: "testdata/slices.go", entry: "ArrayArgument"},
		{file: "testdata/slices.go", entry: "ArrayResult"},
		{file: "testdata/slices.go", entry: "ArrayStructValueIndex"},
	} {
		t.Run(test.entry, func(t *testing.T) {
			program, err := compileTestProgram(t, test.file, test.entry, ebpf.XDP)
			if err != nil {
				t.Fatalf("CompileFile(%s) error = %v", test.entry, err)
			}
			if program == nil || len(program.Instructions) == 0 {
				t.Fatalf("CompileFile(%s) = %#v, want nonempty program", test.entry, program)
			}
		})
	}
}

func TestCompileConcreteMethods(t *testing.T) {
	for _, entry := range []string{"MethodValue", "StructMethodValue", "PointerMethod", "PointerStructMethod"} {
		t.Run(entry, func(t *testing.T) {
			program, err := compileTestProgram(t, "testdata/calls.go", entry, ebpf.XDP)
			if err != nil {
				t.Fatalf("CompileFile(%s) error = %v", entry, err)
			}
			if program == nil || len(program.Instructions) == 0 {
				t.Fatalf("CompileFile(%s) = %#v, want nonempty program", entry, program)
			}
		})
	}

	program, err := testCompileFile("testdata/calls.go", "PointerMethodNil", ebpf.XDP)
	if err == nil || program != nil || !strings.Contains(err.Error(), "pointer receiver must reference proven non-nil local stack storage") {
		t.Fatalf("CompileFile(PointerMethodNil) = (%v, %v), want unproved nil receiver rejection", program, err)
	}
}

func TestCompileGenericInstances(t *testing.T) {
	for _, entry := range []string{"GenericMaxSigned", "GenericMaxUnsigned"} {
		t.Run(entry, func(t *testing.T) {
			program, err := compileTestProgram(t, "testdata/structs.go", entry, ebpf.XDP)
			if err != nil {
				t.Fatalf("CompileFile(%s) error = %v", entry, err)
			}
			if program == nil || len(program.Instructions) == 0 {
				t.Fatalf("CompileFile(%s) = %#v, want nonempty program", entry, program)
			}
		})
	}
}

func TestGenericInstancesUseConcreteSignedness(t *testing.T) {
	for _, test := range []struct {
		entry string
		want  asm.JumpOp
	}{
		{entry: "GenericMaxSigned", want: asm.JSGT},
		{entry: "GenericMaxUnsigned", want: asm.JGT},
	} {
		t.Run(test.entry, func(t *testing.T) {
			program, err := compileTestProgram(t, "testdata/structs.go", test.entry, ebpf.XDP)
			if err != nil {
				t.Fatalf("CompileFile() error = %v", err)
			}
			foundExpected := false
			for _, instruction := range program.Instructions {
				if instruction.OpCode.Class() != asm.JumpClass && instruction.OpCode.Class() != asm.Jump32Class {
					continue
				}
				if instruction.OpCode.JumpOp() == test.want {
					foundExpected = true
				}
			}
			if !foundExpected {
				t.Fatalf("comparison jumps do not include %s", test.want)
			}
		})
	}
}

func TestArenaOwnershipUsesMIRValueIDs(t *testing.T) {
	function := &FunctionIR{Values: []*ValueIR{nil}}
	allocation := &InstructionIR{ID: 1, Operation: IROpCall}
	function.Values = append(function.Values, &ValueIR{
		ID: 1, Kind: ValInstr, Function: function, Def: allocation,
		Type: types.NewPointer(types.Typ[types.Uint32]),
	})
	fieldAddress := &InstructionIR{ID: 2, Operation: IROpFieldAddr, Args: []ValueID{allocation.ID}}
	function.Values = append(function.Values, &ValueIR{
		ID: 2, Kind: ValInstr, Function: function, Def: fieldAddress,
		Type: types.NewPointer(types.Typ[types.Uint32]),
	})
	phi := &InstructionIR{
		ID: 3, Operation: IROpPhi,
		PhiEdges: []PhiEdgeIR{{Value: fieldAddress.ID}, {Value: allocation.ID}},
	}
	function.Values = append(function.Values, &ValueIR{
		ID: 3, Kind: ValInstr, Function: function, Def: phi,
		Type: types.NewPointer(types.Typ[types.Uint32]),
	})
	plan := &arenaFunctionPlan{Calls: map[*InstructionIR]arenaOperation{
		allocation: {Kind: arenaAllocatePages},
	}}

	if got := arenaAllocationOrigin(function, allocation.ID, plan); got != allocation {
		t.Fatalf("arenaAllocationOrigin() = %p, want allocation %p", got, allocation)
	}
	if !arenaValueHasOrigin(function, phi.ID, allocation.ID, make(map[ValueID]bool)) {
		t.Fatal("arenaValueHasOrigin() = false for phi containing an arena pointer")
	}
	if arenaValueHasOrigin(function, fieldAddress.ID, ValueID(99), make(map[ValueID]bool)) {
		t.Fatal("arenaValueHasOrigin() = true for an unrelated allocation")
	}
}

func TestArenaNilCheckUsesMIRValues(t *testing.T) {
	function := &FunctionIR{Values: []*ValueIR{nil}}
	allocation := &InstructionIR{ID: 1, Operation: IROpCall}
	function.Values = append(function.Values, &ValueIR{ID: 1, Kind: ValInstr, Function: function, Def: allocation})
	nilValue := function.NewConst(nil, types.NewPointer(types.Typ[types.Byte]))
	comparison := &InstructionIR{ID: 3, Operation: IROpBinOp, Token: token.NEQ, Args: []ValueID{allocation.ID, nilValue}}
	function.Values = append(function.Values, &ValueIR{ID: 3, Kind: ValInstr, Function: function, Def: comparison})
	if !arenaIsNilComparison(function, comparison, allocation.ID) {
		t.Fatal("arenaIsNilComparison() = false for pointer != nil")
	}
	if got, want := splitArenaLife(function, objectLifeNil|objectLifeOwned, comparison.ID, allocation.ID); got != objectLifeOwned || want != objectLifeNil {
		t.Fatalf("splitArenaLife() = (%b, %b), want (%b, %b)", got, want, objectLifeOwned, objectLifeNil)
	}
}

func TestArenaAllocationObjectMetadata(t *testing.T) {
	object, err := testCompileObject("testdata/objects.go", "ArenaAllocateRelease", ebpf.Syscall, &Options{License: "GPL", EnableBTF: true})
	if err != nil {
		t.Fatalf("compile arena entry: %v", err)
	}
	collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("parse arena ELF and BTF: %v", err)
	}
	program := collection.Programs["ArenaAllocateRelease"]
	if program == nil {
		t.Fatalf("programs = %v, want ArenaAllocateRelease", collection.Programs)
	}
	arena := collection.Maps["ArenaRecords"]
	if arena == nil || arena.Type != ebpf.Arena || arena.KeySize != 0 || arena.ValueSize != 0 || arena.MaxEntries != 16 || arena.MapExtra != 0x1_0000_0000 || arena.Flags&bpfFlagMMapable == 0 {
		t.Fatalf("ArenaRecords spec = %#v, want arena map with 16 pages and BPF_F_MMAPABLE", arena)
	}
	var allocate, release, casts int
	allocateIndex, nilCheckIndex, firstCastIndex, releaseIndex := -1, -1, -1, -1
	for index, instruction := range program.Instructions {
		if instruction.IsKfuncCall() {
			switch instruction.Reference() {
			case "bpf_arena_alloc_pages":
				allocate++
				allocateIndex = index
			case "bpf_arena_free_pages":
				release++
				releaseIndex = index
			}
		}
		if instruction.OpCode.Class().IsJump() && instruction.OpCode.JumpOp() == asm.JEq && instruction.Constant == 0 && allocateIndex >= 0 && nilCheckIndex < 0 {
			nilCheckIndex = index
		}
		if isArenaAddressSpaceCast(instruction) {
			casts++
			if firstCastIndex < 0 {
				firstCastIndex = index
			}
		}
	}
	if allocate != 1 || release != 1 {
		t.Fatalf("arena kfunc calls = alloc:%d free:%d, want exactly one each", allocate, release)
	}
	if casts < 2 {
		t.Fatalf("arena address-space casts = %d, want a cast before memory access and before release; instructions:\n%s", casts, program.Instructions)
	}
	if nilCheckIndex < 0 || firstCastIndex <= nilCheckIndex {
		t.Fatalf("first arena cast index = %d, nil check index = %d; cast must follow the allocation's nil check", firstCastIndex, nilCheckIndex)
	}
	if releaseIndex <= firstCastIndex {
		t.Fatalf("arena release index = %d, first cast index = %d; arena pointer must be classified before release", releaseIndex, firstCastIndex)
	}
}

func TestArenaDeferredRelease(t *testing.T) {
	object, err := testCompileObject("testdata/objects.go", "ArenaDeferredRelease", ebpf.Syscall, &Options{License: "GPL", EnableBTF: true})
	if err != nil {
		t.Fatalf("compile deferred arena release: %v", err)
	}
	collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("parse deferred arena release object: %v", err)
	}
	program := collection.Programs["ArenaDeferredRelease"]
	if program == nil {
		t.Fatalf("programs = %v, want ArenaDeferredRelease", collection.Programs)
	}
	var allocate, release int
	for _, instruction := range program.Instructions {
		if !instruction.IsKfuncCall() {
			continue
		}
		switch instruction.Reference() {
		case "bpf_arena_alloc_pages":
			allocate++
		case "bpf_arena_free_pages":
			release++
		}
	}
	if allocate != 1 || release != 3 {
		t.Fatalf("deferred arena kfunc calls = alloc:%d free:%d, want one allocation and a release on each of three return paths", allocate, release)
	}
}

func TestArenaAllocSupportsLargerObjects(t *testing.T) {
	object, err := testCompileObject("testdata/objects.go", "ArenaAllocLarge", ebpf.Syscall, &Options{License: "GPL", EnableBTF: true})
	if err != nil {
		t.Fatalf("compile multi-page arena allocation: %v", err)
	}
	collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("parse multi-page arena object: %v", err)
	}
	program := collection.Programs["ArenaAllocLarge"]
	if program == nil {
		t.Fatalf("programs = %v, want ArenaAllocLarge", collection.Programs)
	}
	var allocate, release bool
	for _, instruction := range program.Instructions {
		if !instruction.IsKfuncCall() {
			continue
		}
		switch instruction.Reference() {
		case "bpf_arena_alloc_pages":
			allocate = true
		case "bpf_arena_free_pages":
			release = true
		}
	}
	if !allocate || !release {
		t.Fatalf("multi-page arena kfuncs = (allocate %t, release %t), want both", allocate, release)
	}
}

func TestArenaDefaultMapExtra(t *testing.T) {
	object, err := testCompileObject("testdata/objects.go", "ArenaDefaultMapExtra", ebpf.Syscall, &Options{License: "GPL", EnableBTF: true})
	if err != nil {
		t.Fatalf("compile default-MapExtra arena allocation: %v", err)
	}
	collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("parse default-MapExtra arena object: %v", err)
	}
	arena := collection.Maps["ArenaDefault"]
	if arena == nil || arena.Type != ebpf.Arena || arena.MaxEntries != 8 || arena.MapExtra != 0 {
		t.Fatalf("arena map spec = %+v, want BPF_MAP_TYPE_ARENA MaxEntries=8 MapExtra=0", arena)
	}
}

func TestMarshalArenaAddressSpaceCast(t *testing.T) {
	for _, test := range []struct {
		name      string
		byteOrder binary.ByteOrder
		want      []byte
	}{
		{
			name:      "little endian",
			byteOrder: binary.LittleEndian,
			want:      []byte{0xbf, 0x11, 0x01, 0x00, 0x01, 0x00, 0x00, 0x00},
		},
		{
			name:      "big endian",
			byteOrder: binary.BigEndian,
			want:      []byte{0xbf, 0x11, 0x00, 0x01, 0x00, 0x00, 0x00, 0x01},
		},
	} {
		t.Run(test.name, func(t *testing.T) {
			instructions, _, err := marshalObjectFunction(
				objectFunction{Instructions: asm.Instructions{
					asm.LoadImm(asm.R0, 1<<40, asm.DWord),
					arenaAddressSpaceCast(asm.R1),
				}},
				nil,
				nil,
				nil,
				nil,
				nil,
				"",
				0,
				test.byteOrder,
			)
			if err != nil {
				t.Fatalf("marshal arena address-space cast: %v", err)
			}
			if len(instructions) != 3*asm.InstructionSize {
				t.Fatalf("encoded instruction size = %d, want one wide load and one cast", len(instructions))
			}
			cast := instructions[len(instructions)-asm.InstructionSize:]
			if !bytes.Equal(cast, test.want) {
				t.Fatalf("encoded arena address-space cast = % x, want % x", cast, test.want)
			}
		})
	}
}

func TestRestoreArenaAddressSpaceCastAfterNormalizedMarshal(t *testing.T) {
	// Cilium v0.22 normalizes this MOV's reserved offset to zero. The object
	// writer must restore it after Marshal and before writing the ELF section.
	encoded := []byte{
		0x18, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00,
		0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
		0xbf, 0x11, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00,
	}
	code := asm.Instructions{asm.LoadImm(asm.R0, 1, asm.DWord), arenaAddressSpaceCast(asm.R1)}
	if err := restoreArenaAddressSpaceCasts(code, encoded, binary.LittleEndian); err != nil {
		t.Fatalf("restore arena address-space cast: %v", err)
	}
	want := []byte{
		0x18, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00,
		0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
		0xbf, 0x11, 0x01, 0x00, 0x01, 0x00, 0x00, 0x00,
	}
	if !bytes.Equal(encoded, want) {
		t.Fatalf("restored arena address-space cast = % x, want % x", encoded, want)
	}
}

func TestArenaOwnershipRejectsUnprovenLifetimes(t *testing.T) {
	tests := []struct {
		entry string
		want  string
	}{
		{entry: "ArenaLeakRejected", want: "not freed"},
		{entry: "ArenaDeferredDoubleReleaseRejected", want: "registered more than once"},
		{entry: "ArenaDeferredAndManualReleaseRejected", want: "conflicts with a deferred release"},
		{entry: "ArenaDoubleFreeRejected", want: "release the same allocation more than once"},
		{entry: "ArenaUseAfterFreeRejected", want: "dereference requires a non-nil check and a live allocation"},
		{entry: "ArenaDerivedPointerUseAfterFreeRejected", want: "dereference requires a non-nil check and a live allocation"},
		{entry: "ArenaEscapeRejected", want: "aliases, returns, stores"},
		{entry: "ArenaWrongMapRejected", want: "receiver and pointer type must match"},
		{entry: "ArenaAllocLargeRejected", want: "exceeds arena MaxPages capacity"},
		{entry: "ArenaTooManyPagesRejected", want: "MaxPages must not exceed 65536"},
		{entry: "ArenaBadMapExtraRejected", want: "aligned to 64 KiB"},
		{entry: "ArenaCrossMapExtraRejected", want: "within one 4 GiB address window"},
	}
	for _, test := range tests {
		t.Run(test.entry, func(t *testing.T) {
			_, err := testCompileObject("testdata/objects.go", test.entry, ebpf.Syscall, &Options{License: "GPL", EnableBTF: true})
			if err == nil {
				t.Fatal("CompileObject() succeeded; want ownership rejection")
			}
			if !bytes.Contains([]byte(err.Error()), []byte(test.want)) {
				t.Fatalf("CompileObject() error = %v, want substring %q", err, test.want)
			}
		})
	}
}

func TestArenaRequiresObjectOutput(t *testing.T) {
	_, err := testCompileFile("testdata/objects.go", "ArenaAllocateRelease", ebpf.Syscall)
	if err == nil {
		t.Fatal("CompileFile() succeeded; want arena object-output requirement")
	}
	if !bytes.Contains([]byte(err.Error()), []byte("requires CompileObject")) {
		t.Fatalf("CompileFile() error = %v, want CompileObject requirement", err)
	}
	collection, err := testCompileCollection("testdata/objects.go", "ArenaAllocateRelease", ebpf.Syscall)
	if err == nil || collection != nil {
		t.Fatalf("CompileCollection() = (%v, %v), want arena object-output rejection", collection, err)
	}
	if !bytes.Contains([]byte(err.Error()), []byte("requires CompileObject")) {
		t.Fatalf("CompileCollection() error = %v, want CompileObject requirement", err)
	}
}

func TestAsyncPlannerUsesModuleIRCallTargets(t *testing.T) {
	t.Run("direct launch", func(t *testing.T) {
		module := buildIRFixtureFrom(t, "testdata/async.go", "AsyncHelperLaunch")
		parent, launch := findIRInstruction(t, module, IROpGo)
		target, closure, err := asyncLaunchTargetIR(parent, launch.Call)
		if err != nil {
			t.Fatalf("resolve MIR go target: %v", err)
		}
		if target.Name != "asyncStoreScalar" || closure != nil {
			t.Fatalf("resolved target = %s with closure %p, want direct asyncStoreScalar", asyncQualifiedFunction(target), closure)
		}
		planned, err := compileAsyncSitesIR(module, nil, module.SourcePackagePath, ebpf.XDP, make(map[string]mapResource), make(map[string]*ebpf.MapSpec))
		if err != nil {
			t.Fatalf("plan MIR asynchronous launch: %v", err)
		}
		site := planned.ByLaunchIR[launch]
		if site == nil || site.ParentIR != parent || site.TargetIR != target || len(site.Arguments) != 1 {
			t.Fatalf("MIR launch site = %#v, want parent/target and one argument", site)
		}
		argument := site.Arguments[0]
		if argument.ValueID == NoValue || parent.Value(argument.ValueID) == nil || argument.Capture {
			t.Fatalf("MIR launch argument = %#v, want a source ValueID and no capture", argument)
		}
	})

	t.Run("closure launch", func(t *testing.T) {
		module := buildIRFixtureFrom(t, "testdata/async.go", "AsyncScalarClosure")
		parent, launch := findIRInstruction(t, module, IROpGo)
		target, closure, err := asyncLaunchTargetIR(parent, launch.Call)
		if err != nil {
			t.Fatalf("resolve MIR closure target: %v", err)
		}
		if closure == nil || len(asyncClosureBindings(closure)) != 1 || len(target.FreeVars) != 1 || !supportedAsyncClosureIR(parent, closure, target) {
			t.Fatalf("MIR closure target/captures are invalid: target=%s closure=%#v", asyncQualifiedFunction(target), closure)
		}
		resources := make(map[string]mapResource)
		mapSpecs := make(map[string]*ebpf.MapSpec)
		planned, err := compileAsyncSitesIR(module, nil, module.SourcePackagePath, ebpf.XDP, resources, mapSpecs)
		if err != nil {
			t.Fatalf("plan MIR asynchronous closure: %v", err)
		}
		if len(planned.Sites) != 1 || planned.ByLaunchIR[launch] == nil || len(planned.CapturedValues) != 1 || !planned.FailureFunctionsIR[module.Entry] {
			t.Fatalf("MIR async plan = sites %d, launches %d, captures %d, entry failure flag %t; want 1/1/1/true", len(planned.Sites), len(planned.ByLaunchIR), len(planned.CapturedValues), planned.FailureFunctionsIR[module.Entry])
		}
	})

	t.Run("timer callback", func(t *testing.T) {
		module := buildIRFixtureFrom(t, "testdata/async.go", "AsyncAfterFunc")
		var parent *FunctionIR
		var timerCall *InstructionIR
		for _, function := range module.Functions {
			for _, block := range function.Blocks {
				for _, instruction := range block.Instructions {
					if instruction.Operation == IROpCall && isTimeAfterFuncCallIR(function, instruction.Call) {
						parent, timerCall = function, instruction
						break
					}
				}
			}
		}
		if parent == nil || timerCall == nil {
			t.Fatal("MIR contains no time.AfterFunc call")
		}
		callback, closure, ok := asyncStaticFunctionArgument(parent, timerCall.Call.Args[1])
		if !ok || closure != nil || callback.Name != "asyncTimerStore" {
			t.Fatalf("MIR timer callback = %s, closure=%p, ok=%t; want direct asyncTimerStore", asyncQualifiedFunction(callback), closure, ok)
		}
	})
}

func TestAsyncTimeCallIdentityUsesExternalFunc(t *testing.T) {
	standardTime, err := importer.Default().Import("time")
	if err != nil {
		t.Fatalf("import time types: %v", err)
	}

	timeType, ok := standardTime.Scope().Lookup("Time").Type().(*types.Named)
	if !ok {
		t.Fatal("time.Time is not a named type")
	}
	unixSelection := types.NewMethodSet(timeType).Lookup(standardTime, "Unix")
	if unixSelection == nil {
		t.Fatal("time.Time.Unix method is missing")
	}
	unix := unixSelection.Obj().(*types.Func)
	unixCall := &ExternalFunc{PkgPath: "time", Name: unix.Name(), Signature: unix.Type().(*types.Signature), Object: unix}
	if reason, rejected := resolveTimeOperationExternal(unixCall); !rejected || !strings.Contains(reason, "wall-clock") {
		t.Fatalf("time.Time.Unix resolution = %q, %t; want a wall-clock rejection", reason, rejected)
	}

	afterFunc, ok := standardTime.Scope().Lookup("AfterFunc").(*types.Func)
	if !ok {
		t.Fatal("time.AfterFunc function is missing")
	}
	afterFuncCall := &ExternalFunc{PkgPath: "time", Name: afterFunc.Name(), Signature: afterFunc.Type().(*types.Signature), Object: afterFunc}
	if !isTimeAfterFuncExternal(afterFuncCall) || !isTimeAfterFuncCallIR(nil, &CallCommonIR{StaticExt: afterFuncCall}) {
		t.Fatal("time.AfterFunc was not recognized from ExternalFunc identity")
	}
	if isTimeAfterFuncExternal(&ExternalFunc{PkgPath: "example.test/other", Name: "AfterFunc"}) {
		t.Fatal("non-time AfterFunc was recognized as time.AfterFunc")
	}
}

func findIRInstruction(t *testing.T, module *ModuleIR, operation IROperation) (*FunctionIR, *InstructionIR) {
	t.Helper()
	for _, function := range module.Functions {
		for _, block := range function.Blocks {
			for _, instruction := range block.Instructions {
				if instruction.Operation == operation {
					return function, instruction
				}
			}
		}
	}
	t.Fatalf("module contains no %v instruction", operation)
	return nil, nil
}

func TestNestedWorkqueueCallbackRejectsUnreportableAdmissionFailure(t *testing.T) {
	object, err := testCompileObject("testdata/async.go", "AsyncNestedCallback", ebpf.XDP, &Options{License: "GPL", EnableBTF: true})
	if err == nil || !strings.Contains(err.Error(), "an asynchronous callback cannot launch further asynchronous work because it has no packet entry to report admission failure") {
		t.Fatalf("CompileObject() error = %v, want the source-located nested-callback admission rejection", err)
	}
	if object != nil {
		t.Fatalf("CompileObject() returned %d bytes despite the nested-callback rejection", len(object))
	}
}

func TestAsyncCompareAndSwapInstructionEncoding(t *testing.T) {
	var encoded bytes.Buffer
	if _, err := asyncCompareAndSwapInstruction(asm.R1, asm.R2, asm.Word, 0).Marshal(&encoded, binary.LittleEndian); err != nil {
		t.Fatalf("marshal compare-and-swap instruction: %v", err)
	}
	got := binary.LittleEndian.Uint32(encoded.Bytes()[4:])
	want := uint32(asm.CmpXchg >> 8)
	if got != want {
		t.Fatalf("atomic immediate = %#x, want BPF_CMPXCHG %#x", got, want)
	}
}

func TestCompileAsyncWorkqueuePrograms(t *testing.T) {
	requireAsyncWorkqueueKernel(t)
	for _, test := range []struct {
		entry       string
		launchSites int
	}{
		{entry: "AsyncDirectNoArgs", launchSites: 1},
		{entry: "AsyncScalarArgument", launchSites: 1},
		{entry: "AsyncHelperLaunch", launchSites: 1},
		{entry: "AsyncScalarClosure", launchSites: 1},
		{entry: "AsyncDistinctCallSites", launchSites: 3},
		{entry: "AsyncEarlierSubmissionSurvivesLaterFailure", launchSites: 2},
		{entry: "AsyncConcurrentEvents", launchSites: 1},
		{entry: "AsyncRepeatedScheduling", launchSites: 1},
	} {
		t.Run(test.entry, func(t *testing.T) {
			collection, err := testCompileCollection("testdata/async.go", test.entry, ebpf.XDP)
			if err != nil {
				t.Fatalf("CompileCollection() error = %v", err)
			}
			if len(collection.Programs) != 1 || collection.Programs[test.entry] == nil {
				t.Fatalf("programs = %#v, want only %q", collection.Programs, test.entry)
			}
			program := collection.Programs[test.entry]
			wantMaps := 2 + test.launchSites
			if len(collection.Maps) != wantMaps {
				t.Fatalf("map count = %d, want result, callback-count, and %d work-item maps: %v", len(collection.Maps), test.launchSites, collection.Maps)
			}
			var workqueueCalls, callbackReferences int
			for _, instruction := range program.Instructions {
				if instruction.Src == asm.PseudoKfuncCall {
					workqueueCalls++
				}
				if instruction.IsFunctionReference() && instruction.Src == asm.PseudoFunc {
					callbackReferences++
				}
			}
			if workqueueCalls == 0 || callbackReferences == 0 {
				t.Fatalf("program has %d workqueue calls and %d callback references", workqueueCalls, callbackReferences)
			}
		})
	}
}

func TestCompileAsyncTCProgram(t *testing.T) {
	requireAsyncWorkqueueKernel(t)
	collection, err := testCompileCollection("testdata/async.go", "AsyncTCNoArgs", ebpf.SchedCLS)
	if err != nil {
		t.Fatalf("CompileCollection() error = %v", err)
	}
	if collection.Programs["AsyncTCNoArgs"] == nil || len(collection.Maps) != 3 {
		t.Fatalf("TC program/maps = %v/%v", collection.Programs, collection.Maps)
	}
}

func TestCompileAsyncELFObject(t *testing.T) {
	object, err := testCompileObject("testdata/async.go", "AsyncScalarClosure", ebpf.XDP, &Options{
		License:   "GPL",
		EnableBTF: true,
	})
	if err != nil {
		t.Fatalf("CompileObject() error = %v", err)
	}
	collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("parse async object through Cilium: %v", err)
	}
	if collection.Programs["AsyncScalarClosure"] == nil || len(collection.Maps) != 3 {
		t.Fatalf("object has program/maps %v/%v", collection.Programs, collection.Maps)
	}
	program := collection.Programs["AsyncScalarClosure"]
	kfuncs := make(map[string]bool)
	callbackReference := false
	for _, instruction := range program.Instructions {
		if instruction.IsKfuncCall() {
			kfuncs[instruction.Reference()] = true
		}
		callbackReference = callbackReference || instruction.Src == asm.PseudoFunc && instruction.Reference() == "ruraq_async_cb_0000"
	}
	for _, name := range []string{bpfWQInitKfunc, bpfWQSetCallbackKfunc, bpfWQStartKfunc} {
		if !kfuncs[name] {
			t.Errorf("object has no relocated call to %s: %v", name, kfuncs)
		}
	}
	if !callbackReference {
		t.Fatal("object has no relocated callback function reference")
	}
}

func TestWorkqueueELFCallbackABISelection(t *testing.T) {
	var implementation *btf.Func
	for _, function := range workqueueKfuncMetadata() {
		if function.Name == bpfWQSetCallbackImpl {
			implementation = function
		}
	}
	if implementation == nil {
		t.Fatal("legacy callback is missing BTF metadata")
	}
	builder, err := btf.NewBuilder([]btf.Type{implementation}, nil)
	if err != nil {
		t.Fatal(err)
	}
	data, err := builder.Marshal(nil, nil)
	if err != nil {
		t.Fatal(err)
	}
	reference, err := btf.LoadSpecFromReader(bytes.NewReader(data))
	if err != nil {
		t.Fatal(err)
	}
	for _, test := range []struct {
		name      string
		reference *btf.Spec
		want      string
	}{
		{name: "portable default", want: bpfWQSetCallbackKfunc},
		{name: "reference BTF", reference: reference, want: bpfWQSetCallbackImpl},
	} {
		t.Run(test.name, func(t *testing.T) {
			program := &ebpf.ProgramSpec{Type: ebpf.XDP, Instructions: asm.Instructions{kfuncCall(bpfWQSetCallbackKfunc)}}
			if err := resolveAsyncKfuncObjectReferences(program, test.reference); err != nil {
				t.Fatal(err)
			}
			instruction := program.Instructions[0]
			if instruction.Reference() != test.want || instruction.Constant != -1 {
				t.Fatalf("callback call = %v, want symbolic kfunc reference %q", instruction, test.want)
			}
		})
	}
}

func TestCompileAsyncAfterFuncELFObject(t *testing.T) {
	object, err := testCompileObject("testdata/async.go", "AsyncAfterFunc", ebpf.XDP, &Options{
		License:   "GPL",
		EnableBTF: true,
	})
	if err != nil {
		t.Fatalf("CompileObject() error = %v", err)
	}
	collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("parse timer object through Cilium: %v", err)
	}
	if collection.Programs["AsyncAfterFunc"] == nil || len(collection.Programs) != 1 {
		t.Fatalf("object programs = %v, want only AsyncAfterFunc", collection.Programs)
	}
	if len(collection.Maps) != 3 {
		t.Fatalf("object maps = %v, want two observation maps and one timer map", collection.Maps)
	}

	var timerMap *ebpf.MapSpec
	for name, mapSpec := range collection.Maps {
		if strings.HasPrefix(name, asyncMapNamePrefix) {
			timerMap = mapSpec
		}
	}
	if timerMap == nil || timerMap.Type != ebpf.Array || timerMap.KeySize != 4 ||
		timerMap.ValueSize != uint32(alignTo(asyncPayloadOffset, 8)) || timerMap.MaxEntries != asyncWorkItemCount {
		t.Fatalf("timer map = %#v, want fixed array with %d independent timer slots", timerMap, asyncWorkItemCount)
	}
	value, ok := timerMap.Value.(*btf.Struct)
	if !ok || len(value.Members) < 3 || value.Members[0].Name != "timer" {
		t.Fatalf("timer map value BTF = %#v, want bpf_timer special field first", timerMap.Value)
	}
	timer, ok := value.Members[0].Type.(*btf.Struct)
	if !ok || timer.Name != "bpf_timer" || timer.Size != 16 {
		t.Fatalf("timer field BTF = %#v, want 16-byte bpf_timer", value.Members[0].Type)
	}

	helpers := make(map[int64]bool)
	callbackReference := false
	for _, instruction := range collection.Programs["AsyncAfterFunc"].Instructions {
		if instruction.IsBuiltinCall() {
			helpers[instruction.Constant] = true
		}
		callbackReference = callbackReference || instruction.Src == asm.PseudoFunc && instruction.Reference() == "ruraq_async_cb_0000"
	}
	for _, helper := range []asm.BuiltinFunc{asm.FnTimerInit, asm.FnTimerSetCallback, asm.FnTimerStart} {
		if !helpers[int64(helper)] {
			t.Errorf("object has no call to timer helper %s", helper)
		}
	}
	if !callbackReference {
		t.Fatal("object has no relocated timer callback function reference")
	}
}

func TestCompileAsyncAfterFuncDistinctSitesELFObject(t *testing.T) {
	object, err := testCompileObject("testdata/async.go", "AsyncAfterFuncDistinctSites", ebpf.XDP, &Options{
		License:   "GPL",
		EnableBTF: true,
	})
	if err != nil {
		t.Fatalf("CompileObject() error = %v", err)
	}
	collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("parse timer object through Cilium: %v", err)
	}
	if collection.Programs["AsyncAfterFuncDistinctSites"] == nil || len(collection.Programs) != 1 {
		t.Fatalf("object programs = %v, want only AsyncAfterFuncDistinctSites", collection.Programs)
	}
	if len(collection.Maps) != 5 {
		t.Fatalf("object maps = %v, want two observation maps and three timer maps", collection.Maps)
	}
	helperCalls := make(map[int64]int)
	callbackReferences := make(map[string]bool)
	for _, instruction := range collection.Programs["AsyncAfterFuncDistinctSites"].Instructions {
		if instruction.IsBuiltinCall() {
			helperCalls[instruction.Constant]++
		}
		if instruction.Src == asm.PseudoFunc {
			callbackReferences[instruction.Reference()] = true
		}
	}
	for _, helper := range []asm.BuiltinFunc{asm.FnTimerInit, asm.FnTimerSetCallback, asm.FnTimerStart} {
		wantCalls := 3 * asyncWorkItemCount
		if helperCalls[int64(helper)] != wantCalls {
			t.Errorf("timer helper %s call count = %d, want %d calls across the three 16-slot pools", helper, helperCalls[int64(helper)], wantCalls)
		}
	}
	for _, callback := range []string{"ruraq_async_cb_0000", "ruraq_async_cb_0001", "ruraq_async_cb_0002"} {
		if !callbackReferences[callback] {
			t.Errorf("object has no callback reference to %s", callback)
		}
	}
}

func TestCompileAsyncAfterFuncRejectsUnprovenInputs(t *testing.T) {
	for _, test := range []struct {
		entry string
		want  string
	}{
		{entry: "AsyncAfterFuncDynamicDurationUnsupported", want: "duration must be a constant nanosecond value"},
		{entry: "AsyncAfterFuncCaptureUnsupported", want: "callback must be one statically known function with no captures"},
		{entry: "AsyncAfterFuncTimerResultUnsupported", want: "timer result must be discarded"},
	} {
		t.Run(test.entry, func(t *testing.T) {
			collection, err := testCompileCollection("testdata/async.go", test.entry, ebpf.XDP)
			if err == nil || collection != nil || !strings.Contains(err.Error(), test.want) || !strings.Contains(err.Error(), "async.go:") {
				t.Fatalf("CompileCollection() = (%v, %v), want source-located error containing %q", collection, err, test.want)
			}
		})
	}
}

func requireAsyncWorkqueueKernel(t *testing.T) {
	t.Helper()
	kernelTypes, err := btf.LoadKernelSpec()
	if err != nil {
		testenv.SkipUnavailable(t, "kernel BTF is unavailable for workqueue lowering: %v", err)
	}
	if _, err := resolveAsyncKfuncIDs(kernelTypes); err != nil {
		if errors.Is(err, btf.ErrNotFound) {
			testenv.SkipUnsupported(t, "workqueue", "kernel does not expose the required workqueue kfuncs: %v", err)
		}
		t.Fatalf("resolve workqueue kfuncs from kernel BTF: %v", err)
	}
}

func TestCompileAsyncRejectsUnsafeCaptures(t *testing.T) {
	for _, test := range []struct {
		entry string
		want  string
	}{
		{entry: "AsyncContextCaptureUnsupported", want: "asynchronous argument 1 must be assignable to a boolean or integer scalar parameter"},
		{entry: "AsyncMutatedCaptureUnsupported", want: "asynchronous closure capture is written outside the launch's straight-line block"},
	} {
		t.Run(test.entry, func(t *testing.T) {
			collection, err := testCompileCollection("testdata/async.go", test.entry, ebpf.XDP)
			if err == nil || collection != nil || !strings.Contains(err.Error(), test.want) {
				t.Fatalf("CompileCollection() = (%v, %v), want %q", collection, err, test.want)
			}
		})
	}
}

func TestCompileAsyncRejectsUnsupportedProgramTypeAtLaunch(t *testing.T) {
	_, err := testCompileCollection("testdata/async.go", "AsyncTracepointUnsupported", ebpf.TracePoint)
	if err == nil || !strings.Contains(err.Error(), "async.go:") ||
		!strings.Contains(err.Error(), "asynchronous work requires an XDP or TC entry") {
		t.Fatalf("CompileCollection() error = %v, want a source-located XDP/TC requirement at the go statement", err)
	}
}

func TestUnsupportedConcurrencyCallsHaveSourceLocations(t *testing.T) {
	tests := []struct {
		entry string
		want  string
	}{
		{entry: "GoClosure", want: "asynchronous work requires an XDP or TC entry"},
		{entry: "GoClosureCapture", want: "asynchronous work requires an XDP or TC entry"},
		{entry: "TimeAfterFunc", want: "time.AfterFunc requires an XDP or TC entry"},
		{entry: "TimeTimerStop", want: "time.Timer.Stop requires Go timer lifecycle"},
		{entry: "TimeTimerReset", want: "time.Timer.Reset requires Go timer lifecycle"},
		{entry: "TimeTickerStop", want: "time.Ticker.Stop requires Go timer lifecycle"},
		{entry: "TimeSleep", want: "time.Sleep requires goroutine suspension"},
		{entry: "TimeAfter", want: "time.After requires Go runtime timer and channel semantics"},
	}
	for _, test := range tests {
		t.Run(test.entry, func(t *testing.T) {
			spec, err := testCompileFile("testdata/async.go", test.entry, ebpf.TracePoint)
			if err == nil || spec != nil || !strings.Contains(err.Error(), test.want) {
				t.Fatalf("CompileFile() = (%v, %v), want error containing %q", spec, err, test.want)
			}
			if !strings.Contains(err.Error(), "async.go:") {
				t.Fatalf("error %q does not identify a source position", err)
			}
		})
	}
}

type atomicLocalCase struct {
	entry string
	input []uint32
	want  []uint32
	run   func([]uint32) []uint32
}

var atomicLocalCases = []atomicLocalCase{
	{
		entry: "AtomicLocalStoreLoad",
		want:  []uint32{0x9abcdef0, 0x12345678},
		run: func([]uint32) []uint32 {
			var cell uint64
			atomic.StoreUint64(&cell, 0x123456789abcdef0)
			value := atomic.LoadUint64(&cell)
			return []uint32{uint32(value), uint32(value >> 32)}
		},
	},
	{
		entry: "AtomicLocalAdd",
		input: []uint32{0x89abcdef, 0x01234567, 5, 0},
		want:  []uint32{0x89abcdf4, 0x01234567, 0x89abcdf4, 0x01234567},
		run: func(input []uint32) []uint32 {
			initial := uint64(input[1])<<32 | uint64(input[0])
			delta := uint64(input[3])<<32 | uint64(input[2])
			var cell uint64
			atomic.StoreUint64(&cell, initial)
			updated := atomic.AddUint64(&cell, delta)
			return []uint32{uint32(updated), uint32(updated >> 32), uint32(atomic.LoadUint64(&cell)), uint32(atomic.LoadUint64(&cell) >> 32)}
		},
	},
	{
		entry: "AtomicLocalSwap",
		input: []uint32{0, 23, 91},
		want:  []uint32{23, 91},
		run: func(input []uint32) []uint32 {
			var cell uint32
			atomic.StoreUint32(&cell, input[1])
			old := atomic.SwapUint32(&cell, input[2])
			return []uint32{old, atomic.LoadUint32(&cell)}
		},
	},
	{
		entry: "AtomicLocalCompareAndSwap",
		want:  []uint32{1, 0x12345678},
		run: func([]uint32) []uint32 {
			var cell uint32
			atomic.StoreUint32(&cell, 7)
			first := atomic.CompareAndSwapUint32(&cell, 7, 0x12345678)
			second := atomic.CompareAndSwapUint32(&cell, 7, 0xabcdef01)
			var flags uint32
			if first {
				flags |= 1
			}
			if second {
				flags |= 2
			}
			return []uint32{flags, atomic.LoadUint32(&cell)}
		},
	},
	{
		entry: "AtomicLocalBitwise",
		want:  []uint32{0xf3, 0x30, 0xb0},
		run: func([]uint32) []uint32 {
			var cell uint32
			atomic.StoreUint32(&cell, 0xf3)
			oldAnd := atomic.AndUint32(&cell, 0x3c)
			oldOr := atomic.OrUint32(&cell, 0x80)
			return []uint32{oldAnd, oldOr, atomic.LoadUint32(&cell)}
		},
	},
	{
		entry: "AtomicLocalTypedAdd",
		want:  []uint32{6, 4, 6, 4},
		run: func([]uint32) []uint32 {
			var cell atomic.Uint64
			cell.Store(0x100000002)
			updated := cell.Add(0x300000004)
			loaded := cell.Load()
			return []uint32{uint32(updated), uint32(updated >> 32), uint32(loaded), uint32(loaded >> 32)}
		},
	},
	{
		entry: "AtomicLocalTypedInt32",
		want:  []uint32{0xfffffff0, 0xfffffff3},
		run: func([]uint32) []uint32 {
			var cell atomic.Int32
			cell.Store(-16)
			old := cell.Or(3)
			return []uint32{uint32(old), uint32(cell.Load())}
		},
	},
	{
		entry: "AtomicLocalTypedInt64",
		want:  []uint32{2, 0, 2, 0},
		run: func([]uint32) []uint32 {
			var cell atomic.Int64
			cell.Store(-2)
			updated := cell.Add(4)
			loaded := cell.Load()
			return []uint32{uint32(updated), uint32(uint64(updated) >> 32), uint32(loaded), uint32(uint64(loaded) >> 32)}
		},
	},
	{
		entry: "AtomicLocalTypedUint32",
		want:  []uint32{0x20, 0x20},
		run: func([]uint32) []uint32 {
			var cell atomic.Uint32
			cell.Store(0xfffffff0)
			updated := cell.Add(0x30)
			return []uint32{updated, cell.Load()}
		},
	},
	{
		entry: "AtomicLocalTypedUintptr",
		want:  []uint32{9, 17},
		run: func([]uint32) []uint32 {
			var cell atomic.Uintptr
			cell.Store(9)
			old := cell.Swap(17)
			return []uint32{uint32(old), uint32(cell.Load())}
		},
	},
	{
		entry: "AtomicLocalBool",
		want:  []uint32{3},
		run: func([]uint32) []uint32 {
			var cell atomic.Bool
			cell.Store(true)
			loaded := cell.Load()
			swapped := cell.CompareAndSwap(true, false)
			failed := cell.CompareAndSwap(true, true)
			current := cell.Load()
			var flags uint32
			if loaded {
				flags |= 1
			}
			if swapped {
				flags |= 2
			}
			if failed {
				flags |= 4
			}
			if current {
				flags |= 8
			}
			return []uint32{flags}
		},
	},
	{
		entry: "AtomicLocalWrap",
		want:  []uint32{1},
		run: func([]uint32) []uint32 {
			var cell uint32
			atomic.StoreUint32(&cell, ^uint32(0))
			return []uint32{atomic.AddUint32(&cell, 2)}
		},
	},
}

func TestAtomicLocalHostReference(t *testing.T) {
	for _, test := range atomicLocalCases {
		t.Run(test.entry, func(t *testing.T) {
			got := test.run(append([]uint32(nil), test.input...))
			if !equalUint32s(got, test.want) {
				t.Fatalf("host sync/atomic result = %#v, want %#v", got, test.want)
			}
		})
	}
}

func TestAtomicAddressRequiresFixedNaturalAlignment(t *testing.T) {
	sizes := types.SizesFor("gc", "amd64")
	if sizes == nil {
		t.Fatal("amd64 gc sizes are unavailable")
	}
	known := func(offset int64, alignment int) pointerFactIR {
		return pointerFactIR{
			Kind:      pointerStack,
			Offset:    exactRange(offset),
			Alignment: alignment,
		}
	}
	for _, test := range []struct {
		name string
		fact pointerFactIR
		want bool
	}{
		{name: "aligned uint64", fact: known(0, 8), want: true},
		{name: "under-aligned uint64", fact: known(4, 4), want: false},
		{name: "unknown offset", fact: pointerFactIR{Offset: integerRange{}, Alignment: 8}, want: false},
	} {
		t.Run(test.name, func(t *testing.T) {
			if got := atomicAddressAligned(test.fact, types.Typ[types.Uint64], sizes); got != test.want {
				t.Fatalf("atomicAddressAligned() = %t, want %t", got, test.want)
			}
		})
	}
}

func TestAtomicLocalEntriesCompileAndSharedStateRejects(t *testing.T) {
	for _, test := range atomicLocalCases {
		t.Run(test.entry, func(t *testing.T) {
			spec, err := testCompileFile("testdata/async.go", test.entry, ebpf.XDP)
			if err != nil {
				t.Fatalf("CompileFile() error = %v", err)
			}
			if spec == nil || len(spec.Instructions) == 0 {
				t.Fatalf("CompileFile() = %#v, want nonempty XDP program", spec)
			}
		})
	}

	spec, err := testCompileFile("testdata/async.go", "AtomicSharedGlobalUnsupported", ebpf.XDP)
	if err == nil || spec != nil || !strings.Contains(err.Error(), "requires a sync/atomic typed value") {
		t.Fatalf("legacy raw shared atomic CompileFile() = (%v, %v), want a typed-global requirement", spec, err)
	}
	if !strings.Contains(err.Error(), "async.go:") {
		t.Fatalf("legacy raw shared atomic diagnostic %q has no source location", err)
	}
}

func TestAtomicPackageGlobalsLowerTruraqAtomics(t *testing.T) {
	for _, entry := range []string{
		"AtomicGlobalAddDiscard",
		"AtomicGlobalAddReturn",
		"AtomicGlobalCompareAndSwap",
		"AtomicGlobalSwapAndBitwise",
		"AtomicGlobalInt32AndUint32",
	} {
		t.Run(entry, func(t *testing.T) {
			object, err := testCompileObject("testdata/async.go", entry, ebpf.TracePoint, &Options{License: "GPL"})
			if err != nil {
				t.Fatalf("CompileObject(%s): %v", entry, err)
			}
			collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
			if err != nil {
				t.Fatalf("parse %s object: %v", entry, err)
			}
			program := collection.Programs[entry]
			if program == nil {
				t.Fatalf("object has no %s program", entry)
			}
			if data := collection.Maps[".bss"]; data == nil || data.ValueSize == 0 {
				t.Fatalf(".bss map = %#v, want package-global atomic storage", data)
			}
			for _, name := range []string{
				"AtomicGlobalDropped", "AtomicGlobalActive", "AtomicGlobalEnabled",
				"AtomicGlobalCount32", "AtomicGlobalLimit32",
			} {
				variable := collection.Variables[name]
				if variable == nil || variable.SectionName != ".bss" || variable.Constant() || variable.Type == nil {
					t.Fatalf("global atomic variable %q = %#v, want typed writable .bss metadata", name, variable)
				}
			}
			var foundAtomic bool
			for _, instruction := range program.Instructions {
				if instruction.OpCode.Class() == asm.StXClass && instruction.OpCode.Mode() == asm.AtomicMode {
					foundAtomic = true
					break
				}
			}
			if !foundAtomic {
				t.Fatalf("%s has no BPF_ATOMIC instruction", entry)
			}
		})
	}
}

type scOperation struct {
	write       string
	writeValue  int
	read        string
	readResult  string
	requireRead string
	require     int
}

func enumerateSequentiallyConsistent(programs [][]scOperation) map[string][]int {
	outcomes := make(map[string][]int)
	positions := make([]int, len(programs))
	reads := make(map[string]int)
	values := map[string]int{}
	var walk func()
	walk = func() {
		done := true
		for thread, program := range programs {
			if positions[thread] < len(program) {
				done = false
				operation := program[positions[thread]]
				if operation.requireRead != "" && reads[operation.requireRead] != operation.require {
					positions[thread]++
					walk()
					positions[thread]--
					continue
				}
				previous, hadPrevious := values[operation.write]
				if operation.write != "" {
					values[operation.write] = operation.writeValue
				}
				if operation.read != "" {
					reads[operation.readResult] = values[operation.read]
				}
				positions[thread]++
				walk()
				positions[thread]--
				if operation.write != "" {
					if hadPrevious {
						values[operation.write] = previous
					} else {
						delete(values, operation.write)
					}
				}
				if operation.read != "" {
					delete(reads, operation.readResult)
				}
			}
		}
		if done {
			keys := make([]string, 0, len(reads))
			for key := range reads {
				keys = append(keys, key)
			}
			sort.Strings(keys)
			outcome := make([]int, len(keys))
			for index, key := range keys {
				outcome[index] = reads[key]
			}
			outcomes[fmt.Sprint(outcome)] = outcome
		}
	}
	walk()
	return outcomes
}

func TestAtomicSequentialConsistencyLitmusOracle(t *testing.T) {
	tests := []struct {
		name     string
		programs [][]scOperation
		forbid   []int
		allow    [][]int
	}{
		{
			name: "store-buffering forbids both-zero",
			programs: [][]scOperation{
				{{write: "x", writeValue: 1}, {read: "y", readResult: "r0"}},
				{{write: "y", writeValue: 1}, {read: "x", readResult: "r1"}},
			},
			forbid: []int{0, 0},
			allow:  [][]int{{0, 1}, {1, 0}},
		},
		{
			name: "message-passing published flag implies payload",
			programs: [][]scOperation{
				{{write: "payload", writeValue: 42}, {write: "flag", writeValue: 1}},
				{{read: "flag", readResult: "flag"}, {read: "payload", readResult: "payload", requireRead: "flag", require: 1}},
			},
			forbid: []int{1, 0},
			allow:  [][]int{{0}, {1, 42}},
		},
		{
			name: "iriw forbids contradictory independent-read order",
			programs: [][]scOperation{
				{{write: "x", writeValue: 1}},
				{{write: "y", writeValue: 1}},
				{{read: "x", readResult: "r0x"}, {read: "y", readResult: "r0y"}},
				{{read: "y", readResult: "r1y"}, {read: "x", readResult: "r1x"}},
			},
			forbid: []int{1, 0, 0, 1},
			allow:  [][]int{{0, 0, 0, 0}},
		},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			outcomes := enumerateSequentiallyConsistent(test.programs)
			if _, exists := outcomes[fmt.Sprint(test.forbid)]; exists {
				t.Fatalf("sequentially consistent model admitted forbidden outcome %v", test.forbid)
			}
			if len(outcomes) == 0 {
				t.Fatal("model produced no executions")
			}
			for _, allowed := range test.allow {
				if _, exists := outcomes[fmt.Sprint(allowed)]; !exists {
					t.Errorf("sequentially consistent model omitted allowed outcome %v", allowed)
				}
			}
		})
	}
}

func equalUint32s(left, right []uint32) bool {
	if len(left) != len(right) {
		return false
	}
	for index := range left {
		if left[index] != right[index] {
			return false
		}
	}
	return true
}

func TestSyncAtomicUsesPrivateStackSubsetAndRejectsPointerValues(t *testing.T) {
	supported := []string{
		"AtomicAddUint64", "AtomicTypedAdd", "AtomicAnd", "AtomicTypedOr",
		"AtomicCompareAndSwap", "AtomicTypedLoad", "AtomicTypedStore", "AtomicSwap", "AtomicTypedBool",
	}
	for _, entry := range supported {
		t.Run(entry, func(t *testing.T) {
			spec, err := testCompileFile("testdata/async.go", entry, ebpf.TracePoint)
			if err != nil {
				t.Fatalf("CompileFile() error = %v", err)
			}
			if spec == nil || len(spec.Instructions) == 0 {
				t.Fatalf("CompileFile() = %#v, want a nonempty program", spec)
			}
		})
	}
	unsupported := []struct {
		entry string
		want  string
	}{
		{entry: "AtomicTypedPointer", want: "CompileObject"},
		{entry: "AtomicTypedValue", want: "outside the scalar local subset"},
		{entry: "AtomicLegacyPointer", want: "requires integer storage"},
	}
	for _, test := range unsupported {
		t.Run(test.entry, func(t *testing.T) {
			spec, err := testCompileFile("testdata/async.go", test.entry, ebpf.TracePoint)
			if err == nil || spec != nil || !strings.Contains(err.Error(), test.want) {
				t.Fatalf("CompileFile() = (%v, %v), want error containing %q", spec, err, test.want)
			}
			if !strings.Contains(err.Error(), "async.go:") {
				t.Fatalf("error %q does not identify a source position", err)
			}
		})
	}
}

func TestSyncAtomicResolutionUsesDeclarationIdentity(t *testing.T) {
	spec, err := testCompileFile("testdata/async.go", "LocalAtomicLookalike", ebpf.TracePoint)
	if err != nil {
		t.Fatalf("CompileFile() error = %v", err)
	}
	if spec == nil || len(spec.Instructions) == 0 {
		t.Fatalf("CompileFile() = %#v, want a nonempty program", spec)
	}
}

func TestAtomicArrayAdd(t *testing.T) {
	object, err := testCompileObject("testdata/async.go", "AtomicArrayAdd", ebpf.TracePoint, &Options{License: "GPL"})
	if err != nil {
		t.Fatal(err)
	}
	spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatal(err)
	}
	var add, fetch int
	for _, ins := range spec.Programs["AtomicArrayAdd"].Instructions {
		if ins.OpCode.Class() != asm.StXClass || ins.OpCode.Mode() != asm.AtomicMode {
			continue
		}
		switch ins.OpCode.AtomicOp() {
		case asm.AddAtomic:
			add++
		case asm.FetchAdd:
			fetch++
		}
	}
	if add != 2 || fetch != 1 {
		t.Fatalf("atomic add=%d fetch-add=%d", add, fetch)
	}
}

func TestCompileCollection(t *testing.T) {
	tests := []struct {
		file       string
		entry      string
		kind       ebpf.ProgramType
		mapName    string
		dataMaps   int
		mapType    ebpf.MapType
		keySize    uint32
		valueSize  uint32
		maxEntries uint32
		helper     asm.BuiltinFunc
	}{
		{file: "testdata/maps.go", entry: "HashLookup", kind: ebpf.XDP, mapName: "Counts", mapType: ebpf.Hash, keySize: 4, valueSize: 8, maxEntries: 128, helper: asm.FnMapLookupElem},
		{file: "testdata/maps.go", entry: "ArrayUpdate", kind: ebpf.TracePoint, mapName: "Results", mapType: ebpf.Array, keySize: 4, valueSize: 4, maxEntries: 8, helper: asm.FnMapUpdateElem},
		{file: "testdata/maps.go", entry: "EmitEvent", kind: ebpf.TracePoint, mapName: "Events", mapType: ebpf.RingBuf, maxEntries: 1 << 20, helper: asm.FnRingbufSubmit},
		{file: "testdata/tracing.go", entry: "TracepointRingbufEvent", kind: ebpf.TracePoint, mapName: "HelloEvents", dataMaps: 1, mapType: ebpf.RingBuf, maxEntries: 1 << 20, helper: asm.FnRingbufSubmit},
		{file: "testdata/tracing.go", entry: "TracepointProcessEvent", kind: ebpf.TracePoint, mapName: "ProcessEvents", dataMaps: 1, mapType: ebpf.RingBuf, maxEntries: 1 << 20, helper: asm.FnRingbufSubmit},
	}
	for _, test := range tests {
		t.Run(test.entry, func(t *testing.T) {
			collection, err := testCompileCollection(test.file, test.entry, test.kind)
			if err != nil {
				t.Fatal(err)
			}
			if len(collection.Programs) != 1 || collection.Programs[test.entry] == nil {
				t.Fatalf("programs = %#v, want only %q", collection.Programs, test.entry)
			}
			if len(collection.Maps) != 1+test.dataMaps {
				t.Fatalf("maps = %#v, want %q and %d compiler data sections", collection.Maps, test.mapName, test.dataMaps)
			}
			mapSpec := collection.Maps[test.mapName]
			if mapSpec == nil || mapSpec.Type != test.mapType || mapSpec.KeySize != test.keySize ||
				mapSpec.ValueSize != test.valueSize || mapSpec.MaxEntries != test.maxEntries {
				t.Fatalf("map spec = %#v, want type %v, key %d, value %d, entries %d", mapSpec, test.mapType, test.keySize, test.valueSize, test.maxEntries)
			}
			var mapReference, helperCall bool
			for index := range collection.Programs[test.entry].Instructions {
				instruction := &collection.Programs[test.entry].Instructions[index]
				mapReference = mapReference || (instruction.IsLoadFromMap() && instruction.Reference() == test.mapName)
				helperCall = helperCall || (instruction.IsBuiltinCall() && instruction.Constant == int64(test.helper))
			}
			if !mapReference || !helperCall {
				t.Fatalf("program lacks map reference or helper call: map=%v helper=%v", mapReference, helperCall)
			}
		})
	}
}

func TestCompileCollectionSpinLocks(t *testing.T) {
	for _, test := range []struct {
		entry   string
		mapName string
		kind    ebpf.ProgramType
		mapType ebpf.MapType
		core    bool
	}{
		{entry: "SpinLockHash", mapName: "SpinHash", kind: ebpf.XDP, mapType: ebpf.Hash},
		{entry: "SpinLockHashDefer", mapName: "SpinHash", kind: ebpf.XDP, mapType: ebpf.Hash},
		{entry: "SpinLockArray", mapName: "SpinArray", kind: ebpf.XDP, mapType: ebpf.Array},
		{entry: "SpinLockSleepable", mapName: "SpinArray", kind: ebpf.Syscall, mapType: ebpf.Array},
	} {
		t.Run(test.entry, func(t *testing.T) {
			opts := &Options{License: "GPL", EnableBTF: true, EnableCORE: test.core}
			opts.ProbedFeatures.HasSleepableSpinLock = test.kind == ebpf.Syscall
			object, err := testCompileObject("testdata/maps.go", test.entry, test.kind, opts)
			if err != nil {
				t.Fatal(err)
			}
			collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
			if err != nil {
				t.Fatalf("load BTF map spec: %v", err)
			}
			mapSpec := collection.Maps[test.mapName]
			if mapSpec == nil || mapSpec.Type != test.mapType || mapSpec.ValueSize != 24 || mapSpec.Value == nil {
				t.Fatalf("spin-lock map spec = %#v, want a BTF-described 24-byte map value", mapSpec)
			}
			value, ok := btf.UnderlyingType(mapSpec.Value).(*btf.Struct)
			if !ok {
				t.Fatalf("spin-lock value BTF = %T, want struct", mapSpec.Value)
			}
			lockFound := false
			for _, member := range value.Members {
				if member.Name != "mu" {
					continue
				}
				lock, ok := btf.UnderlyingType(member.Type).(*btf.Struct)
				lockFound = ok && lock.Name == "bpf_spin_lock" && lock.Size == 4
			}
			if !lockFound {
				t.Fatalf("spin-lock BTF value = %v, want a four-byte bpf_spin_lock member", value)
			}
			var lock, unlock bool
			for _, instruction := range collection.Programs[test.entry].Instructions {
				if !instruction.IsBuiltinCall() {
					continue
				}
				lock = lock || instruction.Constant == int64(asm.FnSpinLock)
				unlock = unlock || instruction.Constant == int64(asm.FnSpinUnlock)
			}
			if !lock || !unlock {
				t.Fatalf("spin-lock helpers = (lock %t, unlock %t), want both", lock, unlock)
			}
		})
	}
}

func TestCompileCollectionRejectsInvalidSpinLocks(t *testing.T) {
	for _, test := range []struct {
		entry string
		kind  ebpf.ProgramType
		want  string
	}{
		{entry: "SpinLockBadByValue", kind: ebpf.XDP, want: "require pointer values"},
		{entry: "SpinLockBadPerCPU", kind: ebpf.XDP, want: "not supported by percpu map"},
		{entry: "SpinLockBadLRU", kind: ebpf.XDP, want: "not supported by lru map"},
		{entry: "SpinLockBadRingBuffer", kind: ebpf.XDP, want: "not supported by chan<-"},
		{entry: "SpinLockBadQueue", kind: ebpf.XDP, want: "not supported by chan"},
		{entry: "SpinLockBadStack", kind: ebpf.XDP, want: "not supported by stack"},
		{entry: "SpinLockBadLPMTrie", kind: ebpf.XDP, want: "not supported by LPMTrie"},
		{entry: "SpinLockMapPointerEscape", kind: ebpf.XDP, want: "pointer retention would require unsupported heap allocation"},
		{entry: "SpinLockArrayPointerEscape", kind: ebpf.XDP, want: "BPF array element address cannot escape"},
		{entry: "SpinLockHashPointerReturn", kind: ebpf.XDP, want: "called functions may return one supported scalar"},
		{entry: "SpinLockArrayPointerReturn", kind: ebpf.XDP, want: "called functions may return one supported scalar"},
		{entry: "SpinLockBadTwoFields", kind: ebpf.XDP, want: "at most one bpf_spin_lock"},
		{entry: "SpinLockCallsHelper", kind: ebpf.XDP, want: "calls are not allowed while a BPF spin lock is held"},
		{entry: "SpinLockNested", kind: ebpf.XDP, want: "nested sync.Mutex.Lock"},
		{entry: "SpinLockMissingUnlock", kind: ebpf.XDP, want: "held on a function exit path"},
		{entry: "SpinLockTracepoint", kind: ebpf.TracePoint, want: "target that supports BPF spin locks"},
		{entry: "SpinLockKprobe", kind: ebpf.Kprobe, want: "target that supports BPF spin locks"},
		{entry: "SpinLockPerfEvent", kind: ebpf.PerfEvent, want: "target that supports BPF spin locks"},
		{entry: "SpinLockSleepable", kind: ebpf.Syscall, want: "requires kernel support for sleepable spin locks"},
		{entry: "SpinLockTaskStorage", kind: ebpf.TracePoint, want: "sync.Mutex is not supported by task storage map values"},
	} {
		t.Run(test.entry, func(t *testing.T) {
			collection, err := testCompileCollection("testdata/maps.go", test.entry, test.kind)
			if err == nil || collection != nil || !strings.Contains(err.Error(), test.want) {
				t.Fatalf("CompileCollection() = (%v, %v), want error containing %q", collection, err, test.want)
			}
		})
	}
}

func TestCompileFileRejectsMapDependencies(t *testing.T) {
	tests := []struct {
		file  string
		entry string
		kind  ebpf.ProgramType
	}{
		{file: "testdata/maps.go", entry: "HashLookup", kind: ebpf.XDP},
		{file: "testdata/maps.go", entry: "EmitEvent", kind: ebpf.TracePoint},
	}
	for _, test := range tests {
		t.Run(test.entry, func(t *testing.T) {
			spec, err := testCompileFile(test.file, test.entry, test.kind)
			if err == nil || spec != nil || !strings.Contains(err.Error(), "use CompileCollection") {
				t.Fatalf("CompileFile() = (%v, %v), want collection guidance", spec, err)
			}
		})
	}
}

func TestCompileCollectionRejectsInvalidMapAndRingBufferOperations(t *testing.T) {
	tests := []struct {
		file  string
		entry string
		want  string
	}{
		{file: "testdata/maps.go", entry: "UncheckedLookup", want: "checked against nil"},
		{file: "testdata/maps.go", entry: "DynamicMapLookup", want: "positive constant MaxEntries"},
		{file: "testdata/maps.go", entry: "StringKeyLookup", want: "fixed-layout keys"},
		{file: "testdata/maps.go", entry: "InvalidEvent", want: "event composed of fixed-size scalar fields"},
		{file: "testdata/maps.go", entry: "InvalidRingCapacity", want: "positive constant"},
	}
	for _, test := range tests {
		t.Run(test.entry, func(t *testing.T) {
			collection, err := testCompileCollection(test.file, test.entry, ebpf.TracePoint)
			if err == nil || collection != nil || !strings.Contains(err.Error(), test.want) {
				t.Fatalf("CompileCollection() = (%v, %v), want error containing %q", collection, err, test.want)
			}
		})
	}
}

func TestCompileMapOperationContracts(t *testing.T) {
	tests := []struct {
		entry      string
		kind       ebpf.ProgramType
		section    string
		core       bool
		wantMap    string
		wantType   ebpf.MapType
		wantKey    uint32
		wantVal    uint32
		wantFlags  uint32
		wantHelper asm.BuiltinFunc
		wantInner  bool
	}{
		{entry: "HashDeleteOp", kind: ebpf.XDP, wantMap: "DelMap", wantType: ebpf.Hash, wantKey: 4, wantVal: 8, wantHelper: asm.FnMapDeleteElem},
		{entry: "HashDeleteKeepsUnrelatedLookup", kind: ebpf.XDP, wantMap: "DelMap", wantType: ebpf.Hash, wantKey: 4, wantVal: 8, wantHelper: asm.FnMapDeleteElem},
		{entry: "AggregateMapOp", kind: ebpf.XDP, wantMap: "AggMap", wantType: ebpf.Hash, wantKey: 8, wantVal: 16, wantHelper: asm.FnMapUpdateElem},
		{entry: "PerCPUHashOp", kind: ebpf.XDP, wantMap: "PCPUHash", wantType: ebpf.PerCPUHash, wantKey: 4, wantVal: 8, wantHelper: asm.FnMapDeleteElem},
		{entry: "PerCPUArrayOp", kind: ebpf.XDP, wantMap: "PCPUArr", wantType: ebpf.PerCPUArray, wantKey: 4, wantVal: 8, wantHelper: asm.FnMapUpdateElem},
		{entry: "LRUHashOp", kind: ebpf.XDP, wantMap: "LRUHash", wantType: ebpf.LRUHash, wantKey: 4, wantVal: 8, wantHelper: asm.FnMapDeleteElem},
		{entry: "LRUPerCPUHashOp", kind: ebpf.XDP, wantMap: "LRUPCPU", wantType: ebpf.LRUCPUHash, wantKey: 4, wantVal: 8, wantHelper: asm.FnMapDeleteElem},
		{entry: "LPMTrieIPv4Op", kind: ebpf.XDP, wantMap: "Routes4", wantType: ebpf.LPMTrie, wantKey: 8, wantVal: 4, wantFlags: bpfFlagNoPrealloc, wantHelper: asm.FnMapLookupElem},
		{entry: "LPMTrieIPv6Op", kind: ebpf.XDP, wantMap: "Routes6", wantType: ebpf.LPMTrie, wantKey: 20, wantVal: 4, wantFlags: bpfFlagNoPrealloc, wantHelper: asm.FnMapDeleteElem},
		{entry: "XDPDevMapRedirect", kind: ebpf.XDP, wantMap: "Devs", wantType: ebpf.DevMap, wantKey: 4, wantVal: 4, wantHelper: asm.FnRedirectMap},
		{entry: "XDPDevMapHashRedirect", kind: ebpf.XDP, wantMap: "DevHashes", wantType: ebpf.DevMapHash, wantKey: 4, wantVal: 4, wantHelper: asm.FnRedirectMap},
		{entry: "XDPCPUMapRedirect", kind: ebpf.XDP, wantMap: "CPUs", wantType: ebpf.CPUMap, wantKey: 4, wantVal: 4, wantHelper: asm.FnRedirectMap},
		{entry: "XDPXSKMapRedirect", kind: ebpf.XDP, wantMap: "XSKs", wantType: ebpf.XSKMap, wantKey: 4, wantVal: 4, wantHelper: asm.FnRedirectMap},
		{entry: "QueueOps", kind: ebpf.XDP, wantMap: "WorkQueue", wantType: ebpf.Queue, wantKey: 0, wantVal: 4, wantHelper: asm.FnMapPopElem},
		{entry: "StackOps", kind: ebpf.XDP, wantMap: "WorkStack", wantType: ebpf.Stack, wantKey: 0, wantVal: 4, wantHelper: asm.FnMapPeekElem},
		{entry: "BloomFilterOps", kind: ebpf.XDP, wantMap: "SeenBloom", wantType: ebpf.BloomFilter, wantKey: 0, wantVal: 4, wantHelper: asm.FnMapPeekElem},
		{entry: "PerfEventOutputOp", kind: ebpf.TracePoint, wantMap: "PerfOut", wantType: ebpf.PerfEventArray, wantKey: 4, wantVal: 0, wantHelper: asm.FnPerfEventOutput},
		{entry: "StackTraceCaptureOp", kind: ebpf.TracePoint, wantMap: "", wantHelper: asm.FnGetStack},
		{entry: "RingSend", kind: ebpf.XDP, wantMap: "Events", wantType: ebpf.RingBuf, wantKey: 0, wantVal: 0, wantHelper: asm.FnRingbufSubmit},
		{entry: "RingSendZero", kind: ebpf.XDP, wantMap: "Events", wantType: ebpf.RingBuf, wantKey: 0, wantVal: 0, wantHelper: asm.FnRingbufReserve},
		{entry: "SockMapRedirectSKBOp", kind: ebpf.SkSKB, section: "sk_skb/stream_verdict", wantMap: "SockArr", wantType: ebpf.SockMap, wantKey: 4, wantVal: 4, wantHelper: asm.FnSkRedirectMap},
		{entry: "SockHashRedirectMsgOp", kind: ebpf.SkMsg, section: "sk_msg", wantMap: "SockTbl", wantType: ebpf.SockHash, wantKey: 4, wantVal: 4, wantHelper: asm.FnMsgRedirectHash},
		{entry: "ArrayOfHashMapsOp", kind: ebpf.XDP, wantMap: "NestedArr", wantType: ebpf.ArrayOfMaps, wantKey: 4, wantVal: 4, wantHelper: asm.FnMapUpdateElem, wantInner: true},
		{entry: "HashOfHashMapsOp", kind: ebpf.XDP, wantMap: "NestedHash", wantType: ebpf.HashOfMaps, wantKey: 4, wantVal: 4, wantHelper: asm.FnMapDeleteElem, wantInner: true},
		{entry: "TaskStorageOp", kind: ebpf.TracePoint, core: true, wantMap: "TaskData", wantType: ebpf.TaskStorage, wantKey: 4, wantVal: 8, wantFlags: bpfFlagNoPrealloc, wantHelper: asm.FnTaskStorageGet},
	}

	for _, tc := range tests {
		t.Run(tc.entry, func(t *testing.T) {
			opts := &Options{License: "GPL", Section: tc.section, EnableBTF: true, EnableCORE: tc.core}
			obj, err := testCompileObject("testdata/maps.go", tc.entry, tc.kind, opts)
			if err != nil {
				t.Fatalf("CompileObject(%s): %v", tc.entry, err)
			}
			spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(obj))
			if err != nil {
				t.Fatalf("LoadCollectionSpecFromReader(%s): %v", tc.entry, err)
			}
			if tc.wantMap != "" {
				m := spec.Maps[tc.wantMap]
				if m == nil {
					t.Fatalf("missing map %q in compiled ELF (got %v)", tc.wantMap, spec.Maps)
				}
				if m.Type != tc.wantType || m.KeySize != tc.wantKey || m.ValueSize != tc.wantVal || m.Flags != tc.wantFlags {
					t.Fatalf("map %q = {Type:%v Key:%d Val:%d Flags:%#x}, want {Type:%v Key:%d Val:%d Flags:%#x}",
						tc.wantMap, m.Type, m.KeySize, m.ValueSize, m.Flags, tc.wantType, tc.wantKey, tc.wantVal, tc.wantFlags)
				}
				if tc.wantInner && m.InnerMap == nil {
					t.Fatalf("map-in-map %q missing reconstructed InnerMap template in ELF", tc.wantMap)
				}
			}
			prog := spec.Programs[tc.entry]
			if prog == nil {
				t.Fatalf("missing program %q in compiled ELF", tc.entry)
			}
			foundHelper := false
			for _, ins := range prog.Instructions {
				if ins.IsBuiltinCall() && asm.BuiltinFunc(ins.Constant) == tc.wantHelper {
					foundHelper = true
					break
				}
			}
			if !foundHelper {
				t.Fatalf("program %q did not emit expected helper %v", tc.entry, tc.wantHelper)
			}
		})
	}
}

func TestCompileMapRejectsInvalidOperationContracts(t *testing.T) {
	tests := []struct {
		entry   string
		kind    ebpf.ProgramType
		section string
		want    string
	}{
		{entry: "HashDeleteTransitiveInvalidates", kind: ebpf.XDP, want: "not checked against nil"},
		{entry: "LPMTrieBadKeyOp", kind: ebpf.XDP, want: "ParsePrefix"},
		{entry: "XDPDevMapBadFallback", kind: ebpf.XDP, want: "Aborted, Drop, Pass, or Tx"},
		{entry: "DevMapWrongContext", kind: ebpf.TracePoint, want: "XDP entry contract"},
		{entry: "RingBlocking", kind: ebpf.XDP, want: "blocking"},
		{entry: "QueueBlockingSend", kind: ebpf.XDP, want: "blocking"},
		{entry: "QueueBlockingReceive", kind: ebpf.XDP, want: "may block"},
		{entry: "RingCross", kind: ebpf.XDP, want: "single send"},
		{entry: "SockMapRedirectSKBOp", kind: ebpf.SchedCLS, section: "tc", want: "TC entry must be func(*ruraq.TC) ruraq.Verdict"},
		{entry: "ArrayOfHashMapsUnchecked", kind: ebpf.XDP, want: "non-nil handle"},
		{entry: "NestedHashUpdateRejected", kind: ebpf.XDP, want: "map-of-maps outer"},
		{entry: "NestedHashDeleteRejected", kind: ebpf.XDP, want: "map-of-maps outer"},
		{entry: "NestedHashHandleEscapeRejected", kind: ebpf.XDP, want: "called functions may return one supported"},
		{entry: "TaskStorageUntrusted", kind: ebpf.TracePoint, want: "trusted, non-nil"},
		{entry: "TaskStorageCapacityRejected", kind: ebpf.TracePoint, want: "max_entries == 0"},
		{entry: "TaskStorageMissingMakeRejected", kind: ebpf.TracePoint, want: "initialized with make"},
	}
	for _, tc := range tests {
		t.Run(tc.entry, func(t *testing.T) {
			opts := &Options{License: "GPL", Section: tc.section, EnableBTF: true, EnableCORE: true}
			obj, err := testCompileObject("testdata/maps.go", tc.entry, tc.kind, opts)
			if err == nil || obj != nil || !strings.Contains(err.Error(), tc.want) {
				t.Fatalf("CompileObject(%s) = (%d bytes, %v), want error containing %q", tc.entry, len(obj), err, tc.want)
			}
		})
	}
}

func TestAggregateMapUpdateKeepsHelperArgumentsLive(t *testing.T) {
	obj, err := testCompileObject("testdata/maps.go", "AggregateMapOp", ebpf.XDP, &Options{License: "GPL", EnableBTF: true})
	if err != nil {
		t.Fatal(err)
	}
	spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(obj))
	if err != nil {
		t.Fatal(err)
	}
	program := spec.Programs["AggregateMapOp"]
	if program == nil {
		t.Fatal("missing AggregateMapOp")
	}
	active := false
	r2Setup := 0
	for _, ins := range program.Instructions {
		if ins.IsLoadFromMap() && ins.Reference() == "AggMap" {
			active = true
			continue
		}
		if active && ins.IsBuiltinCall() && asm.BuiltinFunc(ins.Constant) == asm.FnMapUpdateElem {
			if r2Setup != 2 {
				t.Fatalf("map update reached helper after %d key-pointer setup instructions, want 2", r2Setup)
			}
			return
		}
		class := ins.OpCode.Class()
		writesDst := class == asm.ALUClass || class == asm.ALU64Class || class == asm.LdXClass
		if active && writesDst {
			if ins.Dst == asm.R1 {
				t.Fatalf("instruction %q clobbers map-update map register before helper call", ins)
			}
			if ins.Dst == asm.R2 {
				r2Setup++
				switch r2Setup {
				case 1:
					if ins.Src != asm.R10 {
						t.Fatalf("first R2 setup instruction %q does not copy the frame pointer", ins)
					}
				case 2:
					if ins.Src != asm.R0 {
						t.Fatalf("second R2 setup instruction %q is not an immediate add", ins)
					}
				default:
					t.Fatalf("instruction %q clobbers map-update key register before helper call", ins)
				}
			}
		}
	}
	t.Fatal("AggregateMapOp did not emit bpf_map_update_elem for AggMap")
}

func TestMapsNativeOperations(t *testing.T) {
	for _, entry := range []string{"NativeMapCount", "NativeMapArray", "NativeMapPerCPU", "NativeMapShared"} {
		t.Run(entry, func(t *testing.T) {
			spec, err := testCompileCollection("testdata/maps.go", entry, ebpf.TracePoint)
			if err != nil {
				t.Fatal(err)
			}
			var atomic, lookups int
			for _, ins := range spec.Programs[entry].Instructions {
				if ins.OpCode == asm.StoreXAdd(asm.R0, asm.R1, asm.DWord).OpCode {
					atomic++
				}
				if ins.IsBuiltinCall() && ins.Constant == int64(asm.FnMapLookupElem) {
					lookups++
				}
			}
			if (entry == "NativeMapPerCPU" && atomic != 0) || (entry != "NativeMapPerCPU" && atomic != 1) || lookups < 2 {
				t.Fatalf("atomics=%d lookups=%d", atomic, lookups)
			}
		})
	}
}

func TestMapsRingSelect(t *testing.T) {
	for _, name := range []string{"NativeRingEmit", "NativeRingShared"} {
		t.Run(name, func(t *testing.T) {
			spec, err := testCompileCollection("testdata/maps.go", name, ebpf.TracePoint)
			if err != nil {
				t.Fatal(err)
			}
			if len(spec.Maps) != 1 || spec.Maps["nativeDrops"] == nil || spec.Maps["nativeDrops"].MaxEntries != 4096 {
				t.Fatalf("maps = %v", spec.Maps)
			}
			var reserve, submit int
			for _, ins := range spec.Programs[name].Instructions {
				if ins.IsBuiltinCall() {
					switch asm.BuiltinFunc(ins.Constant) {
					case asm.FnRingbufReserve:
						reserve++
					case asm.FnRingbufSubmit:
						submit++
					}
				}
			}
			if reserve != 1 || submit != 1 {
				t.Fatalf("reserve=%d submit=%d", reserve, submit)
			}
		})
	}
}

func TestMapsInspectPacket(t *testing.T) {
	spec, err := testCompileCollection("testdata/maps.go", "NativeInspectPacketEntry", ebpf.XDP)
	if err != nil {
		t.Fatal(err)
	}
	if len(spec.Maps) != 2 {
		t.Fatalf("unexpected map set %v", spec.Maps)
	}
}

func TestMapsResourceRejections(t *testing.T) {
	cases := []struct{ entry, want string }{
		{"NativeMapRejectDynamic", "positive constant"},
		{"NativeMapRejectZero", "positive constant"},
		{"NativeMapRejectMissing", "positive constant"},
		{"NativeMapRejectInvalidRing", "positive constant"},
		{"NativeMapRejectReassign", "reassign"},
		{"NativeMapRejectLength", "unsupported"},
		{"NativeMapRejectRange", "range over"},
		{"NativeMapRejectDistinctPhi", "distinct identities"},
		{"NativeMapRejectMixedPhi", "distinct identities"},
	}
	for _, tc := range cases {
		t.Run(tc.entry, func(t *testing.T) {
			_, err := testCompileCollection("testdata/maps.go", tc.entry, ebpf.TracePoint)
			if err == nil || !strings.Contains(err.Error(), tc.want) {
				t.Fatalf("compile error = %v, want substring %q", err, tc.want)
			}
		})
	}
}

func TestMapDirectiveGrammarAndAntiAbuse(t *testing.T) {
	archive, err := txtar.ParseFile("loader/testdata/map_directives.txtar")
	if err != nil {
		t.Fatal(err)
	}
	files := make(map[string]string, len(archive.Files))
	for _, f := range archive.Files {
		files[f.Name] = strings.TrimSpace(string(f.Data)) + "\n"
	}

	valid := []struct {
		name     string
		mapName  string
		wantType ebpf.MapType
		wantMax  uint32
	}{
		{"lru_map", "m", ebpf.LRUHash, 32},
		{"percpu_map", "m", ebpf.PerCPUHash, 16},
		{"lru_percpu_map", "m", ebpf.LRUCPUHash, 64},
		{"percpu_array", "a", ebpf.PerCPUArray, 8},
		{"bloom_set", "seen", ebpf.BloomFilter, 32},
		{"queue_chan", "q", ebpf.Queue, 8},
		{"perf_chan", "ev", ebpf.PerfEventArray, 16},
	}
	for _, tc := range valid {
		t.Run("valid/"+tc.name, func(t *testing.T) {
			src, ok := files["valid/"+tc.name+".go"]
			if !ok {
				t.Fatalf("missing valid/%s.go in testdata/map_directives.txt", tc.name)
			}
			dir := writeTempRuraqModule(t, map[string]string{"entry.go": src})
			obj, err := testCompileObject(filepath.Join(dir, "entry.go"), "Entry", ebpf.XDP, &Options{License: "GPL"})
			if err != nil {
				t.Fatalf("compile %s: %v", tc.name, err)
			}
			spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(obj))
			if err != nil {
				t.Fatalf("load spec: %v", err)
			}
			ms := spec.Maps[tc.mapName]
			if ms == nil || ms.Type != tc.wantType || ms.MaxEntries != tc.wantMax {
				t.Fatalf("map %q = %+v, want type=%v max=%d", tc.mapName, ms, tc.wantType, tc.wantMax)
			}
		})
	}

	invalid := []struct {
		name string
		want string
	}{
		{"semantic_lpm", "unknown or unsupported option"},
		{"bloom_non_empty_val", "map[V]struct{}"},
		{"redundant_hash", "unknown or unsupported option"},
		{"redundant_array", "unknown or unsupported option"},
		{"dup_lru", "duplicate option"},
		{"lru_on_array", "only percpu is supported on array"},
		{"percpu_on_ringbuf", "not supported on channels"},
		{"lru_on_taskstorage", "not supported on task storage"},
		{"max_rejected", "max=<N> is not supported"},
		{"max_conflict_array", "max=<N> is not supported"},
		{"on_func", "single package-level var"},
		{"on_var_block_header", "single package-level var"},
	}
	for _, tc := range invalid {
		t.Run("invalid/"+tc.name, func(t *testing.T) {
			src, ok := files["invalid/"+tc.name+".go"]
			if !ok {
				t.Fatalf("missing invalid/%s.go in testdata/map_directives.txt", tc.name)
			}
			dir := writeTempRuraqModule(t, map[string]string{"entry.go": src})
			_, err := testCompileObject(filepath.Join(dir, "entry.go"), "Entry", ebpf.XDP, &Options{License: "GPL"})
			if err == nil || !strings.Contains(err.Error(), tc.want) {
				t.Fatalf("compile %s error = %v, want substring %q", tc.name, err, tc.want)
			}
		})
	}
}

func TestMapDirectivePinning(t *testing.T) {
	archive, err := txtar.ParseFile(filepath.Join("loader", "testdata", "map_directives.txtar"))
	if err != nil {
		t.Fatal(err)
	}
	files := make(map[string]string, len(archive.Files))
	for _, f := range archive.Files {
		files[f.Name] = strings.TrimSpace(string(f.Data)) + "\n"
	}

	t.Run("valid_combinations", func(t *testing.T) {
		src, ok := files["valid/pin_combinations.go"]
		if !ok {
			t.Fatal("missing valid/pin_combinations.go in loader/testdata/map_directives.txtar")
		}
		dir := writeTempRuraqModule(t, map[string]string{"entry.go": src})
		objBytes, err := testCompileObject(filepath.Join(dir, "entry.go"), "Entry", ebpf.XDP, &Options{License: "GPL"})
		if err != nil {
			t.Fatalf("compile pinned maps: %v", err)
		}
		spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(objBytes))
		if err != nil {
			t.Fatalf("LoadCollectionSpecFromReader: %v", err)
		}
		cases := []struct {
			name    string
			wantTyp ebpf.MapType
			wantPin ebpf.PinType
		}{
			{"pinnedHash", ebpf.Hash, ebpf.PinByName},
			{"plainHash", ebpf.Hash, ebpf.PinNone},
			{"pinnedLRU", ebpf.LRUHash, ebpf.PinByName},
			{"pinFirstLRU", ebpf.LRUHash, ebpf.PinByName},
			{"pinnedPerCPU", ebpf.PerCPUArray, ebpf.PinByName},
			{"pinnedRing", ebpf.RingBuf, ebpf.PinByName},
		}
		for _, tc := range cases {
			ms := spec.Maps[tc.name]
			if ms == nil {
				t.Fatalf("missing map %q in decoded spec", tc.name)
			}
			if ms.Type != tc.wantTyp {
				t.Errorf("map %q type = %v, want %v", tc.name, ms.Type, tc.wantTyp)
			}
			if ms.Pinning != tc.wantPin {
				t.Errorf("map %q pinning = %v, want %v", tc.name, ms.Pinning, tc.wantPin)
			}
		}
		isolated := isa.IsolateSingleProgramSpec(spec, "Entry")
		for _, tc := range cases {
			if got := isolated.Maps[tc.name].Pinning; got != ebpf.PinNone {
				t.Errorf("isolated map %q pinning = %v, want PinNone", tc.name, got)
			}
		}
	})

	invalid := []struct {
		name string
		file string
		want string
	}{
		{name: "duplicate_pin_spaced", file: "invalid/dup_pin_spaced.go", want: `duplicate option "pin"`},
		{name: "duplicate_pin_compact", file: "invalid/dup_pin_compact.go", want: `duplicate option "pin"`},
		{name: "missing_comma", file: "invalid/missing_comma_pin.go", want: "comma-separated option list"},
		{name: "pin_on_scalar_var", file: "invalid/pin_on_scalar.go", want: "ruraq:map is only valid on"},
		{name: "pin_on_initialized_array", file: "invalid/pin_on_init_array.go", want: "initialized array"},
	}
	for _, tc := range invalid {
		t.Run("invalid/"+tc.name, func(t *testing.T) {
			src, ok := files[tc.file]
			if !ok {
				t.Fatalf("missing %s in loader/testdata/map_directives.txtar", tc.file)
			}
			dir := writeTempRuraqModule(t, map[string]string{"entry.go": src})
			_, err := testCompileObject(filepath.Join(dir, "entry.go"), "Entry", ebpf.XDP, &Options{License: "GPL"})
			if err == nil || !strings.Contains(err.Error(), tc.want) {
				t.Fatalf("compile %s error = %v, want substring %q", tc.name, err, tc.want)
			}
		})
	}
}

func TestNativePointerMapValue(t *testing.T) {
	if _, err := testCompileObject("testdata/maps.go", "NativePointerMapInPlace", ebpf.XDP, &Options{License: "GPL"}); err != nil {
		t.Fatalf("NativePointerMapInPlace compile error: %v", err)
	}
	if _, err := testCompileObject("testdata/maps.go", "NativePointerMapNilStoreRejected", ebpf.XDP, &Options{License: "GPL"}); err == nil || !strings.Contains(err.Error(), "nil") {
		t.Fatalf("NativePointerMapNilStoreRejected error = %v, want nil rejection", err)
	}
	if _, err := testCompileObject("testdata/maps.go", "NativePointerMapCrossMapStoreRejected", ebpf.XDP, &Options{License: "GPL"}); err == nil || !strings.Contains(err.Error(), "local value address") {
		t.Fatalf("NativePointerMapCrossMapStoreRejected error = %v, want cross-map pointer rejection", err)
	}
}

func TestNativeStackLPMBloomAndCallers(t *testing.T) {
	if _, err := testCompileObject("testdata/maps.go", "StackBadIndex", ebpf.XDP, &Options{License: "GPL"}); err == nil {
		t.Fatal("StackBadIndex unexpectedly compiled")
	}
	if _, err := testCompileObject("testdata/maps.go", "LPMDirectLookupRejected", ebpf.XDP, &Options{License: "GPL"}); err == nil {
		t.Fatal("LPMDirectLookupRejected unexpectedly compiled")
	}
	if _, err := testCompileObject("testdata/maps.go", "BloomDeleteRejected", ebpf.XDP, &Options{License: "GPL"}); err == nil {
		t.Fatal("BloomDeleteRejected unexpectedly compiled")
	}
	if _, err := testCompileObject("testdata/maps.go", "CallersNonZeroSkipRejected", ebpf.TracePoint, &Options{License: "GPL"}); err == nil {
		t.Fatal("CallersNonZeroSkipRejected unexpectedly compiled")
	}
}

func TestKernelProjectionTaggedFields(t *testing.T) {
	pkg, fset := loadKernelProjectionFixture(t)
	if err := validateKernelProjectionDeclarations(pkg, fset, "ruraq.dev"); err != nil {
		t.Fatalf("validateKernelProjectionDeclarations: %v", err)
	}
	projection, err := kernelProjectionFromGoType(pkg.Scope().Lookup("TaggedKernelTask").Type(), "ruraq.dev", types.SizesFor("gc", "amd64"))
	if err != nil {
		t.Fatalf("kernelProjectionFromGoType: %v", err)
	}
	accessor, err := kernelProjectionFieldAccessor(projection, "real_parent.tgid")
	if err != nil || accessor != "0:1:0" {
		t.Fatalf("nested field accessor = %q, %v; want 0:1:0", accessor, err)
	}
	if _, err := btf.Sizeof(projection.Root); err != nil {
		t.Fatalf("size nested local BTF projection: %v", err)
	}
	if err := (coreRelocation{Accessor: accessor, Kind: unix.BPF_CORE_FIELD_EXISTS, TargetType: projection.Root}).ValidateAccessor(); err != nil {
		t.Fatalf("validate nested FieldExists accessor: %v", err)
	}
}

func TestKernelProjectionRejectsMalformedDeclarations(t *testing.T) {
	for _, test := range []struct {
		name     string
		fixture  string
		fieldTag string
		want     string
	}{
		{name: "missing tag", fixture: "missing_tag.go", want: "missing its btf tag"},
		{name: "bad path", fixture: "bad_path.go", want: "invalid btf path"},
		{name: "unsupported type", fixture: "unsupported_type.go", want: "unsupported Go type"},
	} {
		t.Run(test.name, func(t *testing.T) {
			pkg, fset := loadKernelProjectionArchiveFixture(t, test.fixture)
			if err := validateKernelProjectionDeclarations(pkg, fset, "ruraq.dev"); err == nil || !strings.Contains(err.Error(), test.want) {
				t.Fatalf("validate projection error = %v, want substring %q", err, test.want)
			}
		})
	}
}

func TestKernelProjectionValidatesNestedReferenceFields(t *testing.T) {
	pkg, _ := loadKernelProjectionFixture(t)
	projection, err := kernelProjectionFromGoType(pkg.Scope().Lookup("TaggedKernelTask").Type(), "ruraq.dev", types.SizesFor("gc", "amd64"))
	if err != nil {
		t.Fatal(err)
	}
	accessor, err := kernelProjectionFieldAccessor(projection, "real_parent.tgid")
	if err != nil {
		t.Fatal(err)
	}
	for _, test := range []struct {
		name    string
		parent  btf.Type
		wantErr string
	}{
		{
			name: "matching nested field",
			parent: &btf.Struct{Name: "task_parent", Size: 4, Members: []btf.Member{{
				Name: "tgid", Type: &btf.Int{Name: "int", Size: 4, Encoding: btf.Signed},
			}}},
		},
		{
			name: "missing nested field",
			parent: &btf.Struct{Name: "task_parent", Size: 4, Members: []btf.Member{{
				Name: "pid", Type: &btf.Int{Name: "int", Size: 4, Encoding: btf.Signed},
			}}},
			wantErr: "reference BTF has no field",
		},
		{
			name: "incompatible nested field",
			parent: &btf.Struct{Name: "task_parent", Size: 8, Members: []btf.Member{{
				Name: "tgid", Type: &btf.Int{Name: "long", Size: 8, Encoding: btf.Signed},
			}}},
			wantErr: "incompatible width",
		},
	} {
		t.Run(test.name, func(t *testing.T) {
			root := &btf.Struct{Name: "task_struct", Size: 8, Members: []btf.Member{{
				Name: "real_parent", Type: &btf.Pointer{Target: test.parent},
			}}}
			reference := entryABIReference(t, root)
			err := validateKernelProjectionTypes([]coreRelocation{{
				TargetType: projection.Root, Accessor: accessor, Kind: coreFieldByteOffset, ValidateTarget: true,
			}}, reference)
			if test.wantErr == "" {
				if err != nil {
					t.Fatalf("validate nested reference field: %v", err)
				}
				return
			}
			if err == nil || !strings.Contains(err.Error(), test.wantErr) {
				t.Fatalf("validate nested reference field = %v, want %q", err, test.wantErr)
			}
		})
	}
}

func TestKernelProjectionReadsNestedBTFFields(t *testing.T) {
	parent := &btf.Struct{Name: "task_parent", Size: 4, Members: []btf.Member{{
		Name: "tgid", Type: &btf.Int{Name: "int", Size: 4, Encoding: btf.Signed},
	}}}
	task := &btf.Struct{Name: "task_struct", Size: 16, Members: []btf.Member{
		{Name: "real_parent", Type: &btf.Pointer{Target: parent}},
		{Name: "tgid", Offset: 64, Type: &btf.Int{Name: "int", Size: 4, Encoding: btf.Signed}},
	}}
	socketCommon := &btf.Struct{Name: "sock_common", Size: 4, Members: []btf.Member{{
		Name: "skc_daddr", Type: &btf.Int{Name: "__be32", Size: 4, Encoding: btf.Unsigned},
	}}}
	socket := &btf.Struct{Name: "sock", Size: 4, Members: []btf.Member{{
		Name: "__sk_common", Type: socketCommon,
	}}}
	union := &btf.Union{Size: 4, Members: []btf.Member{{
		Name: "tgid", Type: &btf.Int{Name: "int", Size: 4, Encoding: btf.Signed},
	}}}
	unionTask := &btf.Struct{Name: "task_struct", Size: 4, Members: []btf.Member{{
		Type: union,
	}}}
	for _, test := range []struct {
		entry   string
		section string
		root    *btf.Struct
		name    string
	}{
		{entry: "KernelProjectionPointerRead", section: "fentry/wake_task", root: task, name: "wake_task"},
		{entry: "KernelProjectionInlineRead", section: "fentry/wake_sock", root: socket, name: "wake_sock"},
		{entry: "KernelProjectionUnionRead", section: "fentry/wake_union", root: unionTask, name: "wake_union"},
	} {
		t.Run(test.entry, func(t *testing.T) {
			reference := kernelProjectionEntryReference(t, test.name, test.root)
			object, err := testCompileObject("testdata/objects.go", test.entry, ebpf.Tracing, &Options{
				License: "GPL", Section: test.section, EnableBTF: true, EnableCORE: true, KernelBTF: reference,
			})
			if err != nil {
				t.Fatalf("CompileObject(%s): %v", test.entry, err)
			}
			file, err := elf.NewFile(bytes.NewReader(object))
			if err != nil {
				t.Fatalf("parse object: %v", err)
			}
			defer file.Close()
			section := file.Section(".BTF.ext")
			if section == nil {
				t.Fatal("object has no .BTF.ext section")
			}
			data, err := section.Data()
			if err != nil {
				t.Fatalf("read .BTF.ext: %v", err)
			}
			if !hasCoreRelocationKind(data, unix.BPF_CORE_FIELD_BYTE_OFFSET) {
				t.Fatal(".BTF.ext has no BPF_CORE_FIELD_BYTE_OFFSET relocation")
			}
		})
	}
}

func kernelProjectionEntryReference(t *testing.T, name string, root *btf.Struct) *btf.Spec {
	t.Helper()
	return entryABIReference(t, &btf.Func{
		Name: name, Linkage: btf.GlobalFunc,
		Type: &btf.FuncProto{
			Params: []btf.FuncParam{{Name: "value", Type: &btf.Pointer{Target: root}}},
			Return: &btf.Void{},
		},
	})
}

func TestKernelProjectionByValueIsRejected(t *testing.T) {
	_, err := testCompileFile("testdata/objects.go", "KernelProjectionByValueEntry", ebpf.TracePoint)
	if err == nil || !strings.Contains(err.Error(), "KernelType projection parameter") {
		t.Fatalf("compile KernelType projection passed by value error = %v, want pointer requirement", err)
	}
}

func loadKernelProjectionFixture(t *testing.T) (*types.Package, *token.FileSet) {
	t.Helper()
	loaded, err := newCompiler().loadPackage(filepath.Join("testdata", "objects.go"), nil)
	if err != nil {
		t.Fatalf("load testdata/objects.go: %v", err)
	}
	if loaded.Root == nil || loaded.Root.Types == nil || loaded.Root.Fset == nil {
		t.Fatal("testdata/objects.go package has incomplete type information")
	}
	return loaded.Root.Types, loaded.Root.Fset
}

func loadKernelProjectionArchiveFixture(t *testing.T, name string) (*types.Package, *token.FileSet) {
	t.Helper()
	data, err := os.ReadFile(filepath.Join("obj", "testdata", "kernel_projection_validation.txtar"))
	if err != nil {
		t.Fatalf("read kernel projection fixtures: %v", err)
	}
	archive := txtar.Parse(data)
	for _, fixture := range archive.Files {
		if filepath.Base(fixture.Name) != name {
			continue
		}
		fset := token.NewFileSet()
		file, err := parser.ParseFile(fset, fixture.Name, fixture.Data, parser.AllErrors)
		if err != nil {
			t.Fatalf("parse kernel projection fixture %s: %v", name, err)
		}
		pkg, err := new(types.Config).Check("ruraq.dev", fset, []*ast.File{file}, nil)
		if err != nil {
			t.Fatalf("type-check kernel projection fixture %s: %v", name, err)
		}
		return pkg, fset
	}
	t.Fatalf("kernel projection fixture %s is missing", name)
	return nil, nil
}

func TestKernelProjectionFieldExistsRelocation(t *testing.T) {
	object, err := testCompileObject("testdata/objects.go", "KernelProjectionFieldExists", ebpf.Syscall,
		&Options{License: "GPL", EnableCORE: true})
	if err != nil {
		t.Fatalf("CompileObject(KernelProjectionFieldExists): %v", err)
	}
	file, err := elf.NewFile(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("parse object: %v", err)
	}
	defer file.Close()
	section := file.Section(".BTF.ext")
	if section == nil {
		t.Fatal("object has no .BTF.ext section")
	}
	data, err := section.Data()
	if err != nil {
		t.Fatalf("read .BTF.ext: %v", err)
	}
	if !hasCoreRelocationKind(data, unix.BPF_CORE_FIELD_EXISTS) {
		t.Fatalf(".BTF.ext has no BPF_CORE_FIELD_EXISTS relocation (kind=%d)", unix.BPF_CORE_FIELD_EXISTS)
	}
}

func TestKernelProjectionTypeMatchesRelocation(t *testing.T) {
	object, err := testCompileObject("testdata/objects.go", "KernelProjectionTypeMatches", ebpf.Syscall,
		&Options{License: "GPL", EnableCORE: true})
	if err != nil {
		t.Fatalf("CompileObject(KernelProjectionTypeMatches): %v", err)
	}
	file, err := elf.NewFile(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("parse object: %v", err)
	}
	defer file.Close()
	section := file.Section(".BTF.ext")
	if section == nil {
		t.Fatal("object has no .BTF.ext section")
	}
	data, err := section.Data()
	if err != nil {
		t.Fatalf("read .BTF.ext: %v", err)
	}
	if !hasCoreRelocationKind(data, obj.CORETypeMatches) {
		t.Fatalf(".BTF.ext has no BPF_CORE_TYPE_MATCHES relocation (kind=%d)", obj.CORETypeMatches)
	}
}

func TestCompileStructOpsRegistration(t *testing.T) {
	integer := &btf.Int{Name: "int", Size: 4, Encoding: btf.Signed}
	for _, test := range []struct {
		name string
		arg  []btf.FuncParam
		want string
	}{
		{name: "callback"},
		{name: "incompatible callback", arg: []btf.FuncParam{{Name: "value", Type: integer}}, want: "requires 1 BTF arguments"},
	} {
		t.Run(test.name, func(t *testing.T) {
			ops := &btf.Struct{Name: "bpf_testmod_ops", Size: 24, Members: []btf.Member{{
				Name: "test_1", Offset: 128,
				Type: &btf.Pointer{Target: &btf.FuncProto{Return: integer, Params: test.arg}},
			}}}
			builder, err := btf.NewBuilder([]btf.Type{ops}, nil)
			if err != nil {
				t.Fatal(err)
			}
			reference, err := builder.Spec()
			if err != nil {
				t.Fatal(err)
			}
			object, err := testCompileObject("testdata/tracing.go", "StructOpsRegister", ebpf.StructOps,
				&Options{License: "GPL", KernelBTF: reference})
			if test.want != "" {
				if err == nil || !strings.Contains(err.Error(), test.want) {
					t.Fatalf("CompileObject error = %v, want %q", err, test.want)
				}
				return
			}
			if err != nil {
				t.Fatal(err)
			}
			spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
			if err != nil {
				t.Fatal(err)
			}
			program := spec.Programs["StructOpsRegister"]
			if _, err := spec.Types.AnyTypeByName(".maps"); !errors.Is(err, btf.ErrNotFound) {
				t.Fatalf("object with only global data and linked operations has unexpected .maps BTF: %v", err)
			}
			if program == nil || program.Type != ebpf.StructOps || program.AttachTo != "bpf_testmod_ops:test_1" {
				t.Fatalf("callback loader metadata = %+v", program)
			}
			operations := spec.Maps[structOpsMapName]
			if operations == nil || operations.Type != ebpf.StructOpsMap ||
				operations.Flags != unix.BPF_F_LINK || operations.ValueSize != 8 {
				t.Fatalf("linked operations map loader metadata = %+v", operations)
			}
			projection, ok := operations.Value.(*btf.Struct)
			if !ok || projection.Name != "bpf_testmod_ops" || len(projection.Members) != 1 ||
				projection.Members[0].Name != "test_1" || projection.Members[0].Offset != 0 {
				t.Fatalf("local operations projection = %+v", operations.Value)
			}
		})
	}
}

func TestCompileMultiMemberStructOpsTables(t *testing.T) {
	i32 := &btf.Int{Name: "int", Size: 4, Encoding: btf.Signed}
	ops := &btf.Struct{
		Name: "example_ops",
		Size: 16,
		Members: []btf.Member{
			{Name: "init", Offset: 0, Type: &btf.Pointer{Target: &btf.FuncProto{Return: i32}}},
			{Name: "finish", Offset: 64, Type: &btf.Pointer{Target: &btf.FuncProto{
				Return: i32,
				Params: []btf.FuncParam{{Name: "val", Type: i32}},
			}}},
		},
	}
	builder, err := btf.NewBuilder([]btf.Type{ops}, nil)
	if err != nil {
		t.Fatal(err)
	}
	refBTF, err := builder.Spec()
	if err != nil {
		t.Fatal(err)
	}

	dir, ov := overlaySinglePackageCase(t, "structops", map[string]string{
		"ops.go": readTestdataCase(t, "packages", "structops/ops.go"),
	})
	objs, err := CompilePackageELFs(dir, []string{"."}, "", &Options{License: "GPL", EnableBTF: true, KernelBTF: refBTF, Overlay: ov})
	if err != nil {
		t.Fatalf("CompilePackageELFs: %v", err)
	}
	spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(objs[0].Object))
	if err != nil {
		t.Fatalf("LoadCollectionSpecFromReader: %v", err)
	}
	if spec.Maps["OpsA"] == nil || spec.Maps["OpsA"].Type != ebpf.StructOpsMap || spec.Maps["OpsA"].ValueSize != 16 {
		t.Fatalf("OpsA map = %+v, want StructOpsMap with ValueSize 16", spec.Maps["OpsA"])
	}
	if spec.Programs["Ingress"] == nil || spec.Programs["Ingress"].Type != ebpf.XDP {
		t.Fatalf("mixed XDP program Ingress missing: %+v", spec.Programs["Ingress"])
	}

	// Partial selection via -entry and -split must be rejected for multi-member table OpsA.
	if _, err := CompilePackageELFs(dir, []string{"."}, "InitA", &Options{License: "GPL", EnableBTF: true, KernelBTF: refBTF, Overlay: ov}); err == nil || !strings.Contains(err.Error(), "cannot be partially selected") {
		t.Fatalf("partial -entry = %v, want partial selection error", err)
	}
	if _, err := newCompiler().CompilePackages(dir, []string{"."}, "", true, &Options{License: "GPL", EnableBTF: true, KernelBTF: refBTF, Overlay: ov}); err == nil || !strings.Contains(err.Error(), "cannot be split") {
		t.Fatalf("split multi-member table = %v, want split rejection error", err)
	}
}

func TestCompileMethodExpressions(t *testing.T) {
	for _, entry := range []string{"MethodExpressionValueReceiver", "MethodExpressionPointerReceiver"} {
		t.Run(entry, func(t *testing.T) {
			program, err := testCompileFile("testdata/calls.go", entry, ebpf.XDP)
			if err != nil {
				t.Fatalf("compile method expression: %v", err)
			}
			if program == nil || program.Type != ebpf.XDP || len(program.Instructions) == 0 {
				t.Fatalf("program = %#v, want nonempty XDP program", program)
			}
			directCalls := 0
			for index := range program.Instructions {
				instruction := &program.Instructions[index]
				if instruction.IsFunctionCall() {
					directCalls++
				}
				if instruction.OpCode.JumpOp() == asm.Call && !instruction.IsFunctionCall() &&
					!instruction.IsKfuncCall() && !instruction.IsBuiltinCall() {
					t.Fatalf("instruction %d uses an unsupported indirect BPF call: %s", index, instruction)
				}
			}
			if directCalls == 0 {
				t.Fatal("method expression lowering emitted no direct BPF subprogram call")
			}

			object, err := testCompileObject("testdata/calls.go", entry, ebpf.XDP, &Options{License: "GPL", EnableBTF: true})
			if err != nil {
				t.Fatalf("CompileObject() error = %v", err)
			}
			collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
			if err != nil {
				t.Fatalf("parse compiled object: %v", err)
			}
			objectProgram := collection.Programs[entry]
			if objectProgram == nil || len(objectProgram.Instructions) == 0 {
				t.Fatalf("object program = %#v, want nonempty entry %q", objectProgram, entry)
			}
			if _, err := collection.Types.AnyTypeByName("ruraq_func_0"); err != nil {
				t.Fatalf("object has no BTF entry function: %v", err)
			}
		})
	}
}

func TestBuildModuleIRKeepsFallbackForOutOfModuleCallbacks(t *testing.T) {
	for _, entry := range []string{"EscapeNoEscapeEntry", "LargeLocalScratchpadGlobalEscape"} {
		t.Run(entry, func(t *testing.T) {
			module := buildIRFixtureFrom(t, "testdata/memory.go", entry)
			if module == nil || module.Entry == nil {
				t.Fatal("BuildModuleIR returned no entry function")
			}
		})
	}
}

func TestFunctionValuePlanUsesFrontendFallbackForOutOfModuleCallback(t *testing.T) {
	callbackType := types.NewSignatureType(nil, nil, nil, types.NewTuple(), types.NewTuple(), false)
	consumerParameter := types.NewVar(token.NoPos, nil, "callback", callbackType)
	consumer := &FunctionIR{
		ID:        0,
		Name:      "consume",
		RelName:   "consume",
		Signature: types.NewSignatureType(nil, nil, nil, types.NewTuple(consumerParameter), types.NewTuple(), false),
		Params:    []ValueID{1},
	}
	parameter := &ValueIR{ID: 1, Kind: ValParam, Name: "callback", Type: callbackType, Function: consumer}
	consumer.Values = []*ValueIR{nil, parameter}

	caller := &FunctionIR{ID: 1, Name: "caller", RelName: "caller"}
	externalCallback := &ValueIR{
		ID:       1,
		Kind:     ValFunc,
		Name:     "packageCallback",
		Type:     callbackType,
		Function: caller,
		ExtFunc:  &ExternalFunc{Signature: callbackType},
	}
	caller.Values = []*ValueIR{nil, externalCallback}

	module := &ModuleIR{
		Entry:     caller,
		Functions: []*FunctionIR{consumer, caller},
		CallEdges: []*CallEdgeIR{{
			Caller:    caller,
			Callee:    consumer,
			Kind:      CallDirect,
			Arguments: []ValueID{externalCallback.ID},
		}},
	}
	plans, err := planFunctionValueParametersIR(module)
	if err != nil {
		t.Fatalf("planFunctionValueParametersIR: %v", err)
	}
	if len(plans) != 0 {
		t.Fatalf("IR plans = %d, want no plan for an out-of-module callback", len(plans))
	}
}

func TestFunctionValuePlanIgnoresCallbacksFromUnreachableEntries(t *testing.T) {
	callbackType := types.NewSignatureType(nil, nil, nil, types.NewTuple(), types.NewTuple(), false)
	parameterObject := types.NewVar(token.NoPos, nil, "callback", callbackType)
	consumer := &FunctionIR{
		ID:        1,
		Name:      "consume",
		RelName:   "consume",
		Signature: types.NewSignatureType(nil, nil, nil, types.NewTuple(parameterObject), types.NewTuple(), false),
		Params:    []ValueID{1},
	}
	parameter := &ValueIR{ID: 1, Kind: ValParam, Name: "callback", Type: callbackType, Function: consumer}
	callbackCall := &InstructionIR{Operation: IROpCall, Call: &CallCommonIR{Value: parameter.ID}}
	parameter.Users = []*InstructionIR{callbackCall}
	consumer.Values = []*ValueIR{nil, parameter}

	entry := &FunctionIR{ID: 0, Name: "entry", RelName: "entry"}
	unrelatedEntry := &FunctionIR{ID: 2, Name: "other", RelName: "other"}
	callbackA := &FunctionIR{ID: 3, Name: "callbackA", RelName: "callbackA", Signature: callbackType}
	callbackB := &FunctionIR{ID: 4, Name: "callbackB", RelName: "callbackB", Signature: callbackType}
	callbackAValue := &ValueIR{ID: 1, Kind: ValFunc, Name: callbackA.Name, Type: callbackType, Function: entry, Callee: callbackA}
	callbackBValue := &ValueIR{ID: 1, Kind: ValFunc, Name: callbackB.Name, Type: callbackType, Function: unrelatedEntry, Callee: callbackB}
	entry.Values = []*ValueIR{nil, callbackAValue}
	unrelatedEntry.Values = []*ValueIR{nil, callbackBValue}

	module := &ModuleIR{
		Entry:     entry,
		Functions: []*FunctionIR{entry, consumer, unrelatedEntry, callbackA, callbackB},
		CallEdges: []*CallEdgeIR{
			{Caller: entry, Callee: consumer, Kind: CallDirect, Arguments: []ValueID{callbackAValue.ID}},
			{Caller: unrelatedEntry, Callee: consumer, Kind: CallDirect, Arguments: []ValueID{callbackBValue.ID}},
		},
	}

	reachable := callbackPlanningReachableFunctions(module)
	if !reachable[callbackA] || reachable[unrelatedEntry] || reachable[callbackB] {
		t.Fatalf("callback reachability: entry target=%v unrelated caller=%v target=%v", reachable[callbackA], reachable[unrelatedEntry], reachable[callbackB])
	}
	plans, err := planFunctionValueParametersIR(module)
	if err != nil {
		t.Fatalf("planFunctionValueParametersIR: %v", err)
	}
	plan, ok := plans[parameter]
	if !ok || plan.Target != callbackA {
		t.Fatalf("callback plan = (%v, %v), want target %s", plan.Target, ok, callbackA.RelName)
	}
}

func TestCompileMethodExpressionDispatchesFiniteTargetSet(t *testing.T) {
	program, err := testCompileFile("testdata/calls.go", "MethodExpressionFiniteTargetSet", ebpf.XDP)
	if err != nil || program == nil || len(program.Instructions) == 0 {
		t.Fatalf("CompileFile() = (%v, %v), want finite method-expression dispatch", program, err)
	}
	directCalls := 0
	for _, instruction := range program.Instructions {
		if instruction.IsFunctionCall() {
			directCalls++
		}
	}
	if directCalls < 2 {
		t.Fatalf("finite method-expression dispatch emitted %d direct calls, want both targets", directCalls)
	}
}

func TestCompileMethodValueCaptureSemantics(t *testing.T) {
	for _, entry := range []string{"MethodValueSavedValueReceiver", "MethodValueSavedPointerReceiver"} {
		t.Run(entry, func(t *testing.T) {
			program, err := testCompileFile("testdata/calls.go", entry, ebpf.XDP)
			if err != nil {
				t.Fatalf("compile method value: %v", err)
			}
			if program == nil || program.Type != ebpf.XDP || len(program.Instructions) == 0 {
				t.Fatalf("program = %#v, want nonempty XDP program", program)
			}
			directCalls := 0
			for index := range program.Instructions {
				instruction := &program.Instructions[index]
				if instruction.IsFunctionCall() {
					directCalls++
				}
				if instruction.OpCode.JumpOp() == asm.Call && !instruction.IsFunctionCall() &&
					!instruction.IsKfuncCall() && !instruction.IsBuiltinCall() {
					t.Fatalf("instruction %d uses an unsupported indirect BPF call: %s", index, instruction)
				}
			}
			if directCalls == 0 {
				t.Fatal("method value lowering emitted no direct BPF subprogram call")
			}
			object, err := testCompileObject("testdata/calls.go", entry, ebpf.XDP, &Options{License: "GPL", EnableBTF: true})
			if err != nil {
				t.Fatalf("CompileObject() error = %v", err)
			}
			collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
			if err != nil {
				t.Fatalf("parse compiled object: %v", err)
			}
			if objectProgram := collection.Programs[entry]; objectProgram == nil || len(objectProgram.Instructions) == 0 {
				t.Fatalf("object program = %#v, want nonempty entry %q", objectProgram, entry)
			}
			if _, err := collection.Types.AnyTypeByName("ruraq_func_0"); err != nil {
				t.Fatalf("object has no BTF entry function: %v", err)
			}
		})
	}
}

type methodExpressionReference uint32

func (number methodExpressionReference) Add(value uint32) methodExpressionReference {
	return number + methodExpressionReference(value)
}

func (number methodExpressionReference) Sub(value uint32) methodExpressionReference {
	return number - methodExpressionReference(value)
}

func (number *methodExpressionReference) Increment() uint32 {
	(*number)++
	return uint32(*number)
}

func TestMethodExpressionHostReference(t *testing.T) {
	add := methodExpressionReference.Add
	if got, want := uint32(add(7, 11)), uint32(18); got != want {
		t.Fatalf("value-receiver method expression = %d, want %d", got, want)
	}

	increment := (*methodExpressionReference).Increment
	number := methodExpressionReference(5)
	result := increment(&number) + uint32(number)
	if got, want := result, uint32(12); got != want {
		t.Fatalf("pointer-receiver method expression = %d, want %d", got, want)
	}

	operations := []func(methodExpressionReference, uint32) methodExpressionReference{
		methodExpressionReference.Add,
		methodExpressionReference.Sub,
	}
	for _, test := range []struct {
		name      string
		operation int
		want      uint32
	}{
		{name: "finite Add target", operation: 0, want: 25},
		{name: "finite Sub target", operation: 1, want: 15},
	} {
		t.Run(test.name, func(t *testing.T) {
			if got := uint32(operations[test.operation](20, 5)); got != test.want {
				t.Fatalf("native method-expression result = %d, want %d", got, test.want)
			}
		})
	}
}

func TestMethodValueCaptureHostReference(t *testing.T) {
	number := methodExpressionReference(7)
	add := number.Add
	number = 100
	if got, want := uint32(add(11)), uint32(18); got != want {
		t.Fatalf("saved value-receiver method value = %d, want %d", got, want)
	}

	number = 5
	increment := number.Increment
	if got, want := increment()+uint32(number), uint32(12); got != want {
		t.Fatalf("saved pointer-receiver method value = %d, want %d", got, want)
	}
}

func TestVariadicHostReferences(t *testing.T) {
	t.Run("empty non-nil spread preserves slice identity", func(t *testing.T) {
		values := make([]uint32, 0)
		got := variadicReferenceIsNil(values...)
		if got {
			t.Fatal("expanded non-nil empty slice became nil")
		}
	})
	t.Run("fixed prefix and expanded backing", func(t *testing.T) {
		values := []uint32{2, 3, 5}
		got := variadicReferenceWithPrefix(7, values...)
		if got != 30 {
			t.Fatalf("variadic result = %d, want 30", got)
		}
	})
	t.Run("argument expressions are evaluated left to right", func(t *testing.T) {
		var sequence uint32
		got := variadicReferenceWeighted(
			variadicReferenceNext(&sequence, 1),
			variadicReferenceNext(&sequence, 2),
			variadicReferenceNext(&sequence, 3),
		)
		if got != 14 || sequence != 123 {
			t.Fatalf("variadic result/order = %d/%d, want 14/123", got, sequence)
		}
	})
	t.Run("named scalar element type", func(t *testing.T) {
		got := variadicReferenceWordSum(variadicReferenceWord(4), variadicReferenceWord(6))
		if got != 10 {
			t.Fatalf("variadic named-element sum = %d, want 10", got)
		}
	})
}

type variadicReferenceWord uint32

func variadicReferenceIsNil(values ...uint32) bool { return values == nil }

func variadicReferenceWithPrefix(prefix uint32, values ...uint32) uint32 {
	for index, value := range values {
		prefix += uint32(index+1) * value
	}
	return prefix
}

func variadicReferenceNext(sequence *uint32, value uint32) uint32 {
	*sequence = *sequence*10 + value
	return value
}

func variadicReferenceWeighted(values ...uint32) uint32 {
	if len(values) != 3 {
		return 0
	}
	return values[0] + 2*values[1] + 3*values[2]
}

func variadicReferenceWordSum(values ...variadicReferenceWord) variadicReferenceWord {
	var sum variadicReferenceWord
	for _, value := range values {
		sum += value
	}
	return sum
}

func TestCompileStaticTypeAssertions(t *testing.T) {
	for _, entry := range []string{
		"TypeAssertKnownSuccess",
		"TypeAssertKnownFailureCommaOK",
		"TypeAssertClosedWorldPhi",
		"TypeSwitchClosedScalarSet",
		"TypeSwitchGroupedScalarCases",
	} {
		t.Run(entry, func(t *testing.T) {
			program, err := testCompileFile("testdata/calls.go", entry, ebpf.XDP)
			if err != nil {
				t.Fatal(err)
			}
			if program == nil || program.Type != ebpf.XDP || len(program.Instructions) == 0 {
				t.Fatalf("compiled program = %#v, want a non-empty XDP program", program)
			}
			object, err := testCompileObject("testdata/calls.go", entry, ebpf.XDP, &Options{License: "GPL", EnableBTF: true})
			if err != nil {
				t.Fatalf("CompileObject() error = %v", err)
			}
			collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
			if err != nil {
				t.Fatalf("parse compiled object: %v", err)
			}
			if objectProgram := collection.Programs[entry]; objectProgram == nil || len(objectProgram.Instructions) == 0 {
				t.Fatalf("object program = %#v, want non-empty program %q", objectProgram, entry)
			}
			typ, err := collection.Types.AnyTypeByName("ruraq_func_0")
			if err != nil {
				t.Fatalf("look up entry BTF function: %v", err)
			}
			if _, ok := typ.(*btf.Func); !ok {
				t.Fatalf("entry BTF type = %T, want *btf.Func", typ)
			}
		})
	}
	program, err := testCompileFile("testdata/calls.go", "TypeAssertClosedWorldMayPanicRejected", ebpf.XDP)
	if err == nil || program != nil || !strings.Contains(err.Error(), "type assertion may panic and requires Go panic/recovery semantics") {
		t.Fatalf("CompileFile() = (%v, %v), want source-located rejection for a possibly failing assertion", program, err)
	}
	if !strings.Contains(err.Error(), "calls.go:") {
		t.Fatalf("CompileFile() error = %q, want source position", err)
	}
}

func TestTypeSwitchGroupedScalarCasesHostReference(t *testing.T) {
	type scalar interface{} // The host oracle intentionally uses dynamic interface values.
	type first uint32
	type second uint32
	type fallback uint32
	tests := []struct {
		value scalar
		want  uint32
	}{
		{value: first(19), want: 10},
		{value: second(119), want: 10},
		{value: fallback(219), want: 20},
	}
	for _, test := range tests {
		var got uint32
		switch test.value.(type) {
		case first, second:
			got = 10
		default:
			got = 20
		}
		if got != test.want {
			t.Fatalf("host type-switch result for %T = %d, want %d", test.value, got, test.want)
		}
	}
}

type hostClosedFirstAdder uint32

func (value hostClosedFirstAdder) Add(delta uint32) uint32 {
	return uint32(value) + delta
}

type hostClosedSecondAdder uint32

func (value hostClosedSecondAdder) Add(delta uint32) uint32 {
	return uint32(value) + delta + 100
}

type hostInterfaceSnapshotNumber uint32

func (number hostInterfaceSnapshotNumber) Add(value uint32) uint32 {
	return uint32(number) + value
}

func TestStaticInterfaceCallAfterMutationHostReference(t *testing.T) {
	type adder interface {
		Add(uint32) uint32
	}
	for input := uint32(0); input <= 255; input++ {
		number := hostInterfaceSnapshotNumber(input)
		var value adder = number
		number += 3

		got := value.Add(uint32(number))
		want := input*2 + 3
		if got != want {
			t.Fatalf("interface receiver snapshot for input %d = %d, want %d", input, got, want)
		}
	}
}

func TestClosedInterfaceDispatchHostReference(t *testing.T) {
	type adder interface {
		Add(uint32) uint32
	}
	tests := []struct {
		condition uint8
		want      uint32
	}{
		{condition: 0, want: 4},
		{condition: 1, want: 105},
		{condition: 255, want: 105},
	}
	for _, test := range tests {
		var value adder
		if test.condition == 0 {
			value = hostClosedFirstAdder(1)
		} else {
			value = hostClosedSecondAdder(2)
		}
		got := value.Add(3)
		if got != test.want {
			t.Fatalf("host interface dispatch for condition %d = %d, want %d", test.condition, got, test.want)
		}
	}
}

func TestCompileObjectKeepsImportedSubprogramCalls(t *testing.T) {
	moduleRoot := materializeModule(t, "module_import_external")
	path := filepath.Join(moduleRoot, "app", "kernel", "entry.go")
	object, err := testCompileObject(path, "ImportedEntry", ebpf.TracePoint, &Options{
		License: "GPL",
	})
	if err != nil {
		t.Fatal(err)
	}
	collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatal(err)
	}
	program := collection.Programs["ImportedEntry"]
	if program == nil {
		t.Fatalf("program names = %v, want ImportedEntry", collection.Programs)
	}
	calls := localCallCount(program.Instructions)
	if calls != 6 {
		t.Fatalf("BPF subprogram calls = %d, want six", calls)
	}
	inMemory, err := testCompileFile(path, "ImportedEntry", ebpf.TracePoint)
	if err != nil {
		t.Fatal(err)
	}
	if got, want := localCallReferences(program.Instructions), localCallReferences(inMemory.Instructions); !reflect.DeepEqual(got, want) {
		t.Fatalf("round-trip subprogram references differ:\n got %v\nwant %v", got, want)
	}
}

func localCallReferences(instructions asm.Instructions) map[string]int {
	references := make(map[string]int)
	for _, instruction := range instructions {
		if instruction.OpCode.JumpOp() == asm.Call && instruction.Reference() != "" {
			references[instruction.Reference()]++
		}
	}
	return references
}

func TestCompileClosedFunctionValueCalls(t *testing.T) {
	for _, entry := range []string{"IndirectFunctionStaticValue", "IndirectFunctionClosedPhi"} {
		t.Run(entry, func(t *testing.T) {
			program, err := compileTestProgram(t, "testdata/calls.go", entry, ebpf.XDP)
			if err != nil {
				t.Fatalf("compile %s: %v", entry, err)
			}
			if program == nil || len(program.Instructions) == 0 {
				t.Fatalf("compiled program = %#v, want nonempty XDP program", program)
			}
			directCalls := 0
			for _, instruction := range program.Instructions {
				if instruction.IsFunctionCall() {
					directCalls++
				}
			}
			wantCalls := 1
			if entry == "IndirectFunctionClosedPhi" {
				wantCalls = 2
			}
			if directCalls != wantCalls {
				t.Fatalf("direct subprogram calls = %d, want %d", directCalls, wantCalls)
			}

			object, err := testCompileObject("testdata/calls.go", entry, ebpf.XDP, &Options{License: "GPL", EnableBTF: true})
			if err != nil {
				t.Fatalf("compile BTF-enabled ELF: %v", err)
			}
			collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
			if err != nil {
				t.Fatalf("parse ELF: %v", err)
			}
			objectProgram := collection.Programs[entry]
			if objectProgram == nil || len(objectProgram.Instructions) == 0 {
				t.Fatalf("ELF entry = %#v, want nonempty program %q", objectProgram, entry)
			}
		})
	}
}

func TestCompileClosedFunctionValueCallsRejectOpenTargetSet(t *testing.T) {
	program, err := compileTestProgram(t, "testdata/calls.go", "IndirectFunctionNilTarget", ebpf.XDP)
	if err == nil || program != nil || !strings.Contains(err.Error(), "call target is not statically resolvable") ||
		!strings.Contains(err.Error(), "calls.go:") {
		t.Fatalf("compile nil-containing function target set = (%v, %v), want source-located rejection", program, err)
	}
}

func TestClosedFunctionValueNativeReference(t *testing.T) {
	operations := []func(uint32) uint32{
		func(value uint32) uint32 { return value + 1 },
		func(value uint32) uint32 { return value * 3 },
	}
	for _, test := range []struct {
		name string
		mode uint32
		want uint32
	}{
		{name: "first Phi edge", mode: 0, want: 8},
		{name: "second Phi edge", mode: 1, want: 21},
	} {
		t.Run(test.name, func(t *testing.T) {
			operation := operations[0]
			if test.mode != 0 {
				operation = operations[1]
			}
			if got := operation(7); got != test.want {
				t.Fatalf("native function-value result = %d, want %d", got, test.want)
			}
		})
	}
}

func TestPersistentChannelSelectCompile(t *testing.T) {
	source := filepath.Join(materializeModule(t, "channel_api_package"), "app", "kernel", "entry.go")
	for _, entry := range []string{"PersistentChannelSend", "PersistentChannelReceive"} {
		t.Run(entry, func(t *testing.T) {
			collection, err := testCompileCollection(source, entry, ebpf.XDP)
			if err != nil {
				t.Fatalf("CompileCollection() error = %v", err)
			}
			program := collection.Programs[entry]
			if len(collection.Programs) != 1 || program == nil || len(program.Instructions) == 0 {
				t.Fatalf("compiled %d programs with selected program %#v, want one nonempty program", len(collection.Programs), program)
			}
			if len(collection.Maps) != 1 || collection.Maps["PersistentWork"] == nil || collection.Maps["PersistentWork"].Type != ebpf.Queue {
				t.Fatalf("collection maps = %v, want PersistentWork BPF_MAP_TYPE_QUEUE", mapsNames(collection.Maps))
			}
		})
	}
}

func TestPersistentChannelRejectsClose(t *testing.T) {
	collection, err := testCompileCollection("testdata/channels.go", "PersistentChannelCloseRejected", ebpf.XDP)
	if err == nil || collection != nil {
		t.Fatalf("CompileCollection() = (%v, %v), want a persistent channel close rejection", collection, err)
	}
	if !strings.Contains(err.Error(), "close is supported only") ||
		!strings.Contains(err.Error(), "channels.go:") {
		t.Fatalf("CompileCollection() error = %q, want a source-located close diagnostic", err)
	}
}

func TestPersistentChannelSelectRejectUnsupportedProgramType(t *testing.T) {
	collection, err := testCompileCollection("testdata/channels.go", "ChannelTracepointLockUnsupported", ebpf.TracePoint)
	if err == nil || collection != nil {
		t.Fatalf("CompileCollection() = (%v, %v), want a program-type rejection", collection, err)
	}
	if !strings.Contains(err.Error(), "cannot use BPF spin locks") ||
		!strings.Contains(err.Error(), "channels.go:") {
		t.Fatalf("CompileCollection() error = %q, want a source-located program-type diagnostic", err)
	}
}

func nativeRecoveredClosedChannelSend() (result uint32) {
	queue := make(chan uint32, 1)
	defer func() {
		result = 42
		_ = recover()
	}()
	close(queue)
	queue <- 7
	result = 99
	return result
}

func TestLocalChannelSendClosedRecoveryCompilation(t *testing.T) {
	want := nativeRecoveredClosedChannelSend()
	if want != 42 {
		t.Fatalf("native Go recovered result = %d, want 42", want)
	}
	collection, err := testCompileCollection("testdata/channels.go", "ChannelSendClosedRecovered", ebpf.XDP)
	if err != nil {
		t.Fatalf("CompileCollection() error = %v", err)
	}
	program := collection.Programs["ChannelSendClosedRecovered"]
	if program == nil || len(program.Instructions) == 0 {
		t.Fatalf("compiled entry = %#v, want nonempty program", program)
	}
}

func TestLocalChannelSendClosedWithoutRecoveryRejected(t *testing.T) {
	collection, err := testCompileCollection("testdata/channels.go", "ChannelSendClosedUnrecoveredRejected", ebpf.XDP)
	if err == nil || collection != nil || !strings.Contains(err.Error(), "send to a closed channel requires one statically proven recovery defer") {
		t.Fatalf("CompileCollection() = (%v, %v), want an explicit recovered-panic rejection", collection, err)
	}
	if !strings.Contains(err.Error(), "channels.go:") {
		t.Fatalf("compile error %q does not identify the source location", err)
	}
}

func TestCompileObjectBufferedChannelParameterUsesStaticIdentityBTF(t *testing.T) {
	object, err := testCompileObject("testdata/channels.go", "ChannelCallsiteIdentity", ebpf.XDP, &Options{
		License:   "GPL",
		EnableBTF: true,
	})
	if err != nil {
		t.Fatalf("CompileObject() error = %v", err)
	}
	collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("parse compiled object: %v", err)
	}
	typ, err := collection.Types.AnyTypeByName("ruraq_func_1")
	if err != nil {
		t.Fatalf("look up channel helper BTF function: %v", err)
	}
	function, ok := typ.(*btf.Func)
	if !ok {
		t.Fatalf("channel helper BTF type = %T, want *btf.Func", typ)
	}
	prototype, ok := function.Type.(*btf.FuncProto)
	if !ok || len(prototype.Params) != 2 {
		t.Fatalf("channel helper BTF prototype = %#v, want channel identity and scalar parameters", function.Type)
	}
	if prototype.Params[0].Name != "queue" {
		t.Fatalf("channel ABI parameter name = %q, want queue", prototype.Params[0].Name)
	}
	identity, ok := prototype.Params[0].Type.(*btf.Int)
	if !ok || identity.Size != 8 || identity.Encoding != btf.Unsigned {
		t.Fatalf("channel ABI parameter type = %#v, want an unsigned 64-bit static identity", prototype.Params[0].Type)
	}
}

func TestSemanticValidationAcceptsProvenLocalChannelSend(t *testing.T) {
	program, err := testCompileFile("testdata/calls.go", "ReachableChannelSend", ebpf.TracePoint)
	if err != nil {
		t.Fatalf("CompileFile() error = %v, want a proven ready local send to compile", err)
	}
	if len(program.Instructions) == 0 {
		t.Fatal("CompileFile() returned an empty program for a proven local send")
	}
}

func TestBufferedChannelCompilation(t *testing.T) {
	tests := []struct {
		entry       string
		programType ebpf.ProgramType
		channelMaps int
	}{
		{entry: "ChannelRoundTrip", programType: ebpf.XDP, channelMaps: 1},
		{entry: "ChannelSelectDefaultWhenFull", programType: ebpf.XDP, channelMaps: 1},
		{entry: "ChannelSelectDefaultWhenEmpty", programType: ebpf.XDP, channelMaps: 1},
		{entry: "ChannelLengthCapacity", programType: ebpf.XDP, channelMaps: 1},
		{entry: "ChannelAliasIdentity", programType: ebpf.XDP, channelMaps: 1},
		{entry: "ChannelLocalAliasIdentity", programType: ebpf.XDP, channelMaps: 1},
		{entry: "ChannelCallsiteIdentity", programType: ebpf.XDP, channelMaps: 1},
		{entry: "ChannelIndependentStorage", programType: ebpf.XDP, channelMaps: 2},
		{entry: "PersistentChannelFIFO", programType: ebpf.XDP, channelMaps: 1},
		{entry: "ChannelAggregateSnapshot", programType: ebpf.XDP, channelMaps: 1},
		{entry: "ChannelPaddedSnapshot", programType: ebpf.XDP, channelMaps: 1},
		{entry: "ChannelNestedArraySnapshot", programType: ebpf.XDP, channelMaps: 1},
		{entry: "ChannelNilSendEvaluatesOperand", programType: ebpf.XDP},
		{entry: "ChannelSendOperandEvaluationOrder", programType: ebpf.XDP, channelMaps: 1},
		{entry: "ChannelReceiveLHSSelected", programType: ebpf.XDP, channelMaps: 1},
		{entry: "ChannelReceiveLHSDefault", programType: ebpf.XDP, channelMaps: 1},
		{entry: "ChannelNilLengthCapacity", programType: ebpf.XDP},
		{entry: "ChannelMultipleSelectCases", programType: ebpf.XDP, channelMaps: 1},
		{entry: "ChannelConcurrentOperations", programType: ebpf.XDP, channelMaps: 1},
		{entry: "ChannelAsyncCallbackReceive", programType: ebpf.XDP, channelMaps: 1},
		{entry: "ChannelAsyncCallbackMultiSelect", programType: ebpf.XDP, channelMaps: 2},
		{entry: "ChannelTCBuffered", programType: ebpf.SchedCLS, channelMaps: 1},
	}
	for _, test := range tests {
		t.Run(test.entry, func(t *testing.T) {
			collection, err := testCompileCollection("testdata/channels.go", test.entry, test.programType)
			if err != nil {
				t.Fatalf("CompileCollection() error = %v", err)
			}
			program := collection.Programs[test.entry]
			if program == nil || len(program.Instructions) == 0 {
				t.Fatalf("compiled entry = %#v, want nonempty program", program)
			}

			channelMaps := 0
			for name, mapSpec := range collection.Maps {
				if !strings.HasPrefix(name, "obc_") {
					continue
				}
				channelMaps++
				if mapSpec.Flags&channelMapReadOnlyUser == 0 {
					t.Errorf("channel map %q is writable from userspace, want BPF_F_RDONLY", name)
				}
				if mapSpec.Type != ebpf.Array || mapSpec.KeySize != 4 || mapSpec.MaxEntries != 1 || mapSpec.ValueSize < channelSlotsOffset {
					t.Errorf("channel map %q has invalid layout: %#v", name, mapSpec)
				}
				value, ok := mapSpec.Value.(*btf.Struct)
				if !ok || len(value.Members) < 4 || value.Members[0].Name != "lock" {
					t.Errorf("channel map %q value BTF = %#v, want a struct beginning with bpf_res_spin_lock", name, mapSpec.Value)
				}
			}
			if channelMaps != test.channelMaps {
				t.Errorf("generated channel maps = %d, want %d", channelMaps, test.channelMaps)
			}
		})
	}
}

func TestLocalBufferedChannelCompilation(t *testing.T) {
	const localSource = "testdata/channels.go"
	const closeSource = "testdata/channels.go"
	tests := []struct {
		source string
		entry  string
	}{
		{source: localSource, entry: "LocalChannelRoundTrip"},
		{source: localSource, entry: "LocalChannelFIFO"},
		{source: localSource, entry: "LocalChannelDirectAggregate"},
		{source: closeSource, entry: "LocalChannelDirectCloseDrain"},
		{source: localSource, entry: "LocalChannelAliasIdentity"},
		{source: localSource, entry: "LocalChannelLengthCapacity"},
		{source: localSource, entry: "LocalChannelAggregateSnapshot"},
		{source: localSource, entry: "LocalChannelMultipleReady"},
		{source: closeSource, entry: "LocalChannelAliasCloseDrain"},
		{source: closeSource, entry: "LocalChannelRangeClosedValues"},
		{source: closeSource, entry: "LocalChannelRangeClosedEmpty"},
	}
	for _, test := range tests {
		t.Run(test.entry, func(t *testing.T) {
			collection, err := testCompileCollection(test.source, test.entry, ebpf.XDP)
			if err != nil {
				t.Fatalf("CompileCollection() error = %v", err)
			}
			program := collection.Programs[test.entry]
			if program == nil || len(program.Instructions) == 0 {
				t.Fatalf("compiled entry = %#v, want nonempty program", program)
			}
			for name := range collection.Maps {
				if strings.HasPrefix(name, "obc_") {
					t.Errorf("local channel generated persistent map %q", name)
				}
			}
		})
	}
}

func TestBufferedChannelCompilationRejectsUnsupportedSemantics(t *testing.T) {
	tests := []struct {
		entry       string
		programType ebpf.ProgramType
		want        string
	}{
		{entry: "ChannelBlockingSend", programType: ebpf.XDP, want: "channel send may block unless a local buffered channel has proven free capacity"},
		{entry: "ChannelBlockingReceive", programType: ebpf.XDP, want: "channel receive may block unless a local buffered channel has proven queued data or closed state"},
		{entry: "ChannelBlockingSelect", programType: ebpf.XDP, want: "blocking select requires channel suspension"},
		{entry: "ChannelBlockingSendSelect", programType: ebpf.XDP, want: "blocking select requires channel suspension"},
		{entry: "ChannelBlockingMultiSelect", programType: ebpf.XDP, want: "blocking select requires channel suspension"},
		{entry: "ChannelUnbufferedSelect", programType: ebpf.XDP, want: "channel global must be initialized by make(chan T, positiveConstant)"},
		{entry: "ChannelPointerElement", programType: ebpf.XDP, want: "channel elements must be fixed-size values without pointers"},
		{entry: "ChannelInitMutationUnsupported", programType: ebpf.XDP, want: "channel global mutation is unsupported because package initialization and later assignments are not modeled"},
		{entry: "ChannelCloseUnsupported", programType: ebpf.XDP, want: "close is supported only for a proven invocation-local buffered channel"},
		{entry: "ChannelRangeUnsupported", programType: ebpf.XDP, want: "range over channels requires a single-pass invocation-local buffered channel closed before iteration"},
		{entry: "ChannelAmbiguousLocalIdentity", programType: ebpf.XDP, want: "channel Phi must preserve one static channel identity"},
		{entry: "ChannelAmbiguousParameter", programType: ebpf.XDP, want: "select channel must resolve to one static buffered channel identity"},
		{entry: "ChannelTracepointLockUnsupported", programType: ebpf.TracePoint, want: "buffered channel operations require an XDP or TC program"},
	}
	for _, test := range tests {
		t.Run(test.entry, func(t *testing.T) {
			collection, err := testCompileCollection("testdata/channels.go", test.entry, test.programType)
			if err == nil || collection != nil || !strings.Contains(err.Error(), test.want) {
				t.Fatalf("CompileCollection() = (%v, %v), want error containing %q", collection, err, test.want)
			}
			if !strings.Contains(err.Error(), "channels.go:") {
				t.Fatalf("error %q does not identify the source location", err)
			}
		})
	}
}

func TestPotentiallyBlockingChannelDiagnosticsIncludeIdentityAndWitness(t *testing.T) {
	tests := []struct {
		file     string
		entry    string
		kind     ebpf.ProgramType
		identity string
		message  string
		details  []string
	}{
		{file: "testdata/calls.go", entry: "ReachableChannelReceive", kind: ebpf.TracePoint, identity: "invocation-local channel", message: "channel identity:"},
		{file: "testdata/calls.go", entry: "ReachableSelect", kind: ebpf.TracePoint, identity: "RuntimeChannel", message: "communications:", details: []string{"there is no default"}},
		{file: "testdata/channels.go", entry: "ChannelBlockingSend", kind: ebpf.XDP, identity: "ChannelFullQueue", message: "channel identity:"},
		{file: "testdata/channels.go", entry: "ChannelBlockingReceive", kind: ebpf.XDP, identity: "ChannelFullQueue", message: "channel identity:"},
		{file: "testdata/channels.go", entry: "ChannelBlockingSelect", kind: ebpf.XDP, identity: "ChannelFullQueue", message: "communications:", details: []string{"there is no default"}},
		{file: "testdata/channels.go", entry: "ChannelBlockingSendSelect", kind: ebpf.XDP, identity: "ChannelFullQueue", message: "communications:", details: []string{"send on persistent channel ChannelFullQueue", "there is no default"}},
		{file: "testdata/channels.go", entry: "ChannelBlockingMultiSelect", kind: ebpf.XDP, identity: "ChannelFullQueue", message: "communications:", details: []string{"receive on persistent channel ChannelFullQueue", "send on persistent channel ChannelSelectQueue", "there is no default"}},
	}
	for _, test := range tests {
		t.Run(test.entry, func(t *testing.T) {
			program, err := testCompileFile(test.file, test.entry, test.kind)
			if err == nil || program != nil {
				t.Fatalf("compile result = (%v, %v), want explicit may-block rejection", program, err)
			}
			for _, required := range []string{test.message, "proof witness:", test.identity} {
				if !strings.Contains(err.Error(), required) {
					t.Errorf("compile error %q does not contain %q", err, required)
				}
			}
			for _, required := range test.details {
				if !strings.Contains(err.Error(), required) {
					t.Errorf("compile error %q does not contain %q", err, required)
				}
			}
		})
	}
}

func TestLocalBufferedChannelCompilationRejectsUnprovenLifetime(t *testing.T) {
	const localSource = "testdata/channels.go"
	const closeSource = "testdata/channels.go"
	tests := []struct {
		source string
		entry  string
		want   string
	}{
		{source: localSource, entry: "LocalChannelDynamicCapacityRejected", want: "local buffered channel capacity must have a statically proven range within 1..2147483647"},
		{source: localSource, entry: "LocalChannelCallEscapeRejected", want: "local channel identity cannot cross a function call"},
		{source: localSource, entry: "LocalChannelLoopAllocationRejected", want: "local channel allocation is repeated by a loop"},
		{source: localSource, entry: "LocalChannelInterfaceEscapeRejected", want: "local channel identity cannot cross an interface value"},
		{source: closeSource, entry: "LocalChannelSendAfterCloseRejected", want: "a send select may run after close and requires Go panic/recovery semantics"},
		{source: closeSource, entry: "LocalChannelCloseNilRejected", want: "close is supported only for a proven invocation-local buffered channel"},
		{source: closeSource, entry: "LocalChannelCloseRepeatedRejected", want: "multiple close sites for one local channel require Go panic/recovery semantics"},
		{source: closeSource, entry: "LocalChannelCloseLoopedRejected", want: "local channel close may execute more than once through a loop"},
		{source: localSource, entry: "LocalChannelReceiveMayBlockRejected", want: "channel receive may block unless a local buffered channel has proven queued data or closed state"},
		{source: localSource, entry: "LocalChannelSendMayBlockRejected", want: "channel send may block unless a local buffered channel has proven free capacity"},
		{source: closeSource, entry: "LocalChannelRangeMayBlockRejected", want: "range over channels requires a single-pass invocation-local buffered channel closed before iteration"},
	}
	for _, test := range tests {
		t.Run(test.entry, func(t *testing.T) {
			collection, err := testCompileCollection(test.source, test.entry, ebpf.XDP)
			if err == nil || collection != nil || !strings.Contains(err.Error(), test.want) {
				t.Fatalf("CompileCollection() = (%v, %v), want error containing %q", collection, err, test.want)
			}
			if !strings.Contains(err.Error(), filepath.Base(test.source)+":") {
				t.Fatalf("error %q does not identify the source location", err)
			}
		})
	}
}

func TestLocalBufferedChannelCompilationAcceptsProvenDynamicCapacity(t *testing.T) {
	collection, err := testCompileCollection("testdata/channels.go", "LocalChannelBoundedDynamicCapacity", ebpf.XDP)
	if err != nil || collection == nil {
		t.Fatalf("CompileCollection() = (%v, %v), want a compiled local channel with proven capacity bounds", collection, err)
	}
	if len(collection.Maps) != 0 {
		t.Fatalf("local buffered channel generated persistent maps; want stack-owned storage")
	}
}

func TestBufferedChannelObjectPreservesSpinLockBTF(t *testing.T) {
	object, err := testCompileObject("testdata/channels.go", "ChannelRoundTrip", ebpf.XDP, &Options{
		License:   "GPL",
		EnableBTF: true,
	})
	if err != nil {
		t.Fatalf("CompileObject() error = %v", err)
	}
	collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("parse channel object: %v", err)
	}
	if collection.Programs["ChannelRoundTrip"] == nil {
		t.Fatal("channel object has no ChannelRoundTrip program")
	}
	channelMaps := 0
	for name, mapSpec := range collection.Maps {
		if !strings.HasPrefix(name, "obc_") {
			continue
		}
		channelMaps++
		value, ok := mapSpec.Value.(*btf.Struct)
		if !ok || len(value.Members) < 4 {
			t.Fatalf("channel map %q has invalid BTF value type %#v", name, mapSpec.Value)
		}
		lock, ok := value.Members[0].Type.(*btf.Struct)
		if !ok || lock.Name != "bpf_res_spin_lock" || value.Members[0].Offset != 0 || lock.Size != 4 {
			t.Fatalf("channel map %q lock BTF = %#v, want 4-byte bpf_res_spin_lock at offset 0", name, value.Members[0])
		}
	}
	if channelMaps != 1 {
		t.Fatalf("channel maps in object = %d, want 1", channelMaps)
	}
}

type localChannelOracleValue[T comparable] struct {
	Received      T
	InitialLength int
	Capacity      int
	FinalLength   int
	OK            bool
}

type localChannelOracleRecord struct {
	Kind     uint8
	Sequence uint32
	Pair     [2]uint16
}

func nativeLocalChannelRoundTrip[T comparable](source T, mutate func(*T)) localChannelOracleValue[T] {
	queue := make(chan T, 1)
	alias := queue
	result := localChannelOracleValue[T]{InitialLength: len(queue), Capacity: cap(queue)}
	select {
	case alias <- source:
	default:
		return result
	}
	mutate(&source)
	select {
	case result.Received, result.OK = <-queue:
	default:
	}
	result.FinalLength = len(alias)
	return result
}

func nativeLocalChannelLengthCapacity() [4]int {
	queue := make(chan uint32, 2)
	observed := [4]int{len(queue), cap(queue)}
	select {
	case queue <- 17:
	default:
		return observed
	}
	observed[2] = len(queue)
	select {
	case <-queue:
	default:
	}
	observed[3] = len(queue)
	return observed
}

func nativeLocalChannelMultipleReady() [6]uint32 {
	queue := make(chan uint32, 2)
	queue <- 7
	var result [6]uint32
	select {
	case result[1] = <-queue:
		result[0] = 1
	case queue <- 9:
		result[0] = 2
	default:
		result[0] = 3
	}
	result[2] = uint32(len(queue))
	select {
	case result[3] = <-queue:
	default:
	}
	select {
	case result[4] = <-queue:
	default:
	}
	result[5] = uint32(len(queue))
	return result
}

func nativeBoundedDynamicLocalChannel(request uint32) [4]uint32 {
	capacity := request
	if capacity < 1 {
		capacity = 1
	}
	if capacity > 3 {
		capacity = 3
	}
	queue := make(chan uint32, int(capacity))
	var accepted uint32
	select {
	case queue <- 11:
		accepted |= 1
	default:
	}
	select {
	case queue <- 22:
		accepted |= 2
	default:
	}
	select {
	case queue <- 33:
		accepted |= 4
	default:
	}
	length := uint32(len(queue))
	actualCapacity := uint32(cap(queue))
	var first uint32
	select {
	case first = <-queue:
	default:
	}
	return [4]uint32{actualCapacity, accepted, length, first}
}

func nativeLocalChannelCloseDrain() [6]uint32 {
	queue := make(chan uint32, 1)
	alias := queue
	queue <- 42
	close(alias)
	first, firstOK := <-queue
	second, secondOK := <-alias
	return [6]uint32{first, boolToUint32(firstOK), second, boolToUint32(secondOK), uint32(len(queue)), uint32(cap(queue))}
}

func nativeLocalChannelRangeClosedValues() [4]uint32 {
	queue := make(chan uint32, 3)
	queue <- 11
	queue <- 22
	queue <- 33
	close(queue)

	var sum, count uint32
	for value := range queue {
		sum += value
		count++
	}
	return [4]uint32{sum, count, uint32(len(queue)), uint32(cap(queue))}
}

func nativeLocalChannelRangeClosedEmpty() [3]uint32 {
	queue := make(chan uint32, 1)
	close(queue)

	var sum, count uint32
	for value := range queue {
		sum += value
		count++
	}
	return [3]uint32{count, sum, uint32(len(queue))}
}

func boolToUint32(value bool) uint32 {
	if value {
		return 1
	}
	return 0
}

func localChannelMultipleReadyIsValid(result [6]uint32) bool {
	switch result[0] {
	case 1:
		return result == [6]uint32{1, 7, 0, 0, 0, 0}
	case 2:
		return result == [6]uint32{2, 0, 2, 7, 9, 0}
	default:
		return false
	}
}

func TestLocalBufferedChannelGoOracle(t *testing.T) {
	t.Run("generic alias and value copy", func(t *testing.T) {
		value := uint32(0x89abcdef)
		got := nativeLocalChannelRoundTrip(value, func(source *uint32) { *source = 0 })
		if got.Received != value || !got.OK || got.InitialLength != 0 || got.Capacity != 1 || got.FinalLength != 0 {
			t.Fatalf("native Go channel observation = %+v, want value %#x and state 0/1/0", got, value)
		}
	})
	t.Run("length and capacity transitions", func(t *testing.T) {
		if got, want := nativeLocalChannelLengthCapacity(), [4]int{0, 2, 1, 0}; got != want {
			t.Fatalf("native Go len/cap observations = %v, want %v", got, want)
		}
	})
	t.Run("aggregate send snapshots the value", func(t *testing.T) {
		source := localChannelOracleRecord{Kind: 7, Sequence: 0x12345678, Pair: [2]uint16{12, 34}}
		want := source
		got := nativeLocalChannelRoundTrip(source, func(value *localChannelOracleRecord) {
			value.Kind = 99
			value.Sequence = 0
			value.Pair = [2]uint16{}
		})
		if got.Received != want || !got.OK || got.FinalLength != 0 {
			t.Fatalf("native Go aggregate channel observation = %+v, want snapshot %+v", got, want)
		}
	})
	t.Run("multiple ready cases", func(t *testing.T) {
		var selected [2]int
		for range 256 {
			result := nativeLocalChannelMultipleReady()
			if !localChannelMultipleReadyIsValid(result) {
				t.Fatalf("native Go select result = %v, violates one-commit FIFO state", result)
			}
			selected[result[0]-1]++
		}
		for index, count := range selected {
			if count < 96 || count > 160 {
				t.Errorf("native Go select case %d selected %d times in 256 runs; want [96, 160]", index+1, count)
			}
		}
	})
	t.Run("bounded dynamic capacity", func(t *testing.T) {
		for _, request := range []uint32{0, 1, 2, 3, 4, ^uint32(0)} {
			got := nativeBoundedDynamicLocalChannel(request)
			capacity := min(max(request, 1), 3)
			want := [4]uint32{capacity, (1 << capacity) - 1, capacity, 11}
			if got != want {
				t.Errorf("native Go channel result for request %d = %v, want %v", request, got, want)
			}
		}
	})
	t.Run("close drains values then returns zero and false", func(t *testing.T) {
		if got, want := nativeLocalChannelCloseDrain(), [6]uint32{42, 1, 0, 0, 0, 1}; got != want {
			t.Fatalf("native Go closed-channel observations = %v, want %v", got, want)
		}
	})
	t.Run("range over closed channel drains every queued value", func(t *testing.T) {
		if got, want := nativeLocalChannelRangeClosedValues(), [4]uint32{66, 3, 0, 3}; got != want {
			t.Fatalf("native Go closed-channel range = %v, want %v", got, want)
		}
	})
	t.Run("range over closed empty channel executes zero times", func(t *testing.T) {
		if got, want := nativeLocalChannelRangeClosedEmpty(), [3]uint32{0, 0, 0}; got != want {
			t.Fatalf("native Go empty closed-channel range = %v, want %v", got, want)
		}
	})
}

var complexArithmeticEntries = [...]string{
	"Complex64Add",
	"Complex64Subtract",
	"Complex64Multiply",
	"Complex64Divide",
	"Complex128Add",
	"Complex128Subtract",
	"Complex128Multiply",
	"Complex128Divide",
}

func TestCompileComplexArithmeticEntries(t *testing.T) {
	for _, entry := range complexArithmeticEntries {
		t.Run(entry, func(t *testing.T) {
			program, err := testCompileFile("testdata/numeric.go", entry, ebpf.XDP)
			if err != nil {
				t.Fatal(err)
			}
			if program == nil || len(program.Instructions) == 0 {
				t.Fatal("compiled program has no instructions")
			}
		})
	}
}

func TestCompileComplexArithmeticBTFELFRoundTrip(t *testing.T) {
	for _, entry := range complexArithmeticEntries {
		t.Run(entry, func(t *testing.T) {
			object, err := testCompileObject("testdata/numeric.go", entry, ebpf.XDP,
				&Options{License: "GPL", EnableBTF: true})
			if err != nil {
				t.Fatalf("compile BTF object: %v", err)
			}
			collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
			if err != nil {
				t.Fatalf("parse BTF object: %v", err)
			}
			if program := collection.Programs[entry]; program == nil || len(program.Instructions) == 0 {
				t.Fatalf("BTF object has no executable %s program", entry)
			}
		})
	}
}

var complexWidthConversionEntries = [...]string{"Complex64To128", "Complex128To64"}

func TestCompileComplexWidthConversions(t *testing.T) {
	for _, entry := range complexWidthConversionEntries {
		t.Run(entry, func(t *testing.T) {
			program, err := testCompileFile("testdata/numeric.go", entry, ebpf.XDP)
			if err != nil {
				t.Fatal(err)
			}
			if program == nil || len(program.Instructions) == 0 {
				t.Fatal("compiled program has no instructions")
			}
		})
	}
}

func TestCompileComplexWidthConversionsBTFELFRoundTrip(t *testing.T) {
	for _, entry := range complexWidthConversionEntries {
		t.Run(entry, func(t *testing.T) {
			object, err := testCompileObject("testdata/numeric.go", entry, ebpf.XDP,
				&Options{License: "GPL", EnableBTF: true})
			if err != nil {
				t.Fatalf("compile BTF object: %v", err)
			}
			collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
			if err != nil {
				t.Fatalf("parse BTF object: %v", err)
			}
			if program := collection.Programs[entry]; program == nil || len(program.Instructions) == 0 {
				t.Fatalf("BTF object has no executable %s program", entry)
			}
		})
	}
}

type complex64Input struct {
	name      string
	leftReal  uint32
	leftImag  uint32
	rightReal uint32
	rightImag uint32
}

type complex128Input struct {
	name      string
	leftReal  uint64
	leftImag  uint64
	rightReal uint64
	rightImag uint64
}

var complex64Inputs = [...]complex64Input{
	{name: "ordinary", leftReal: 0x3fc00000, leftImag: 0xc0000000, rightReal: 0x40400000, rightImag: 0x3f800000},
	{name: "imaginary denominator dominates", leftReal: 0x41200000, leftImag: 0xc0a00000, rightReal: 0x3f800000, rightImag: 0x40800000},
	{name: "real denominator dominates", leftReal: 0xc1200000, leftImag: 0x40a00000, rightReal: 0x40800000, rightImag: 0x3f800000},
	{name: "subnormal components", leftReal: 1, leftImag: 2, rightReal: 0x3f800000, rightImag: 1},
	{name: "minimum subnormal identity", leftReal: 1, rightReal: 0x3f800000},
	{name: "second subnormal identity", leftReal: 2, rightReal: 0x3f800000},
	{name: "largest subnormal identity", leftReal: 0x007fffff, rightReal: 0x3f800000},
	{name: "negative minimum subnormal identity", leftReal: 0x80000001, rightReal: 0x3f800000},
	{name: "zero denominator", leftReal: 0x3f800000, leftImag: 0xc0000000},
	{name: "negative zero denominator", leftReal: 0x3f800000, leftImag: 0xc0000000, rightReal: 0x80000000},
	{name: "infinite numerator", leftReal: 0x7f800000, leftImag: 0x3f800000, rightReal: 0x3f800000},
	{name: "infinite denominator", leftReal: 0x3f800000, leftImag: 0x40000000, rightReal: 0x7f800000},
	{name: "infinite denominator components", leftReal: 0x3f800000, leftImag: 0xc0000000, rightReal: 0x7f800000, rightImag: 0xff800000},
	{name: "nan numerator", leftReal: 0x7fc00001, leftImag: 0x3f800000, rightReal: 0x3f800000, rightImag: 0x40000000},
}

var complex64DivisionInputs = [...]complex64Input{
	{name: "zero real denominator component", leftReal: 0x3f800000, leftImag: 0xc0000000, rightImag: 0x40000000},
	{name: "zero imaginary denominator component", leftReal: 0x3f800000, leftImag: 0xc0000000, rightReal: 0x40000000},
	{name: "zero real numerator component", leftImag: 0x3f800000, rightReal: 0x3f800000, rightImag: 0x40000000},
	{name: "zero imaginary numerator component", leftReal: 0x3f800000, rightReal: 0x3f800000, rightImag: 0x40000000},
	{name: "cancellation to signed zero", leftReal: 0x3f800000, leftImag: 0x3f800000, rightReal: 0x3f800000, rightImag: 0x3f800000},
	{name: "maximum finite over minimum subnormal", leftReal: 0x7f7fffff, rightReal: 1},
	{name: "minimum subnormal over maximum finite", leftReal: 1, rightReal: 0x7f7fffff},
	{name: "zero numerator over zero denominator"},
	{name: "both NaN numerator components over zero denominator", leftReal: 0x7fc00001, leftImag: 0xffc00001},
	{name: "infinite numerator C99 cancellation", leftReal: 0x7f800000, leftImag: 0x7f800000, rightReal: 0x3f800000, rightImag: 0xbf800000},
	{name: "NaN and infinity numerator", leftReal: 0x7fc00001, leftImag: 0x7f800000, rightReal: 0x3f800000},
	{name: "infinite numerator and denominator", leftReal: 0x7f800000, rightReal: 0x7f800000, rightImag: 0x3f800000},
	{name: "NaN denominator", leftReal: 0x3f800000, leftImag: 0x40000000, rightReal: 0x7fc00001, rightImag: 0x3f800000},
	{name: "infinite and NaN denominator", leftReal: 0x3f800000, leftImag: 0xc0000000, rightReal: 0x7f800000, rightImag: 0x7fc00001},
	{name: "zero numerator over infinite denominator", leftImag: 0x80000000, rightReal: 0x7f800000},
}

var complex128Inputs = [...]complex128Input{
	{name: "ordinary", leftReal: 0x3ff8000000000000, leftImag: 0xc000000000000000, rightReal: 0x4008000000000000, rightImag: 0x3ff0000000000000},
	{name: "imaginary denominator dominates", leftReal: 0x4024000000000000, leftImag: 0xc014000000000000, rightReal: 0x3ff0000000000000, rightImag: 0x4010000000000000},
	{name: "real denominator dominates", leftReal: 0xc024000000000000, leftImag: 0x4014000000000000, rightReal: 0x4010000000000000, rightImag: 0x3ff0000000000000},
	{name: "subnormal components", leftReal: 1, leftImag: 2, rightReal: 0x3ff0000000000000, rightImag: 1},
	{name: "zero denominator", leftReal: 0x3ff0000000000000, leftImag: 0xc000000000000000},
	{name: "negative zero denominator", leftReal: 0x3ff0000000000000, leftImag: 0xc000000000000000, rightReal: 0x8000000000000000},
	{name: "infinite numerator", leftReal: 0x7ff0000000000000, leftImag: 0x3ff0000000000000, rightReal: 0x3ff0000000000000},
	{name: "infinite denominator", leftReal: 0x3ff0000000000000, leftImag: 0x4000000000000000, rightReal: 0x7ff0000000000000},
	{name: "infinite denominator components", leftReal: 0x3ff0000000000000, leftImag: 0xc000000000000000, rightReal: 0x7ff0000000000000, rightImag: 0xfff0000000000000},
	{name: "nan numerator", leftReal: 0x7ff8000000000001, leftImag: 0x3ff0000000000000, rightReal: 0x3ff0000000000000, rightImag: 0x4000000000000000},
}

var complex128DivisionInputs = [...]complex128Input{
	{
		name:      "float32 exponent extremes",
		leftReal:  0x47efffffe0000000, // maximum finite float32, represented exactly as float64
		rightReal: 0x36a0000000000000, // minimum positive float32 subnormal, represented exactly as float64
	},
}

func TestEffectSummariesPropagatePreciseAliasRangesAcrossCalls(t *testing.T) {
	module := buildIRFixtureFrom(t, "testdata/memory.go", "EffectsClearTailEntry")
	clearer := functionByName(t, module, "effectsClearTail")
	forwarder := functionByName(t, module, "effectsForwardTail")
	entry := module.Entry

	for name, function := range map[string]*FunctionIR{"clear helper": clearer, "forwarding helper": forwarder} {
		summary := function.Effects
		if _, ok := summary.WriteParameters[0]; !ok {
			t.Errorf("%s summary does not mark parameter 0 as written", name)
		}
		found := false
		for access := range summary.WriteAccesses {
			if access.Region.Kind == RegionBorrowed && access.Region.ParameterIndex == 0 &&
				access.Range.OffsetKnown && access.Range.Offset == 4 && access.Range.ToEnd {
				found = true
			}
		}
		if !found {
			t.Errorf("%s summary lost clear(values[1:]) interval: %+v", name, summary.WriteAccesses)
		}
	}

	entrySummary := entry.Effects
	foundTail := false
	for access := range entrySummary.WriteAccesses {
		if access.Region.Kind == RegionStack && access.Range.OffsetKnown && access.Range.Offset == 4 &&
			access.Range.SizeKnown && access.Range.Size == 12 && !access.Range.ToEnd {
			foundTail = true
		}
	}
	if !foundTail {
		t.Fatalf("caller did not receive the exact stack write interval [4,16): %+v", entrySummary.WriteAccesses)
	}
}

func TestEffectSummariesSubstituteAliasedArgumentsToOneRegion(t *testing.T) {
	module := buildIRFixtureFrom(t, "testdata/memory.go", "EffectsAliasSameBackingEntry")
	entry := module.Entry
	var call *InstructionIR
	for _, block := range reachableBlocksIR(entry) {
		for _, instruction := range block.Instructions {
			if instruction.Operation == IROpCall && instruction.Call != nil &&
				instruction.Call.StaticCallee != nil && instruction.Call.StaticCallee.Name == "effectsReadWriteAliases" {
				call = instruction
			}
		}
	}
	if call == nil || len(call.Call.Args) != 2 {
		t.Fatal("alias fixture has no two-argument helper call")
	}
	resolver := fixtureMemoryResolver(module)
	leftValue := entry.Value(call.Call.Args[0])
	rightValue := entry.Value(call.Call.Args[1])
	if leftValue == nil || rightValue == nil {
		t.Fatal("alias fixture operands were not translated to IR")
	}
	left := resolver.Reference(entry, leftValue.ID)
	right := resolver.Reference(entry, rightValue.ID)
	if !memoryRefsMayAlias(left, right) {
		t.Fatalf("two slices of the same backing array were considered disjoint: left=%+v right=%+v", left, right)
	}

	summary := entry.Effects
	var stackRead, stackWrite bool
	for access := range summary.ReadAccesses {
		stackRead = stackRead || access.Region.Kind == RegionStack && access.Range.OffsetKnown && access.Range.Offset == 0
	}
	for access := range summary.WriteAccesses {
		stackWrite = stackWrite || access.Region.Kind == RegionStack && access.Range.OffsetKnown && access.Range.Offset == 0
	}
	if !stackRead || !stackWrite {
		t.Fatalf("aliased helper effects were not substituted to the caller's stack region: reads=%+v writes=%+v", summary.ReadAccesses, summary.WriteAccesses)
	}
}

func TestIntrinsicCopyAndClearExposeTheirMemoryEffects(t *testing.T) {
	module := buildIRFixtureFrom(t, "testdata/memory.go", "CopyThenClearAliasedSlice")
	resolver := fixtureMemoryResolver(module)
	found := map[string]bool{}

	for _, function := range module.Functions {
		for _, block := range function.Blocks {
			for _, instruction := range block.Instructions {
				if instruction.Operation != IROpCall || instruction.Call == nil ||
					(instruction.Call.Builtin != "copy" && instruction.Call.Builtin != "clear") {
					continue
				}
				builtin := instruction.Call.Builtin
				found[builtin] = true
				effects := newEffectSummary()
				if err := check.AddCallEffects(module, function, resolver, &effects, instruction.Call, checkEffectHooks()); err != nil {
					t.Fatalf("addCallEffects(%s): %v", builtin, err)
				}
				if effects.Unknown {
					t.Fatalf("addCallEffects(%s) produced unknown effects: %+v", builtin, effects)
				}
				if len(instruction.Call.Args) == 0 {
					t.Fatalf("%s call has no destination argument", builtin)
				}
				destination := resolver.Reference(function, instruction.Call.Args[0])
				if !effectSummaryHasAccess(effects.WriteAccesses, destination) {
					t.Fatalf("%s write effects = %+v, want argument 0's complete slice range %+v", builtin, effects.WriteAccesses, destination)
				}
				if builtin == "copy" {
					if len(instruction.Call.Args) != 2 {
						t.Fatalf("copy call has %d arguments, want 2", len(instruction.Call.Args))
					}
					source := resolver.Reference(function, instruction.Call.Args[1])
					if !effectSummaryHasAccess(effects.ReadAccesses, source) {
						t.Fatalf("copy read effects = %+v, want argument 1's complete slice range %+v", effects.ReadAccesses, source)
					}
				}
			}
		}
	}
	for _, builtin := range []string{"copy", "clear"} {
		if !found[builtin] {
			t.Errorf("fixture has no reachable %s builtin", builtin)
		}
	}
}

func effectSummaryHasAccess(accesses map[MemoryAccess]struct{}, ref MemoryRef) bool {
	if ref.Unknown || len(ref.Regions) == 0 {
		return false
	}
	for _, region := range ref.Regions {
		if _, ok := accesses[MemoryAccess{Region: region, Range: ref.Range}]; !ok {
			return false
		}
	}
	return true
}

func functionByName(t *testing.T, module *ModuleIR, name string) *FunctionIR {
	t.Helper()
	for _, function := range module.Functions {
		if function.Name == name {
			return function
		}
	}
	t.Fatalf("IR module has no function %q", name)
	return nil
}

func TestEmbedFileLessOrder(t *testing.T) {
	// Directory-grouped order: entries in "." ("p", "q/", "w") precede entries in "q" ("q/r").
	if !embedFileLess("w", "q/r") {
		t.Fatalf("expected %q < %q in embed directory-grouped order", "w", "q/r")
	}
	if !embedFileLess("p", "q/") {
		t.Fatalf("expected %q < %q", "p", "q/")
	}
	if !embedFileLess("q/", "w") {
		t.Fatalf("expected %q < %q", "q/", "w")
	}
}

func TestCompileGoEmbedStringAndBytes(t *testing.T) {
	obj, err := testCompileObject("testdata/slices.go", "FilterEmbed", ebpf.XDP, &Options{License: "GPL"})
	if err != nil {
		t.Fatalf("CompileObject(FilterEmbed) error = %v", err)
	}
	spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(obj))
	if err != nil {
		t.Fatalf("LoadCollectionSpecFromReader: %v", err)
	}
	if _, ok := spec.Maps[".rodata"]; !ok {
		t.Fatalf("expected frozen .rodata map for //go:embed globals, got maps %v", spec.Maps)
	}
}

func TestStructsHostLayoutBTFOmitsMarkersAndRejectsPointers(t *testing.T) {
	obj, err := testCompileObject("testdata/structs.go", "HostLayoutGood", ebpf.XDP, &Options{License: "GPL", EnableBTF: true})
	if err != nil {
		t.Fatalf("CompileObject(HostLayoutGood) error = %v", err)
	}
	spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(obj))
	if err != nil {
		t.Fatalf("LoadCollectionSpecFromReader: %v", err)
	}
	m := spec.Maps["HostEvents"]
	if m == nil || m.Value == nil {
		t.Fatalf("missing HostEvents map BTF value type")
	}
	st, ok := btf.UnderlyingType(m.Value).(*btf.Struct)
	if !ok {
		t.Fatalf("HostEvents value BTF = %T, want *btf.Struct", m.Value)
	}
	if len(st.Members) != 2 || st.Members[0].Name != "Src" || st.Members[1].Name != "Dst" {
		t.Fatalf("HostLayoutWireEvent BTF members = %#v, want only [Src Dst] without zero-sized markers", st.Members)
	}
	if st.Size != 8 {
		t.Fatalf("HostLayoutWireEvent BTF size = %d, want 8", st.Size)
	}

	if _, err := testCompileObject("testdata/structs.go", "HostLayoutBad", ebpf.XDP, &Options{License: "GPL", EnableBTF: true}); err == nil {
		t.Fatal("CompileObject(HostLayoutBad) succeeded, want rejection for pointer-bearing structs.HostLayout")
	}
}

func TestUnsafeRodataWriteAndUintptrForgeryRejected(t *testing.T) {
	if _, err := testCompileObject("testdata/memory.go", "WriteRodataString", ebpf.XDP, &Options{License: "GPL"}); err == nil {
		t.Fatal("WriteRodataString compiled, want compile-time rejection for write through read-only slice")
	}
	if _, err := testCompileObject("testdata/memory.go", "ForgeUintptr", ebpf.XDP, &Options{License: "GPL"}); err == nil {
		t.Fatal("ForgeUintptr compiled, want compile-time rejection for uintptr->unsafe.Pointer forgery")
	}
}

func TestIterPullRejectedAtCoroutineBoundary(t *testing.T) {
	_, err := testCompileObject("testdata/control.go", "IterPullRejected", ebpf.XDP, &Options{License: "GPL"})
	if err == nil || !strings.Contains(err.Error(), "pull iterators require Go runtime stack-switching coroutines") {
		t.Fatalf("CompileObject(IterPullRejected) error = %v, want coroutine boundary diagnostic", err)
	}
}

func TestByteSwapPeepholeEmitsBPFEnd(t *testing.T) {
	spec, err := testCompileFile("testdata/stdlib.go", "StdlibAuditByteSwapPeephole", ebpf.XDP)
	if err != nil {
		t.Fatalf("CompileFile(StdlibAuditByteSwapPeephole) error = %v", err)
	}
	foundSwap := false
	for _, ins := range spec.Instructions {
		if ins.OpCode.ALUOp() == asm.Swap {
			foundSwap = true
			break
		}
	}
	if !foundSwap {
		t.Fatalf("expected BPF_END byte-swap instruction in StdlibAuditByteSwapPeephole")
	}
}

var float32ComparisonEntries = [...]string{
	"Float32Equal",
	"Float32NotEqual",
	"Float32Less",
	"Float32LessEqual",
	"Float32Greater",
	"Float32GreaterEqual",
}

var float64ComparisonEntries = [...]string{
	"Float64Equal",
	"Float64NotEqual",
	"Float64Less",
	"Float64LessEqual",
	"Float64Greater",
	"Float64GreaterEqual",
}

var floatMinMaxEntries = [...]string{
	"Float32Min", "Float32Max", "Float64Min", "Float64Max",
}

type floatMinMaxCase struct {
	name    string
	left    uint64
	right   uint64
	wantMin uint64
	wantMax uint64
	wantNaN bool
}

var float32MinMaxCases = [...]floatMinMaxCase{
	{name: "signed zeros", left: 0x00000000, right: 0x80000000, wantMin: 0x80000000, wantMax: 0x00000000},
	{name: "negative zero and positive value", left: 0x80000000, right: 0x3f800000, wantMin: 0x80000000, wantMax: 0x3f800000},
	{name: "negative value and negative zero", left: 0xbf800000, right: 0x80000000, wantMin: 0xbf800000, wantMax: 0x80000000},
	{name: "equal finite values preserve first", left: 0x3fc00000, right: 0x3fc00000, wantMin: 0x3fc00000, wantMax: 0x3fc00000},
	{name: "negative and positive infinity", left: 0xff800000, right: 0x7f800000, wantMin: 0xff800000, wantMax: 0x7f800000},
	{name: "subnormal and zero", left: 0x00000001, right: 0x00000000, wantMin: 0x00000000, wantMax: 0x00000001},
	{name: "quiet NaN on left", left: 0x7fc00001, right: 0x3f800000, wantNaN: true},
	{name: "quiet NaN on right", left: 0x3f800000, right: 0x7fc00001, wantNaN: true},
	{name: "two signaling NaNs", left: 0x7f800001, right: 0xff800001, wantNaN: true},
}

var float64MinMaxCases = [...]floatMinMaxCase{
	{name: "signed zeros", left: 0x0000000000000000, right: 0x8000000000000000, wantMin: 0x8000000000000000, wantMax: 0x0000000000000000},
	{name: "negative zero and positive value", left: 0x8000000000000000, right: 0x3ff0000000000000, wantMin: 0x8000000000000000, wantMax: 0x3ff0000000000000},
	{name: "negative value and negative zero", left: 0xbff0000000000000, right: 0x8000000000000000, wantMin: 0xbff0000000000000, wantMax: 0x8000000000000000},
	{name: "equal finite values preserve first", left: 0x3ff8000000000000, right: 0x3ff8000000000000, wantMin: 0x3ff8000000000000, wantMax: 0x3ff8000000000000},
	{name: "negative and positive infinity", left: 0xfff0000000000000, right: 0x7ff0000000000000, wantMin: 0xfff0000000000000, wantMax: 0x7ff0000000000000},
	{name: "subnormal and zero", left: 0x0000000000000001, right: 0x0000000000000000, wantMin: 0x0000000000000000, wantMax: 0x0000000000000001},
	{name: "quiet NaN on left", left: 0x7ff8000000000001, right: 0x3ff0000000000000, wantNaN: true},
	{name: "quiet NaN on right", left: 0x3ff0000000000000, right: 0x7ff8000000000001, wantNaN: true},
	{name: "two signaling NaNs", left: 0x7ff0000000000001, right: 0xfff0000000000001, wantNaN: true},
}

type float32ComparisonCase struct {
	name        string
	left, right uint32
	want        [6]uint32
}

type float64ComparisonCase struct {
	name        string
	left, right uint64
	want        [6]uint32
}

var float32ComparisonCases = [...]float32ComparisonCase{
	{name: "signed zero equality", left: 0x00000000, right: 0x80000000, want: [6]uint32{1, 0, 0, 1, 0, 1}},
	{name: "positive order", left: 0x3f800000, right: 0x40000000, want: [6]uint32{0, 1, 1, 1, 0, 0}},
	{name: "negative to zero", left: 0xbf800000, right: 0x00000000, want: [6]uint32{0, 1, 1, 1, 0, 0}},
	{name: "infinities", left: 0xff800000, right: 0x7f800000, want: [6]uint32{0, 1, 1, 1, 0, 0}},
	{name: "minimum subnormal", left: 0x00000001, right: 0x00000000, want: [6]uint32{0, 1, 0, 0, 1, 1}},
	{name: "quiet NaN on left", left: 0x7fc00001, right: 0x3f800000, want: [6]uint32{0, 1, 0, 0, 0, 0}},
	{name: "quiet NaN on right", left: 0x3f800000, right: 0x7fc00001, want: [6]uint32{0, 1, 0, 0, 0, 0}},
	{name: "signaling NaNs", left: 0x7f800001, right: 0xff800001, want: [6]uint32{0, 1, 0, 0, 0, 0}},
}

var float64ComparisonCases = [...]float64ComparisonCase{
	{name: "signed zero equality", left: 0x0000000000000000, right: 0x8000000000000000, want: [6]uint32{1, 0, 0, 1, 0, 1}},
	{name: "positive order", left: 0x3ff0000000000000, right: 0x4000000000000000, want: [6]uint32{0, 1, 1, 1, 0, 0}},
	{name: "negative to zero", left: 0xbff0000000000000, right: 0x0000000000000000, want: [6]uint32{0, 1, 1, 1, 0, 0}},
	{name: "infinities", left: 0xfff0000000000000, right: 0x7ff0000000000000, want: [6]uint32{0, 1, 1, 1, 0, 0}},
	{name: "minimum subnormal", left: 0x0000000000000001, right: 0x0000000000000000, want: [6]uint32{0, 1, 0, 0, 1, 1}},
	{name: "quiet NaN on left", left: 0x7ff8000000000001, right: 0x3ff0000000000000, want: [6]uint32{0, 1, 0, 0, 0, 0}},
	{name: "quiet NaN on right", left: 0x3ff0000000000000, right: 0x7ff8000000000001, want: [6]uint32{0, 1, 0, 0, 0, 0}},
	{name: "signaling NaNs", left: 0x7ff0000000000001, right: 0xfff0000000000001, want: [6]uint32{0, 1, 0, 0, 0, 0}},
}

func TestCompileFloatComparisonEntries(t *testing.T) {
	for _, entry := range float32ComparisonEntries {
		t.Run(entry, func(t *testing.T) {
			program, err := testCompileFile("testdata/numeric.go", entry, ebpf.XDP)
			if err != nil {
				t.Fatal(err)
			}
			if program == nil || len(program.Instructions) == 0 {
				t.Fatal("compiled program has no instructions")
			}
		})
	}
	for _, entry := range float64ComparisonEntries {
		t.Run(entry, func(t *testing.T) {
			program, err := testCompileFile("testdata/numeric.go", entry, ebpf.XDP)
			if err != nil {
				t.Fatal(err)
			}
			if program == nil || len(program.Instructions) == 0 {
				t.Fatal("compiled program has no instructions")
			}
		})
	}
	for _, entry := range []string{
		"Float32RoundTripBits", "Float64RoundTripBits", "Float32Negate", "Float64Negate",
		"FloatMultipleResults", "FloatAggregateResult",
	} {
		t.Run(entry, func(t *testing.T) {
			program, err := testCompileFile("testdata/numeric.go", entry, ebpf.XDP)
			if err != nil {
				t.Fatal(err)
			}
			if program == nil || len(program.Instructions) == 0 {
				t.Fatal("compiled program has no instructions")
			}
		})
	}
	for _, entry := range floatMinMaxEntries {
		t.Run(entry, func(t *testing.T) {
			program, err := testCompileFile("testdata/numeric.go", entry, ebpf.XDP)
			if err != nil {
				t.Fatal(err)
			}
			if program == nil || len(program.Instructions) == 0 {
				t.Fatal("compiled program has no instructions")
			}
		})
	}
}

func TestCompileFloatNegationEntries(t *testing.T) {
	for _, entry := range []string{"Float32Negate", "Float64Negate"} {
		t.Run(entry, func(t *testing.T) {
			program, err := testCompileFile("testdata/numeric.go", entry, ebpf.XDP)
			if err != nil {
				t.Fatal(err)
			}
			if program == nil || len(program.Instructions) == 0 {
				t.Fatal("compiled program has no instructions")
			}
		})
	}
}

func TestFloatNegationExpectedValuesMatchGo(t *testing.T) {
	for _, input := range []uint32{
		0x00000000, 0x80000000, 0x3f800000, 0xbf800000,
		0x7f800000, 0xff800000, 0x00000001, 0x007fffff,
		0x7fc12345, 0x7f812345,
	} {
		value := math.Float32frombits(input)
		got := math.Float32bits(-value)
		if math.IsNaN(float64(value)) {
			if !math.IsNaN(float64(math.Float32frombits(got))) {
				t.Fatalf("negate float32 %#08x = %#08x, want NaN", input, got)
			}
			continue
		}
		want := input ^ 0x80000000
		if got != want {
			t.Fatalf("negate float32 %#08x = %#08x, want %#08x", input, got, want)
		}
	}
	for _, input := range []uint64{
		0x0000000000000000, 0x8000000000000000,
		0x3ff0000000000000, 0xbff0000000000000,
		0x7ff0000000000000, 0xfff0000000000000,
		0x0000000000000001, 0x000fffffffffffff,
		0x7ff8123456789abc, 0x7ff0123456789abc,
	} {
		value := math.Float64frombits(input)
		got := math.Float64bits(-value)
		if math.IsNaN(value) {
			if !math.IsNaN(math.Float64frombits(got)) {
				t.Fatalf("negate float64 %#016x = %#016x, want NaN", input, got)
			}
			continue
		}
		want := input ^ 0x8000000000000000
		if got != want {
			t.Fatalf("negate float64 %#016x = %#016x, want %#016x", input, got, want)
		}
	}
}

func TestCompileFloatComparisonBTFELFRoundTrip(t *testing.T) {
	entries := append(append([]string(nil), float32ComparisonEntries[:]...), float64ComparisonEntries[:]...)
	entries = append(entries, floatMinMaxEntries[:]...)
	entries = append(entries, "Float32Negate", "Float64Negate")
	for _, entry := range entries {
		t.Run(entry, func(t *testing.T) {
			object, err := testCompileObject("testdata/numeric.go", entry, ebpf.XDP, &Options{License: "GPL", EnableBTF: true})
			if err != nil {
				t.Fatalf("CompileObject() error = %v", err)
			}
			collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
			if err != nil {
				t.Fatalf("parse compiled object: %v", err)
			}
			program := collection.Programs[entry]
			if program == nil || len(program.Instructions) == 0 {
				t.Fatalf("object program = %#v, want nonempty %s entry", program, entry)
			}
		})
	}
	for _, test := range []struct {
		entry        string
		typeName     string
		floatSize    uint32
		structFields int
	}{
		{entry: "Float32Less", typeName: "float32", floatSize: 4},
		{entry: "Float64Less", typeName: "float64", floatSize: 8},
		{entry: "FloatAggregateResult", typeName: "FloatPair", structFields: 2},
	} {
		object, err := testCompileObject("testdata/numeric.go", test.entry, ebpf.XDP, &Options{License: "GPL", EnableBTF: true})
		if err != nil {
			t.Fatalf("compile %s BTF object: %v", test.entry, err)
		}
		collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
		if err != nil {
			t.Fatalf("parse %s BTF object: %v", test.entry, err)
		}
		types, err := collection.Types.AnyTypesByName(test.typeName)
		if err != nil {
			t.Fatalf("look up BTF floating-point type %s: %v", test.typeName, err)
		}
		foundFloat := false
		for _, typ := range types {
			typ = btf.UnderlyingType(typ)
			if test.floatSize != 0 {
				if floating, ok := typ.(*btf.Float); ok && floating.Size == test.floatSize {
					foundFloat = true
				}
			} else if structure, ok := typ.(*btf.Struct); ok && len(structure.Members) == test.structFields &&
				structure.Size == 16 && structure.Members[0].Offset == 0 && structure.Members[1].Offset == 64 {
				first, firstOK := structure.Members[0].Type.(*btf.Float)
				second, secondOK := structure.Members[1].Type.(*btf.Float)
				foundFloat = firstOK && secondOK && first.Size == 4 && second.Size == 8
			}
		}
		if !foundFloat {
			t.Fatalf("BTF types named %s = %v, want a float with the matching width", test.typeName, types)
		}
	}
}

func TestFloatComparisonExpectedValuesMatchGo(t *testing.T) {
	for _, test := range float32ComparisonCases {
		left, right := math.Float32frombits(test.left), math.Float32frombits(test.right)
		got := [6]bool{left == right, left != right, left < right, left <= right, left > right, left >= right}
		for index, value := range got {
			if value != (test.want[index] == 1) {
				t.Errorf("float32 %s %s oracle = %t, want %d", test.name, float32ComparisonEntries[index], value, test.want[index])
			}
		}
	}
	for _, test := range float64ComparisonCases {
		left, right := math.Float64frombits(test.left), math.Float64frombits(test.right)
		got := [6]bool{left == right, left != right, left < right, left <= right, left > right, left >= right}
		for index, value := range got {
			if value != (test.want[index] == 1) {
				t.Errorf("float64 %s %s oracle = %t, want %d", test.name, float64ComparisonEntries[index], value, test.want[index])
			}
		}
	}
}

func TestFloatResultHostReferences(t *testing.T) {
	smallInput := math.Float32frombits(0x7fc00001)
	wideInput := math.Float64frombits(0x8000000000000000)
	returnValues := func(small float32, wide float64) (float32, float64) {
		return small, wide
	}
	small, wide := returnValues(smallInput, wideInput)
	if got := math.Float32bits(small); got != 0x7fc00001 {
		t.Fatalf("float32 tuple result bits = %#08x, want %#08x", got, uint32(0x7fc00001))
	}
	if got := math.Float64bits(wide); got != 0x8000000000000000 {
		t.Fatalf("float64 tuple result bits = %#016x, want %#016x", got, uint64(0x8000000000000000))
	}

	pair := struct {
		Small float32
		Wide  float64
	}{Small: smallInput, Wide: wideInput}
	if got := math.Float32bits(pair.Small); got != 0x7fc00001 {
		t.Fatalf("float32 aggregate result bits = %#08x, want %#08x", got, uint32(0x7fc00001))
	}
	if got := math.Float64bits(pair.Wide); got != 0x8000000000000000 {
		t.Fatalf("float64 aggregate result bits = %#016x, want %#016x", got, uint64(0x8000000000000000))
	}
}

func TestFloatMinMaxExpectedValuesMatchGo(t *testing.T) {
	for _, test := range float32MinMaxCases {
		left, right := math.Float32frombits(uint32(test.left)), math.Float32frombits(uint32(test.right))
		checkFloatMinMaxOracle(t, "float32", test, uint64(math.Float32bits(min(left, right))), uint64(math.Float32bits(max(left, right))))
	}
	for _, test := range float64MinMaxCases {
		left, right := math.Float64frombits(test.left), math.Float64frombits(test.right)
		checkFloatMinMaxOracle(t, "float64", test, math.Float64bits(min(left, right)), math.Float64bits(max(left, right)))
	}
}

func checkFloatMinMaxOracle(t *testing.T, width string, test floatMinMaxCase, gotMin, gotMax uint64) {
	t.Helper()
	if test.wantNaN {
		if !floatBitsAreNaN(gotMin, width) || !floatBitsAreNaN(gotMax, width) {
			t.Errorf("%s %s host min/max = %#x/%#x, want NaNs", width, test.name, gotMin, gotMax)
		}
		return
	}
	if gotMin != test.wantMin || gotMax != test.wantMax {
		t.Errorf("%s %s host min/max = %#x/%#x, want %#x/%#x", width, test.name, gotMin, gotMax, test.wantMin, test.wantMax)
	}
}

func floatBitsAreNaN(bits uint64, width string) bool {
	if width == "float32" {
		return bits&0x7f800000 == 0x7f800000 && bits&0x007fffff != 0
	}
	return bits&0x7ff0000000000000 == 0x7ff0000000000000 && bits&0x000fffffffffffff != 0
}

var floatNumericConversionEntries = [...]string{
	"Float32ToInt32", "Float32ToUint32", "Float32ToInt64", "Float32ToUint64",
	"Float64ToInt32", "Float64ToUint32", "Float64ToInt64", "Float64ToUint64",
	"Float32ToInt8", "Float32ToUint8", "Float32ToInt16", "Float32ToUint16",
	"Float64ToInt8", "Float64ToUint8", "Float64ToInt16", "Float64ToUint16",
	"Int32ToFloat32", "Uint32ToFloat32", "Int64ToFloat32", "Uint64ToFloat32",
	"Int32ToFloat64", "Uint32ToFloat64", "Int64ToFloat64", "Uint64ToFloat64",
	"Int8ToFloat32", "Uint8ToFloat32", "Int16ToFloat32", "Uint16ToFloat32",
	"Int8ToFloat64", "Uint8ToFloat64", "Int16ToFloat64", "Uint16ToFloat64",
}

type floatConversionVector struct {
	Name        string
	Input       uint64
	Want        uint64
	InputOffset int
	InputWidth  int
	OutputWidth int
}

func floatConversionVectors() map[string][]floatConversionVector {
	input32 := func(name string, input uint32, want uint64, outputWidth int) floatConversionVector {
		return floatConversionVector{Name: name, Input: uint64(input), Want: want, InputOffset: 4, InputWidth: 4, OutputWidth: outputWidth}
	}
	input64 := func(name string, input, want uint64, inputOffset, outputWidth int) floatConversionVector {
		return floatConversionVector{Name: name, Input: input, Want: want, InputOffset: inputOffset, InputWidth: 8, OutputWidth: outputWidth}
	}
	f32 := math.Float32bits
	f64 := math.Float64bits
	return map[string][]floatConversionVector{
		"Float32ToInt32": {
			input32("fraction truncates toward zero", f32(19.875), float32ToInt32(19.875), 4),
			input32("negative fraction truncates toward zero", f32(-19.875), float32ToInt32(-19.875), 4),
			input32("minimum signed value", f32(math.MinInt32), 0x80000000, 4),
			input32("largest representable value below signed limit", f32(math.Nextafter32(1<<31, 0)), float32ToInt32(math.Nextafter32(1<<31, 0)), 4),
			input32("positive overflow uses deterministic zero", f32(1<<31), 0, 4),
			input32("NaN uses deterministic zero", 0x7fc12345, 0, 4),
			input32("infinity uses deterministic zero", 0x7f800000, 0, 4),
		},
		"Float32ToUint32": {
			input32("fraction truncates toward zero", f32(19.875), float32ToUint32(19.875), 4),
			input32("negative fraction truncates to zero", f32(-0.875), 0, 4),
			input32("largest representable value below unsigned limit", f32(math.Nextafter32(1<<32, 0)), uint64(uint32(math.Nextafter32(1<<32, 0))), 4),
			input32("unsigned overflow uses deterministic zero", f32(1<<32), 0, 4),
			input32("negative integer uses deterministic zero", f32(-1), 0, 4),
		},
		"Float32ToInt64": {
			input32("fraction truncates toward zero", f32(-8193.75), float32ToInt64(-8193.75), 8),
			input32("minimum signed value", f32(-1<<63), 0x8000000000000000, 8),
			input32("largest representable positive value", f32(math.Nextafter32(1<<63, 0)), float32ToInt64(math.Nextafter32(1<<63, 0)), 8),
			input32("positive overflow uses deterministic zero", f32(1<<63), 0, 8),
			input32("NaN uses deterministic zero", 0x7fc12345, 0, 8),
		},
		"Float32ToUint64": {
			input32("fraction truncates toward zero", f32(8193.75), uint64(8193), 8),
			input32("largest representable value below unsigned limit", f32(math.Nextafter32(1<<64, 0)), uint64(math.Nextafter32(1<<64, 0)), 8),
			input32("unsigned overflow uses deterministic zero", f32(1<<64), 0, 8),
			input32("negative fraction truncates to zero", f32(-0.875), 0, 8),
		},
		"Float64ToInt32": {
			input64("fraction truncates toward zero", f64(19.875), float64ToInt32(19.875), 8, 4),
			input64("negative fraction truncates toward zero", f64(-19.875), float64ToInt32(-19.875), 8, 4),
			input64("minimum signed value", f64(math.MinInt32), 0x80000000, 8, 4),
			input64("largest value below signed limit", f64(math.Nextafter(1<<31, 0)), float64ToInt32(math.Nextafter(1<<31, 0)), 8, 4),
			input64("positive overflow uses deterministic zero", f64(1<<31), 0, 8, 4),
			input64("negative overflow uses deterministic zero", f64(-1<<31-1), 0, 8, 4),
			input64("infinity uses deterministic zero", 0x7ff0000000000000, 0, 8, 4),
		},
		"Float64ToUint32": {
			input64("fraction truncates toward zero", f64(19.875), float64ToUint32(19.875), 8, 4),
			input64("largest value below unsigned limit", f64(math.Nextafter(1<<32, 0)), float64ToUint32(math.Nextafter(1<<32, 0)), 8, 4),
			input64("unsigned overflow uses deterministic zero", f64(1<<32), 0, 8, 4),
			input64("negative fraction truncates to zero", f64(-0.875), 0, 8, 4),
			input64("NaN uses deterministic zero", 0x7ff8123456789abc, 0, 8, 4),
		},
		"Float64ToInt64": {
			input64("fraction truncates toward zero", f64(-8193.75), float64ToInt64(-8193.75), 8, 8),
			input64("minimum signed value", f64(math.MinInt64), 0x8000000000000000, 8, 8),
			input64("largest representable positive value", f64(math.Nextafter(1<<63, 0)), float64ToInt64(math.Nextafter(1<<63, 0)), 8, 8),
			input64("positive overflow uses deterministic zero", f64(1<<63), 0, 8, 8),
			input64("negative overflow uses deterministic zero", f64(-1<<63-2048), 0, 8, 8),
			input64("infinity uses deterministic zero", 0xfff0000000000000, 0, 8, 8),
		},
		"Float64ToUint64": {
			input64("fraction truncates toward zero", f64(8193.75), 8193, 8, 8),
			input64("largest representable value below unsigned limit", f64(math.Nextafter(1<<64, 0)), uint64(math.Nextafter(1<<64, 0)), 8, 8),
			input64("unsigned overflow uses deterministic zero", f64(1<<64), 0, 8, 8),
			input64("negative fraction truncates to zero", f64(-0.875), 0, 8, 8),
			input64("negative integer uses deterministic zero", f64(-1), 0, 8, 8),
		},
		"Float32ToInt8":   floatToSmallIntegerCases(32, 8, true),
		"Float32ToUint8":  floatToSmallIntegerCases(32, 8, false),
		"Float32ToInt16":  floatToSmallIntegerCases(32, 16, true),
		"Float32ToUint16": floatToSmallIntegerCases(32, 16, false),
		"Float64ToInt8":   floatToSmallIntegerCases(64, 8, true),
		"Float64ToUint8":  floatToSmallIntegerCases(64, 8, false),
		"Float64ToInt16":  floatToSmallIntegerCases(64, 16, true),
		"Float64ToUint16": floatToSmallIntegerCases(64, 16, false),
		"Int32ToFloat32":  integerToFloat32Cases(true, 32),
		"Uint32ToFloat32": integerToFloat32Cases(false, 32),
		"Int64ToFloat32":  integerToFloat32Cases(true, 64),
		"Uint64ToFloat32": integerToFloat32Cases(false, 64),
		"Int32ToFloat64":  integerToFloat64Cases(true, 32),
		"Uint32ToFloat64": integerToFloat64Cases(false, 32),
		"Int64ToFloat64":  integerToFloat64Cases(true, 64),
		"Uint64ToFloat64": integerToFloat64Cases(false, 64),
		"Int8ToFloat32":   smallIntegerToFloatCases(8, true, 32),
		"Uint8ToFloat32":  smallIntegerToFloatCases(8, false, 32),
		"Int16ToFloat32":  smallIntegerToFloatCases(16, true, 32),
		"Uint16ToFloat32": smallIntegerToFloatCases(16, false, 32),
		"Int8ToFloat64":   smallIntegerToFloatCases(8, true, 64),
		"Uint8ToFloat64":  smallIntegerToFloatCases(8, false, 64),
		"Int16ToFloat64":  smallIntegerToFloatCases(16, true, 64),
		"Uint16ToFloat64": smallIntegerToFloatCases(16, false, 64),
	}
}

func floatToSmallIntegerCases(sourceWidth, targetWidth int, signed bool) []floatConversionVector {
	values := []float64{-65537.75, -65536, -32769.75, -32768.75, -129.75, -128.75, -1.9, -0.9, 0, 0.9, 1.9, 127.9, 128, 255.9, 256, 32767.9, 32768, 65535.9, 65536, math.Inf(1), math.NaN()}
	cases := make([]floatConversionVector, 0, len(values))
	for _, value := range values {
		inputOffset, inputBytes := 4, 4
		var raw uint64
		if sourceWidth == 32 {
			f := float32(value)
			raw = uint64(math.Float32bits(f))
			value = float64(f)
		} else {
			inputOffset, inputBytes = 8, 8
			raw = math.Float64bits(value)
		}
		var want uint64
		truncated := math.Trunc(value)
		if !math.IsNaN(value) && !math.IsInf(value, 0) {
			if signed {
				minimum, maximum := -float64(uint64(1)<<(targetWidth-1)), float64((uint64(1)<<(targetWidth-1))-1)
				if truncated >= minimum && truncated <= maximum {
					if targetWidth == 8 {
						want = uint64(uint32(int32(int8(value))))
					} else {
						want = uint64(uint32(int32(int16(value))))
					}
				}
			} else {
				maximum := float64((uint64(1) << targetWidth) - 1)
				if truncated >= 0 && truncated <= maximum || value > -1 && truncated == 0 {
					if targetWidth == 8 {
						want = uint64(uint8(value))
					} else {
						want = uint64(uint16(value))
					}
				}
			}
		}
		cases = append(cases, floatConversionVector{Name: "input " + formatInteger(raw), Input: raw, Want: want, InputOffset: inputOffset, InputWidth: inputBytes, OutputWidth: 4})
	}
	return cases
}

func smallIntegerToFloatCases(sourceWidth int, signed bool, targetWidth int) []floatConversionVector {
	values := []uint64{0, 1, 127, 128, 255}
	if sourceWidth == 16 {
		values = []uint64{0, 1, 0x7fff, 0x8000, 0xffff}
	}
	if signed {
		values = []uint64{0, 1, ^uint64(0)}
		if sourceWidth == 8 {
			values = append(values, 0x80, 0x7f)
		} else {
			values = append(values, 0x8000, 0x7fff)
		}
	}
	cases := make([]floatConversionVector, 0, len(values))
	for _, raw := range values {
		var value int64
		if signed {
			if sourceWidth == 8 {
				value = int64(int8(raw))
			} else {
				value = int64(int16(raw))
			}
		} else if sourceWidth == 8 {
			value = int64(uint8(raw))
		} else {
			value = int64(uint16(raw))
		}
		input := uint64(uint32(value))
		var want uint64
		if targetWidth == 32 {
			want = uint64(math.Float32bits(float32(value)))
		} else {
			want = math.Float64bits(float64(value))
		}
		cases = append(cases, floatConversionVector{Name: "input " + formatInteger(input), Input: input, Want: want, InputOffset: 4, InputWidth: 4, OutputWidth: targetWidth / 8})
	}
	return cases
}

func float32ToInt32(value float32) uint64 { return uint64(uint32(int32(value))) }

func float32ToUint32(value float32) uint64 { return uint64(uint32(value)) }

func float32ToInt64(value float32) uint64 { return uint64(int64(value)) }

func float64ToInt32(value float64) uint64 { return uint64(uint32(int32(value))) }

func float64ToUint32(value float64) uint64 { return uint64(uint32(value)) }

func float64ToInt64(value float64) uint64 { return uint64(int64(value)) }

func integerToFloat32Cases(signed bool, inputWidth int) []floatConversionVector {
	var values []uint64
	switch {
	case signed && inputWidth == 32:
		values = []uint64{0, 1, 1<<24 + 1, ^uint64(0), 0x80000000, math.MaxInt32}
	case signed:
		values = []uint64{0, 1, 1<<53 + 1, ^uint64(0), 0x8000000000000000, math.MaxInt64}
	case inputWidth == 32:
		values = []uint64{0, 1, 1<<24 + 1, 1 << 31, math.MaxUint32}
	default:
		values = []uint64{0, 1, 1<<53 + 1, 1 << 63, math.MaxUint64}
	}
	cases := make([]floatConversionVector, 0, len(values))
	for _, raw := range values {
		inputOffset, inputBytes := 4, 4
		var converted float32
		if inputWidth == 64 {
			inputOffset, inputBytes = 8, 8
			if signed {
				converted = float32(int64(raw))
			} else {
				converted = float32(raw)
			}
		} else if signed {
			value := int32(raw)
			raw = uint64(uint32(value))
			converted = float32(value)
		} else {
			raw = uint64(uint32(raw))
			converted = float32(uint32(raw))
		}
		cases = append(cases, floatConversionVector{
			Name: "input " + formatInteger(raw), Input: raw, Want: uint64(math.Float32bits(converted)),
			InputOffset: inputOffset, InputWidth: inputBytes, OutputWidth: 4,
		})
	}
	return cases
}

func integerToFloat64Cases(signed bool, inputWidth int) []floatConversionVector {
	var values []uint64
	switch {
	case signed && inputWidth == 32:
		values = []uint64{0, 1, 1<<24 + 1, ^uint64(0), 0x80000000, math.MaxInt32}
	case signed:
		values = []uint64{0, 1, 1<<53 + 1, ^uint64(0), 0x8000000000000000, math.MaxInt64}
	case inputWidth == 32:
		values = []uint64{0, 1, 1<<24 + 1, 1 << 31, math.MaxUint32}
	default:
		values = []uint64{0, 1, 1<<53 + 1, 1 << 63, math.MaxUint64}
	}
	cases := make([]floatConversionVector, 0, len(values))
	for _, raw := range values {
		inputOffset, inputBytes := 4, 4
		var converted float64
		if inputWidth == 64 {
			inputOffset, inputBytes = 8, 8
			if signed {
				converted = float64(int64(raw))
			} else {
				converted = float64(raw)
			}
		} else if signed {
			value := int32(raw)
			raw = uint64(uint32(value))
			converted = float64(value)
		} else {
			raw = uint64(uint32(raw))
			converted = float64(uint32(raw))
		}
		cases = append(cases, floatConversionVector{
			Name: "input " + formatInteger(raw), Input: raw, Want: math.Float64bits(converted),
			InputOffset: inputOffset, InputWidth: inputBytes, OutputWidth: 8,
		})
	}
	return cases
}

func formatInteger(value uint64) string {
	return "0x" + strconv.FormatUint(value, 16)
}

func TestCompileFloatNumericConversionBTFELFRoundTrip(t *testing.T) {
	for _, entry := range floatNumericConversionEntries {
		entry := entry
		t.Run(entry, func(t *testing.T) {
			object, err := testCompileObject("testdata/numeric.go", entry, ebpf.XDP,
				&Options{License: "GPL", EnableBTF: true})
			if err != nil {
				t.Fatalf("compile BTF object: %v", err)
			}
			collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
			if err != nil {
				t.Fatalf("parse BTF object: %v", err)
			}
			program := collection.Programs[entry]
			if program == nil || len(program.Instructions) == 0 {
				t.Fatalf("BTF object has no executable %s program", entry)
			}
		})
	}
}

func TestFloatNumericConversionHostReferences(t *testing.T) {
	for entry, vectors := range floatConversionVectors() {
		if len(vectors) == 0 {
			t.Errorf("%s has no conversion vectors", entry)
		}
		for _, vector := range vectors {
			if vector.InputWidth != 4 && vector.InputWidth != 8 || vector.OutputWidth != 4 && vector.OutputWidth != 8 {
				t.Errorf("%s/%s has invalid input/output width %d/%d", entry, vector.Name, vector.InputWidth, vector.OutputWidth)
			}
			if got := hostFloatConversion(entry, vector.Input); got != vector.Want {
				t.Errorf("%s/%s host reference = %#x, want %#x", entry, vector.Name, got, vector.Want)
			}
		}
	}
}

func hostFloatConversion(entry string, input uint64) uint64 {
	parts := strings.Split(entry, "To")
	if len(parts) != 2 {
		return 0
	}
	sourceWidth, err := strconv.Atoi(strings.TrimPrefix(parts[0], "Float"))
	if err != nil {
		integerWidth, signed, ok := integerTypeWidth(parts[0])
		if !ok {
			return 0
		}
		targetWidth, err := strconv.Atoi(strings.TrimPrefix(parts[1], "Float"))
		if err != nil {
			return 0
		}
		if !signed && integerWidth == 64 {
			if targetWidth == 32 {
				return uint64(math.Float32bits(float32(input)))
			}
			return math.Float64bits(float64(input))
		}
		var value int64
		if signed {
			switch integerWidth {
			case 8:
				value = int64(int8(input))
			case 16:
				value = int64(int16(input))
			case 32:
				value = int64(int32(input))
			case 64:
				value = int64(input)
			}
		} else {
			switch integerWidth {
			case 8:
				value = int64(uint8(input))
			case 16:
				value = int64(uint16(input))
			case 32:
				value = int64(uint32(input))
			}
		}
		if targetWidth == 32 {
			return uint64(math.Float32bits(float32(value)))
		}
		return math.Float64bits(float64(value))
	}

	var value float64
	if sourceWidth == 32 {
		value = float64(math.Float32frombits(uint32(input)))
	} else {
		value = math.Float64frombits(input)
	}
	targetWidth, signed, ok := integerTypeWidth(parts[1])
	if !ok || math.IsNaN(value) || math.IsInf(value, 0) {
		return 0
	}
	truncated := math.Trunc(value)
	if signed {
		minimum := -math.Ldexp(1, targetWidth-1)
		limit := math.Ldexp(1, targetWidth-1)
		if truncated < minimum || truncated >= limit {
			return 0
		}
	} else if truncated < 0 || truncated >= math.Ldexp(1, targetWidth) {
		return 0
	}
	switch targetWidth {
	case 8:
		if signed {
			return uint64(uint32(int32(int8(value))))
		}
		return uint64(uint8(value))
	case 16:
		if signed {
			return uint64(uint32(int32(int16(value))))
		}
		return uint64(uint16(value))
	case 32:
		if signed {
			return uint64(uint32(int32(value)))
		}
		return uint64(uint32(value))
	case 64:
		if signed {
			return uint64(int64(value))
		}
		return uint64(value)
	default:
		return 0
	}
}

func integerTypeWidth(name string) (int, bool, bool) {
	signed := strings.HasPrefix(name, "Int")
	widthText := strings.TrimPrefix(strings.TrimPrefix(name, "Int"), "Uint")
	width, err := strconv.Atoi(widthText)
	return width, signed, err == nil && (width == 8 || width == 16 || width == 32 || width == 64)
}

func TestCompilePackageGlobals(t *testing.T) {
	root := materializeModule(t, "globals_package")
	stateFile := filepath.Join(root, "app", "kernel", "state.go")
	object, err := CompileObject(stateFile, "ReadGlobals", ebpf.XDP, &Options{License: "GPL"})
	if err != nil {
		t.Fatalf("compile ReadGlobals object: %v", err)
	}
	read, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("parse ReadGlobals ELF: %v", err)
	}
	if read.Programs["ReadGlobals"] == nil {
		t.Fatal("collection has no ReadGlobals program")
	}
	if _, ok := read.Maps[".rodata"]; !ok {
		t.Fatalf("GlobalStateRead maps = %v, want initialized .rodata", mapsNames(read.Maps))
	}
	if _, ok := read.Maps[".bss"]; ok {
		t.Fatalf("GlobalStateRead unexpectedly references .bss: %v", mapsNames(read.Maps))
	}
	rodataMap := read.Maps[".rodata"]
	if rodataMap.Flags&(1<<7) == 0 {
		t.Fatalf(".rodata flags = %#x, want BPF_F_RDONLY_PROG", rodataMap.Flags)
	}
	data := rodataMap.Contents
	if len(data) != 1 {
		t.Fatalf(".rodata contents = %v, want one initialized map value", data)
	}
	initial, ok := data[0].Value.([]byte)
	if !ok {
		t.Fatalf(".rodata initial value has type %T, want []byte", data[0].Value)
	}
	if len(initial) != 32 {
		t.Fatalf(".rodata initial value = % x, length %d; want 32 bytes", initial, len(initial))
	}
	want := make([]byte, 32)
	binary.LittleEndian.PutUint32(want[0:], 9)   // initial
	binary.LittleEndian.PutUint32(want[4:], 12)  // derived after package initialization
	binary.LittleEndian.PutUint32(want[8:], 5)   // config.Count
	want[12] = 2                                 // config.Mode
	binary.LittleEndian.PutUint16(want[14:], 3)  // config.Limits[0]
	binary.LittleEndian.PutUint16(want[16:], 7)  // config.Limits[1]
	binary.LittleEndian.PutUint32(want[20:], 24) // imported policy.Derived after dependency init
	binary.LittleEndian.PutUint32(want[24:], 6)  // policy.Seed
	binary.LittleEndian.PutUint32(want[28:], 24) // policy.Derived after init
	if !bytes.Equal(initial, want) {
		t.Fatalf(".rodata bytes = % x, want % x", initial, want)
	}
	initialVariable := read.Variables["initial"]
	if initialVariable == nil || !initialVariable.Constant() {
		t.Fatalf("initial variable = %v, want a .rodata variable; available variables = %v", initialVariable, read.Variables)
	}
	if err := initialVariable.Set(uint32(33)); err != nil {
		t.Fatalf("VariableSpec.Set() for .rodata global: %v", err)
	}
	if binary.LittleEndian.Uint32(initialVariable.Value) != 33 {
		t.Fatalf("rewritten .rodata initial = %v, want uint32(33)", initialVariable.Value)
	}

	write, err := CompileCollection(stateFile, "WriteGlobals", ebpf.XDP)
	if err != nil {
		t.Fatalf("compile WriteGlobals: %v", err)
	}
	if write.Programs["WriteGlobals"] == nil {
		t.Fatal("collection has no WriteGlobals program")
	}
	if write.Maps[".bss"] == nil {
		t.Errorf("WriteGlobals maps = %v, want .bss", mapsNames(write.Maps))
	}
	if write.Maps[".bss"].ValueSize != 4 || len(write.Maps[".bss"].Contents) != 0 {
		t.Errorf(".bss map = %#v, want four zero-initialized bytes without ELF file contents", write.Maps[".bss"])
	}

	program, err := CompileFile(stateFile, "ReadGlobals", ebpf.XDP)
	if err == nil || program != nil || !strings.Contains(err.Error(), "use CompileCollection or CompileObject") {
		t.Fatalf("CompileFile() = (%v, %v), want a global-state API diagnostic", program, err)
	}
}

func TestCompilePackageGlobalsRejectUnsupportedInitAtSource(t *testing.T) {
	root := materializeModule(t, "globals_init_unsupported")
	stateFile := filepath.Join(root, "app", "kernel", "state.go")
	collection, err := CompileCollection(stateFile, "ReadInitializedGlobal", ebpf.XDP)
	if err == nil || collection != nil {
		t.Fatalf("CompileCollection() = (%v, %v), want source-located unsupported-init error", collection, err)
	}
	if !strings.Contains(err.Error(), "state.go:") || !strings.Contains(err.Error(), "os.Getpid") {
		t.Fatalf("CompileCollection() error = %v, want source-located rejection of impure calculate() in init", err)
	}
}

func TestCompilePackageELFsSharesGlobalStorageAcrossEntries(t *testing.T) {
	root := materializeModule(t, "globals_package")
	directory := filepath.Join(root, "app", "kernel")
	objects, err := CompilePackageELFs(directory, nil, "", &Options{License: "GPL"})
	if err != nil {
		t.Fatalf("CompilePackageELFs(): %v", err)
	}
	if len(objects) != 1 {
		t.Fatalf("package ELF count = %d, want one", len(objects))
	}
	collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(objects[0].Object))
	if err != nil {
		t.Fatalf("parse package ELF through Cilium: %v", err)
	}
	if len(collection.Programs) != 5 {
		t.Fatalf("package ELF programs = %v, want five independent entries", collection.Programs)
	}
	if len(collection.Maps) != 3 || collection.Maps[".rodata"] == nil || collection.Maps[".data"] == nil || collection.Maps[".bss"] == nil {
		t.Fatalf("package ELF maps = %v, want shared .rodata, .data, and .bss", mapsNames(collection.Maps))
	}
	if collection.Maps[".rodata"].ValueSize != 32 || collection.Maps[".data"].ValueSize != 4 || collection.Maps[".bss"].ValueSize != 4 {
		t.Fatalf("package data map sizes = .rodata:%d .data:%d .bss:%d, want 32, 4, and 4", collection.Maps[".rodata"].ValueSize, collection.Maps[".data"].ValueSize, collection.Maps[".bss"].ValueSize)
	}
	for name, want := range map[string][]string{
		"ReadGlobals":      {".rodata"},
		"WriteGlobals":     {".bss", ".data"},
		"ReadCounter":      {".bss"},
		"ReadImported":     {".rodata"},
		"ReadPolicyGlobal": {".rodata"},
	} {
		program := collection.Programs[name]
		if program == nil || program.Type != ebpf.XDP {
			t.Fatalf("package ELF program %q = %#v, want independent XDP program", name, program)
		}
		got := make(map[string]bool)
		for _, instruction := range program.Instructions {
			if instruction.IsLoadFromMap() {
				got[instruction.Reference()] = true
			}
		}
		if len(got) != len(want) {
			t.Errorf("program %q map references = %v, want %v", name, got, want)
			continue
		}
		for _, reference := range want {
			if !got[reference] {
				t.Errorf("program %q does not reference shared %s map", name, reference)
			}
		}
	}
}

func TestGlobalOrParameterRootIRUsesValueIDs(t *testing.T) {
	global := &GlobalIR{Name: "counter"}
	fn := &FunctionIR{Values: []*ValueIR{
		nil,
		{ID: 1, Kind: ValGlobal, Global: global},
		{ID: 2, Kind: ValParam},
		{ID: 3, Kind: ValInstr, Def: &InstructionIR{
			ID: 3, Operation: IROpFieldAddr, Args: []ValueID{1},
		}},
		{ID: 4, Kind: ValInstr, Def: &InstructionIR{
			ID: 4, Operation: IROpPhi,
			PhiEdges: []PhiEdgeIR{{Value: 1}, {Value: 3}},
		}},
	}}

	gotGlobal, gotParameter, ok := globalOrParameterRootIR(fn, 3, make(map[ValueID]bool))
	if !ok || gotGlobal != global || gotParameter != NoValue {
		t.Fatalf("field address root = (%v, %d, %t), want (%p, 0, true)", gotGlobal, gotParameter, ok, global)
	}
	gotGlobal, gotParameter, ok = globalOrParameterRootIR(fn, 4, make(map[ValueID]bool))
	if !ok || gotGlobal != global || gotParameter != NoValue {
		t.Fatalf("same-root phi = (%v, %d, %t), want (%p, 0, true)", gotGlobal, gotParameter, ok, global)
	}
	fn.Values = append(fn.Values, &ValueIR{ID: 5, Kind: ValInstr, Def: &InstructionIR{
		ID: 5, Operation: IROpPhi,
		PhiEdges: []PhiEdgeIR{{Value: 1}, {Value: 2}},
	}})
	gotGlobal, gotParameter, ok = globalOrParameterRootIR(fn, 5, make(map[ValueID]bool))
	if ok || gotGlobal != nil || gotParameter != NoValue {
		t.Fatalf("mixed-root phi = (%v, %d, %t), want no proven root", gotGlobal, gotParameter, ok)
	}
}

func TestModifiedPackageGlobalsIRPropagatesThroughCalls(t *testing.T) {
	global := &GlobalIR{Name: "counter"}
	callee := &FunctionIR{
		Params: []ValueID{1},
		Values: []*ValueIR{
			nil,
			{ID: 1, Kind: ValParam},
			{ID: 2, Kind: ValInstr, Def: &InstructionIR{
				ID: 2, Operation: IROpStore, Args: []ValueID{1},
			}},
		},
		Blocks: []*BlockIR{{Instructions: []*InstructionIR{{
			ID: 2, Operation: IROpStore, Args: []ValueID{1},
		}}}},
	}
	caller := &FunctionIR{
		Values: []*ValueIR{
			nil,
			{ID: 1, Kind: ValGlobal, Global: global},
			{ID: 2, Kind: ValInstr, Def: &InstructionIR{
				ID: 2, Operation: IROpCall, Call: &CallCommonIR{
					StaticCallee: callee, Args: []ValueID{1},
				},
			}},
		},
		Blocks: []*BlockIR{{Instructions: []*InstructionIR{{
			ID: 2, Operation: IROpCall, Call: &CallCommonIR{
				StaticCallee: callee, Args: []ValueID{1},
			},
		}}}},
	}

	modified := modifiedPackageGlobalsIR([]*FunctionIR{caller, callee})
	if !modified[global] {
		t.Fatal("callee write through a parameter was not propagated to the package global")
	}
}

func TestGlobalLayoutStoresNativeAddresses(t *testing.T) {
	global := &GlobalIR{Name: "counter"}
	layout := newGlobalLayout()
	want := globalAddress{Section: ".bss", Offset: 8, Size: 4, Alignment: 4}
	layout.SetAddress(global, want)
	layout.MarkUsed(global)

	got, ok := layout.Address(global)
	if !ok || got != want {
		t.Fatalf("addressIR() = (%+v, %t), want (%+v, true)", got, ok, want)
	}
	if !layout.HasUsedGlobals() {
		t.Fatal("hasUsedGlobals() = false after marking a native global with a section")
	}
}

func TestRodataBuilderDedupAlignAndEmpty(t *testing.T) {
	empty := newRodataBuilder(nil)
	if _, ok := empty.Section(); ok {
		t.Fatal("empty rodataBuilder unexpectedly emitted a .rodata section")
	}

	b := newRodataBuilder(nil)
	off1, err := b.Intern(1, []byte("0123456789abcdefX")) // 17 bytes
	if err != nil || off1 != 0 {
		t.Fatalf("intern(17-byte string) = (%d, %v), want (0, nil)", off1, err)
	}
	offDup, err := b.Intern(1, []byte("0123456789abcdefX"))
	if err != nil || offDup != off1 {
		t.Fatalf("duplicate intern = (%d, %v), want (%d, nil)", offDup, err, off1)
	}
	arrBytes, align, ok := serializeRodataScalarArray(types.Typ[types.Uint32], make([]int64, 64), binary.LittleEndian)
	if !ok || align != 4 || len(arrBytes) != 256 {
		t.Fatalf("serializeRodataScalarArray([64]uint32) = (len=%d, align=%d, ok=%v), want (256, 4, true)", len(arrBytes), align, ok)
	}
	off2, err := b.Intern(align, arrBytes)
	if err != nil || off2 != 20 {
		t.Fatalf("intern([64]uint32 after 17-byte string) = (%d, %v), want (20, nil)", off2, err)
	}
	sec, ok := b.Section()
	if !ok || sec.Name != ".rodata" || sec.Align != 4 || len(sec.Data) != 276 {
		t.Fatalf("rodata section = (%+v, %v), want name=.rodata align=4 len=276", sec, ok)
	}
}

func TestRodataELFProperties(t *testing.T) {
	// Deduplication & instruction budget: 4 lookups into 256-byte pop8tab -> 256-byte .rodata, < 250 insns.
	obj, err := testCompileObject("testdata/stdlib.go", "StdlibBitsOnesCount32", ebpf.XDP, &Options{License: "GPL"})
	if err != nil {
		t.Fatalf("compile StdlibBitsOnesCount32: %v", err)
	}
	spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(obj))
	if err != nil {
		t.Fatalf("load StdlibBitsOnesCount32 spec: %v", err)
	}
	ro := spec.Maps[".rodata"]
	if ro == nil || ro.ValueSize != 256 {
		t.Fatalf("StdlibBitsOnesCount32 .rodata = %+v, want ValueSize=256", ro)
	}
	if insns := len(spec.Programs["StdlibBitsOnesCount32"].Instructions); insns >= 250 {
		t.Fatalf("StdlibBitsOnesCount32 program.insns = %d, want < 250", insns)
	}

	// Alignment: 17-byte string + [64]uint32 -> array at offset 20 and emits LDXW.
	alignObj, err := testCompileObject("testdata/stdlib.go", "RodataStringAndUint32Array", ebpf.XDP, &Options{License: "GPL"})
	if err != nil {
		t.Fatalf("compile RodataStringAndUint32Array: %v", err)
	}
	alignSpec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(alignObj))
	if err != nil {
		t.Fatalf("load RodataStringAndUint32Array spec: %v", err)
	}
	if ro := alignSpec.Maps[".rodata"]; ro == nil || ro.ValueSize != 276 {
		t.Fatalf("RodataStringAndUint32Array .rodata = %+v, want ValueSize=276 (17 + 3 pad + 256)", ro)
	}
	foundOffset20 := false
	foundLDXW := false
	for _, ins := range alignSpec.Programs["RodataStringAndUint32Array"].Instructions {
		if ins.IsLoadFromMap() && ins.Reference() == ".rodata" && uint64(ins.Constant)>>32 == 20 {
			foundOffset20 = true
		}
		if ins.OpCode.Class() == asm.LdXClass && ins.OpCode.Mode() == asm.MemMode && ins.OpCode.Size() == asm.Word {
			foundLDXW = true
		}
	}
	if !foundOffset20 || !foundLDXW {
		t.Fatalf("RodataStringAndUint32Array foundOffset20=%v foundLDXW=%v, want both true", foundOffset20, foundLDXW)
	}

	// Constant-index folding: constStr[5] folds to immediate with no .rodata map.
	foldObj, err := testCompileObject("testdata/stdlib.go", "RodataConstIndexFold", ebpf.XDP, &Options{License: "GPL"})
	if err != nil {
		t.Fatalf("compile RodataConstIndexFold: %v", err)
	}
	foldSpec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(foldObj))
	if err != nil {
		t.Fatalf("load RodataConstIndexFold spec: %v", err)
	}
	if _, exists := foldSpec.Maps[".rodata"]; exists {
		t.Fatalf("RodataConstIndexFold emitted unexpected .rodata map")
	}

	// Mutability guard: written package-level [32]uint32 stays in .data, not .rodata.
	mutObj, err := testCompileObject("testdata/stdlib.go", "RodataMutableArrayNotFrozen", ebpf.XDP, &Options{License: "GPL"})
	if err != nil {
		t.Fatalf("compile RodataMutableArrayNotFrozen: %v", err)
	}
	mutSpec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(mutObj))
	if err != nil {
		t.Fatalf("load RodataMutableArrayNotFrozen spec: %v", err)
	}
	if _, exists := mutSpec.Maps[".rodata"]; exists {
		t.Fatalf("RodataMutableArrayNotFrozen placed mutable array in .rodata")
	}
	if mutSpec.Maps[".data"] == nil {
		t.Fatalf("RodataMutableArrayNotFrozen missing expected .data map")
	}
}

func TestCompileBoundedNativeGoMaps(t *testing.T) {
	for _, entry := range []string{
		"NativeGoMapLookup",
		"NativeGoMapPaddedStructKey",
		"NativeGoMapPaddedStructKeyRange",
		"NativeGoMapArrayKey",
		"NativeGoMapFloatSignedZero",
		"NativeGoMapFloatNaNKey",
		"NativeGoMapOverwriteDelete",
		"NativeGoMapClearAndLength",
		"NativeGoMapAbsentValue",
		"NativeGoMapBranchBound",
		"NativeGoMapIdentityThroughAlias",
		"NativeGoMapReadOnlyRangeSum",
		"NativeGoMapDeleteCurrentDuringRange",
		"NativeGoMapDeleteFutureDuringRange",
		"NativeGoMapInsertDuringRange",
		"NativeGoMapUpdateCurrentDuringRange",
		"NativeGoMapBoundedPopulation",
		"NativeGoMapBoundedLifecycle",
		"NativeNilGoMapReads",
	} {
		t.Run(entry, func(t *testing.T) {
			program, err := testCompileFile("testdata/structs.go", entry, ebpf.XDP)
			if err != nil {
				t.Fatalf("compile bounded Go map entry: %v", err)
			}
			if program == nil || program.Type != ebpf.XDP || len(program.Instructions) == 0 {
				t.Fatalf("program = %#v, want nonempty XDP program", program)
			}
		})
	}
}

func TestCompileObjectNativeGoMapAggregateKeys(t *testing.T) {
	for _, entry := range []string{"NativeGoMapPaddedStructKey", "NativeGoMapPaddedStructKeyRange", "NativeGoMapArrayKey", "NativeGoMapFloatSignedZero", "NativeGoMapFloatNaNKey"} {
		t.Run(entry, func(t *testing.T) {
			object, err := testCompileObject("testdata/structs.go", entry, ebpf.XDP, &Options{License: "GPL", EnableBTF: true})
			if err != nil {
				t.Fatalf("CompileObject() error = %v", err)
			}
			collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
			if err != nil {
				t.Fatalf("parse compiled object: %v", err)
			}
			program := collection.Programs[entry]
			if program == nil || len(program.Instructions) == 0 {
				t.Fatalf("object program = %#v, want non-empty entry %q", program, entry)
			}
			if len(collection.Maps) != 0 {
				t.Fatalf("object maps = %v, want invocation-local Go map storage", mapKeys(collection.Maps))
			}
			if _, err := collection.Types.AnyTypeByName("ruraq_func_0"); err != nil {
				t.Fatalf("object has no BTF entry function: %v", err)
			}
		})
	}
}

func TestCompileNativeGoMapRejectsUnboundedMutation(t *testing.T) {
	program, err := testCompileFile("testdata/structs.go", "NativeGoMapUpdateInLoopRejected", ebpf.XDP)
	if err == nil || program != nil || !strings.Contains(err.Error(), "map cardinality is unbounded") || !strings.Contains(err.Error(), "structs.go:") {
		t.Fatalf("CompileFile() = (%v, %v), want source-located unbounded map-growth rejection", program, err)
	}
}

func TestCompileNativeGoMapRejectsTableAboveStackBudget(t *testing.T) {
	program, err := testCompileFile("testdata/structs.go", "NativeGoMapPopulationExceedsStackRejected", ebpf.XDP)
	if err == nil || program != nil || !strings.Contains(err.Error(), "native map table exceeds the 512-byte stack budget") || !strings.Contains(err.Error(), "structs.go:") {
		t.Fatalf("CompileFile() = (%v, %v), want source-located map resource rejection", program, err)
	}
}

func TestCompileNilGoMapUpdateRejectsUnwinding(t *testing.T) {
	program, err := testCompileFile("testdata/structs.go", "NativeNilGoMapUpdateRejected", ebpf.XDP)
	if err == nil || program != nil || !strings.Contains(err.Error(), "assignment to a nil Go map panics") || !strings.Contains(err.Error(), "structs.go:") {
		t.Fatalf("CompileFile() = (%v, %v), want source-located nil-map panic rejection", program, err)
	}
}

func TestNativeGoMapBoundedPopulationHostReference(t *testing.T) {
	values := make(map[uint32]uint32, 1)
	for index := uint32(0); index < 32; index++ {
		values[index] = index + 1
	}
	want := []uint32{32, 32}
	got := []uint32{uint32(len(values)), values[31]}
	if !reflect.DeepEqual(got, want) {
		t.Fatalf("native Go map reference = %v, want %v", got, want)
	}
}

func TestNativeGoMapBoundedLifecycleHostReference(t *testing.T) {
	values := make(map[uint32]uint32, 1)
	for index := uint32(0); index < 32; index++ {
		values[index] = index + 1
	}
	if got := len(values); got != 32 {
		t.Fatalf("map length before delete = %d, want 32", got)
	}
	delete(values, 7)
	if _, present := values[7]; present {
		t.Fatal("deleted key 7 is still present")
	}
	clear(values)
	if got := uint32(len(values)); got != 0 {
		t.Fatalf("map length after clear = %d, want 0", got)
	}
	const wantOutput = uint32(0)
	if got := uint32(len(values)); got != wantOutput {
		t.Fatalf("host reference output = %d, want %d", got, wantOutput)
	}
}

func TestNativeGoMapRangeMutationHostReferences(t *testing.T) {
	t.Run("delete current entry", func(t *testing.T) {
		values := map[uint32]uint32{3: 30, 5: 50}
		var count, sum uint32
		for key, value := range values {
			count++
			sum += key + value
			delete(values, key)
		}
		if count != 2 || sum != 88 || len(values) != 0 {
			t.Fatalf("delete-current range = count %d, sum %d, len %d; want 2, 88, 0", count, sum, len(values))
		}
	})

	t.Run("delete not-yet-visited entry", func(t *testing.T) {
		for iteration := 0; iteration < 32; iteration++ {
			values := map[uint32]uint32{3: 30, 5: 50}
			var count, sum uint32
			for key := range values {
				count++
				sum += key
				if key == 3 {
					delete(values, 5)
				}
			}
			if (count != 1 && count != 2) || (sum != 3 && sum != 8) || len(values) != 1 {
				t.Fatalf("delete-future range = count %d, sum %d, len %d", count, sum, len(values))
			}
			if _, hasThree := values[3]; !hasThree {
				t.Fatal("delete-future range removed the wrong key")
			}
			if _, hasFive := values[5]; hasFive {
				t.Fatal("delete-future range retained deleted key 5")
			}
		}
	})

	t.Run("insert during range", func(t *testing.T) {
		for iteration := 0; iteration < 32; iteration++ {
			values := map[uint32]uint32{3: 30, 5: 50}
			var count, sum uint32
			for key, value := range values {
				count++
				sum += key + value
				if key == 3 {
					values[9] = 90
				}
			}
			if (count != 2 && count != 3) || (sum != 88 && sum != 187) || len(values) != 3 {
				t.Fatalf("insert-during range = count %d, sum %d, len %d", count, sum, len(values))
			}
		}
	})

	t.Run("update current entry", func(t *testing.T) {
		values := map[uint32]uint32{3: 30, 5: 50}
		var count, sum uint32
		for key, value := range values {
			values[key] = value + 1
			count++
			sum += values[key]
		}
		if count != 2 || sum != 82 || len(values) != 2 {
			t.Fatalf("update-current range = count %d, sum %d, len %d; want 2, 82, 2", count, sum, len(values))
		}
	})
}

func TestNativeGoMapPaddedStructKeyHostReference(t *testing.T) {
	values := make(map[struct {
		Prefix uint8
		Value  uint32
		Suffix int16
	}]uint32, 1)
	first := struct {
		Prefix uint8
		Value  uint32
		Suffix int16
	}{Prefix: 3, Value: 0x11223344, Suffix: -7}
	values[first] = 11
	second := struct {
		Prefix uint8
		Value  uint32
		Suffix int16
	}{}
	second.Suffix = -7
	second.Value = 0x11223344
	second.Prefix = 3
	values[second] = 22
	lookup := first
	value, present := values[lookup]
	presentWord := uint32(0)
	if present {
		presentWord = 1
	}
	got := []uint32{uint32(len(values)), value, presentWord}
	want := []uint32{1, 22, 1}
	if !reflect.DeepEqual(got, want) {
		t.Fatalf("native Go padded-key reference = %v, want %v", got, want)
	}
}

func TestNativeGoMapPaddedStructKeyRangeHostReference(t *testing.T) {
	type key struct {
		Prefix uint8
		Value  uint32
		Suffix int16
	}
	values := map[key]uint32{{Prefix: 3, Value: 7, Suffix: 2}: 11}
	var got uint32
	for item, value := range values {
		got += uint32(item.Prefix) + item.Value + uint32(item.Suffix) + value
	}
	const want = uint32(23)
	if got != want {
		t.Fatalf("native Go struct-key range sum = %d, want %d", got, want)
	}
}

func TestNativeGoMapArrayKeyHostReference(t *testing.T) {
	type key [2]uint16
	values := make(map[key]uint32, 1)
	lookup := key{3, 7}
	values[lookup] = 11
	alias := values
	lookup[0] = 99
	alias[key{3, 7}] = 22
	value, present := values[key{3, 7}]
	_, mutatedKeyPresent := values[lookup]
	presentWord, mutatedKeyPresentWord := uint32(0), uint32(0)
	if present {
		presentWord = 1
	}
	if mutatedKeyPresent {
		mutatedKeyPresentWord = 1
	}
	got := []uint32{uint32(len(values)), value, presentWord, mutatedKeyPresentWord}
	want := []uint32{1, 22, 1, 0}
	if !reflect.DeepEqual(got, want) {
		t.Fatalf("native Go array-key reference = %v, want %v", got, want)
	}
}

func TestNativeGoMapFloatSignedZeroHostReference(t *testing.T) {
	values := make(map[float32]uint32, 1)
	values[math.Float32frombits(0)] = 11
	values[math.Float32frombits(0x80000000)] = 22
	value, present := values[math.Float32frombits(0)]
	presentValue := uint32(0)
	if present {
		presentValue = 1
	}
	got := []uint32{uint32(len(values)), value, presentValue}
	want := []uint32{1, 22, 1}
	if !reflect.DeepEqual(got, want) {
		t.Fatalf("native Go signed-zero-key reference = %v, want %v", got, want)
	}
}

func TestNativeGoMapFloatNaNKeyHostReference(t *testing.T) {
	values := make(map[float64]uint32, 1)
	nan := math.Float64frombits(0x7ff8000000000001)
	values[nan] = 11
	values[nan] = 22
	value, present := values[nan]
	presentValue := uint32(0)
	if present {
		presentValue = 1
	}
	got := []uint32{uint32(len(values)), value, presentValue}
	want := []uint32{2, 0, 0}
	if !reflect.DeepEqual(got, want) {
		t.Fatalf("native Go NaN-key reference = %v, want %v", got, want)
	}
}

func TestPlanGoMapKeyPartsIncludesFloatFieldsAndExcludesPadding(t *testing.T) {
	sizes := types.SizesFor("gc", "amd64")
	keyType := types.NewStruct([]*types.Var{
		types.NewField(token.NoPos, nil, "Prefix", types.Typ[types.Uint8], false),
		types.NewField(token.NoPos, nil, "Small", types.Typ[types.Float32], false),
		types.NewField(token.NoPos, nil, "Large", types.Typ[types.Float64], false),
	}, []string{"", "", ""})

	parts, ok := bpf.PlanGoMapKeyParts(keyType, sizes)
	if !ok {
		t.Fatal("planGoMapKeyParts() rejected a comparable struct containing float32 and float64 fields")
	}
	want := []bpf.GoMapKeyPart{
		{Offset: 0, Size: 1, Typ: types.Typ[types.Uint8]},
		{Offset: 4, Size: 4, Typ: types.Typ[types.Float32]},
		{Offset: 8, Size: 8, Typ: types.Typ[types.Float64]},
	}
	if len(parts) != len(want) {
		t.Fatalf("key parts = %+v, want %+v", parts, want)
	}
	for index := range want {
		if parts[index].Offset != want[index].Offset || parts[index].Size != want[index].Size ||
			!types.Identical(parts[index].Typ, want[index].Typ) {
			t.Errorf("key part %d = %+v, want %+v", index, parts[index], want[index])
		}
	}
}

func TestPlanGoMapKeyPartsSupportsScalarFloatWidths(t *testing.T) {
	sizes := types.SizesFor("gc", "amd64")
	for _, typ := range []types.Type{types.Typ[types.Float32], types.Typ[types.Float64]} {
		parts, ok := bpf.PlanGoMapKeyParts(typ, sizes)
		if !ok || len(parts) != 1 || parts[0].Offset != 0 || parts[0].Size != scalarWidth(typ)/8 {
			t.Errorf("planGoMapKeyParts(%s) = (%+v, %t), want one width-matched part", typ, parts, ok)
		}
	}
}

func TestCompileNativeGoMapFloatKeyAvoidsCalleeSavedScratch(t *testing.T) {
	masks := map[int64]bool{
		0x7f800000:         true,
		0x007fffff:         true,
		0x7fffffff:         true,
		0x7ff0000000000000: true,
		0x000fffffffffffff: true,
		0x7fffffffffffffff: true,
	}
	for _, entry := range []string{"NativeGoMapFloatSignedZero", "NativeGoMapFloatNaNKey"} {
		t.Run(entry, func(t *testing.T) {
			object, err := testCompileObject("testdata/structs.go", entry, ebpf.XDP, &Options{License: "GPL"})
			if err != nil {
				t.Fatal(err)
			}
			spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
			if err != nil {
				t.Fatal(err)
			}
			program := spec.Programs[entry]
			if program == nil {
				t.Fatalf("compiled object is missing %s", entry)
			}
			sawMask := false
			for _, ins := range program.Instructions {
				if !masks[ins.Constant] {
					continue
				}
				sawMask = true
				if ins.Dst >= asm.R6 && ins.Dst <= asm.R9 {
					t.Fatalf("float key mask load clobbers callee-saved register %s: %v", ins.Dst, ins)
				}
			}
			if !sawMask {
				t.Fatalf("expected IEEE-754 float key mask loads in %s", entry)
			}
		})
	}
}

func TestIRBoundaryNoSSALeak(t *testing.T) {
	allowed := map[string]bool{"packages.go": true, "ir.go": true}
	entries, err := filepath.Glob("*.go")
	if err != nil {
		t.Fatal(err)
	}
	for _, name := range entries {
		if strings.HasSuffix(name, "_test.go") || allowed[name] {
			continue
		}
		file, err := parser.ParseFile(token.NewFileSet(), name, nil, parser.ParseComments)
		if err != nil {
			t.Fatalf("parse %s: %v", name, err)
		}
		for _, imported := range file.Imports {
			path, err := strconv.Unquote(imported.Path.Value)
			if err != nil {
				t.Fatalf("unquote import in %s: %v", name, err)
			}
			if path == "golang.org/x/tools/go/ssa" || path == "golang.org/x/tools/go/ssa/ssautil" ||
				path == "golang.org/x/tools/go/analysis/passes/buildssa" {
				t.Errorf("%s imports %q; only packages.go and ir.go may touch go/ssa", name, path)
			}
		}
	}
}

func TestIRTestsDoNotUseFrontendBridgeFields(t *testing.T) {
	forbidden := map[string]struct{}{
		"SSA":               {},
		"Operands":          {},
		"ssaValue":          {},
		"bySSA":             {},
		"ValueForSSA":       {},
		"InstructionForSSA": {},
		"BlockForSSA":       {},
	}
	files, err := filepath.Glob("*_test.go")
	if err != nil {
		t.Fatal(err)
	}
	fileSet := token.NewFileSet()
	for _, name := range files {
		file, err := parser.ParseFile(fileSet, name, nil, parser.ParseComments)
		if err != nil {
			t.Fatalf("parse %s: %v", name, err)
		}
		ast.Inspect(file, func(node ast.Node) bool {
			var ident *ast.Ident
			switch node := node.(type) {
			case *ast.SelectorExpr:
				ident = node.Sel
			case *ast.KeyValueExpr:
				ident, _ = node.Key.(*ast.Ident)
			}
			if ident == nil {
				return true
			}
			if _, found := forbidden[ident.Name]; found {
				position := fileSet.Position(ident.Pos())
				t.Errorf("%s: test refers to temporary frontend bridge %q", position, ident.Name)
			}
			return true
		})
	}
}

func TestBuildModuleIRSealedValuesAndControlFlow(t *testing.T) {
	module := buildIRFixture(t, "IRRegionEntry")
	for _, function := range module.Functions {
		if len(function.Values) == 0 || function.Values[0] != nil {
			t.Fatalf("function %s did not reserve ValueID zero", function.Name)
		}
		if got, want := len(function.DomPreorder()), len(function.Blocks); got != want {
			t.Fatalf("function %s dominator preorder has %d blocks, want %d", function.Name, got, want)
		}
		if len(function.Blocks) > 0 {
			for _, block := range function.Blocks {
				if !function.Blocks[0].Dominates(block) {
					t.Fatalf("entry block does not dominate block %d in %s", block.Index, function.Name)
				}
			}
		}
		for index, value := range function.Values[1:] {
			if value == nil || value.ID != ValueID(index+1) || value.Function != function {
				t.Fatalf("function %s has invalid dense value at slot %d: %#v", function.Name, index+1, value)
			}
		}
		for _, block := range function.Blocks {
			for _, instruction := range block.Instructions {
				if instruction.Operation == IROpUnknown {
					t.Fatalf("function %s retained an unknown operation", function.Name)
				}
			}
		}
	}
}

func TestFunctionParameterPlanIRIncludesIteratorControlFlow(t *testing.T) {
	module := buildIRFixtureFrom(t, "testdata/control.go", "RangeFuncSum")
	for parameter, plan := range module.FunctionParameterIR {
		if parameter == nil || plan.Target == nil || plan.Target.Synthetic != "range-over-func yield" {
			continue
		}
		if plan.Parameter != parameter || plan.Parameter.Function == nil || len(plan.Calls) == 0 {
			t.Fatalf("iterator plan has incomplete IR identities: %#v", plan)
		}
		if !rangeFuncIteratorStopsOnFalseIR(plan) {
			t.Fatal("IR iterator proof rejected a callback that returns when yield is false")
		}
		return
	}
	t.Fatal("fixture has no range-over-function yield plan")
}

func TestVerifyModuleIRRejectsMissingValueUser(t *testing.T) {
	module := buildIRFixture(t, "IRRegionEntry")
	for _, function := range module.Functions {
		for _, block := range function.Blocks {
			for _, instruction := range block.Instructions {
				for _, id := range instruction.Args {
					if id == NoValue {
						continue
					}
					value := function.Value(id)
					for index, user := range value.Users {
						if user != instruction {
							continue
						}
						value.Users = append(value.Users[:index], value.Users[index+1:]...)
						if err := VerifyModuleIR(module); err == nil {
							t.Fatalf("VerifyModuleIR() accepted missing user edge for value %d", id)
						}
						return
					}
				}
			}
		}
	}
	t.Fatal("fixture has no value use to remove")
}

func TestIRSSAInstructionExhaustiveness(t *testing.T) {
	samples := []ssa.Instruction{
		new(ssa.Alloc), new(ssa.Phi), new(ssa.Call), new(ssa.Go), new(ssa.Defer),
		new(ssa.RunDefers), new(ssa.Store), new(ssa.UnOp), new(ssa.BinOp),
		new(ssa.Convert), new(ssa.MultiConvert), new(ssa.ChangeType),
		new(ssa.ChangeInterface), new(ssa.MakeInterface), new(ssa.SliceToArrayPointer),
		new(ssa.TypeAssert), new(ssa.Field), new(ssa.FieldAddr), new(ssa.Index),
		new(ssa.IndexAddr), new(ssa.Extract), new(ssa.Slice), new(ssa.MakeSlice),
		new(ssa.MakeMap), new(ssa.MakeChan), new(ssa.MakeClosure), new(ssa.Send),
		new(ssa.Select), new(ssa.Lookup), new(ssa.MapUpdate), new(ssa.Range),
		new(ssa.Next), new(ssa.If), new(ssa.Jump), new(ssa.Return), new(ssa.Panic),
		new(ssa.DebugRef),
	}
	byName := make(map[string]ssa.Instruction, len(samples))
	for _, sample := range samples {
		byName[reflect.TypeOf(sample).Elem().Name()] = sample
	}

	loaded, err := packages.Load(&packages.Config{Mode: packages.NeedName | packages.NeedTypes}, "golang.org/x/tools/go/ssa")
	if err != nil {
		t.Fatalf("load go/ssa package: %v", err)
	}
	if len(loaded) != 1 || loaded[0].Types == nil {
		t.Fatalf("load go/ssa package returned %d packages without type information", len(loaded))
	}
	for _, loadErr := range loaded[0].Errors {
		t.Errorf("load go/ssa package: %v", loadErr)
	}
	instructionObject := loaded[0].Types.Scope().Lookup("Instruction")
	if instructionObject == nil {
		t.Fatal("go/ssa package has no Instruction interface")
	}
	instructionInterface, ok := instructionObject.Type().Underlying().(*types.Interface)
	if !ok {
		t.Fatal("go/ssa Instruction is not an interface")
	}
	instructionInterface.Complete()
	for _, name := range loaded[0].Types.Scope().Names() {
		object := loaded[0].Types.Scope().Lookup(name)
		named, ok := object.Type().(*types.Named)
		if !ok || !object.Exported() {
			continue
		}
		if _, ok := named.Underlying().(*types.Struct); !ok || !types.Implements(types.NewPointer(named), instructionInterface) {
			continue
		}
		if name == "DebugRef" {
			continue
		}
		sample, exists := byName[name]
		if !exists {
			t.Errorf("SSA instruction %s is missing from the translator and this test", name)
			continue
		}
		if operation := loader.ClassifyIROperation(sample); operation == IROpUnknown {
			t.Errorf("SSA instruction %s is classified as IROpUnknown", name)
		}
		if _, err := loader.InstructionOperandsInIROrder(sample); err != nil {
			t.Errorf("SSA instruction %s has no ordered operand translation: %v", name, err)
		}
		delete(byName, name)
	}
	for name := range byName {
		if name != "DebugRef" {
			t.Errorf("translator test names %s, which does not implement ssa.Instruction", name)
		}
	}
}

func TestVerifyModuleIRRejectsMissingMemoryWitness(t *testing.T) {
	module := buildIRFixture(t, "IRRegionEntry")
	if err := VerifyModuleIR(module); err != nil {
		t.Fatalf("VerifyModuleIR() rejected the compiler-built module: %v", err)
	}

	for _, function := range module.Functions {
		for _, block := range function.Blocks {
			for _, instruction := range block.Instructions {
				if len(instruction.Writes) == 0 {
					continue
				}
				access := MemoryAccess{Region: instruction.Writes[0].Regions[0], Range: instruction.Writes[0].Range}
				for index, proof := range module.Proofs {
					if proof.Rule == ProofMemoryRegion && proof.Function == qualifiedFunctionIR(function) &&
						proof.Position == instruction.Position && proof.Origin == instruction.Writes[0].Origin &&
						proof.AccessMode == MemoryWrite && proof.HasMemoryAccess && proof.MemoryAccess == access {
						module.Proofs = append(module.Proofs[:index], module.Proofs[index+1:]...)
						if err := VerifyModuleIR(module); err == nil {
							t.Fatal("VerifyModuleIR() accepted a memory write after its region witness was removed")
						}
						return
					}
				}
				t.Fatal("compiler-built write has no region witness to remove")
			}
		}
	}
	t.Fatal("fixture has no memory write to verify")
}

func TestBuildModuleIRUsesInterfacePayloadForCallPlan(t *testing.T) {
	module := buildIRFixtureFrom(t, "testdata/calls.go", "StaticInterfaceCallAfterMutation")
	for _, edge := range module.CallEdges {
		call := edge.CallSite
		if call == nil || call.Operation != IROpCall || call.Call == nil || edge.Kind != CallInterface || !call.Call.IsInvoke {
			continue
		}
		if edge.Caller.Name != "StaticInterfaceCallAfterMutation" {
			continue
		}
		if len(edge.Arguments) != len(call.Call.Args)+1 {
			t.Fatalf("interface call plan has %d arguments, want receiver plus %d explicit arguments", len(edge.Arguments), len(call.Call.Args))
		}
		want := call.Call.Value
		if edge.Arguments[0] != want {
			t.Fatalf("interface call plan receiver = ValueID %d, want interface payload ValueID %d", edge.Arguments[0], want)
		}
		return
	}
	t.Fatal("module has no planned interface call in StaticInterfaceCallAfterMutation")
}

func TestVerifyModuleIRRejectsMissingTypedMemoryReference(t *testing.T) {
	module := buildIRFixture(t, "IRRegionEntry")
	for _, function := range module.Functions {
		for _, block := range function.Blocks {
			for _, instruction := range block.Instructions {
				if len(instruction.Writes) == 0 {
					continue
				}
				instruction.Writes = nil
				if err := VerifyModuleIR(module); err == nil {
					t.Fatal("VerifyModuleIR() accepted a memory store without its typed MemoryRef")
				}
				return
			}
		}
	}
	t.Fatal("fixture has no memory write to remove from IR")
}

func TestVerifyModuleIRRejectsFabricatedMemoryRegion(t *testing.T) {
	module := buildIRFixture(t, "IRRegionEntry")
	for _, function := range module.Functions {
		for _, block := range function.Blocks {
			for _, instruction := range block.Instructions {
				if len(instruction.Writes) == 0 || len(instruction.Writes[0].Regions) == 0 {
					continue
				}
				instruction.Writes[0].PointerClass = VerifierMapValuePointer
				if err := VerifyModuleIR(module); err == nil {
					t.Fatal("VerifyModuleIR() accepted a fabricated map-value pointer class for a stack write")
				}
				return
			}
		}
	}
	t.Fatal("fixture has no resolved memory write to corrupt")
}

func TestVerifyModuleIRRejectsInconsistentCFG(t *testing.T) {
	module := buildIRFixture(t, "IRRegionEntry")
	var branch *BlockIR
	for _, block := range module.Entry.Blocks {
		if len(block.Successors) != 0 {
			branch = block
			break
		}
	}
	if branch == nil {
		t.Fatal("fixture has no CFG edge to corrupt")
	}
	branch.Successors = branch.Successors[:len(branch.Successors)-1]
	if err := VerifyModuleIR(module); err == nil {
		t.Fatal("VerifyModuleIR() accepted inconsistent predecessor/successor edges")
	}
}

func TestVerifyModuleIRRejectsNilCallEdge(t *testing.T) {
	module := buildIRFixture(t, "IRRegionEntry")
	module.Entry.Calls = append(module.Entry.Calls, nil)
	if err := VerifyModuleIR(module); err == nil {
		t.Fatal("VerifyModuleIR() accepted a nil function call edge")
	}
}

func TestVerifyModuleIRRejectsCallEdgeOutsideModuleList(t *testing.T) {
	module := buildIRFixture(t, "IRRegionEntry")
	if len(module.Entry.Calls) == 0 {
		t.Fatal("fixture has no call edge to remove")
	}
	module.Entry.Calls = module.Entry.Calls[1:]
	if err := VerifyModuleIR(module); err == nil {
		t.Fatal("VerifyModuleIR() accepted a function call edge missing from ModuleIR.CallEdges")
	}
}

func TestVerifyModuleIRRejectsInvalidCallArgument(t *testing.T) {
	module := buildIRFixture(t, "IRRegionEntry")
	if len(module.CallEdges) == 0 {
		t.Fatal("fixture has no call edge to corrupt")
	}
	edge := module.CallEdges[0]
	edge.Arguments = append(edge.Arguments, ValueID(len(edge.Caller.Values)+1))
	if err := VerifyModuleIR(module); err == nil {
		t.Fatal("VerifyModuleIR() accepted a call argument outside its caller")
	}
}

func TestVerifyModuleIRRejectsIncompleteBranchTargets(t *testing.T) {
	module := buildIRFixture(t, "IRRegionEntry")
	for _, function := range module.Functions {
		for _, block := range function.Blocks {
			for _, instruction := range block.Instructions {
				if instruction.Operation != IROpIf {
					continue
				}
				instruction.Targets = instruction.Targets[:1]
				if err := VerifyModuleIR(module); err == nil {
					t.Fatal("VerifyModuleIR() accepted an if instruction with one target")
				}
				return
			}
		}
	}
	t.Fatal("fixture has no if instruction to corrupt")
}

func TestVerifyModuleIRRejectsUseBeforeDefinition(t *testing.T) {
	function := &FunctionIR{ID: 0, Name: "invalid", RelName: "invalid", Values: []*ValueIR{nil}}
	block := &BlockIR{Function: function, Index: 0}
	block.SetDomInterval(1, 2)
	definition := &InstructionIR{ID: 1, Operation: IROpBinOp, Type: types.Typ[types.Int], Block: block}
	use := &InstructionIR{ID: 2, Args: []ValueID{1}, Operation: IROpBinOp, Type: types.Typ[types.Int], Block: block}
	function.Values = append(function.Values,
		&ValueIR{ID: 1, Kind: ValInstr, Type: types.Typ[types.Int], Function: function, Def: definition, Users: []*InstructionIR{use}},
		&ValueIR{ID: 2, Kind: ValInstr, Type: types.Typ[types.Int], Function: function, Def: use},
	)
	function.Blocks = []*BlockIR{block}
	block.Instructions = []*InstructionIR{use, definition}
	module := &ModuleIR{Entry: function, Functions: []*FunctionIR{function}}
	if err := VerifyModuleIR(module); err == nil {
		t.Fatal("VerifyModuleIR() accepted a use before its value definition")
	}
}

func TestVerifyModuleIRRejectsMalformedPhiIncomingValue(t *testing.T) {
	module := buildIRFixtureFrom(t, "testdata/control.go", "RangeFuncSum")
	for _, function := range module.Functions {
		for _, block := range function.Blocks {
			for _, instruction := range block.Instructions {
				if instruction.Operation != IROpPhi || instruction.ID == NoValue || len(instruction.PhiEdges) == 0 {
					continue
				}
				candidate := NoValue
				for _, value := range function.Values[1:] {
					if value.ID != instruction.Args[0] {
						candidate = value.ID
						break
					}
				}
				if candidate == NoValue {
					t.Fatal("phi fixture has no alternate value ID")
				}
				instruction.PhiEdges[0].Value = candidate
				if err := VerifyModuleIR(module); err == nil {
					t.Fatal("VerifyModuleIR() accepted a phi edge that disagrees with its operand")
				}
				return
			}
		}
	}
	t.Fatal("iterator fixture has no phi node to corrupt")
}

func TestVerifyModuleIRRejectsDominatorCycle(t *testing.T) {
	module := buildIRFixture(t, "IRRegionEntry")
	root := module.Entry.Blocks[0]
	root.Dominees = append(root.Dominees, root)
	if got := len(module.Entry.DomPreorder()); got > len(module.Entry.Blocks) {
		t.Fatalf("DomPreorder() returned %d blocks for a %d-block function", got, len(module.Entry.Blocks))
	}
	if err := VerifyModuleIR(module); err == nil {
		t.Fatal("VerifyModuleIR() accepted a cyclic dominator tree")
	}
}

func buildIRFixture(t *testing.T, entryName string) *ModuleIR {
	return buildIRFixtureFrom(t, "testdata/memory.go", entryName)
}

func buildIRFixtureFrom(t *testing.T, fixture, entryName string) *ModuleIR {
	t.Helper()
	path, err := filepath.Abs(fixture)
	if err != nil {
		t.Fatalf("resolve IR fixture path: %v", err)
	}
	compiler := cachedTestCompiler()
	loaded, err := compiler.loadPackage(path, nil)
	if err != nil {
		t.Fatalf("load IR fixture: %v", err)
	}
	entryObj, ok := loaded.Root.Types.Scope().Lookup(entryName).(*types.Func)
	if !ok || entryObj == nil {
		t.Fatalf("package has no %q", entryName)
	}
	module, _, _, err := compiler.reachableModuleIR(loaded, entryObj, compiler.sourcePackagePath, loaded.Sources)
	if err != nil {
		t.Fatalf("discover IR fixture call graph: %v", err)
	}
	if _, err := ComputeEffectSummaries(module); err != nil {
		t.Fatalf("compute IR fixture effects: %v", err)
	}
	if _, err := ComputeEscapeSummaries(module); err != nil {
		t.Fatalf("compute IR fixture escape summaries: %v", err)
	}
	if err := VerifyModuleIR(module); err != nil {
		t.Fatalf("verify IR fixture escape summaries: %v", err)
	}
	return module
}

// buildIRFixtureUnchecked is used only to inspect source constructs that the
// current backend correctly rejects, such as pointer-valued Go returns.
func buildIRFixtureUnchecked(t *testing.T, fixture, entryName string) *ModuleIR {
	t.Helper()
	path, err := filepath.Abs(fixture)
	if err != nil {
		t.Fatalf("resolve IR fixture path: %v", err)
	}
	compiler := cachedTestCompiler()
	loaded, err := compiler.loadPackage(path, nil)
	if err != nil {
		t.Fatalf("load IR fixture: %v", err)
	}
	ssaPackage, err := loaded.BuildSSA()
	if err != nil {
		t.Fatalf("build IR fixture SSA: %v", err)
	}
	entry := ssaPackage.Func(entryName)
	if entry == nil {
		t.Fatalf("SSA package has no %q", entryName)
	}
	if err := loaded.EnsureFunctionBuilt(entry); err != nil {
		t.Fatalf("build IR fixture entry: %v", err)
	}
	var functions []*ssa.Function
	seen := make(map[*ssa.Function]bool)
	var visit func(*ssa.Function)
	visit = func(function *ssa.Function) {
		if function == nil || seen[function] {
			return
		}
		if err := loaded.EnsureFunctionBuilt(function); err != nil {
			t.Fatalf("build IR fixture function %s: %v", function.Name(), err)
		}
		seen[function] = true
		functions = append(functions, function)
		for _, block := range loader.ReachableBlocks(function) {
			for _, instruction := range block.Instrs {
				common, _, _ := loader.InstructionCall(instruction)
				if common == nil {
					continue
				}
				callee := common.StaticCallee()
				if closure, ok := common.Value.(*ssa.MakeClosure); ok {
					callee, _ = closure.Fn.(*ssa.Function)
				}
				if callee != nil && callee.Pkg == ssaPackage {
					visit(callee)
				}
			}
		}
	}
	visit(entry)
	module, err := loader.BuildModuleIR(functions, loaded.Sources, compiler.sourcePackagePath, loaderBuildHooks())
	if err != nil {
		t.Fatalf("build unchecked IR fixture module: %v", err)
	}
	if _, err := ComputeEffectSummaries(module); err != nil {
		t.Fatalf("compute unchecked IR fixture effects: %v", err)
	}
	if _, err := ComputeEscapeSummaries(module); err != nil {
		t.Fatalf("compute unchecked IR fixture escape summaries: %v", err)
	}
	if err := VerifyModuleIR(module); err != nil {
		t.Fatalf("verify unchecked IR fixture: %v", err)
	}
	return module
}

func TestEscapeSummariesFollowRetentionAndReturnedAliases(t *testing.T) {
	for _, test := range []struct {
		entry           string
		wantStackEscape bool
	}{
		{entry: "EscapeNoEscapeEntry"},
		{entry: "EscapeTransitiveStoreEntry", wantStackEscape: true},
		{entry: "EscapeReturnedAliasStoreEntry", wantStackEscape: true},
	} {
		t.Run(test.entry, func(t *testing.T) {
			var module *ModuleIR
			if test.entry == "EscapeReturnedAliasStoreEntry" {
				module = buildIRFixtureUnchecked(t, "testdata/memory.go", test.entry)
			} else {
				module = buildIRFixtureFrom(t, "testdata/memory.go", test.entry)
			}
			entry := module.EscapeSummaries[module.Entry]
			if entry.Unknown && test.entry == "EscapeNoEscapeEntry" {
				t.Fatalf("read-only helper chain has unknown escape summary: %+v", entry)
			}
			foundStack := false
			for region := range entry.Regions {
				if region.Kind == RegionStack {
					foundStack = true
				}
			}
			if foundStack != test.wantStackEscape {
				t.Fatalf("entry stack escape = %t, want %t; summary=%+v", foundStack, test.wantStackEscape, entry)
			}
			if !test.wantStackEscape && (entry.Values || len(entry.Parameters) != 0 || len(entry.Captures) != 0) {
				t.Fatalf("non-retaining helper chain reported an escape: %+v", entry)
			}
			if test.entry == "EscapeTransitiveStoreEntry" {
				for _, function := range module.Functions {
					if function.Name != "escapeLeaf" && function.Name != "escapeMiddle" {
						continue
					}
					if _, ok := module.EscapeSummaries[function].Parameters[0]; !ok {
						t.Errorf("%s does not propagate its retained first parameter", function.Name)
					}
				}
			}
		})
	}
}

func TestEscapeNoEscapeHostReferenceAndCompilation(t *testing.T) {
	value := uint32(41)
	got := *(&value) //nolint:staticcheck // intentionally exercises address-of + dereference
	if got != 41 {
		t.Fatalf("native read-only helper reference = %d, want 41", got)
	}
	spec, err := testCompileFile("testdata/memory.go", "EscapeNoEscapeEntry", ebpf.XDP)
	if err != nil {
		t.Fatalf("compile EscapeNoEscapeEntry: %v", err)
	}
	if spec == nil || len(spec.Instructions) == 0 {
		t.Fatalf("CompileFile() = %#v, want a nonempty XDP program", spec)
	}
}

func TestVerifyModuleIRRejectsEscapeFactWithoutWitness(t *testing.T) {
	module := buildIRFixtureFrom(t, "testdata/memory.go", "EscapeTransitiveStoreEntry")
	for index, proof := range module.Proofs {
		if proof.Rule != ProofEscapeAnalysis {
			continue
		}
		module.Proofs = append(module.Proofs[:index], module.Proofs[index+1:]...)
		if err := VerifyModuleIR(module); err == nil || !strings.Contains(err.Error(), "lifetime witness") {
			t.Fatalf("VerifyModuleIR() after removing an escape witness = %v, want missing-witness error", err)
		}
		return
	}
	t.Fatal("escape fixture has no source-located escape witness")
}

func TestExtendedLoopHostReferences(t *testing.T) {
	var ascending uint32
	for index := uint32(1); index < 10; index += 3 {
		ascending += index
	}
	var descending int32
	for index := int32(10); index > 0; index -= 3 {
		descending += index
	}
	var inclusive int32
	for index := int32(10); index >= 2; index -= 2 {
		inclusive += index
	}
	var reversed int32
	for index := int32(5); 0 < index; index-- {
		reversed += index
	}
	var unequal uint32
	for index := uint32(0); index != 12; index += 3 {
		unequal += index
	}
	for _, test := range []struct {
		name string
		got  uint32
		want uint32
	}{
		{name: "ascending step", got: ascending, want: 12},
		{name: "descending step", got: uint32(descending), want: 22},
		{name: "descending inclusive", got: uint32(inclusive), want: 30},
		{name: "reversed condition", got: uint32(reversed), want: 15},
		{name: "exact unequal stride", got: unequal, want: 18},
	} {
		if test.got != test.want {
			t.Errorf("%s host result = %d, want %d", test.name, test.got, test.want)
		}
	}
	for limit, want := range map[uint32]uint32{0: 120, 12: 42, 15: 0, 255: 0} {
		var got uint32
		for index := uint32(15); index > limit; index-- {
			got += index
		}
		if got != want {
			t.Errorf("descending dynamic limit %d host result = %d, want %d", limit, got, want)
		}
	}
	var breakAscending uint32
	for index := uint32(1); ; index++ {
		if index >= 7 {
			break
		}
		breakAscending += index
	}
	var breakDescending int32
	for index := int32(7); ; index-- {
		if index <= 2 {
			break
		}
		breakDescending += index
	}
	if breakAscending != 21 || breakDescending != 25 {
		t.Fatalf("break-controlled host references = %d/%d, want 21/25", breakAscending, breakDescending)
	}
	for limit, want := range map[uint32]uint32{0: 0, 1: 0, 5: 10, 7: 21} {
		var got uint32
		for index := uint32(0); ; index++ {
			if index >= limit {
				break
			}
			got += index
		}
		if got != want {
			t.Errorf("break-controlled dynamic limit %d host result = %d, want %d", limit, got, want)
		}
	}
}

func TestCompileExtendedLoopForms(t *testing.T) {
	for _, entry := range []string{
		"SteppedAscendingLoop",
		"SteppedDescendingLoop",
		"SteppedInclusiveDescendingLoop",
		"ReversedConditionLoop",
		"ExactUnequalStrideLoop",
		"DynamicDescendingLoopCompileOnly",
		"DescendingLoopWithRuntimeThreshold",
		"BreakControlledAscendingLoop",
		"BreakControlledDescendingLoop",
		"BreakControlledRuntimeBoundCompileOnly",
	} {
		t.Run(entry, func(t *testing.T) {
			program, err := testCompileFile("testdata/control.go", entry, ebpf.XDP)
			if err != nil {
				t.Fatalf("CompileFile() error = %v", err)
			}
			if program == nil || len(program.Instructions) == 0 {
				t.Fatalf("CompileFile() = %#v, want nonempty XDP program", program)
			}
		})
	}
}

func TestCompileExtendedLoopRejectsUnprovenTermination(t *testing.T) {
	for _, entry := range []string{
		"UnreachableUnequalStrideLoop", "AscendingInclusiveOverflowLoop",
		"BreakControlledMutatedBoundRejected", "BreakControlledInclusiveWrapRejected",
	} {
		t.Run(entry, func(t *testing.T) {
			program, err := testCompileFile("testdata/control.go", entry, ebpf.XDP)
			if err == nil || program != nil || !strings.Contains(err.Error(), "cannot prove loop termination for this for-loop form") {
				t.Fatalf("CompileFile() = (%v, %v), want source-located termination rejection", program, err)
			}
			if !strings.Contains(err.Error(), "control.go:") {
				t.Fatalf("CompileFile() error = %q, want source position", err)
			}
		})
	}
}

func planSingleMIRLoop(t *testing.T, fn *FunctionIR) (sourceLoopPlan, bool) {
	t.Helper()
	loops := check.PlanFunctionLoopsIR(fn, nil)
	if len(loops) != 1 {
		t.Fatalf("function %s has %d natural loops, want 1", fn.Name, len(loops))
	}
	for _, nl := range loops {
		return nl.Plan, nl.Proven
	}
	return sourceLoopPlan{}, false
}

func TestSourceLoopPlanSeparatesTerminationFromStaticCapacity(t *testing.T) {
	planFor := func(entry string) (sourceLoopPlan, bool) {
		t.Helper()
		mod := buildIRFixtureUnchecked(t, "testdata/control.go", entry)
		return planSingleMIRLoop(t, mod.Entry)
	}

	staticPlan, ok := planFor("LoopPlanStatic")
	if !ok || !staticPlan.HasStaticMaximum || staticPlan.MaximumIterations != 32 {
		t.Fatalf("static loop plan = (%+v, %t), want exactly 32 iterations", staticPlan, ok)
	}

	dynamicPlan, ok := planFor("LoopPlanDynamic")
	if !ok || dynamicPlan.HasStaticMaximum {
		t.Fatalf("dynamic loop plan = (%+v, %t), want termination proof without static storage bound", dynamicPlan, ok)
	}

	if plan, ok := planFor("LoopPlanMutated"); ok {
		t.Fatalf("mutated-bound loop plan = %+v, want failed termination proof", plan)
	}
}

func TestSourceLoopPlanProvesMonotonicInductionVariants(t *testing.T) {
	type loopCase struct {
		name      string
		wantCount int
		wantBound bool
		wantOK    bool
	}
	for _, test := range []loopCase{
		{name: "LoopPlanAscendingStep", wantCount: 3, wantBound: true, wantOK: true},
		{name: "LoopPlanDescendingStep", wantCount: 4, wantBound: true, wantOK: true},
		{name: "LoopPlanDescendingInclusive", wantCount: 5, wantBound: true, wantOK: true},
		{name: "LoopPlanReversedCondition", wantCount: 5, wantBound: true, wantOK: true},
		{name: "LoopPlanExactUnequalStride", wantCount: 4, wantBound: true, wantOK: true},
		{name: "LoopPlanUnreachableUnequalStride", wantOK: false},
		{name: "LoopPlanAscendingWrap", wantOK: false},
		{name: "LoopPlanDynamicDescending", wantOK: true},
		{name: "LoopPlanDynamicNonUnit", wantOK: false},
		{name: "LoopPlanDynamicInclusive", wantOK: false},
		{name: "LoopPlanDynamicStringLength", wantOK: true},
	} {
		t.Run(test.name, func(t *testing.T) {
			mod := buildIRFixtureUnchecked(t, "testdata/control.go", test.name)
			plan, ok := planSingleMIRLoop(t, mod.Entry)
			if ok != test.wantOK {
				t.Fatalf("planSingleMIRLoop() = (%+v, %t), want ok=%t", plan, ok, test.wantOK)
			}
			if ok && (plan.HasStaticMaximum != test.wantBound || test.wantBound && plan.MaximumIterations != test.wantCount) {
				t.Fatalf("loop plan = %+v, want static=%t count=%d", plan, test.wantBound, test.wantCount)
			}
		})
	}
}

func TestSourceLoopPlanProvesLeadingBreakLoops(t *testing.T) {
	want := map[string]struct {
		ok      bool
		count   int
		bounded bool
	}{
		"LoopPlanAscendingStatic":  {ok: true, count: 5, bounded: true},
		"LoopPlanDescendingStatic": {ok: true, count: 5, bounded: true},
		"LoopPlanAscendingDynamic": {ok: true},
		"LoopPlanDynamicStride":    {},
		"LoopPlanMutatedBound":     {},
		"LoopPlanSkippedProgress":  {},
		"LoopPlanWrongDirection":   {},
		"LoopPlanInclusiveWrap":    {},
	}
	for name, expect := range want {
		t.Run(name, func(t *testing.T) {
			mod := buildIRFixtureUnchecked(t, "testdata/control.go", name)
			plan, gotOK := planSingleMIRLoop(t, mod.Entry)
			if gotOK != expect.ok {
				t.Fatalf("planSingleMIRLoop() = (%+v, %t), want ok=%t", plan, gotOK, expect.ok)
			}
			if gotOK && (plan.HasStaticMaximum != expect.bounded || expect.bounded && plan.MaximumIterations != expect.count) {
				t.Fatalf("loop plan = %+v, want static=%t count=%d", plan, expect.bounded, expect.count)
			}
		})
	}
}

func TestCompileRangeFuncEntriesIndependently(t *testing.T) {
	for _, entry := range []string{
		"RangeFuncSum",
		"RangeFuncTwoValues",
		"RangeFuncSeq",
		"RangeFuncContinue",
		"RangeFuncBreak",
		"RangeFuncLabeledExit",
		"RangeFuncReturn",
	} {
		t.Run(entry, func(t *testing.T) {
			program, err := testCompileFile("testdata/control.go", entry, ebpf.XDP)
			if err != nil {
				t.Fatalf("CompileFile(%s) error = %v", entry, err)
			}
			if program == nil || len(program.Instructions) == 0 {
				t.Fatalf("CompileFile(%s) = %#v, want one nonempty XDP program", entry, program)
			}
		})
	}
}

func TestRangeFuncRejectsDynamicRecursiveAndUnboundedIterators(t *testing.T) {
	for _, tc := range []struct{ entry, want string }{
		{"RangeFuncDynamicRejected", "called function parameters must be supported"},
		{"RangeFuncRecursiveRejected", "recursive calls are not supported"},
		{"RangeFuncUnboundedRejected", "cannot prove loop termination"},
	} {
		t.Run(tc.entry, func(t *testing.T) {
			program, err := testCompileFile("testdata/control.go", tc.entry, ebpf.XDP)
			if err == nil || program != nil {
				t.Fatalf("CompileFile() = (%v, %v), want rejection for %s", program, err, tc.entry)
			}
			if !strings.Contains(err.Error(), tc.want) || !strings.Contains(err.Error(), "control.go:") {
				t.Fatalf("CompileFile() error = %q, want source-located diagnostic containing %q", err, tc.want)
			}
		})
	}
}

func TestRangeFuncBTFNamesEveryCallbackParameter(t *testing.T) {
	object, err := testCompileObject("testdata/control.go", "RangeFuncSum", ebpf.XDP, &Options{License: "GPL", EnableBTF: true})
	if err != nil {
		t.Fatalf("compile range-function entry: %v", err)
	}
	collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("parse range-function ELF and BTF: %v", err)
	}

	sawYieldCallback := false
	for index := range 16 {
		typ, err := collection.Types.AnyTypeByName(fmt.Sprintf("ruraq_func_%d", index))
		if errors.Is(err, btf.ErrNotFound) {
			continue
		}
		if err != nil {
			t.Fatalf("look up generated BTF function %d: %v", index, err)
		}
		function, ok := typ.(*btf.Func)
		if !ok {
			continue
		}
		proto, ok := function.Type.(*btf.FuncProto)
		if !ok {
			continue
		}
		for index, parameter := range proto.Params {
			if parameter.Name == "" {
				t.Errorf("BTF function %q parameter %d has an empty name", function.Name, index)
			}
		}
		if len(proto.Params) != 1 || proto.Return == nil {
			continue
		}
		result, isBool := btf.UnderlyingType(proto.Return).(*btf.Int)
		argument, isUint32 := btf.UnderlyingType(proto.Params[0].Type).(*btf.Int)
		if isBool && isUint32 && result.Encoding == btf.Bool && result.Size == 1 && argument.Name == "uint32" {
			sawYieldCallback = true
		}
	}
	if !sawYieldCallback {
		t.Fatal("BTF has no uint32-to-bool range yield callback")
	}
}

func TestRangeFuncHostReferences(t *testing.T) {
	rangeValues := func(yield func(uint32) bool) {
		for value := uint32(1); value <= 3; value++ {
			if !yield(value) {
				return
			}
		}
	}
	rangeIndexed := func(yield func(uint32, uint32) bool) {
		for index, value := range [3]uint32{1, 2, 3} {
			if !yield(uint32(index), value) {
				return
			}
		}
	}
	tests := []struct {
		name string
		got  uint32
		want uint32
	}{
		{name: "one yielded value", got: func() uint32 {
			var sum uint32
			for value := range rangeValues {
				sum += value
			}
			return sum
		}(), want: 6},
		{name: "two yielded values", got: func() uint32 {
			var weighted uint32
			for index, value := range rangeIndexed {
				weighted += index * value
			}
			return weighted
		}(), want: 8},
		{name: "continue requests another value", got: func() uint32 {
			var sum uint32
			for value := range rangeValues {
				if value == 2 {
					continue
				}
				sum += value
			}
			return sum
		}(), want: 4},
		{name: "break stops the iterator", got: func() uint32 {
			var sum uint32
			for value := range rangeValues {
				sum += value
				if value == 2 {
					break
				}
			}
			return sum
		}(), want: 3},
		{name: "labeled break stops the iterator", got: func() uint32 {
			var sum uint32
		outer:
			for value := range rangeValues {
				if value == 2 {
					break outer
				}
				sum += value
			}
			return sum
		}(), want: 1},
		{name: "return exits the enclosing function", got: func() uint32 {
			for value := range rangeValues {
				if value == 2 {
					return uint32(testenv.XDPDrop)
				}
			}
			return uint32(testenv.XDPPass)
		}(), want: uint32(testenv.XDPDrop)},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			if test.got != test.want {
				t.Fatalf("native Go reference = %d, want %d", test.got, test.want)
			}
		})
	}
}

func TestRangeFuncRejectsIteratorThatIgnoresFalse(t *testing.T) {
	program, err := testCompileFile("testdata/control.go", "RangeFuncIgnoringFalseRejected", ebpf.XDP)
	if err == nil || program != nil {
		t.Fatalf("CompileFile() = (%v, %v), want rejection and no program", program, err)
	}
	if !strings.Contains(err.Error(), "control.go:") || !strings.Contains(err.Error(), "must branch on every yield result and return without yielding again when it is false") {
		t.Fatalf("CompileFile() error = %q, want source-located iterator protocol diagnostic", err)
	}
}

func TestRangeFuncRejectsIteratorPanic(t *testing.T) {
	program, err := testCompileFile("testdata/control.go", "RangeFuncIteratorPanicRejected", ebpf.XDP)
	if err == nil || program != nil {
		t.Fatalf("CompileFile() = (%v, %v), want rejection and no program", program, err)
	}
	if !strings.Contains(err.Error(), "control.go:") || !strings.Contains(err.Error(), "panic") {
		t.Fatalf("CompileFile() error = %q, want source-located panic diagnostic", err)
	}
}

func TestHasControlFlowCycle(t *testing.T) {
	newFunction := func(blockCount int) (*FunctionIR, []*BlockIR) {
		function := &FunctionIR{}
		blocks := make([]*BlockIR, blockCount)
		for index := range blocks {
			blocks[index] = &BlockIR{Function: function, Index: index}
		}
		function.Blocks = blocks
		return function, blocks
	}

	_, acyclic := newFunction(2)
	acyclic[0].Successors = []*BlockIR{acyclic[1]}

	_, selfLoop := newFunction(1)
	selfLoop[0].Successors = []*BlockIR{selfLoop[0]}

	_, multiBlockLoop := newFunction(3)
	multiBlockLoop[0].Successors = []*BlockIR{multiBlockLoop[1]}
	multiBlockLoop[1].Successors = []*BlockIR{multiBlockLoop[2]}
	multiBlockLoop[2].Successors = []*BlockIR{multiBlockLoop[1]}

	unreachableFunction, unreachable := newFunction(3)
	unreachable[0].Successors = []*BlockIR{unreachable[1]}
	// The cycle is present in the function but unreachable from its entry block.
	unreachableLoop := unreachable[2]
	unreachableLoop.Successors = []*BlockIR{unreachableLoop}

	tests := []struct {
		name   string
		blocks []*BlockIR
		want   bool
	}{
		{
			name:   "acyclic",
			blocks: acyclic,
			want:   false,
		},
		{
			name:   "self loop",
			blocks: selfLoop,
			want:   true,
		},
		{
			name:   "multi block loop",
			blocks: multiBlockLoop,
			want:   true,
		},
		{
			name:   "unreachable loop",
			blocks: unreachableFunction.Blocks,
			want:   false,
		},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			if got := hasControlFlowCycleIR(test.blocks); got != test.want {
				t.Fatalf("hasControlFlowCycleIR() = %t, want %t", got, test.want)
			}
		})
	}
}

func TestTupleResultsHaveSameBlockExtractsIR(t *testing.T) {
	function := &FunctionIR{Values: []*ValueIR{nil}}
	block := &BlockIR{Function: function}
	function.Blocks = []*BlockIR{block}
	call := &InstructionIR{ID: 1, Operation: IROpCall, Block: block}
	first := &InstructionIR{ID: 2, Operation: IROpExtract, Block: block}
	second := &InstructionIR{ID: 3, Operation: IROpExtract, Block: block}
	function.Values = append(function.Values,
		&ValueIR{ID: 1, Users: []*InstructionIR{first, second}},
		&ValueIR{ID: 2}, &ValueIR{ID: 3})
	block.Instructions = []*InstructionIR{call, first, second}
	if !tupleResultsHaveSameBlockExtractsIR(function, call) {
		t.Fatal("consecutive tuple extracts were not marked reusable")
	}
	intervening := &InstructionIR{ID: 4, Operation: IROpCall, Block: block}
	block.Instructions = []*InstructionIR{call, intervening, first, second}
	if tupleResultsHaveSameBlockExtractsIR(function, call) {
		t.Fatal("tuple storage was marked reusable across an intervening call")
	}
}

func TestCompileXDPParallelPhi(t *testing.T) {
	first, err := compileTestProgram(t, "testdata/control.go", "ParallelAssignmentCycle", ebpf.XDP)
	if err != nil {
		t.Fatal(err)
	}
	second, err := compileTestProgram(t, "testdata/control.go", "ParallelAssignmentCycle", ebpf.XDP)
	if err != nil {
		t.Fatal(err)
	}
	if first.Type != ebpf.XDP || !reflect.DeepEqual(first.Instructions, second.Instructions) {
		t.Fatal("parallel-Phi program has wrong type or nondeterministic instructions")
	}
	var conditionalBranches, stackEdgeWrites int
	for _, instruction := range first.Instructions {
		if instruction.OpCode.Class() == asm.Jump32Class || instruction.OpCode.Class() == asm.JumpClass {
			if instruction.OpCode.JumpOp() != asm.Call && instruction.OpCode.JumpOp() != asm.Exit && instruction.OpCode.JumpOp() != asm.Ja {
				conditionalBranches++
			}
		}
		if instruction.OpCode == asm.StoreMemOp(asm.DWord) && instruction.Dst == asm.R10 {
			stackEdgeWrites++
		}
	}
	if conditionalBranches < 3 || stackEdgeWrites < 3 {
		t.Fatalf("parallel-Phi lowering lacks edge control or stack values: branches=%d stores=%d", conditionalBranches, stackEdgeWrites)
	}
}

func TestNormalizeIntegerConstant(t *testing.T) {
	tests := []struct {
		name  string
		value int64
		type_ types.Type
		want  int64
	}{
		{name: "signed 8-bit sign extension", value: 0xff, type_: types.Typ[types.Int8], want: -1},
		{name: "unsigned 8-bit truncation", value: 0x1ff, type_: types.Typ[types.Uint8], want: 0xff},
		{name: "signed 16-bit sign extension", value: 0x8000, type_: types.Typ[types.Int16], want: -0x8000},
		{name: "unsigned 16-bit truncation", value: 0x1ffff, type_: types.Typ[types.Uint16], want: 0xffff},
		{name: "signed 32-bit sign extension", value: 0x80000000, type_: types.Typ[types.Int32], want: -0x80000000},
		{name: "unsigned 32-bit preservation", value: 0xffffffff, type_: types.Typ[types.Uint32], want: 0xffffffff},
		{name: "64-bit preservation", value: -1, type_: types.Typ[types.Int64], want: -1},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			if got := normalizeIntegerConstant(test.value, test.type_); got != test.want {
				t.Fatalf("normalizeIntegerConstant(%#x, %s) = %#x, want %#x", test.value, test.type_, got, test.want)
			}
		})
	}
}

func TestCompileStaticStringAndUnsafeConstants(t *testing.T) {
	for _, test := range []struct {
		source string
		entry  string
	}{
		{source: "testdata/slices.go", entry: "StaticStringLength"},
		{source: "testdata/slices.go", entry: "StaticStringComparison"},
		{source: "testdata/memory.go", entry: "StaticUnsafeLayout"},
	} {
		t.Run(test.entry, func(t *testing.T) {
			program, err := testCompileFile(test.source, test.entry, ebpf.XDP)
			if err != nil {
				t.Fatalf("CompileFile() error = %v", err)
			}
			if program == nil || len(program.Instructions) == 0 {
				t.Fatalf("CompileFile() = %#v, want a nonempty program", program)
			}
		})
	}
}

func TestCompileDivisionWithNonZeroProof(t *testing.T) {
	for _, entry := range []string{"DivideUnsigned", "RemainderUnsigned", "DivideSigned", "RemainderSigned"} {
		t.Run(entry, func(t *testing.T) {
			program, err := compileTestProgram(t, "testdata/numeric.go", entry, ebpf.XDP)
			if err != nil {
				t.Fatalf("CompileFile() error = %v", err)
			}
			if program == nil || len(program.Instructions) == 0 {
				t.Fatalf("CompileFile() = %#v, want nonempty program", program)
			}
		})
	}
	program, err := testCompileFile("testdata/numeric.go", "DivideWithoutProof", ebpf.XDP)
	if err == nil || program != nil || !strings.Contains(err.Error(), "division or remainder by zero is not proven unreachable") || !strings.Contains(err.Error(), "numeric.go:") {
		t.Fatalf("CompileFile() = (%v, %v), want an unproven division rejection", program, err)
	}
}

func TestCompileUnaryAndBitClearOperators(t *testing.T) {
	for _, entry := range []string{"UnaryIntegerOperators", "BitClear32", "BitClear64"} {
		t.Run(entry, func(t *testing.T) {
			program, err := compileTestProgram(t, "testdata/numeric.go", entry, ebpf.XDP)
			if err != nil {
				t.Fatalf("CompileFile() error = %v", err)
			}
			if program == nil || len(program.Instructions) == 0 {
				t.Fatalf("CompileFile() = %#v, want nonempty program", program)
			}
		})
	}
}

func TestCompileXDPScalarBoundaries(t *testing.T) {
	first, err := compileTestProgram(t, "testdata/numeric.go", "ScalarBoundaries", ebpf.XDP)
	if err != nil {
		t.Fatal(err)
	}
	second, err := compileTestProgram(t, "testdata/numeric.go", "ScalarBoundaries", ebpf.XDP)
	if err != nil {
		t.Fatal(err)
	}
	if !reflect.DeepEqual(first.Instructions, second.Instructions) {
		t.Fatal("repeated scalar-boundary compilation returned different instructions")
	}
	if len(first.Instructions) == 0 {
		t.Fatal("scalar-boundary program has no instructions")
	}
}

func TestCompilePacketIntegerSemantics(t *testing.T) {
	tests := []struct {
		file  string
		entry string
	}{
		{file: "testdata/numeric.go", entry: "ScalarBoundaries"},
		{file: "testdata/numeric.go", entry: "IntegerBitwiseMask"},
		{file: "testdata/numeric.go", entry: "ShortCircuitAnd"},
		{file: "testdata/numeric.go", entry: "ShortCircuitOr"},
		{file: "testdata/numeric.go", entry: "ShiftVariable"},
		{file: "testdata/numeric.go", entry: "SignedShift"},
		{file: "testdata/control.go", entry: "ParallelAssignmentCycle"},
	}
	for _, test := range tests {
		t.Run(test.entry, func(t *testing.T) {
			spec, err := testCompileFile(test.file, test.entry, ebpf.XDP)
			if err != nil {
				t.Fatalf("CompileFile() error = %v", err)
			}
			if spec == nil || spec.Type != ebpf.XDP || spec.Name != test.entry || len(spec.Instructions) == 0 {
				t.Fatalf("CompileFile() = %#v, want nonempty XDP program %q", spec, test.entry)
			}
		})
	}
}

func TestCompileFileRejectsSignedRuntimeShiftCount(t *testing.T) {
	spec, err := testCompileFile("testdata/numeric.go", "SignedShiftCount", ebpf.TracePoint)
	if err == nil || spec != nil || !strings.Contains(err.Error(), "runtime shift counts must be unsigned") || !strings.Contains(err.Error(), "numeric.go:") {
		t.Fatalf("CompileFile() = (%v, %v), want signed-shift-count error", spec, err)
	}
}

func TestVerifyEmittedInstructionsK2SafetyRules(t *testing.T) {
	valid := asm.Instructions{
		asm.StoreImm(asm.R10, -8, 42, asm.DWord),
		asm.LoadMem(asm.R0, asm.R10, -8, asm.DWord),
		asm.Return(),
	}
	attrs, err := analyzeAndVerifyInstructions(valid, 8, true)
	if err != nil {
		t.Fatalf("valid program rejected: %v", err)
	}
	if len(attrs) != len(valid) {
		t.Fatalf("len(attrs) = %d, want %d", len(attrs), len(valid))
	}
	if attrs[0].Regs[asm.R1].Class != VerifierContextPointer || attrs[0].Regs[asm.R10].Class != VerifierStackPointer {
		t.Fatalf("entry attrs = R1:%v R10:%v, want Context/Stack", attrs[0].Regs[asm.R1].Class, attrs[0].Regs[asm.R10].Class)
	}
	if attrs[1].LiveOutRegs&regMaskBit(asm.R0) == 0 {
		t.Fatalf("expected R0 live-out before Return, got mask %#x", attrs[1].LiveOutRegs)
	}

	negatives := []struct {
		name  string
		insns asm.Instructions
		want  string
	}{
		{
			name: "StoreImm to Ctx pointer",
			insns: asm.Instructions{
				asm.StoreImm(asm.R1, 0, 1, asm.Word),
				asm.Mov.Imm(asm.R0, 0),
				asm.Return(),
			},
			want: "StoreImm on context pointer",
		},
		{
			name: "misaligned stack store",
			insns: asm.Instructions{
				asm.StoreImm(asm.R10, -12, 0, asm.DWord),
				asm.Mov.Imm(asm.R0, 0),
				asm.Return(),
			},
			want: "misaligned stack store",
		},
		{
			name: "ALU32 on pointer",
			insns: asm.Instructions{
				asm.Mov.Reg32(asm.R0, asm.R1),
				asm.Return(),
			},
			want: "32-bit ALU on pointer",
		},
		{
			name: "post-call R1 read",
			insns: asm.Instructions{
				asm.FnGetCurrentPidTgid.Call(),
				asm.Mov.Reg(asm.R0, asm.R1),
				asm.Return(),
			},
			want: "uninitialized register",
		},
		{
			name: "write to R10",
			insns: asm.Instructions{
				asm.Mov.Imm(asm.R10, 0),
				asm.Mov.Imm(asm.R0, 0),
				asm.Return(),
			},
			want: "read-only frame pointer R10",
		},
		{
			name: "uninitialized stack read",
			insns: asm.Instructions{
				asm.LoadMem(asm.R0, asm.R10, -8, asm.DWord),
				asm.Return(),
			},
			want: "uninitialized stack byte",
		},
		{
			name: "unreachable instruction",
			insns: asm.Instructions{
				asm.Mov.Imm(asm.R0, 0),
				asm.Return(),
				asm.Mov.Imm(asm.R0, 1),
			},
			want: "unreachable insn",
		},
	}
	for _, tc := range negatives {
		t.Run(tc.name, func(t *testing.T) {
			err := verifyEmittedInstructions(tc.insns, 64)
			if err == nil || !strings.Contains(err.Error(), tc.want) {
				t.Fatalf("verifyEmittedInstructions(%s) = %v, want %q", tc.name, err, tc.want)
			}
		})
	}
}

func TestPacketContextLayouts(t *testing.T) {
	tests := []struct {
		name     string
		contract programContract
		want     bpf.PacketContextLayout
	}{
		{name: "xdp", contract: programContract{contextClass: contextXDP, kind: ebpf.XDP}, want: bpf.PacketContextLayout{DataOffset: 0, DataEndOffset: 4, DataSize: asm.Word, HasDirectData: true}},
		{name: "skb", contract: programContract{contextClass: contextSKB, kind: ebpf.SkSKB}, want: bpf.PacketContextLayout{DataOffset: 76, DataEndOffset: 80, LengthOffset: 0, DataSize: asm.Word, HasDirectData: true}},
		{name: "socket filter", contract: programContract{contextClass: contextSKB, kind: ebpf.SocketFilter}, want: bpf.PacketContextLayout{DataOffset: 76, DataEndOffset: 80, LengthOffset: 0, DataSize: asm.Word}},
		{name: "reuseport", contract: programContract{contextClass: contextReusePort, kind: ebpf.SkReuseport}, want: bpf.PacketContextLayout{DataOffset: 0, DataEndOffset: 8, LengthOffset: 16, DataSize: asm.DWord, HasDirectData: true}},
		{name: "sk msg", contract: programContract{contextClass: contextSkMsg, kind: ebpf.SkMsg}, want: bpf.PacketContextLayout{DataOffset: 0, DataEndOffset: 8, LengthOffset: 68, DataSize: asm.DWord, HasDirectData: true}},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			if got := bpf.PacketLayoutForContract(test.contract.mirContract()); got != test.want {
				t.Fatalf("packetLayout() = %+v, want %+v", got, test.want)
			}
		})
	}
}

func TestAllocateAlignedEnforcesVerifierStackBoundary(t *testing.T) {
	for _, test := range []struct {
		size    int
		wantErr bool
	}{
		{size: 511},
		{size: 512},
		{size: 513, wantErr: true},
	} {
		t.Run(fmt.Sprintf("%d_bytes", test.size), func(t *testing.T) {
			offset, frameBytes, err := bpf.AllocateAlignedForTest(FunctionPlan{}, test.size, 1)
			if test.wantErr {
				if err == nil {
					t.Fatalf("allocateAligned(%d, 1) succeeded with offset %d; want stack-limit rejection", test.size, offset)
				}
				if !strings.Contains(err.Error(), "FunctionPlan limit is 512") {
					t.Fatalf("allocateAligned(%d, 1) error = %v, want the exact verifier stack bound", test.size, err)
				}
				return
			}
			if err != nil {
				t.Fatalf("allocateAligned(%d, 1): %v", test.size, err)
			}
			if want := int16(-test.size); offset != want || frameBytes != test.size {
				t.Fatalf("allocated offset/stack size = %d/%d, want %d/%d", offset, frameBytes, want, test.size)
			}
		})
	}
}

func TestAllocateAlignedUsesFunctionPlanStackBudget(t *testing.T) {
	plan := FunctionPlan{
		Function: &FunctionIR{Name: "budgeted", RelName: "budgeted"},
		Budget:   FunctionBudget{StackLimit: 24},
	}
	if _, _, err := bpf.AllocateAlignedForTest(plan, 24, 8); err != nil {
		t.Fatalf("allocateAligned() within planned budget: %v", err)
	}
	if _, _, err := bpf.AllocateAlignedForTest(plan, 25, 1); err == nil || !strings.Contains(err.Error(), "budgeted stack frame requires 25 bytes; FunctionPlan limit is 24") {
		t.Fatalf("allocateAligned() beyond FunctionPlan budget error = %v", err)
	}
}

func TestPacketGuardPlanningReadsMIR(t *testing.T) {
	compiled, err := compileSource("testdata/network.go", "XDPFilterMarker", ebpf.XDP, false)
	if err != nil {
		t.Fatalf("compile XDPFilterMarker: %v", err)
	}
	if compiled.moduleIR == nil || compiled.moduleIR.Entry == nil {
		t.Fatal("compile result has no entry FunctionIR")
	}
	function := compiled.moduleIR.Entry
	var packet *ValueIR
	for _, block := range function.Blocks {
		for _, instruction := range block.Instructions {
			if instruction.Operation != IROpCall || instruction.Call == nil || !packetDataCallIR(instruction.Call, compiled.moduleIR.SourcePackagePath) {
				continue
			}
			packet = function.Value(instruction.ID)
			break
		}
		if packet != nil {
			break
		}
	}
	if packet == nil {
		t.Fatal("FunctionIR has no translated packet Bytes call")
	}
	views := map[ValueID]mir.PacketView{
		packet.ID: {Root: packet.ID, Region: regionPacketRW, End: -1},
	}
	for _, block := range function.Blocks {
		for _, instruction := range block.Instructions {
			if instruction.Operation != IROpIf {
				continue
			}
			guard, ok := packetGuardForFunctionIR(instruction, function, views)
			if !ok {
				continue
			}
			if guard.Root != packet.ID || guard.Size != 18 || guard.Success != 1 {
				t.Fatalf("MIR packet guard = %+v, want 18-byte true-branch proof for Bytes()", guard)
			}
			return
		}
	}
	t.Fatal("FunctionIR has no length guard for packet Bytes()")
}

func TestMemoryCopyUsesScratchDistinctFromSourceAndDestination(t *testing.T) {
	for source := asm.R0; source <= asm.R10; source++ {
		for destination := asm.R0; destination <= asm.R10; destination++ {
			if source == destination {
				continue
			}
			value, ok := memoryCopyValueRegister(source, destination)
			if !ok {
				t.Fatalf("memoryCopyValueRegister(%s, %s) found no scratch register", source, destination)
			}
			if value == source || value == destination {
				t.Errorf("memoryCopyValueRegister(%s, %s) reused an input register %s", source, destination, value)
			}
		}
	}
}

func TestCompileFileAcceptsProvenDynamicArrayIndexes(t *testing.T) {
	for _, entry := range []string{
		"DynamicArrayIndex",
		"GuardedSignedIndex",
		"GuardedOrIndex",
		"GuardedUnsignedIndex",
		"JoinedIndex",
		"BoundedLoopIndex",
		"GuardedStructArrayIndex",
	} {
		t.Run(entry, func(t *testing.T) {
			spec, err := testCompileFile("testdata/slices.go", entry, ebpf.XDP)
			if err != nil {
				t.Fatalf("CompileFile() error = %v", err)
			}
			if spec == nil || len(spec.Instructions) == 0 {
				t.Fatalf("CompileFile() = %#v, want nonempty program", spec)
			}
		})
	}
}

func TestCompiledFunctionPlanRetainsAnalysisProofsAndMeasurements(t *testing.T) {
	compiled, err := compileSource("testdata/slices.go", "DynamicArrayIndex", ebpf.XDP, true)
	if err != nil {
		t.Fatalf("compile DynamicArrayIndex: %v", err)
	}
	functionPlan, ok := compiled.resourcePlan.FunctionPlans[compiled.moduleIR.Entry]
	if !ok {
		t.Fatal("resource plan omitted entry FunctionPlan")
	}
	if functionPlan.Function != compiled.moduleIR.Entry {
		t.Error("entry FunctionPlan does not retain its semantic IR function")
	}
	if !functionPlan.Budget.Measured || functionPlan.Budget.MeasuredStackBytes <= 0 || functionPlan.Budget.MeasuredInstructionCount <= 0 {
		t.Errorf("entry FunctionPlan has no emitted resource measurements: %+v", functionPlan.Budget)
	}
	foundIndexProof := false
	for _, proof := range functionPlan.Proofs {
		if proof.Rule == ProofMemoryRange && proof.Subject == "indexed memory access" {
			foundIndexProof = true
			if proof.Function == "" || proof.Reason == "" || proof.Position == token.NoPos {
				t.Errorf("indexed memory proof lacks source provenance: %+v", proof)
			}
		}
	}
	if !foundIndexProof {
		t.Errorf("entry FunctionPlan has no index range proof: %+v", functionPlan.Proofs)
	}
}

func TestCompileFileRejectsUnprovenDynamicArrayIndexes(t *testing.T) {
	tests := []struct {
		entry string
		want  string
	}{
		{entry: "UnsafeDynamicIndex", want: "dynamic array or slice index range unknown"},
		{entry: "UnsafeSignedIndex", want: "dynamic array or slice index range unknown"},
		{entry: "UnsafeEqualLengthIndex", want: "dynamic array or slice index range [0, 2]"},
		{entry: "UnsafeJoinIndex", want: "dynamic array or slice index range [0, 2]"},
		{entry: "UnsafeWrappingConversion", want: "dynamic array or slice index range unknown"},
	}
	for _, test := range tests {
		t.Run(test.entry, func(t *testing.T) {
			spec, err := testCompileFile("testdata/slices.go", test.entry, ebpf.TracePoint)
			if err == nil || spec != nil || !strings.Contains(err.Error(), test.want) || !strings.Contains(err.Error(), "add an explicit bounds check") || !strings.Contains(err.Error(), "slices.go:") {
				t.Fatalf("CompileFile() = (%v, %v), want located proof error containing %q", spec, err, test.want)
			}
		})
	}
}

func TestCompileCollectionRejectsMapPointerAfterTransitiveWrite(t *testing.T) {
	spec, err := testCompileCollection("testdata/memory.go", "UnsafeStaleMapValue", ebpf.TracePoint)
	if err == nil || spec != nil || !strings.Contains(err.Error(), "map lookup result is not checked against nil") {
		t.Fatalf("CompileCollection() = (%v, %v), want stale map value proof error", spec, err)
	}
}

func TestCompileCollectionKeepsMapPointerProofAcrossUnrelatedWrite(t *testing.T) {
	spec, err := testCompileCollection("testdata/memory.go", "SafeMapValueAfterUnrelatedWrite", ebpf.XDP)
	if err != nil {
		t.Fatalf("CompileCollection() error = %v", err)
	}
	if spec == nil || len(spec.Maps) != 2 {
		t.Fatalf("CompileCollection() = %#v, want both referenced maps", spec)
	}
}

func TestCompileFixedBackedSlices(t *testing.T) {
	for _, entry := range []string{"StaticSlice", "SliceLiteralAlias", "SliceRange", "SliceReslice", "SliceLengthCapacity", "SliceAppendNoGrowth", "SliceAppendOverlap", "SliceAppendFromOtherBacking", "SliceDescriptorSubprogramCall", "SliceDescriptorDynamicSubprogramCall", "SliceDescriptorAggregateResultCall", "SliceIndexSubprogramCall"} {
		t.Run(entry, func(t *testing.T) {
			program, err := compileTestProgram(t, "testdata/slices.go", entry, ebpf.XDP)
			if err != nil {
				t.Fatalf("CompileFile() error = %v", err)
			}
			if program == nil || len(program.Instructions) == 0 {
				t.Fatalf("CompileFile() = %#v, want a nonempty program", program)
			}
		})
	}
	program, err := compileTestProgram(t, "testdata/slices.go", "BoundedDynamicByteSlice", ebpf.XDP)
	if err != nil {
		t.Fatalf("CompileFile() for bounded dynamic make: %v", err)
	}
	if program == nil || len(program.Instructions) == 0 {
		t.Fatalf("bounded dynamic slice program = %#v, want nonempty instructions", program)
	}
	program, err = compileTestProgram(t, "testdata/slices.go", "BoundedDynamicMakeSlice", ebpf.XDP)
	if err != nil {
		t.Fatalf("CompileFile() for bounded dynamic make([]T, n): %v", err)
	}
	if program == nil || len(program.Instructions) == 0 {
		t.Fatalf("bounded dynamic make program = %#v, want nonempty instructions", program)
	}
	program, err = compileTestProgram(t, "testdata/slices.go", "DynamicMakeSliceReslice", ebpf.XDP)
	if err != nil {
		t.Fatalf("CompileFile() for dynamic reslice of bounded make: %v", err)
	}
	if program == nil || len(program.Instructions) == 0 {
		t.Fatalf("dynamic make reslice program = %#v, want nonempty instructions", program)
	}
	program, err = compileTestProgram(t, "testdata/slices.go", "DynamicMakeSliceResliceFromOne", ebpf.XDP)
	if err != nil {
		t.Fatalf("CompileFile() for dynamic reslice with a constant nonzero low offset: %v", err)
	}
	if program == nil || len(program.Instructions) == 0 {
		t.Fatalf("dynamic make reslice with constant low offset = %#v, want nonempty instructions", program)
	}
	program, err = compileTestProgram(t, "testdata/slices.go", "DynamicAppendNoGrowth", ebpf.XDP)
	if err != nil {
		t.Fatalf("CompileFile() for bounded no-growth append: %v", err)
	}
	if program == nil || len(program.Instructions) == 0 {
		t.Fatalf("dynamic append program = %#v, want nonempty instructions", program)
	}
	program, err = compileTestProgram(t, "testdata/slices.go", "SliceDescriptorPhi", ebpf.XDP)
	if err != nil {
		t.Fatalf("CompileFile() for same-backing slice Phi: %v", err)
	}
	if program == nil || len(program.Instructions) == 0 {
		t.Fatalf("slice Phi program = %#v, want nonempty instructions", program)
	}
	program, err = compileTestProgram(t, "testdata/slices.go", "DynamicMakeSliceRange", ebpf.XDP)
	if err != nil {
		t.Fatalf("CompileFile() for range over bounded dynamic slice: %v", err)
	}
	if program == nil || len(program.Instructions) == 0 {
		t.Fatalf("dynamic slice range program = %#v, want nonempty instructions", program)
	}
	for _, test := range []struct {
		entry string
		want  string
	}{
		{entry: "DynamicSliceMake", want: "proven capacity within the eBPF stack budget"},
		{entry: "DynamicSliceIndexWithoutLengthProof", want: "not proven below its runtime length"},
		{entry: "DynamicSliceMakePossiblyNegative", want: "nonnegative length"},
		{entry: "DynamicSliceMakeLengthExceedsCapacity", want: "slice bounds and fixed backing storage"},
		{entry: "DynamicResliceLowOffset", want: "dynamic slice low offset cannot address local stack backing"},
		{entry: "DynamicAppendMayGrow", want: "built-in append requires fixed backing storage with a statically proven no-growth result"},
		{entry: "SliceDescriptorDifferentBackingPhi", want: "slice phi requires one fixed backing across all incoming edges"},
	} {
		t.Run(test.entry+"Rejected", func(t *testing.T) {
			program, err := compileTestProgram(t, "testdata/slices.go", test.entry, ebpf.XDP)
			if err == nil || program != nil || !strings.Contains(err.Error(), test.want) {
				t.Fatalf("CompileFile() = (%v, %v), want error containing %q", program, err, test.want)
			}
		})
	}
}

func TestCompileBuiltinCopyAndClear(t *testing.T) {
	for _, entry := range []string{
		"CopyOverlappingRight",
		"CopyOverlappingLeft",
		"CopyOverlapAllRanges",
		"CopyBoundedDynamicLength",
		"CopyAggregateElements",
		"CopyZeroSizedElements",
		"CopyNilSource",
		"CopyNilDestination",
		"CopyBothNil",
		"ClearNilMapNoop",
		"ClearOnlySliceLength",
		"ClearBoundedDynamicLength",
		"ClearAggregateElements",
	} {
		t.Run(entry, func(t *testing.T) {
			program, err := testCompileFile("testdata/memory.go", entry, ebpf.XDP)
			if err != nil {
				t.Fatalf("compile builtin entry: %v", err)
			}
			if program == nil || program.Type != ebpf.XDP || len(program.Instructions) == 0 {
				t.Fatalf("program = %#v, want nonempty XDP program", program)
			}
		})
	}
}

func TestBuiltinCopyHostReferences(t *testing.T) {
	right := []uint32{1, 2, 3, 4}
	rightCount := copy(right[1:], right[:3])
	left := []uint32{1, 2, 3, 4}
	leftCount := copy(left[:3], left[1:])
	var nilSource []uint32
	nilSourceDestination := [2]uint32{7, 11}
	nilSourceCount := copy(nilSourceDestination[:], nilSource)
	var nilDestination []uint32
	nilDestinationSource := [2]uint32{7, 11}
	nilDestinationCount := copy(nilDestination, nilDestinationSource[:])
	var nilBothDestination, nilBothSource []uint32
	nilBothCount := copy(nilBothDestination, nilBothSource)
	type record struct {
		value uint32
		kind  uint16
	}
	aggregateSource := [2]record{{value: 0x12345678, kind: 0x3456}, {value: 0xabcdef01, kind: 0x2345}}
	var aggregateDestination [2]record
	aggregateCount := copy(aggregateDestination[:], aggregateSource[:])
	var zeroSizedSource [2]struct{}
	var zeroSizedDestination [3]struct{}
	zeroSizedCount := copy(zeroSizedDestination[:], zeroSizedSource[:])
	shortDestination := make([]uint32, 2)
	shortSource := []uint32{11, 22, 33}
	boundedCopyCount := copy(shortDestination, shortSource)

	tests := []struct {
		name string
		got  []uint32
		want []uint32
	}{
		{name: "overlap toward higher indexes", got: []uint32{uint32(rightCount), right[0], right[1], right[2], right[3]}, want: []uint32{3, 1, 1, 2, 3}},
		{name: "overlap toward lower indexes", got: []uint32{uint32(leftCount), left[0], left[1], left[2], left[3]}, want: []uint32{3, 2, 3, 4, 4}},
		{name: "nil source leaves destination unchanged", got: []uint32{uint32(nilSourceCount), nilSourceDestination[0], nilSourceDestination[1]}, want: []uint32{0, 7, 11}},
		{name: "nil destination copies zero elements", got: []uint32{uint32(nilDestinationCount)}, want: []uint32{0}},
		{name: "both nil copies zero elements", got: []uint32{uint32(nilBothCount)}, want: []uint32{0}},
		{name: "count is the smaller length", got: []uint32{uint32(boundedCopyCount), shortDestination[0], shortDestination[1]}, want: []uint32{2, 11, 22}},
		{name: "aggregate elements copy by value", got: []uint32{uint32(aggregateCount), aggregateDestination[0].value, uint32(aggregateDestination[0].kind), aggregateDestination[1].value, uint32(aggregateDestination[1].kind)}, want: []uint32{2, 0x12345678, 0x3456, 0xabcdef01, 0x2345}},
		{name: "zero-sized elements still return the count", got: []uint32{uint32(zeroSizedCount)}, want: []uint32{2}},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			if !reflect.DeepEqual(test.got, test.want) {
				t.Fatalf("native Go copy reference = %#v, want %#v", test.got, test.want)
			}
		})
	}
	for _, length := range []uint32{0, 1, 3} {
		t.Run(fmt.Sprintf("bounded dynamic length %d", length), func(t *testing.T) {
			destination := make([]uint32, int(length), 3)
			source := []uint32{11, 22, 33}
			count := copy(destination, source)
			var first, second uint32
			if len(destination) > 0 {
				first = destination[0]
			}
			if len(destination) > 1 {
				second = destination[1]
			}
			want := []uint32{length, 0, 0}
			if length > 0 {
				want[1] = 11
			}
			if length > 1 {
				want[2] = 22
			}
			got := []uint32{uint32(count), first, second}
			if !reflect.DeepEqual(got, want) {
				t.Fatalf("native Go bounded copy reference = %#v, want %#v", got, want)
			}
		})
	}
}

func TestBuiltinCopyOverlapLengthsHostReference(t *testing.T) {
	for length := 0; length <= 8; length++ {
		for _, direction := range []struct {
			name        string
			destination int
			source      int
		}{
			{name: "toward higher indexes", destination: 1, source: 0},
			{name: "toward lower indexes", destination: 0, source: 1},
		} {
			t.Run(fmt.Sprintf("%s/length=%d", direction.name, length), func(t *testing.T) {
				var got, want [10]uint32
				for index := range got {
					got[index] = uint32(index*13 + 7)
				}
				want = got
				snapshot := append([]uint32(nil), want[direction.source:direction.source+length]...)
				for index, value := range snapshot {
					want[direction.destination+index] = value
				}
				count := copy(
					got[direction.destination:direction.destination+length],
					got[direction.source:direction.source+length],
				)
				if count != length || !reflect.DeepEqual(got, want) {
					t.Fatalf("native overlapping copy = (count %d, values %v), want (count %d, values %v)", count, got, length, want)
				}
			})
		}
	}
}

func TestBuiltinCopyOverlapAllRangesHostReference(t *testing.T) {
	for arrayLength := 0; arrayLength <= 8; arrayLength++ {
		for destinationStart := 0; destinationStart <= arrayLength; destinationStart++ {
			for destinationEnd := destinationStart; destinationEnd <= arrayLength; destinationEnd++ {
				for sourceStart := 0; sourceStart <= arrayLength; sourceStart++ {
					for sourceEnd := sourceStart; sourceEnd <= arrayLength; sourceEnd++ {
						var got, want [8]uint32
						for index := range got {
							got[index] = uint32(index*17 + 3)
						}
						want = got

						source := want[sourceStart:sourceEnd]
						snapshot := append([]uint32(nil), source...)
						wantCount := min(destinationEnd-destinationStart, sourceEnd-sourceStart)
						copy(want[destinationStart:destinationEnd], snapshot)

						gotCount := copy(
							got[destinationStart:destinationEnd],
							got[sourceStart:sourceEnd],
						)
						if gotCount != wantCount || got != want {
							t.Fatalf(
								"copy(array len %d, dst [%d:%d], src [%d:%d]) = (count %d, %v), want (count %d, %v)",
								arrayLength,
								destinationStart,
								destinationEnd,
								sourceStart,
								sourceEnd,
								gotCount,
								got,
								wantCount,
								want,
							)
						}
					}
				}
			}
		}
	}
}

func TestCompileBuiltinMinMax(t *testing.T) {
	for _, entry := range []string{
		"MinSignedValues",
		"MaxSignedValues",
		"MinUnsignedValues",
		"MaxUnsignedValues",
		"MinNamedSignedValue",
		"MaxSingleValue",
		"MinArgumentsEvaluatedOnceInOrder",
		"StaticMinMixedConstants",
		"StaticMaxIotaConstants",
	} {
		t.Run(entry, func(t *testing.T) {
			program, err := testCompileFile("testdata/memory.go", entry, ebpf.XDP)
			if err != nil {
				t.Fatalf("compile min/max entry: %v", err)
			}
			if program == nil || program.Type != ebpf.XDP || len(program.Instructions) == 0 {
				t.Fatalf("program = %#v, want nonempty XDP program", program)
			}
		})
	}
}

func TestCompileBuiltinNew(t *testing.T) {
	for _, entry := range []string{
		"NewScalarZero",
		"NewScalarAliasMutation",
		"NewAggregateZero",
		"NewArrayIndex",
		"NewLoopAllocationReset",
	} {
		t.Run(entry, func(t *testing.T) {
			program, err := testCompileFile("testdata/memory.go", entry, ebpf.XDP)
			if err != nil {
				t.Fatalf("compile new(T) entry: %v", err)
			}
			if program == nil || program.Type != ebpf.XDP || len(program.Instructions) == 0 {
				t.Fatalf("program = %#v, want nonempty XDP program", program)
			}
		})
	}
}

func TestCompileBuiltinNewExpression(t *testing.T) {
	for _, entry := range []string{
		"NewExpressionSnapshot",
		"NewAggregateExpressionSnapshot",
		"NewExpressionEvaluatedOnce",
	} {
		t.Run(entry, func(t *testing.T) {
			program, err := testCompileFile("testdata/memory.go", entry, ebpf.XDP)
			if err != nil {
				t.Fatalf("compile new(expr) entry: %v", err)
			}
			if program == nil || program.Type != ebpf.XDP || len(program.Instructions) == 0 {
				t.Fatalf("program = %#v, want nonempty XDP program", program)
			}
		})
	}
}

func TestBuiltinNewHostReference(t *testing.T) {
	tests := []struct {
		name string
		got  uint32
		want uint32
	}{
		{name: "scalar zero", got: *new(uint32), want: 0}, //nolint:gocritic // intentionally tests new(T) zero value
		{name: "alias mutation", got: func() uint32 {
			original := new(uint32)
			alias := original
			*alias = 0x12345678
			return *original + *alias
		}(), want: 0x2468acf0},
		{name: "aggregate zero", got: func() uint32 {
			type record struct {
				Count  uint32
				Detail struct {
					Kind  uint8
					Flags [2]uint16
				}
			}
			value := new(record)
			return value.Count + uint32(value.Detail.Kind) + uint32(value.Detail.Flags[0]) + uint32(value.Detail.Flags[1])
		}(), want: 0},
		{name: "array index", got: func() uint32 {
			values := new([3]uint32)
			values[2] = 0x89abcdef
			return values[0] + values[1] + values[2]
		}(), want: 0x89abcdef},
		{name: "allocation reset", got: func() uint32 {
			var sum uint32
			for index := range 3 {
				value := new(uint32)
				*value = uint32(index) + 1
				sum += *value
			}
			return sum
		}(), want: 6},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			if test.got != test.want {
				t.Fatalf("Go new(T) result = %#x, want %#x", test.got, test.want)
			}
		})
	}
}

func TestNewExpressionHostReference(t *testing.T) {
	var seed uint32 = 10
	scalar := new(seed + 1)
	seed = 0
	*scalar += 5
	if *scalar != 16 {
		t.Fatalf("new(expr) scalar snapshot = %d, want 16", *scalar)
	}

	type record struct {
		Count  uint32
		Detail struct {
			Kind  uint8
			Flags [2]uint16
		}
	}
	seed = 4
	aggregate := new(record{
		Count: seed,
		Detail: struct {
			Kind  uint8
			Flags [2]uint16
		}{Kind: uint8(seed), Flags: [2]uint16{uint16(seed + 1), uint16(seed + 2)}},
	})
	seed = 0
	aggregate.Detail.Flags[1]++
	aggregateResult := aggregate.Count + uint32(aggregate.Detail.Kind) + uint32(aggregate.Detail.Flags[0]) + uint32(aggregate.Detail.Flags[1])
	if aggregateResult != 20 {
		t.Fatalf("new(expr) aggregate snapshot = %d, want 20", aggregateResult)
	}

	seed = 10
	var evaluations uint32
	initializer := func() uint32 {
		evaluations++
		return seed + evaluations
	}
	value := new(initializer())
	seed = 0
	*value += 5
	result := *value + evaluations*100
	if result != 116 || evaluations != 1 {
		t.Fatalf("new(expr) evaluated result/count = %d/%d, want 116/1", result, evaluations)
	}
}

func TestCompileBuiltinNewRejectsPointerReturnAcrossSubprogram(t *testing.T) {
	program, err := testCompileFile("testdata/memory.go", "NewEscapingPointerUnsupported", ebpf.XDP)
	want := "called functions may return one supported scalar, fixed aggregate, bounded string, or statically resolved channel"
	if err == nil || program != nil || !strings.Contains(err.Error(), want) || !strings.Contains(err.Error(), "memory.go:") {
		t.Fatalf("CompileFile() = (%v, %v), want source-located pointer-result rejection containing %q", program, err, want)
	}
}

func TestCompileRejectsUnprovenPointerArgument(t *testing.T) {
	program, err := testCompileFile("testdata/memory.go", "NewPointerArgumentNilUnsupported", ebpf.XDP)
	want := "pointer argument must reference proven non-nil local stack storage"
	if err == nil || program != nil || !strings.Contains(err.Error(), want) || !strings.Contains(err.Error(), "memory.go:") {
		t.Fatalf("CompileFile() = (%v, %v), want source-located pointer proof rejection containing %q", program, err, want)
	}
}

func TestCompileUnsafeAlignof(t *testing.T) {
	for _, entry := range []string{
		"StaticAlignofScalar",
		"StaticAlignofArray",
		"StaticAlignofStruct",
		"StaticAlignofNamedAlias",
		"StaticAlignofGenericInstance",
		"StaticAlignofOperandNotEvaluated",
	} {
		t.Run(entry, func(t *testing.T) {
			program, err := testCompileFile("testdata/memory.go", entry, ebpf.XDP)
			if err != nil {
				t.Fatalf("compile unsafe.Alignof entry: %v", err)
			}
			if program == nil || program.Type != ebpf.XDP || len(program.Instructions) == 0 {
				t.Fatalf("program = %#v, want nonempty XDP program", program)
			}
		})
	}
}

func TestCompilePromotedFieldSelectors(t *testing.T) {
	for _, entry := range []string{
		"PromotedSelectorNestedValue",
		"PromotedSelectorShallowShadow",
	} {
		t.Run(entry, func(t *testing.T) {
			program, err := testCompileFile("testdata/structs.go", entry, ebpf.XDP)
			if err != nil {
				t.Fatalf("compile promoted field selector entry: %v", err)
			}
			if program == nil || program.Type != ebpf.XDP || len(program.Instructions) == 0 {
				t.Fatalf("program = %#v, want nonempty XDP program", program)
			}
		})
	}
}

func TestPromotedSelectorHostReference(t *testing.T) {
	type leaf struct{ Value uint32 }
	type middle struct {
		leaf
		Version uint32
	}
	type root struct {
		middle
		Extra uint32
	}
	var nested root
	nested.middle.leaf.Value = 5
	nested.middle.Version = 7
	nested.Extra = 11
	if got, want := nested.Value*10000+nested.Version*100+nested.Extra, uint32(50711); got != want {
		t.Fatalf("nested promoted selectors = %d, want %d", got, want)
	}

	type shadowRoot struct {
		leaf
		Value uint32
	}
	var shadow shadowRoot
	shadow.leaf.Value = 11
	shadow.Value = 29
	if got, want := shadow.leaf.Value+shadow.Value, uint32(40); got != want {
		t.Fatalf("explicit and shallow shadow selectors = %d, want %d", got, want)
	}
}

func TestCompilePromotedFieldKeys(t *testing.T) {
	for _, entry := range []string{"PromotedFieldKey", "PromotedFieldKeyNested"} {
		t.Run(entry, func(t *testing.T) {
			const source = "testdata/structs.go"
			program, err := testCompileFile(source, entry, ebpf.XDP)
			if err != nil {
				t.Fatalf("compile %s: %v", entry, err)
			}
			if program == nil || program.Type != ebpf.XDP || len(program.Instructions) == 0 {
				t.Fatalf("program = %#v, want nonempty XDP program", program)
			}

			object, err := testCompileObject(source, entry, ebpf.XDP, &Options{License: "GPL", EnableBTF: true})
			if err != nil {
				t.Fatalf("compile %s to ELF: %v", entry, err)
			}
			collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
			if err != nil {
				t.Fatalf("parse %s ELF: %v", entry, err)
			}
			program = collection.Programs[entry]
			if program == nil || len(program.Instructions) == 0 {
				t.Fatalf("object program = %#v, want nonempty %s entry", program, entry)
			}
			if _, err := collection.Types.AnyTypeByName("ruraq_func_0"); err != nil {
				t.Fatalf("object has no BTF entry function: %v", err)
			}
		})
	}
}

func TestLargeLocalUsesCompilerScratchpad(t *testing.T) {
	object, metrics, err := newCompiler().CompileObjectWithMetrics(
		"testdata/memory.go", "LargeLocalScratchpad", ebpf.XDP,
		&Options{License: "GPL", EnableBTF: true},
	)
	if err != nil {
		t.Fatalf("compile large local: %v", err)
	}
	if len(metrics) < 2 {
		t.Fatalf("backend metrics = %#v, want entry and large-local helper measurements", metrics)
	}
	for _, metric := range metrics {
		if metric.StackBytes > maxStackBytes {
			t.Fatalf("function %s uses %d stack bytes, want at most %d", metric.Function, metric.StackBytes, maxStackBytes)
		}
	}
	collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("parse large-local object: %v", err)
	}
	var scratchName string
	for name, spec := range collection.Maps {
		if strings.HasPrefix(name, "ruraq_s_") {
			if scratchName != "" {
				t.Fatalf("scratchpad maps = %q and %q, want one map", scratchName, name)
			}
			scratchName = name
			if spec.Type != ebpf.PerCPUArray || spec.KeySize != 4 || spec.MaxEntries != 1 || spec.ValueSize < 1024 {
				t.Fatalf("scratchpad map %q = %#v, want a one-entry per-CPU array large enough for the local", name, spec)
			}
		}
	}
	if scratchName == "" {
		t.Fatal("object has no compiler-managed per-CPU scratchpad map")
	}
	program := collection.Programs["LargeLocalScratchpad"]
	if program == nil {
		t.Fatalf("object programs = %v, want LargeLocalScratchpad", collection.Programs)
	}
	foundLookup := false
	for _, instruction := range program.Instructions {
		if instruction.IsLoadFromMap() && instruction.Reference() == scratchName {
			foundLookup = true
			break
		}
	}
	if !foundLookup {
		t.Fatalf("program has no map relocation for scratchpad %q", scratchName)
	}
}

func TestLargeLocalScratchpadRejectsEscapes(t *testing.T) {
	for _, test := range []struct {
		entry string
		want  string
	}{
		{entry: "LargeLocalScratchpadGlobalEscape", want: "pointer retention would require unsupported heap allocation"},
		{entry: "LargeLocalScratchpadReturnEscape", want: "called functions may return one supported scalar"},
	} {
		test := test
		t.Run(test.entry, func(t *testing.T) {
			program, err := testCompileFile("testdata/memory.go", test.entry, ebpf.XDP)
			if err == nil || program != nil || !strings.Contains(err.Error(), test.want) {
				t.Fatalf("CompileFile() = (%#v, %v), want scratchpad escape rejection", program, err)
			}
		})
	}
}

func TestCombinedLocalsPromoteToScratchpadAtFrameBudget(t *testing.T) {
	object, metrics, err := newCompiler().CompileObjectWithMetrics(
		"testdata/memory.go", "CombinedLocalScratchpad", ebpf.XDP,
		&Options{License: "GPL", EnableBTF: true},
	)
	if err != nil {
		t.Fatalf("compile combined locals: %v", err)
	}
	if len(metrics) != 1 || metrics[0].StackBytes > scratchFrameBudget {
		t.Fatalf("backend metrics = %#v, want a frame no larger than %d bytes", metrics, scratchFrameBudget)
	}
	collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("parse combined-local object: %v", err)
	}
	var found bool
	for name, spec := range collection.Maps {
		if strings.HasPrefix(name, "ruraq_s_") {
			found = true
			if spec.Type != ebpf.PerCPUArray || spec.ValueSize < 300 {
				t.Fatalf("scratchpad map %q = %#v, want a per-CPU array containing a promoted local", name, spec)
			}
		}
	}
	if !found {
		t.Fatal("combined locals did not produce a compiler-managed scratchpad")
	}
}

func TestPromotedFieldKeysHostReference(t *testing.T) {
	type leaf struct{ Value uint32 }
	type outer struct{ leaf }
	type middle struct{ leaf }
	type root struct{ middle }

	const want uint32 = 99
	if got := (outer{Value: 99}).Value; got != want {
		t.Errorf("promoted field key = %d, want %d", got, want)
	}
	if got := (root{Value: 99}).Value; got != want {
		t.Errorf("nested promoted field key = %d, want %d", got, want)
	}
}

func TestUnsafeAlignofHostReference(t *testing.T) {
	type alignedWord uint64
	type alignedWordAlias = alignedWord
	type alignedCell[T any] struct{ Value T }
	type padded struct {
		Byte  uint8
		Value uint32
	}

	cases := []struct {
		name string
		got  uintptr
		want uintptr
	}{
		{name: "scalar", got: unsafe.Alignof(uint64(0)), want: 8},
		{name: "array", got: unsafe.Alignof([3]uint16{}), want: 2},
		{name: "struct", got: unsafe.Alignof(padded{}), want: unsafe.Alignof(uint32(0))},
		{name: "named alias", got: unsafe.Alignof(alignedWordAlias(0)), want: 8},
		{name: "generic instance", got: unsafe.Alignof(alignedCell[uint64]{}), want: 8},
	}
	var calls uint32
	observe := func() uint32 { //nolint:staticcheck // intentionally passed unevaluated to unsafe.Alignof
		calls++
		return 0
	}
	cases = append(cases, struct {
		name string
		got  uintptr
		want uintptr
	}{name: "operand not evaluated", got: unsafe.Alignof(observe()) + uintptr(calls), want: 4})

	for _, test := range cases {
		t.Run(test.name, func(t *testing.T) {
			if test.got != test.want {
				t.Fatalf("unsafe.Alignof result = %d, want %d", test.got, test.want)
			}
		})
	}
	if calls != 0 {
		t.Fatalf("unsafe.Alignof evaluated its operand %d times, want 0", calls)
	}
}

func TestCompileUnsafeSliceData(t *testing.T) {
	for _, entry := range []string{
		"UnsafeSliceDataOffset",
		"UnsafeSliceDataZeroLengthWithCapacity",
		"UnsafeSliceDataMakeZeroLengthWithCapacity",
		"UnsafeSliceDataNil",
		"UnsafeAddPositiveOffset",
		"UnsafeAddNegativeOffset",
		"UnsafeSliceLocalPrefix",
		"UnsafeSliceNilZero",
		"UnsafeSliceZeroLengthNonNil",
	} {
		t.Run(entry, func(t *testing.T) {
			program, err := compileTestProgram(t, "testdata/memory.go", entry, ebpf.XDP)
			if err != nil {
				t.Fatalf("compile %s: %v", entry, err)
			}
			if program == nil || len(program.Instructions) == 0 {
				t.Fatalf("compiled program = %#v, want nonempty XDP program", program)
			}
		})
	}
}

func TestUnsafeSliceDataHostReferenceSemantics(t *testing.T) {
	t.Run("nonzero slice offset", func(t *testing.T) {
		backing := [4]uint32{3, 5, 7, 11}
		*unsafe.SliceData(backing[1:3]) += 9
		if backing[1] != 14 || backing[0] != 3 || backing[2] != 7 {
			t.Fatalf("backing after first-element mutation = %v", backing)
		}
	})
	t.Run("zero length but positive capacity", func(t *testing.T) {
		backing := [2]uint32{17, 29}
		*unsafe.SliceData(backing[:0]) += 3
		if backing != [2]uint32{20, 29} {
			t.Fatalf("backing after mutation = %v, want [20 29]", backing)
		}
	})
	t.Run("nil slice", func(t *testing.T) {
		var empty []uint32
		if unsafe.SliceData(empty) != nil {
			t.Fatal("unsafe.SliceData(nil) is non-nil")
		}
	})
}

func TestUnsafeAddHostReferenceSemantics(t *testing.T) {
	t.Run("positive offset", func(t *testing.T) {
		backing := [3]uint32{3, 5, 7}
		second := (*uint32)(unsafe.Add(unsafe.Pointer(unsafe.SliceData(backing[:])), unsafe.Sizeof(backing[0])))
		*second += 9
		if backing != [3]uint32{3, 14, 7} {
			t.Fatalf("backing after mutation = %v, want [3 14 7]", backing)
		}
	})
	t.Run("negative offset", func(t *testing.T) {
		backing := [3]uint32{3, 5, 7}
		first := (*uint32)(unsafe.Add(unsafe.Pointer(&backing[1]), -4))
		*first += 9
		if backing != [3]uint32{12, 5, 7} {
			t.Fatalf("backing after mutation = %v, want [12 5 7]", backing)
		}
	})
}

func TestUnsafeSliceHostReferenceSemantics(t *testing.T) {
	t.Run("local backing and exact descriptor", func(t *testing.T) {
		backing := [4]uint32{2, 3, 5, 7}
		values := unsafe.Slice(&backing[1], 2)
		values[1] += 9
		if values[0] != 3 || values[1] != 14 || len(values) != 2 || cap(values) != 2 {
			t.Fatalf("values/backing = %v/%v, want [3 14]/[2 3 14 7]", values, backing)
		}
	})
	t.Run("nil pointer and zero length", func(t *testing.T) {
		values := unsafe.Slice((*uint32)(nil), 0)
		if values != nil || len(values) != 0 || cap(values) != 0 {
			t.Fatalf("unsafe.Slice(nil, 0) = %#v, len=%d cap=%d", values, len(values), cap(values))
		}
	})
	t.Run("non-nil pointer and zero length", func(t *testing.T) {
		backing := [1]uint32{11}
		values := unsafe.Slice(&backing[0], 0)
		if values == nil || len(values) != 0 || cap(values) != 0 {
			t.Fatalf("unsafe.Slice(non-nil, 0) = %#v, len=%d cap=%d", values, len(values), cap(values))
		}
	})
}

func TestCompileUnsafeSliceDataRejectsUnspecifiedCapacityAndOtherUnsafeCalls(t *testing.T) {
	for _, test := range []struct {
		entry string
		want  string
	}{
		{entry: "UnsafeSliceDataCapZeroRejected", want: "unsafe.SliceData requires a proven positive slice capacity"},
		{entry: "UnsafeAddDynamicOffsetRejected", want: "unsafe.Add offset must be a representable integer constant"},
		{entry: "UnsafeAddOutsideAllocationRejected", want: "unsafe.Add result must remain within a live local allocation"},
		{entry: "UnsafeSliceDynamicLengthRejected", want: "unsafe.Slice length must be a representable integer constant"},
		{entry: "UnsafeSlicePastAllocationRejected", want: "unsafe.Slice requires a live local pointer and a length within its allocation"},
		{entry: "UnsafeSliceNilPositiveRejected", want: "unsafe.Slice requires a live local pointer and a length within its allocation"},
	} {
		t.Run(test.entry, func(t *testing.T) {
			_, err := compileTestProgram(t, "testdata/memory.go", test.entry, ebpf.XDP)
			if err == nil || !strings.Contains(err.Error(), test.want) {
				t.Fatalf("compile error = %v, want substring %q", err, test.want)
			}
		})
	}
}

func TestCompileCopySliceStartOffsetUsesElementUnits(t *testing.T) {
	object, err := testCompileObject("testdata/memory.go", "CopyThenClearAliasedSlice", ebpf.XDP, &Options{License: "GPL"})
	if err != nil {
		t.Fatal(err)
	}
	spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatal(err)
	}
	program := spec.Programs["CopyThenClearAliasedSlice"]
	if program == nil {
		t.Fatal("compiled object is missing CopyThenClearAliasedSlice")
	}
	inCopyTail := false
	sawElementOffset := false
	for _, ins := range program.Instructions {
		if sym := ins.Symbol(); sym != "" {
			inCopyTail = strings.Contains(sym, "effectsCopyTail")
		}
		if !inCopyTail {
			continue
		}
		if ins.OpCode == asm.Add.Op(asm.ImmSource) && ins.Dst == asm.R1 {
			if ins.Constant == 16 {
				t.Fatalf("effectsCopyTail double-scaled []uint32 startOffset by elementSize: %v", ins)
			}
			if ins.Constant == 4 {
				sawElementOffset = true
			}
		}
	}
	if !sawElementOffset {
		t.Fatal("expected effectsCopyTail to offset destination pointer by 4 bytes for destination[1:]")
	}
}

func TestCompileTaskOwnershipRejectsInvalidUse(t *testing.T) {
	for _, test := range []struct {
		entry string
		want  string
	}{
		{"TaskUncheckedDeref", "live ownership reference"},
		{"TaskUseAfterTransfer", "live ownership reference"},
	} {
		t.Run(test.entry, func(t *testing.T) {
			object, err := testCompileObject("testdata/objects.go", test.entry, ebpf.Syscall, &Options{License: "GPL", EnableCORE: true})
			if object != nil || err == nil || !strings.Contains(err.Error(), test.want) {
				t.Fatalf("CompileObject(%s) = (%d bytes, %v), want error containing %q", test.entry, len(object), err, test.want)
			}
		})
	}
}

func TestCompileSessionProbeClosuresRejectInvalidCaptures(t *testing.T) {
	for _, entry := range []string{
		"KprobeSessionOversizedCapture",
		"KprobeSessionPointerCapture",
		"KprobeSessionKernelRefCapture",
	} {
		t.Run(entry, func(t *testing.T) {
			object, err := testCompileObject("testdata/tracing.go", entry, ebpf.Kprobe, &Options{
				License: "GPL",
				Section: "kprobe.session/bpf_fentry_test1",
			})
			if object != nil || err == nil || diag.CodeOf(err) != diag.CodeUnsupported {
				t.Fatalf("CompileObject(%s) = (%d bytes, %v [code %v]), want CodeUnsupported", entry, len(object), err, diag.CodeOf(err))
			}
		})
	}
}

func TestCompileKernelSocketOwnershipRejectsInvalidUse(t *testing.T) {
	for _, tc := range []struct{ entry, want string }{
		{"KernelSocketLeak", "owned object is not released"},
		{"KernelSocketDoubleClose", "release the same object more than once"},
	} {
		t.Run(tc.entry, func(t *testing.T) {
			object, err := testCompileObject("testdata/objects.go", tc.entry, ebpf.Syscall, &Options{License: "GPL"})
			if object != nil || err == nil || !strings.Contains(err.Error(), tc.want) {
				t.Fatalf("CompileObject(%s) = (%d bytes, %v), want error containing %q", tc.entry, len(object), err, tc.want)
			}
		})
	}
}

func TestObjectKfuncExternLinkage(t *testing.T) {
	for _, test := range []struct {
		entry  string
		names  []string
		absent string
	}{
		{"TaskInferredKptrStore", []string{taskAcquireKfunc, taskReleaseKfunc}, "bpf_obj_new_impl"},
		{"TaskAcquireRelease", []string{"bpf_task_from_vpid", taskReleaseKfunc}, "bpf_obj_new_impl"},
		{"TaskDeferredClose", []string{"bpf_task_from_vpid", taskReleaseKfunc}, "bpf_obj_new_impl"},
		{"KptrSetAndClear", []string{"bpf_obj_new_impl", "bpf_obj_drop_impl"}, taskAcquireKfunc},
		{"ArenaAllocateRelease", []string{"bpf_arena_alloc_pages", "bpf_arena_free_pages"}, "bpf_obj_new_impl"},
	} {
		t.Run(test.entry, func(t *testing.T) {
			object, err := testCompileObject("testdata/objects.go", test.entry, ebpf.Syscall, &Options{License: "GPL", EnableCORE: true})
			if err != nil {
				t.Fatal(err)
			}
			spec, err := btf.LoadSpecFromReader(bytes.NewReader(object))
			if err != nil {
				t.Fatal(err)
			}
			if _, err := spec.AnyTypeByName(test.absent); !errors.Is(err, btf.ErrNotFound) {
				t.Errorf("unreferenced extern %s: got %v, want absent from BTF", test.absent, err)
			}
			var ksyms *btf.Datasec
			if err := spec.TypeByName(".ksyms", &ksyms); err != nil {
				t.Fatal(err)
			}
			for _, name := range test.names {
				var decl *btf.Func
				if err := spec.TypeByName(name, &decl); err != nil {
					t.Fatal(err)
				}
				if decl.Linkage != btf.ExternFunc {
					t.Errorf("%s BTF linkage = %v, want extern", name, decl.Linkage)
				}
				var found bool
				for _, symbol := range ksyms.Vars {
					if symbol.Type == decl {
						found = true
						break
					}
				}
				if !found {
					t.Errorf("extern %s is missing from .ksyms", name)
				}
			}
		})
	}
}

func deniedKernelKfunc(verifierError *ebpf.VerifierError) string {
	if verifierError == nil {
		return ""
	}
	return deniedKernelKfuncLog(strings.Join(verifierError.Log, "\n"))
}

func deniedKernelKfuncLog(log string) string {
	for _, name := range []string{"bpf_obj_new_impl", "bpf_obj_drop_impl", "bpf_kptr_xchg", "bpf_arena_alloc_pages", "bpf_arena_free_pages", taskAcquireKfunc, taskReleaseKfunc} {
		if strings.Contains(log, "calling kernel function "+name+" is not allowed") {
			return name
		}
	}
	return ""
}

func verifierHasUntypedArenaReturn(verifierError *ebpf.VerifierError) bool {
	if verifierError == nil {
		return false
	}
	log := strings.Join(verifierError.Log, "\n")
	scalarReturn := strings.Contains(log, "R0=scalar()") || strings.Contains(log, "R0_w=scalar()")
	return strings.Contains(log, "call bpf_arena_alloc_pages") &&
		scalarReturn &&
		strings.Contains(log, "invalid mem access 'scalar'")
}

func TestDeniedKernelKfuncRequiresExactVerifierDiagnostic(t *testing.T) {
	tests := []struct {
		name string
		log  []string
		want string
	}{
		{
			name: "sleepable object allocation is unavailable",
			log:  []string{"calling kernel function bpf_obj_new_impl is not allowed"},
			want: "bpf_obj_new_impl",
		},
		{
			name: "arena free is unavailable",
			log:  []string{"processed 12 insns", "calling kernel function bpf_arena_free_pages is not allowed"},
			want: "bpf_arena_free_pages",
		},
		{
			name: "other verifier rejection is not a capability skip",
			log:  []string{"invalid mem access 'scalar'"},
		},
		{
			name: "similar diagnostic is not a capability skip",
			log:  []string{"calling kernel function bpf_obj_new_impl requires privilege"},
		},
	}

	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			got := deniedKernelKfunc(&ebpf.VerifierError{Log: test.log})
			if got != test.want {
				t.Fatalf("deniedKernelKfunc() = %q, want %q", got, test.want)
			}
		})
	}
}

func TestVerifierHasUntypedArenaReturnRequiresCompleteDiagnostic(t *testing.T) {
	tests := []struct {
		name string
		log  []string
		want bool
	}{
		{
			name: "wide register scalar return",
			log: []string{
				"call bpf_arena_alloc_pages#48755 ; R0_w=scalar()",
				"R1 invalid mem access 'scalar'",
			},
			want: true,
		},
		{
			name: "narrow register scalar return",
			log: []string{
				"call bpf_arena_alloc_pages#48755 ; R0=scalar()",
				"R1 invalid mem access 'scalar'",
			},
			want: true,
		},
		{
			name: "unrelated scalar rejection",
			log:  []string{"R1 invalid mem access 'scalar'"},
			want: false,
		},
		{
			name: "typed arena pointer rejection",
			log: []string{
				"call bpf_arena_alloc_pages#48755 ; R0=ptr_arena",
				"R1 invalid mem access 'scalar'",
			},
			want: false,
		},
	}

	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			got := verifierHasUntypedArenaReturn(&ebpf.VerifierError{Log: test.log})
			if got != test.want {
				t.Fatalf("verifierHasUntypedArenaReturn() = %t, want %t", got, test.want)
			}
		})
	}
}

func TestKptrSetObjectMetadata(t *testing.T) {
	object, err := testCompileObject("testdata/objects.go", "KptrSet", ebpf.Syscall, &Options{License: "GPL", EnableBTF: true})
	if err != nil {
		t.Fatalf("compile Kptr.Set: %v", err)
	}
	collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("parse Kptr.Set object and BTF: %v", err)
	}
	program := collection.Programs["KptrSet"]
	if program == nil {
		t.Fatalf("programs = %v, want KptrSet", collection.Programs)
	}
	mapSpec := collection.Maps["KptrRoots"]
	if mapSpec == nil || mapSpec.Type != ebpf.Array || mapSpec.ValueSize == 0 {
		t.Fatalf("KptrRoots spec = %#v, want an array map with a typed value", mapSpec)
	}
	mapValue, ok := btf.UnderlyingType(mapSpec.Value).(*btf.Struct)
	if !ok {
		t.Fatalf("map value BTF = %T, want struct", mapSpec.Value)
	}
	fieldType := mapValue.Members[0].Type
	pointer, ok := fieldType.(*btf.Pointer)
	if !ok {
		t.Fatalf("KptrRoots.Next BTF = %v, want a pointer to a __kptr-tagged type", fieldType)
	}
	taggedTarget, ok := pointer.Target.(*btf.TypeTag)
	if !ok || taggedTarget.Value != "kptr" {
		t.Fatalf("KptrRoots.Next target BTF = %v, want a __kptr type tag", pointer.Target)
	}
	mapObjectTypeID, err := collection.Types.TypeID(taggedTarget.Type)
	if err != nil {
		t.Fatalf("resolve KptrRoots.Next target type ID: %v", err)
	}
	var objectNew, objectDrop, kptrExchange int
	var allocatedObjectTypeID uint32
	for instructionIndex, instruction := range program.Instructions {
		if instruction.IsKfuncCall() {
			switch instruction.Reference() {
			case "bpf_obj_new_impl":
				objectNew++
				for _, argument := range program.Instructions[max(0, instructionIndex-3):instructionIndex] {
					if argument.OpCode.IsDWordLoad() && argument.Dst == asm.R1 && argument.Constant > 0 {
						allocatedObjectTypeID = uint32(argument.Constant)
					}
				}
			case "bpf_obj_drop_impl":
				objectDrop++
			}
		}
		if instruction.IsBuiltinCall() && asm.BuiltinFunc(instruction.Constant) == asm.FnKptrXchg {
			kptrExchange++
		}
	}
	if objectNew != 1 || objectDrop == 0 || kptrExchange != 1 {
		t.Fatalf("Kptr.Set operations = new:%d drop:%d kptr_xchg:%d, want one allocation, at least one release, and one exchange", objectNew, objectDrop, kptrExchange)
	}
	if allocatedObjectTypeID == 0 || btf.TypeID(allocatedObjectTypeID) != mapObjectTypeID {
		t.Fatalf("bpf_obj_new_impl local type ID = %d, KptrRoots.Next target type ID = %d; want the same BTF type", allocatedObjectTypeID, mapObjectTypeID)
	}
	file, err := elf.NewFile(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("parse Kptr.Set ELF: %v", err)
	}
	defer file.Close()
	extension := file.Section(".BTF.ext")
	if extension == nil {
		t.Fatal("Kptr.Set object has no .BTF.ext section")
	}
	extensionData, err := extension.Data()
	if err != nil {
		t.Fatalf("read .BTF.ext: %v", err)
	}
	if !hasCoreRelocationKind(extensionData, coreTypeIDLocal) {
		t.Fatal("Kptr.Set .BTF.ext has no local type-ID CO-RE relocation")
	}
}

func TestKptrPackageObjectKeepsEntriesIndependentInOneBTFDomain(t *testing.T) {
	moduleRoot := materializeModule(t, "kptr_runtime")
	packageDir := filepath.Join(moduleRoot, "app", "kernel")
	objects, err := CompilePackageELFs(packageDir, nil, "", &Options{License: "GPL"})
	if err != nil {
		t.Fatalf("CompilePackageELFs() error = %v", err)
	}
	if len(objects) != 1 {
		t.Fatalf("package ELF count = %d, want one", len(objects))
	}

	collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(objects[0].Object))
	if err != nil {
		t.Fatalf("parse package ELF: %v", err)
	}
	wantEntries := []string{"Clear", "SetAndReplace"}
	if len(collection.Programs) != len(wantEntries) {
		t.Fatalf("program count = %d, want %d independent entries", len(collection.Programs), len(wantEntries))
	}
	if len(collection.Maps) != 1 || collection.Maps["Roots"] == nil {
		t.Fatalf("package maps = %v, want one shared Roots map", mapsNames(collection.Maps))
	}

	mapTargetID := kptrMapTargetTypeID(t, collection.Types, collection.Maps["Roots"])
	for _, entry := range wantEntries {
		program := collection.Programs[entry]
		if program == nil || program.Type != ebpf.Syscall {
			t.Fatalf("program %q = %#v, want an independent syscall entry", entry, program)
		}
		if !programReferencesMap(program, "Roots") {
			t.Errorf("program %q has no relocation to shared Roots map", entry)
		}
	}

	set := collection.Programs["SetAndReplace"]
	var allocatedTypeID btf.TypeID
	for instructionIndex, instruction := range set.Instructions {
		if !instruction.IsKfuncCall() || instruction.Reference() != "bpf_obj_new_impl" {
			continue
		}
		for _, argument := range set.Instructions[max(0, instructionIndex-3):instructionIndex] {
			if argument.OpCode.IsDWordLoad() && argument.Dst == asm.R1 && argument.Constant > 0 {
				allocatedTypeID = btf.TypeID(argument.Constant)
			}
		}
	}
	if allocatedTypeID == 0 || allocatedTypeID != mapTargetID {
		t.Fatalf("bpf_obj_new_impl BTF type ID = %d, Roots kptr target type ID = %d; want one shared BTF type", allocatedTypeID, mapTargetID)
	}
}

func kptrMapTargetTypeID(t *testing.T, types *btf.Spec, mapSpec *ebpf.MapSpec) btf.TypeID {
	t.Helper()
	value, ok := btf.UnderlyingType(mapSpec.Value).(*btf.Struct)
	if !ok || len(value.Members) == 0 {
		t.Fatalf("map value BTF = %T, want a non-empty struct", mapSpec.Value)
	}
	pointer, ok := value.Members[0].Type.(*btf.Pointer)
	if !ok {
		t.Fatalf("map field %q BTF = %v, want a pointer", value.Members[0].Name, value.Members[0].Type)
	}
	tagged, ok := pointer.Target.(*btf.TypeTag)
	if !ok || tagged.Value != "kptr" {
		t.Fatalf("map field %q target BTF = %v, want a kptr type tag", value.Members[0].Name, pointer.Target)
	}
	typeID, err := types.TypeID(tagged.Type)
	if err != nil {
		t.Fatalf("resolve kptr target type ID: %v", err)
	}
	return typeID
}

func programReferencesMap(program *ebpf.ProgramSpec, mapName string) bool {
	for _, instruction := range program.Instructions {
		if instruction.IsLoadFromMap() && instruction.Reference() == mapName {
			return true
		}
	}
	return false
}

func TestKptrOwnershipRejectsLegacyUnsafeUse(t *testing.T) {
	tests := []struct {
		entry string
		want  string
	}{
		{entry: "KptrLocalSlotRejected", want: "slot must be a package-level Kptr variable"},
		{entry: "KptrMapUpdateRejected", want: "Kptr map values cannot be copied"},
	}
	for _, test := range tests {
		t.Run(test.entry, func(t *testing.T) {
			_, err := testCompileObject("testdata/objects.go", test.entry, ebpf.Syscall, &Options{License: "GPL", EnableBTF: true})
			if err == nil {
				t.Fatal("CompileObject() succeeded; want an ownership or kptr-map rejection")
			}
			if !bytes.Contains([]byte(err.Error()), []byte(test.want)) {
				t.Fatalf("CompileObject() error = %v, want substring %q", err, test.want)
			}
		})
	}
}

func TestKptrSetClearLowering(t *testing.T) {
	object, err := testCompileObject("testdata/objects.go", "KptrSetAndClear", ebpf.Syscall, &Options{License: "GPL", EnableCORE: true})
	if err != nil {
		t.Fatalf("compile Kptr.Set/Clear fixture: %v", err)
	}
	collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("parse Kptr.Set/Clear object: %v", err)
	}
	program := collection.Programs["KptrSetAndClear"]
	if program == nil {
		t.Fatalf("programs = %v, want KptrSetAndClear", collection.Programs)
	}
	var allocate, release, exchange int
	for _, instruction := range program.Instructions {
		if instruction.IsKfuncCall() {
			switch instruction.Reference() {
			case "bpf_obj_new_impl":
				allocate++
			case "bpf_obj_drop_impl":
				release++
			}
		}
		if instruction.IsBuiltinCall() && asm.BuiltinFunc(instruction.Constant) == asm.FnKptrXchg {
			exchange++
		}
	}
	if allocate != 1 || release != 3 || exchange != 2 {
		t.Fatalf("Kptr.Set/Clear operations = new:%d drop:%d exchange:%d; want 1, 3, 2", allocate, release, exchange)
	}
}

func hasCoreRelocationKind(extension []byte, want uint32) bool {
	if len(extension) < 32 {
		return false
	}
	headerLength := binary.LittleEndian.Uint32(extension[4:8])
	relocationOffset := binary.LittleEndian.Uint32(extension[24:28])
	relocationLength := binary.LittleEndian.Uint32(extension[28:32])
	start := uint64(headerLength) + uint64(relocationOffset)
	end := start + uint64(relocationLength)
	if start > uint64(len(extension)) || end > uint64(len(extension)) || start > end {
		return false
	}
	if start+4 > end {
		return false
	}
	recordSize := uint64(binary.LittleEndian.Uint32(extension[start : start+4]))
	if recordSize < 16 {
		return false
	}
	for offset := start + 4; offset+8 <= end; {
		recordCount := binary.LittleEndian.Uint32(extension[offset+4 : offset+8])
		offset += 8
		for range recordCount {
			if offset+recordSize > end {
				return false
			}
			if binary.LittleEndian.Uint32(extension[offset+12:offset+16]) == want {
				return true
			}
			offset += recordSize
		}
	}
	return false
}

func TestKptrSetRequiresObjectOutput(t *testing.T) {
	program, err := testCompileFile("testdata/objects.go", "KptrSet", ebpf.Syscall)
	if err == nil || program != nil || !strings.Contains(err.Error(), "require CompileObject") {
		t.Fatalf("CompileFile() = (%#v, %v), want object-output rejection", program, err)
	}
}

func writeSyntheticKsockBTF(t *testing.T) *btf.Spec {
	t.Helper()
	u8 := &btf.Int{Name: "u8", Size: 1, Encoding: btf.Unsigned}
	u16 := &btf.Int{Name: "u16", Size: 2, Encoding: btf.Unsigned}
	u32 := &btf.Int{Name: "u32", Size: 4, Encoding: btf.Unsigned}
	i32 := &btf.Int{Name: "int", Size: 4, Encoding: btf.Signed}
	voidPtr := &btf.Pointer{Target: &btf.Void{}}
	constVoidPtr := &btf.Pointer{Target: &btf.Const{Type: &btf.Void{}}}

	sockStruct := &btf.Struct{Name: "socket", Size: 128}
	sockaddrStruct := &btf.Struct{Name: "sockaddr", Size: 16}
	ksockStruct := &btf.Struct{
		Name: "bpf_ksock",
		Size: 72,
		Members: []btf.Member{
			{Name: "sock", Type: &btf.Pointer{Target: sockStruct}, Offset: 0},
		},
	}
	optsStruct := &btf.Struct{
		Name: "bpf_ksock_create_opts",
		Size: 4,
		Members: []btf.Member{
			{Name: "family", Type: u8, Offset: 0},
			{Name: "type", Type: u8, Offset: 8},
			{Name: "protocol", Type: u8, Offset: 16},
			{Name: "reserved", Type: u8, Offset: 24},
		},
	}
	inAddr := &btf.Struct{
		Name: "in_addr",
		Size: 4,
		Members: []btf.Member{
			{Name: "s_addr", Type: u32, Offset: 0},
		},
	}
	sinStruct := &btf.Struct{
		Name: "sockaddr_in",
		Size: 16,
		Members: []btf.Member{
			{Name: "sin_family", Type: u16, Offset: 0},
			{Name: "sin_port", Type: u16, Offset: 16},
			{Name: "sin_addr", Type: inAddr, Offset: 32},
			{Name: "__pad", Type: &btf.Array{Index: i32, Type: u8, Nelems: 8}, Offset: 64},
		},
	}
	in6Addr := &btf.Struct{
		Name: "in6_addr",
		Size: 16,
		Members: []btf.Member{
			{Name: "u6_addr8", Type: &btf.Array{Index: i32, Type: u8, Nelems: 16}, Offset: 0},
		},
	}
	sin6Struct := &btf.Struct{
		Name: "sockaddr_in6",
		Size: 28,
		Members: []btf.Member{
			{Name: "sin6_family", Type: u16, Offset: 0},
			{Name: "sin6_port", Type: u16, Offset: 16},
			{Name: "sin6_flowinfo", Type: u32, Offset: 32},
			{Name: "sin6_addr", Type: in6Addr, Offset: 64},
			{Name: "sin6_scope_id", Type: u32, Offset: 192},
		},
	}
	addrUnion := &btf.Union{
		Name: "bpf_ksock_addr",
		Size: 28,
		Members: []btf.Member{
			{Name: "sin", Type: sinStruct, Offset: 0},
			{Name: "sin6", Type: sin6Struct, Offset: 0},
		},
	}
	ksockPtr := &btf.Pointer{Target: ksockStruct}
	typesList := []btf.Type{
		ksockStruct,
		optsStruct,
		addrUnion,
		sockStruct,
		sockaddrStruct,
		&btf.Func{
			Name: "bpf_ksock_create",
			Type: &btf.FuncProto{
				Return: ksockPtr,
				Params: []btf.FuncParam{
					{Name: "opts", Type: constVoidPtr},
					{Name: "opts__sz", Type: u32},
					{Name: "err__uninit", Type: &btf.Pointer{Target: i32}},
				},
			},
		},
		&btf.Func{
			Name: "bpf_ksock_connect",
			Type: &btf.FuncProto{
				Return: i32,
				Params: []btf.FuncParam{
					{Name: "ks", Type: ksockPtr},
					{Name: "addr", Type: constVoidPtr},
					{Name: "addr__sz", Type: u32},
				},
			},
		},
		&btf.Func{
			Name: "bpf_ksock_acquire",
			Type: &btf.FuncProto{
				Return: ksockPtr,
				Params: []btf.FuncParam{{Name: "ks", Type: ksockPtr}},
			},
		},
		&btf.Func{
			Name: "bpf_ksock_send",
			Type: &btf.FuncProto{
				Return: i32,
				Params: []btf.FuncParam{
					{Name: "ks", Type: ksockPtr},
					{Name: "data", Type: voidPtr},
					{Name: "data__sz", Type: u32},
				},
			},
		},
		&btf.Func{
			Name: "bpf_ksock_release",
			Type: &btf.FuncProto{
				Return: &btf.Void{},
				Params: []btf.FuncParam{{Name: "ks", Type: ksockPtr}},
			},
		},
		&btf.Func{
			Name: "bpf_rcu_read_lock",
			Type: &btf.FuncProto{Return: &btf.Void{}},
		},
		&btf.Func{
			Name: "bpf_rcu_read_unlock",
			Type: &btf.FuncProto{Return: &btf.Void{}},
		},
		&btf.Func{
			Name: "bpf_lsm_socket_bind",
			Type: &btf.FuncProto{
				Return: i32,
				Params: []btf.FuncParam{
					{Name: "sock", Type: &btf.Pointer{Target: sockStruct}},
					{Name: "address", Type: &btf.Pointer{Target: sockaddrStruct}},
					{Name: "addrlen", Type: i32},
				},
			},
		},
		&btf.Func{
			Name: "bpf_lsm_socket_sendmsg",
			Type: &btf.FuncProto{
				Return: i32,
				Params: []btf.FuncParam{
					{Name: "sock", Type: &btf.Pointer{Target: sockStruct}},
					{Name: "msg", Type: &btf.Int{Name: "u64", Size: 8, Encoding: btf.Unsigned}},
					{Name: "size", Type: i32},
				},
			},
		},
	}
	builder, err := btf.NewBuilder(typesList, nil)
	if err != nil {
		t.Fatalf("new synthetic BTF builder: %v", err)
	}
	raw, err := builder.Marshal(nil, nil)
	if err != nil {
		t.Fatalf("marshal synthetic BTF: %v", err)
	}
	spec, err := btf.LoadSpecFromReader(bytes.NewReader(raw))
	if err != nil {
		t.Fatalf("load synthetic BTF: %v", err)
	}
	return spec
}

func TestCompileKfuncContractCompleteness(t *testing.T) {
	if err := validateKernelContractCatalog(); err != nil {
		t.Fatalf("validateKernelContractCatalog() = %v", err)
	}
	if err := bpf.ValidateKernelOperationContractForTest("bpf_bad", "", "v1", true, false, 0, 0); err == nil || !strings.Contains(err.Error(), "missing explicit memory effect") {
		t.Fatalf("expected missing memory effect error, got %v", err)
	}
	if err := bpf.ValidateKernelOperationContractForTest("bpf_bad2", "none", "v1", true, true, bpf.KfuncAcquire, bpf.KfuncOwnershipNone); err == nil || !strings.Contains(err.Error(), "contradictory acquire") {
		t.Fatalf("expected contradictory acquire error, got %v", err)
	}
}

func TestCompileKfuncRejectsInvalidDirective(t *testing.T) {
	cases := []struct {
		name  string
		entry string
		src   string
		want  string
	}{
		{
			name: "uncontracted symbol",
			src:  readTestdataCase(t, "rejections", "kfunc/uncontracted_symbol.go"),
			want: "no complete trusted kernel operation contract",
		},
		{
			name: "non-canonical package",
			src:  readTestdataCase(t, "rejections", "kfunc/non_canonical_package.go"),
			want: "restricted to the canonical ruraq package",
		},
		{
			name: "noncanonical stub body",
			src:  readTestdataCase(t, "rejections", "kfunc/noncanonical_stub_body.go"),
			want: "canonical intrinsic panic stub body",
		},
		{
			name: "wildcard symbol",
			src:  readTestdataCase(t, "rejections", "kfunc/wildcard_symbol.go"),
			want: "must not contain wildcards",
		},
		{
			name: "missing arg",
			src:  readTestdataCase(t, "rejections", "kfunc/missing_arg.go"),
			want: "requires exactly one external kernel symbol",
		},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			dir := writeTempRuraqModule(t, map[string]string{"main.go": tc.src})
			_, err := CompilePackageELFs(dir, []string{"."}, "", &Options{License: "GPL"})
			if err == nil || !strings.Contains(err.Error(), tc.want) {
				t.Fatalf("CompilePackageELFs() err = %v, want substring %q", err, tc.want)
			}
		})
	}
}

func TestCompileGlobalKptrAndTelemetryPipeline(t *testing.T) {
	btfPath := writeSyntheticKsockBTF(t)
	objs, err := CompilePackageELFs("testdata", []string{"ksock.go"}, "", &Options{
		License:   "GPL",
		EnableBTF: true,
		KernelBTF: btfPath,
	})
	if err != nil {
		t.Fatalf("CompilePackageELFs(ksock.go) failed: %v", err)
	}
	if len(objs) != 1 {
		t.Fatalf("compiled objects = %d, want 1", len(objs))
	}
	spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(objs[0].Object))
	if err != nil {
		t.Fatalf("LoadCollectionSpecFromReader: %v", err)
	}
	for _, progName := range []string{"KsockLSMInit1", "KsockLSMInit2", "KsockLSMDisable", "KsockLSMAuditBind"} {
		if spec.Programs[progName] == nil {
			t.Fatalf("missing program %s in compiled ELF", progName)
		}
	}
	transportMap := spec.Maps["KsockLSMSock"]
	if transportMap == nil || transportMap.Type != ebpf.Array || transportMap.MaxEntries != 1 || transportMap.KeySize != 4 || transportMap.ValueSize != 8 {
		t.Fatalf("KsockLSMSock map spec = %#v, want 1-entry Array(4, 8)", transportMap)
	}
	valStruct, ok := transportMap.Value.(*btf.Struct)
	if !ok || len(valStruct.Members) != 1 {
		t.Fatalf("Transport value BTF = %#v, want 1-member struct", transportMap.Value)
	}
	ptr, ok := valStruct.Members[0].Type.(*btf.Pointer)
	if !ok {
		t.Fatalf("Transport.ref BTF = %T, want *btf.Pointer", valStruct.Members[0].Type)
	}
	tag, ok := ptr.Target.(*btf.TypeTag)
	if !ok || tag.Value != "kptr" {
		t.Fatalf("Transport.ref target = %#v, want kptr TypeTag", ptr.Target)
	}
	st, ok := tag.Type.(*btf.Struct)
	if !ok || st.Name != "bpf_ksock" {
		t.Fatalf("Transport.ref kptr target = %#v, want Struct(bpf_ksock)", tag.Type)
	}
}

func TestCompileErrorAndNetipSemantics(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectError)
	btfPath := writeSyntheticKsockBTF(t)
	object, err := testCompileObject("testdata/stdlib.go", "CheckErrorsAndNetip", ebpf.Syscall, &Options{
		License:   "GPL",
		EnableBTF: true,
		KernelBTF: btfPath,
	})
	if err != nil {
		t.Fatalf("CompileObject(CheckErrorsAndNetip) failed: %v", err)
	}
	if len(object) == 0 {
		t.Fatal("expected non-empty ELF object")
	}
}

func TestCompileReferenceWriterInterface(t *testing.T) {
	btfPath := writeSyntheticKsockBTF(t)
	object, err := testCompileObject("testdata/objects.go", "SendViaWriter", ebpf.Syscall, &Options{
		License:   "GPL",
		EnableBTF: true,
		KernelBTF: btfPath,
	})
	if err != nil {
		t.Fatalf("CompileObject(SendViaWriter) failed: %v", err)
	}
	objs := []PackageObject{{Object: object}}
	if len(objs) != 1 {
		t.Fatalf("expected 1 object, got %d", len(objs))
	}
}

func writeSyntheticFileReaderBTF(t *testing.T, mutate func(types *[]btf.Type)) *btf.Spec {
	t.Helper()
	u16 := &btf.Int{Name: "umode_t", Size: 2, Encoding: btf.Unsigned}
	u32 := &btf.Int{Name: "u32", Size: 4, Encoding: btf.Unsigned}
	u64 := &btf.Int{Name: "u64", Size: 8, Encoding: btf.Unsigned}
	i32 := &btf.Int{Name: "int", Size: 4, Encoding: btf.Signed}
	i64 := &btf.Int{Name: "loff_t", Size: 8, Encoding: btf.Signed}

	inodeStruct := &btf.Struct{
		Name: "inode",
		Size: 128,
		Members: []btf.Member{
			{Name: "i_mode", Type: u16, Offset: 0},
			{Name: "i_size", Type: i64, Offset: 640},
		},
	}
	fileStruct := &btf.Struct{
		Name: "file",
		Size: 128,
		Members: []btf.Member{
			{Name: "f_mode", Type: u32, Offset: 32},
			{Name: "f_inode", Type: &btf.Pointer{Target: inodeStruct}, Offset: 256},
		},
	}
	bprmStruct := &btf.Struct{
		Name: "linux_binprm",
		Size: 128,
		Members: []btf.Member{
			{Name: "file", Type: &btf.Pointer{Target: fileStruct}, Offset: 704},
		},
	}
	dynptrStruct := &btf.Struct{
		Name: "bpf_dynptr",
		Size: 16,
		Members: []btf.Member{
			{Name: "__opaque", Type: &btf.Array{Index: u32, Type: u64, Nelems: 2}, Offset: 0},
		},
	}

	bprmHook := &btf.Func{
		Name: "bpf_lsm_bprm_check_security",
		Type: &btf.FuncProto{
			Return: i32,
			Params: []btf.FuncParam{
				{Name: "bprm", Type: &btf.Pointer{Target: bprmStruct}},
			},
		},
	}
	fileOpenHook := &btf.Func{
		Name: "bpf_lsm_file_open",
		Type: &btf.FuncProto{
			Return: i32,
			Params: []btf.FuncParam{
				{Name: "file", Type: &btf.Pointer{Target: fileStruct}},
			},
		},
	}
	fromFile := &btf.Func{
		Name: "bpf_dynptr_from_file",
		Tags: []string{"bpf_kfunc"},
		Type: &btf.FuncProto{
			Return: i32,
			Params: []btf.FuncParam{
				{Name: "file", Type: &btf.Pointer{Target: fileStruct}},
				{Name: "flags", Type: u32},
				{Name: "ptr__uninit", Type: &btf.Pointer{Target: dynptrStruct}},
			},
		},
	}
	discardFile := &btf.Func{
		Name: "bpf_dynptr_file_discard",
		Tags: []string{"bpf_kfunc"},
		Type: &btf.FuncProto{
			Return: i32,
			Params: []btf.FuncParam{
				{Name: "dynptr", Type: &btf.Pointer{Target: dynptrStruct}},
			},
		},
	}

	allTypes := []btf.Type{inodeStruct, fileStruct, bprmStruct, dynptrStruct, bprmHook, fileOpenHook, fromFile, discardFile}
	if mutate != nil {
		mutate(&allTypes)
	}
	builder, err := btf.NewBuilder(allTypes, nil)
	if err != nil {
		t.Fatalf("btf.NewBuilder: %v", err)
	}
	raw, err := builder.Marshal(nil, nil)
	if err != nil {
		t.Fatalf("btf.Builder.Marshal: %v", err)
	}
	spec, err := btf.LoadSpecFromReader(bytes.NewReader(raw))
	if err != nil {
		t.Fatalf("btf.LoadSpecFromReader: %v", err)
	}
	return spec
}

func TestCompileFileReader(t *testing.T) {
	btfSpec := writeSyntheticFileReaderBTF(t, nil)

	cases := []struct {
		name  string
		files map[string]string
		entry string
	}{
		{
			name: "shared_package_is_elf",
			files: map[string]string{
				"binaryinspect/elf.go": readTestdataCase(t, "packages", "filereader/binaryinspect/elf.go"),
				"main.go":              readTestdataCase(t, "packages", "filereader/main.go"),
			},
			entry: "CheckExec",
		},
		{
			name: "direct_alias_and_phi",
			files: map[string]string{
				"main.go": readTestdataCase(t, "packages", "filereader/main_2.go"),
			},
			entry: "CheckAliasPhi",
		},
		{
			name: "ordinary_concrete_reader_at_non_sleepable",
			files: map[string]string{
				"main.go": readTestdataCase(t, "packages", "filereader/main_3.go"),
			},
			entry: "Filter",
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			dir := writeTempRuraqModule(t, tc.files)
			objs, err := CompilePackageELFs(dir, []string{"."}, tc.entry, &Options{
				License:    "GPL",
				EnableBTF:  true,
				EnableCORE: true,
				KernelBTF:  btfSpec,
			})
			if err != nil {
				t.Fatalf("CompilePackageELFs failed: %v", err)
			}
			if len(objs) != 1 {
				t.Fatalf("compiled %d objects, want 1", len(objs))
			}
			spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(objs[0].Object))
			if err != nil {
				t.Fatalf("LoadCollectionSpecFromReader: %v", err)
			}
			prog := spec.Programs[tc.entry]
			if prog == nil {
				t.Fatalf("missing program %q", tc.entry)
			}
			if tc.name == "ordinary_concrete_reader_at_non_sleepable" {
				for _, ins := range prog.Instructions {
					if ins.Reference() == "bpf_dynptr_from_file" || ins.Reference() == "bpf_dynptr_file_discard" {
						t.Fatalf("ordinary concrete io.ReaderAt unexpectedly emitted file dynptr kfunc %q", ins.Reference())
					}
				}
			}
		})
	}
}

func TestCompileFileReaderBTFAndCleanup(t *testing.T) {
	btfSpec := writeSyntheticFileReaderBTF(t, nil)
	objs, err := CompilePackageELFs("testdata", []string{"."}, "FileReaderInspect64", &Options{
		License:    "GPL",
		EnableBTF:  true,
		EnableCORE: true,
		KernelBTF:  btfSpec,
	})
	if err != nil {
		t.Fatalf("CompilePackageELFs failed: %v", err)
	}
	spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(objs[0].Object))
	if err != nil {
		t.Fatalf("LoadCollectionSpecFromReader: %v", err)
	}
	prog := spec.Programs["FileReaderInspect64"]
	if prog == nil {
		t.Fatal("missing FileReaderInspect64 program")
	}
	if prog.Type != ebpf.LSM {
		t.Fatalf("program type = %v, want LSM", prog.Type)
	}
	if prog.AttachType != ebpf.AttachLSMMac {
		t.Fatalf("attach type = %v, want AttachLSMMac", prog.AttachType)
	}
	if prog.Flags&unix.BPF_F_SLEEPABLE == 0 {
		t.Fatalf("expected BPF_F_SLEEPABLE flag, got %#x", prog.Flags)
	}
	if prog.SectionName != "lsm.s/bprm_check_security" {
		t.Fatalf("section = %q, want lsm.s/bprm_check_security", prog.SectionName)
	}

	var sawFromFile, sawDiscard, sawDynptrRead int
	var fromIdx, readIdx, discardIdx int
	for idx, ins := range prog.Instructions {
		switch {
		case ins.Reference() == "bpf_dynptr_from_file":
			sawFromFile++
			fromIdx = idx
		case ins.Reference() == "bpf_dynptr_file_discard":
			sawDiscard++
			discardIdx = idx
		case ins.OpCode.JumpOp() == asm.Call && !ins.IsFunctionCall() && ins.Constant == int64(asm.FnDynptrRead):
			sawDynptrRead++
			readIdx = idx
		}
	}
	if sawFromFile != 1 || sawDiscard != 1 || sawDynptrRead != 1 {
		t.Fatalf("expected 1 from_file, 1 dynptr_read, 1 file_discard; got %d, %d, %d", sawFromFile, sawDynptrRead, sawDiscard)
	}
	if !(fromIdx < readIdx && readIdx < discardIdx) {
		t.Fatalf("expected order from_file (%d) < dynptr_read (%d) < file_discard (%d)", fromIdx, readIdx, discardIdx)
	}

	// Control-flow proof of the dynptr state machine over the emitted entry function.
	succ := instructionSuccessors(t, prog.Instructions)
	isRead := func(i int) bool { return i == readIdx }
	isDiscard := func(i int) bool { return i == discardIdx }
	isFrom := func(i int) bool { return i == fromIdx }
	isExit := func(i int) bool { return prog.Instructions[i].OpCode.JumpOp() == asm.Exit }

	// No discard is reachable from entry without first attempting the constructor.
	if reachable(succ, []int{0}, isFrom, isDiscard) {
		t.Fatal("file_discard is reachable before bpf_dynptr_from_file")
	}
	// A pre-constructor path reaches exit without initializing the dynptr.
	if !reachable(succ, []int{0}, isFrom, isExit) {
		t.Fatal("no pre-constructor exit path (negative offset, nil file, zero length, EOF)")
	}
	// Every continuation after the constructor reaches discard before exit.
	if reachable(succ, succ[fromIdx], isDiscard, isExit) {
		t.Fatal("a path after bpf_dynptr_from_file reaches exit without file_discard")
	}
	// The constructor-failure path reaches discard without executing the read.
	if !reachable(succ, succ[fromIdx], isRead, isDiscard) {
		t.Fatal("constructor failure path does not reach file_discard while skipping dynptr_read")
	}
	// The read reaches discard on both its success and failure continuations.
	if reachable(succ, succ[readIdx], isDiscard, isExit) {
		t.Fatal("a path after dynptr_read reaches exit without file_discard")
	}
	// Discard executes at most once per attempted constructor.
	if reachable(succ, succ[discardIdx], isFrom, isDiscard) {
		t.Fatal("file_discard can execute twice for one constructor")
	}
}

// instructionSuccessors builds an intra-function control-flow graph from
// linked BPF instructions, treating calls as fall-through.
func instructionSuccessors(t *testing.T, insns asm.Instructions) [][]int {
	t.Helper()
	rawToIndex := make(map[int]int, len(insns))
	raw := 0
	rawOffsets := make([]int, len(insns))
	for i, ins := range insns {
		rawToIndex[raw] = i
		rawOffsets[i] = raw
		raw += int(ins.Size() / asm.InstructionSize)
	}
	succ := make([][]int, len(insns))
	for i, ins := range insns {
		next := i + 1
		op := ins.OpCode
		if !op.Class().IsJump() {
			if next < len(insns) {
				succ[i] = []int{next}
			}
			continue
		}
		switch op.JumpOp() {
		case asm.Exit:
			continue
		case asm.Call:
			if next < len(insns) {
				succ[i] = []int{next}
			}
			continue
		}
		targetRaw := rawOffsets[i] + int(ins.Size()/asm.InstructionSize) + int(ins.Offset)
		target, ok := rawToIndex[targetRaw]
		if !ok {
			t.Fatalf("instruction %d (%v) jumps to unknown raw offset %d", i, ins, targetRaw)
		}
		if op.JumpOp() == asm.Ja {
			succ[i] = []int{target}
			continue
		}
		succ[i] = []int{target}
		if next < len(insns) {
			succ[i] = append(succ[i], next)
		}
	}
	return succ
}

// reachable reports whether any node satisfying goal is reachable from start
// without passing through a node satisfying stop (stop nodes are not expanded).
func reachable(succ [][]int, start []int, stop, goal func(int) bool) bool {
	seen := make(map[int]bool)
	work := append([]int(nil), start...)
	for len(work) > 0 {
		n := work[len(work)-1]
		work = work[:len(work)-1]
		if seen[n] {
			continue
		}
		seen[n] = true
		if goal(n) {
			return true
		}
		if stop(n) {
			continue
		}
		work = append(work, succ[n]...)
	}
	return false
}

func TestCompileFileReaderReachabilityAndStackBudget(t *testing.T) {
	// Combined BTF containing both ksock and file dynptr contracts.
	ksockSpec := writeSyntheticKsockBTF(t)
	fileSpec := writeSyntheticFileReaderBTF(t, nil)
	var combined []btf.Type
	seen := make(map[string]bool)
	for _, sp := range []*btf.Spec{ksockSpec, fileSpec} {
		for typ, err := range sp.All() {
			if err != nil {
				t.Fatalf("spec.All: %v", err)
			}
			if named, ok := typ.(interface{ TypeName() string }); ok && named.TypeName() != "" {
				key := fmt.Sprintf("%T:%s", typ, named.TypeName())
				if seen[key] {
					continue
				}
				seen[key] = true
			}
			combined = append(combined, typ)
		}
	}
	builder, err := btf.NewBuilder(combined, nil)
	if err != nil {
		t.Fatalf("btf.NewBuilder: %v", err)
	}
	raw, err := builder.Marshal(nil, nil)
	if err != nil {
		t.Fatalf("Marshal combined BTF: %v", err)
	}
	combinedSpec, err := btf.LoadSpecFromReader(bytes.NewReader(raw))
	if err != nil {
		t.Fatalf("LoadSpecFromReader combined BTF: %v", err)
	}

	objs, err := CompilePackageELFs("testdata", []string{"."}, "FileReaderAndSocket", &Options{
		License:    "GPL",
		EnableBTF:  true,
		EnableCORE: true,
		KernelBTF:  combinedSpec,
	})
	if err != nil {
		t.Fatalf("CompilePackageELFs mixed file+socket failed: %v", err)
	}
	spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(objs[0].Object))
	if err != nil {
		t.Fatalf("LoadCollectionSpecFromReader: %v", err)
	}
	prog := spec.Programs["FileReaderAndSocket"]
	if prog == nil {
		t.Fatal("missing FileReaderAndSocket program")
	}
	refs := make(map[string]bool)
	for _, ins := range prog.Instructions {
		if ref := ins.Reference(); ref != "" {
			refs[ref] = true
		}
	}
	for _, want := range []string{"bpf_dynptr_from_file", "bpf_dynptr_file_discard", "bpf_ksock_acquire", "bpf_ksock_send", "bpf_ksock_release"} {
		if !refs[want] {
			t.Fatalf("missing expected kfunc %q in mixed program (refs=%v)", want, refs)
		}
	}

	// The dynptr slot address passed to from_file (R3) and discard (R1) must be
	// the same 8-byte-aligned frame offset with 16 bytes inside the 512-byte frame.
	slotArg := func(at int, reg asm.Register) (int32, bool) {
		for i := at - 1; i >= 0 && i >= at-12; i-- {
			ins := prog.Instructions[i]
			if ins.Dst == reg && ins.OpCode.ALUOp() == asm.Add && ins.OpCode.Source() == asm.ImmSource && ins.OpCode.Class().IsALU() {
				return int32(ins.Constant), true
			}
		}
		return 0, false
	}
	var fromSlot, discardSlot int32
	var haveFrom, haveDiscard bool
	for idx, ins := range prog.Instructions {
		switch ins.Reference() {
		case "bpf_dynptr_from_file":
			fromSlot, haveFrom = slotArg(idx, asm.R3)
		case "bpf_dynptr_file_discard":
			discardSlot, haveDiscard = slotArg(idx, asm.R1)
		}
	}
	if !haveFrom || !haveDiscard {
		t.Fatalf("dynptr slot address not found (from=%v discard=%v)", haveFrom, haveDiscard)
	}
	if fromSlot != discardSlot {
		t.Fatalf("from_file slot %d differs from discard slot %d", fromSlot, discardSlot)
	}
	if fromSlot >= 0 || fromSlot%8 != 0 || fromSlot < -512 || fromSlot+16 > 0 {
		t.Fatalf("dynptr slot offset %d is not an aligned in-frame 16-byte slot", fromSlot)
	}
	// The slot must not overlap any socket scratch address passed to ksock kfuncs
	// within the same BPF function frame.
	funcOf := make([]int, len(prog.Instructions))
	fn, fromFunc := 0, -1
	for idx, ins := range prog.Instructions {
		if idx > 0 && ins.Symbol() != "" {
			fn++
		}
		funcOf[idx] = fn
		if ins.Reference() == "bpf_dynptr_from_file" {
			fromFunc = fn
		}
	}
	for idx, ins := range prog.Instructions {
		if !strings.HasPrefix(ins.Reference(), "bpf_ksock_") || funcOf[idx] != fromFunc {
			continue
		}
		for _, reg := range []asm.Register{asm.R1, asm.R2, asm.R3} {
			if off, ok := slotArg(idx, reg); ok && off < 0 && off < fromSlot+16 && fromSlot < off+8 {
				t.Fatalf("socket kfunc %s argument at fp%d overlaps dynptr slot fp%d", ins.Reference(), off, fromSlot)
			}
		}
	}
}

func TestFileReaderNativeOracle(t *testing.T) {
	isELF := func(r io.ReaderAt) (bool, error) {
		var magic [4]byte
		if _, err := r.ReadAt(magic[:], 0); err != nil {
			return false, err
		}
		return magic == [4]byte{0x7f, 'E', 'L', 'F'}, nil
	}

	if ok, err := isELF(bytes.NewReader([]byte{0x7f, 'E', 'L', 'F', 2, 1})); err != nil || !ok {
		t.Fatalf("bytes.Reader ELF = (%v, %v), want (true, nil)", ok, err)
	}
	if ok, err := isELF(bytes.NewReader([]byte("#!/bin/sh\n"))); err != nil || ok {
		t.Fatalf("bytes.Reader non-ELF = (%v, %v), want (false, nil)", ok, err)
	}
	if _, err := isELF(bytes.NewReader([]byte{0x7f, 'E'})); !errors.Is(err, io.ErrUnexpectedEOF) && !errors.Is(err, io.EOF) {
		t.Fatalf("bytes.Reader short = %v, want EOF", err)
	}

	tmp := filepath.Join(t.TempDir(), "sample.elf")
	if err := os.WriteFile(tmp, []byte{0x7f, 'E', 'L', 'F', 0, 0, 0, 0}, 0o600); err != nil {
		t.Fatal(err)
	}
	f, err := os.Open(tmp)
	if err != nil {
		t.Fatal(err)
	}
	defer f.Close()
	if ok, err := isELF(f); err != nil || !ok {
		t.Fatalf("os.File ELF = (%v, %v), want (true, nil)", ok, err)
	}
}

func TestMergeCompileMapsChecksChannelIdentity(t *testing.T) {
	newDefinition := func(identity string) (map[string]*ebpf.MapSpec, map[string]mapResource) {
		const name = "obc_collision"
		return map[string]*ebpf.MapSpec{
			name: {
				Name:       name,
				Type:       ebpf.Array,
				KeySize:    4,
				ValueSize:  16,
				MaxEntries: 1,
			},
		}, map[string]mapResource{
			name: {
				Name:            name,
				Kind:            ebpf.Array,
				KeySize:         4,
				ValueSize:       16,
				MaxEntries:      1,
				ChannelIdentity: identity,
			},
		}
	}

	t.Run("same static channel merges across entries", func(t *testing.T) {
		firstSpecs, firstResources := newDefinition("example.com/app.shared.Queue@queue.go:42")
		secondSpecs, secondResources := newDefinition("example.com/app.shared.Queue@queue.go:42")
		if err := mergeCompileMaps(firstSpecs, firstResources, secondSpecs, secondResources); err != nil {
			t.Fatalf("merge compatible channel map: %v", err)
		}
	})

	t.Run("different channels with identical layouts are rejected", func(t *testing.T) {
		firstSpecs, firstResources := newDefinition("example.com/app.left.Queue@left.go:42")
		secondSpecs, secondResources := newDefinition("example.com/app.right.Queue@right.go:42")
		err := mergeCompileMaps(firstSpecs, firstResources, secondSpecs, secondResources)
		if err == nil || !strings.Contains(err.Error(), "conflicting BTF layouts") {
			t.Fatalf("merge colliding channel map names error = %v, want identity conflict", err)
		}
	})
}

func TestCompilePackageMainRejectsGoProcessEntry(t *testing.T) {
	moduleRoot := materializeModule(t, "main_model")
	entryPath := filepath.Join(moduleRoot, "app", "main.go")
	program, err := testCompileFile(entryPath, "main", ebpf.XDP)
	if err == nil || program != nil || !strings.Contains(err.Error(), "Go main function is a userspace process entry, not a BPF hook entry") {
		t.Fatalf("CompileFile(main) = (%#v, %v), want explicit userspace-main rejection", program, err)
	}
}

func TestCompilerReleasesFrontendSSAOnRequest(t *testing.T) {
	compiler := newCompiler()
	program, err := compiler.CompileFile("testdata/control.go", "FactorialConstants", ebpf.XDP)
	if err != nil || program == nil {
		t.Fatalf("CompileFile(FactorialConstants) = (%v, %v), want a compiled program", program, err)
	}
	if !compiler.cache.HasRetainedSSA() {
		t.Fatal("compiler discarded cached SSA before an explicit release")
	}
	compiler.ReleaseSSA()
	if compiler.cache.HasRetainedSSA() {
		t.Error("compiler package cache retained frontend SSA after ReleaseSSA")
	}
}

func TestMergeCompileMapsChecksChannelDiagnosticIdentity(t *testing.T) {
	newDefinition := func(sites map[uint32]string) (map[string]*ebpf.MapSpec, map[string]mapResource) {
		const name = channelDiagnosticsMap
		return map[string]*ebpf.MapSpec{
			name: {
				Name:       name,
				Type:       ebpf.Hash,
				KeySize:    4,
				ValueSize:  4,
				MaxEntries: maxChannelDiagnostics,
			},
		}, map[string]mapResource{
			name: {
				Name:                   name,
				Kind:                   ebpf.Hash,
				KeySize:                4,
				ValueSize:              4,
				MaxEntries:             maxChannelDiagnostics,
				ChannelDiagnosticSites: sites,
			},
		}
	}

	t.Run("same site merges across entries", func(t *testing.T) {
		firstSpecs, firstResources := newDefinition(map[uint32]string{7: "example.com/app.a:queue.go:10"})
		secondSpecs, secondResources := newDefinition(map[uint32]string{7: "example.com/app.a:queue.go:10", 8: "example.com/app.b:queue.go:20"})
		if err := mergeCompileMaps(firstSpecs, firstResources, secondSpecs, secondResources); err != nil {
			t.Fatalf("merge diagnostic map: %v", err)
		}
		if got := len(firstResources[channelDiagnosticsMap].ChannelDiagnosticSites); got != 2 {
			t.Fatalf("merged diagnostic sites = %d, want 2", got)
		}
	})

	t.Run("hash collision across entries is rejected", func(t *testing.T) {
		firstSpecs, firstResources := newDefinition(map[uint32]string{7: "example.com/app.a:queue.go:10"})
		secondSpecs, secondResources := newDefinition(map[uint32]string{7: "example.com/app.b:queue.go:10"})
		err := mergeCompileMaps(firstSpecs, firstResources, secondSpecs, secondResources)
		if err == nil || !strings.Contains(err.Error(), "diagnostic ID collision") {
			t.Fatalf("merge colliding diagnostic IDs error = %v, want collision error", err)
		}
	})

	t.Run("merged package sites respect map capacity", func(t *testing.T) {
		firstSites := make(map[uint32]string, maxChannelDiagnostics)
		for id := uint32(0); id < maxChannelDiagnostics; id++ {
			firstSites[id] = fmt.Sprintf("example.com/app.a:queue.go:%d", id)
		}
		firstSpecs, firstResources := newDefinition(firstSites)
		secondSpecs, secondResources := newDefinition(map[uint32]string{maxChannelDiagnostics: "example.com/app.b:queue.go:1"})
		err := mergeCompileMaps(firstSpecs, firstResources, secondSpecs, secondResources)
		if err == nil || !strings.Contains(err.Error(), "package ELF limit") {
			t.Fatalf("merge over-capacity diagnostic IDs error = %v, want capacity error", err)
		}
	})
}

func TestCompilePackageSelectBeyondVerifierStackReportsResourceLimit(t *testing.T) {
	moduleRoot := materializeModule(t, "channel_select_resource")
	_, err := CompilePackageELFs(
		filepath.Join(moduleRoot, "app", "kernel"),
		nil,
		"SelectBeyondVerifierStack",
		&Options{License: "GPL"},
	)
	if err == nil {
		t.Fatal("CompilePackageELFs() succeeded for a select exceeding the eBPF stack budget")
	}
	for _, want := range []string{
		"entry.go:",
		"buffered select resource limit",
		"20 communication cases across 20 channel maps",
		"688 stack bytes total",
		"520 additional bytes",
		"168 already used",
		"eBPF limit is 512",
	} {
		if !strings.Contains(err.Error(), want) {
			t.Errorf("CompilePackageELFs() error %q does not contain %q", err, want)
		}
	}
}

func TestCompilePackageELFsKeepsEntriesSeparateAndSharesMaps(t *testing.T) {
	dir := writeTempRuraqModule(t, map[string]string{
		"kernel/entry.go":  readTestdataCase(t, "packages", "sharedmaps/kernel/entry.go"),
		"policy/policy.go": readTestdataCase(t, "packages", "sharedmaps/policy/policy.go"),
	})

	objects, err := CompilePackageELFs(filepath.Join(dir, "kernel"), nil, "", &Options{License: "GPL"})
	if err != nil {
		t.Fatalf("CompilePackageELFs() error = %v", err)
	}
	if len(objects) != 1 || len(objects[0].Programs) != 3 {
		t.Fatalf("compiled packages/programs = %d/%v, want one package with three programs", len(objects), objects[0].Programs)
	}
	collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(objects[0].Object))
	if err != nil {
		t.Fatalf("load package ELF through Cilium: %v", err)
	}
	if len(collection.Programs) != 3 {
		t.Fatalf("ELF programs = %v, want three independent entry programs", collection.Programs)
	}
	for _, name := range []string{"FirstMapEntry", "SecondEntry"} {
		program := collection.Programs[name]
		if program == nil {
			t.Fatalf("ELF does not contain independent program %q", name)
		}
		foundShared := false
		for _, instruction := range program.Instructions {
			foundShared = foundShared || (instruction.IsLoadFromMap() && instruction.Reference() == "Shared")
		}
		if !foundShared {
			t.Errorf("program %q has no relocation to shared map", name)
		}
	}
	if len(collection.Maps) != 1 || collection.Maps["Shared"] == nil {
		t.Fatalf("ELF maps = %v, want one shared Shared map", collection.Maps)
	}
}

func TestCompilePackageELFsPreservesChannelProgramsAndMapIdentity(t *testing.T) {
	moduleRoot := materializeModule(t, "package_elf")
	packageDir := filepath.Join(moduleRoot, "app", "kernel")
	objects, err := CompilePackageELFs(packageDir, nil, "", &Options{License: "GPL"})
	if err != nil {
		t.Fatalf("CompilePackageELFs() error = %v", err)
	}
	if len(objects) != 1 {
		t.Fatalf("package ELF count = %d, want one", len(objects))
	}
	collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(objects[0].Object))
	if err != nil {
		t.Fatalf("load package ELF through Cilium: %v", err)
	}
	wantPrograms := []string{
		"SelectCasesOnOneChannel", "SelectAcrossChannels", "SeedConcurrentSelect",
		"SelectNoReadyAcrossChannels", "SeedOnlyWide", "SeedThreeReady", "SelectThreeReady",
		"SeedOneOfFourReady", "DrainOneOfFourReady", "SelectFourReady",
		"SelectLeftThenRight", "SelectRightThenLeft",
	}
	if len(collection.Programs) != len(wantPrograms) {
		t.Fatalf("program count = %d, want %d", len(collection.Programs), len(wantPrograms))
	}
	for _, name := range wantPrograms {
		program := collection.Programs[name]
		if program == nil || program.Type != ebpf.XDP || program.SectionName != "xdp" {
			t.Errorf("program %q = %#v, want an independent XDP entry", name, program)
		}
	}
	if len(collection.Maps) != 7 || collection.Maps["ruraq_cdiag"] == nil {
		t.Fatalf("package maps = %v, want six channel maps and their shared diagnostic map", mapsNames(collection.Maps))
	}
	for name, program := range collection.Programs {
		mapReferences := make(map[string]bool)
		for _, instruction := range program.Instructions {
			if instruction.IsLoadFromMap() {
				mapReferences[instruction.Reference()] = true
			}
		}
		wantReferences := 3 // two channel maps and the shared diagnostic map
		switch name {
		case "SelectCasesOnOneChannel":
			wantReferences = 2 // one channel map and the shared diagnostic map
		case "SeedOnlyWide":
			wantReferences = 2 // one channel map and the shared diagnostic map
		case "SeedThreeReady", "SelectThreeReady":
			wantReferences = 4 // three channel maps and the shared diagnostic map
		case "SeedOneOfFourReady", "DrainOneOfFourReady", "SelectFourReady":
			wantReferences = 5 // four channel maps and the shared diagnostic map
		}
		if len(mapReferences) != wantReferences {
			t.Errorf("program %q map references = %v, want %d stable channel maps", name, mapReferences, wantReferences)
		}
	}
}

func TestCompilePackageELFsSharesImportedChannelAcrossEntries(t *testing.T) {
	moduleRoot := materializeModule(t, "channel_cross_package")
	objects, err := CompilePackageELFs(filepath.Join(moduleRoot, "app", "kernel"), nil, "", &Options{License: "GPL"})
	if err != nil {
		t.Fatalf("CompilePackageELFs() error = %v", err)
	}
	if len(objects) != 1 {
		t.Fatalf("package ELF count = %d, want one", len(objects))
	}
	collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(objects[0].Object))
	if err != nil {
		t.Fatalf("load cross-package ELF through Cilium: %v", err)
	}
	if len(collection.Programs) != 2 || len(collection.Maps) != 3 {
		t.Fatalf("cross-package ELF programs/maps = %v/%v, want two entries and queue, result, and diagnostics maps", collection.Programs, mapsNames(collection.Maps))
	}
	if collection.Programs["SendSharedQueue"] == nil || collection.Programs["SendSharedQueue"].Type != ebpf.XDP {
		t.Errorf("SendSharedQueue = %#v, want an XDP entry", collection.Programs["SendSharedQueue"])
	}
	if collection.Programs["ReceiveSharedQueue"] == nil || collection.Programs["ReceiveSharedQueue"].Type != ebpf.SchedCLS {
		t.Errorf("ReceiveSharedQueue = %#v, want a TC entry", collection.Programs["ReceiveSharedQueue"])
	}
	var sharedQueue string
	for name := range collection.Maps {
		if strings.HasPrefix(name, "obc_") {
			if sharedQueue != "" {
				t.Fatalf("channel maps = %q and %q, want one imported queue identity", sharedQueue, name)
			}
			sharedQueue = name
		}
	}
	if sharedQueue == "" {
		t.Fatal("cross-package ELF has no generated channel map")
	}
	for _, entry := range []string{"SendSharedQueue", "ReceiveSharedQueue"} {
		found := false
		for _, instruction := range collection.Programs[entry].Instructions {
			found = found || instruction.IsLoadFromMap() && instruction.Reference() == sharedQueue
		}
		if !found {
			t.Errorf("entry %q does not reference shared imported channel map %q", entry, sharedQueue)
		}
	}
}

func TestCompilePackageELFsSharesPersistentChannelAcrossIndependentEntries(t *testing.T) {
	moduleRoot := materializeModule(t, "channel_api_package")
	objects, err := CompilePackageELFs(filepath.Join(moduleRoot, "app", "kernel"), nil, "", &Options{License: "GPL"})
	if err != nil {
		t.Fatalf("CompilePackageELFs() error = %v", err)
	}
	if len(objects) != 1 {
		t.Fatalf("package ELF count = %d, want one", len(objects))
	}
	collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(objects[0].Object))
	if err != nil {
		t.Fatalf("load persistent channel package ELF through Cilium: %v", err)
	}
	if len(collection.Programs) != 2 || len(collection.Maps) != 1 || collection.Maps["PersistentWork"] == nil || collection.Maps["PersistentWork"].Type != ebpf.Queue {
		t.Fatalf("package ELF programs/maps = %d/%v, want two entries and one shared BPF_MAP_TYPE_QUEUE", len(collection.Programs), mapsNames(collection.Maps))
	}
	queueMap := "PersistentWork"
	for _, entry := range []string{"PersistentChannelSend", "PersistentChannelReceive"} {
		program := collection.Programs[entry]
		if program == nil || program.Type != ebpf.XDP || program.SectionName != "xdp" {
			t.Errorf("program %q = %#v, want an independent XDP entry", entry, program)
			continue
		}
		if !referencesMap(program.Instructions, queueMap) {
			t.Errorf("entry %q does not reference shared queue map %q", entry, queueMap)
		}
	}
}

func referencesMap(instructions asm.Instructions, name string) bool {
	for _, instruction := range instructions {
		if instruction.IsLoadFromMap() && instruction.Reference() == name {
			return true
		}
	}
	return false
}

func mapsNames(maps map[string]*ebpf.MapSpec) []string {
	names := make([]string, 0, len(maps))
	for name := range maps {
		names = append(names, name)
	}
	sort.Strings(names)
	return names
}

func materializeModule(t testing.TB, name string) string {
	t.Helper()
	candidates := []struct {
		path string
		root string
	}{
		{filepath.Join("testdata", name+".txt"), ".."},
		{filepath.Join("obj", "testdata", name+".txtar"), ".."},
		{filepath.Join("loader", "testdata", name+".txtar"), ".."},
		{filepath.Join("check", "testdata", name+".txtar"), ".."},
		{filepath.Join("internal", "testdata", name+".txt"), "."},
		{filepath.Join("internal", "obj", "testdata", name+".txtar"), "."},
		{filepath.Join("internal", "loader", "testdata", name+".txtar"), "."},
		{filepath.Join("internal", "check", "testdata", name+".txtar"), "."},
	}
	var archivePath, repoRootPath string
	var data []byte
	var err error
	for _, c := range candidates {
		data, err = os.ReadFile(c.path)
		if err == nil {
			archivePath, repoRootPath = c.path, c.root
			break
		}
	}
	if err != nil {
		t.Fatalf("read module fixture %q: %v", name, err)
	}
	archive := txtar.Parse(data)
	if len(archive.Files) == 0 {
		t.Fatalf("module fixture %q has no files", archivePath)
	}

	repoRoot, err := filepath.Abs(repoRootPath)
	if err != nil {
		t.Fatalf("resolve repository root: %v", err)
	}
	root := t.TempDir()
	if err := extractModuleArchive(archive, root, repoRoot); err != nil {
		t.Fatalf("extract module fixture %q: %v", archivePath, err)
	}
	if _, err := os.Stat(filepath.Join(root, "app", "go.mod")); err == nil {
		goSum, err := os.ReadFile(filepath.Join(repoRoot, "go.sum"))
		if err != nil {
			t.Fatalf("read repository go.sum: %v", err)
		}
		if err := os.WriteFile(filepath.Join(root, "app", "go.sum"), goSum, 0o600); err != nil {
			t.Fatalf("write application go.sum: %v", err)
		}
	} else if !os.IsNotExist(err) {
		t.Fatalf("check application module: %v", err)
	}
	return root
}

func useModuleVariant(t testing.TB, root, variant, destination string) {
	t.Helper()
	content, err := os.ReadFile(filepath.Join(root, filepath.FromSlash(variant)))
	if err != nil {
		t.Fatalf("read module variant %q: %v", variant, err)
	}
	path := filepath.Join(root, filepath.FromSlash(destination))
	if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
		t.Fatalf("create module variant destination: %v", err)
	}
	if err := os.WriteFile(path, content, 0o600); err != nil {
		t.Fatalf("write module variant %q: %v", destination, err)
	}
}

func extractModuleArchive(archive *txtar.Archive, root, repoRoot string) error {
	if archive == nil || len(archive.Files) == 0 {
		return errors.New("archive has no files")
	}
	seen := make(map[string]bool, len(archive.Files))
	for _, file := range archive.Files {
		name := filepath.Clean(filepath.FromSlash(file.Name))
		if file.Name == "" || filepath.IsAbs(name) || filepath.VolumeName(name) != "" || name == "." || name == ".." || strings.HasPrefix(name, ".."+string(filepath.Separator)) {
			return FormatError("unsafe archive path %q", file.Name)
		}
		if seen[name] {
			return FormatError("duplicate archive path %q", file.Name)
		}
		seen[name] = true
		destination := filepath.Join(root, name)
		if err := os.MkdirAll(filepath.Dir(destination), 0o755); err != nil {
			return WrapError(fmt.Sprintf("create directory for %q", file.Name), err)
		}
		content := strings.ReplaceAll(string(file.Data), "__RURAQ_ROOT__", filepath.ToSlash(repoRoot))
		if err := os.WriteFile(destination, []byte(content), 0o600); err != nil {
			return WrapError(fmt.Sprintf("write %q", file.Name), err)
		}
	}
	return nil
}

func TestCompileImportedFunctionsFromLocalPackage(t *testing.T) {
	moduleRoot := materializeModule(t, "module_import_local")
	entryPath := filepath.Join(moduleRoot, "app", "kernel", "entry.go")
	spec, err := CompileFile(entryPath, "ImportedEntry", ebpf.TracePoint)
	if err != nil {
		t.Fatal(err)
	}
	if got := localCallCount(spec.Instructions); got != 1 {
		t.Fatalf("local BPF calls = %d, want one call to policy.Allowed", got)
	}
}

func TestCompileImportedGenericInstantiation(t *testing.T) {
	moduleRoot := materializeModule(t, "module_import_local")
	useModuleVariant(t, moduleRoot, "variants/policy_generic.go", "app/policy/policy.go")
	entryPath := filepath.Join(moduleRoot, "app", "kernel", "entry.go")
	spec, err := CompileFile(entryPath, "ImportedEntry", ebpf.TracePoint)
	if err != nil {
		t.Fatalf("CompileFile() error = %v", err)
	}
	if got := localCallCount(spec.Instructions); got != 2 {
		t.Fatalf("local BPF calls = %d, want calls to policy.Allowed and its specialized identity instance", got)
	}
}

func TestCompileImportedFunctionsFromAnotherModule(t *testing.T) {
	moduleRoot := materializeModule(t, "module_import_external")
	entryPath := filepath.Join(moduleRoot, "app", "kernel", "entry.go")
	first, err := CompileFile(entryPath, "ImportedEntry", ebpf.TracePoint)
	if err != nil {
		t.Fatal(err)
	}
	second, err := CompileFile(entryPath, "ImportedEntry", ebpf.TracePoint)
	if err != nil {
		t.Fatal(err)
	}
	if !reflect.DeepEqual(first.Instructions, second.Instructions) {
		t.Fatal("repeated cross-module compilation returned different instructions")
	}
	if got := localCallCount(first.Instructions); got != 6 {
		t.Fatalf("local BPF calls = %d, want six calls across repeated, transitive, and shared dependencies", got)
	}
}

func TestCompileImportedFunctionsReportsTransitiveErrors(t *testing.T) {
	moduleRoot := materializeModule(t, "module_import_external")
	useModuleVariant(t, moduleRoot, "variants/common_unsupported.go", "rules/common/bounds.go")
	entryPath := filepath.Join(moduleRoot, "app", "kernel", "entry.go")
	spec, err := CompileFile(entryPath, "ImportedEntry", ebpf.TracePoint)
	want := "call chain kernel.ImportedEntry -> example.org/rules/policy.Allowed -> example.org/rules/low.AtLeast -> example.org/rules/common.Minimum"
	if err == nil || spec != nil || !strings.Contains(err.Error(), want) || !strings.Contains(err.Error(), "make chan") {
		t.Fatalf("CompileFile() = (%v, %v), want transitive source error containing %q", spec, err, want)
	}
	if !strings.Contains(err.Error(), filepath.Join("rules", "common", "bounds.go")+":") {
		t.Fatalf("imported-source error %q does not locate the external source file", err)
	}
}

func TestCompileImportedFunctionValueDispatch(t *testing.T) {
	moduleRoot := materializeModule(t, "module_import_local")
	useModuleVariant(t, moduleRoot, "variants/policy_indirect.go", "app/policy/policy.go")
	entryPath := filepath.Join(moduleRoot, "app", "kernel", "entry.go")
	spec, err := CompileFile(entryPath, "ImportedEntry", ebpf.TracePoint)
	if err != nil || spec == nil {
		t.Fatalf("CompileFile() = (%v, %v), want finite imported function-value dispatch", spec, err)
	}
	var compareCall, alternateCall bool
	for _, instruction := range spec.Instructions {
		if !instruction.IsFunctionCall() {
			continue
		}
		reference := instruction.Reference()
		compareCall = compareCall || strings.Contains(reference, "compare")
		alternateCall = alternateCall || strings.Contains(reference, "alternate")
	}
	if !compareCall || !alternateCall {
		t.Fatalf("imported finite dispatch references compare=%v alternate=%v, want both direct call targets", compareCall, alternateCall)
	}
}

func TestCompileImportedFunctionsRejectsUnsupportedReachableCode(t *testing.T) {
	tests := []struct {
		name    string
		variant string
		want    string
	}{
		{name: "mutable global", variant: "variants/policy_global.go", want: "ordinary package variable threshold"},
		{name: "recursion", variant: "variants/policy_recursion.go", want: "recursive calls are not supported"},
		{name: "generic function with runtime operation", variant: "variants/policy_generic_unsupported.go", want: "make chan"},
		{name: "call depth", variant: "variants/policy_depth.go", want: "static function call depth exceeds"},
		{name: "package type error", variant: "variants/policy_type_error.go", want: "unknownPolicyFunction"},
		{name: "unsupported operation and call path", variant: "variants/policy_unsupported.go", want: "call chain kernel.ImportedEntry -> example.com/importapp/policy.Allowed"},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			moduleRoot := materializeModule(t, "module_import_local")
			useModuleVariant(t, moduleRoot, test.variant, "app/policy/policy.go")
			entryPath := filepath.Join(moduleRoot, "app", "kernel", "entry.go")
			spec, err := CompileFile(entryPath, "ImportedEntry", ebpf.TracePoint)
			if err == nil || spec != nil || !strings.Contains(err.Error(), test.want) {
				t.Fatalf("CompileFile() = (%v, %v), want an error containing %q", spec, err, test.want)
			}
			if test.name == "generic function with runtime operation" && !strings.Contains(err.Error(), "example.com/importapp/policy.create") {
				t.Fatalf("generic SSA diagnostic %q lost its loaded source package", err)
			}
			if test.name == "generic function with runtime operation" && !strings.Contains(err.Error(), filepath.Join("policy", "policy.go")+":") {
				t.Fatalf("generic SSA diagnostic %q lost its instantiated source location", err)
			}
		})
	}
}

func TestCompileImportedMapEffectsAcrossModules(t *testing.T) {
	moduleRoot := materializeModule(t, "module_import_external")
	useModuleVariant(t, moduleRoot, "variants/kernel_map_effect_entry.go", "app/kernel/entry.go")
	useModuleVariant(t, moduleRoot, "variants/policy_map_effect.go", "rules/policy/policy.go")
	entryPath := filepath.Join(moduleRoot, "app", "kernel", "entry.go")
	collection, err := CompileCollection(entryPath, "ImportedMapEffects", ebpf.TracePoint)
	if err != nil {
		t.Fatalf("CompileCollection() error = %v", err)
	}
	if len(collection.Maps) != 2 {
		t.Fatalf("maps = %#v, want root and imported maps", collection.Maps)
	}
}

func TestCompileImportedMapEffectsRejectStalePointer(t *testing.T) {
	moduleRoot := materializeModule(t, "module_import_external")
	useModuleVariant(t, moduleRoot, "variants/kernel_map_effect_entry.go", "app/kernel/entry.go")
	useModuleVariant(t, moduleRoot, "variants/policy_map_effect.go", "rules/policy/policy.go")
	entryPath := filepath.Join(moduleRoot, "app", "kernel", "entry.go")
	collection, err := CompileCollection(entryPath, "ImportedStaleMapEffects", ebpf.TracePoint)
	if err == nil || collection != nil || !strings.Contains(err.Error(), "map lookup result is not checked against nil") {
		t.Fatalf("CompileCollection() = (%v, %v), want transitive stale map pointer proof error", collection, err)
	}
}

func localCallCount(instructions asm.Instructions) int {
	count := 0
	for _, instruction := range instructions {
		if instruction.OpCode.JumpOp() == asm.Call && instruction.Reference() != "" {
			count++
		}
	}
	return count
}

func TestCompilePackageVersionMetadataIsPackageScoped(t *testing.T) {
	moduleRoot := materializeModule(t, "module_import_external")
	entryPath := filepath.Join(moduleRoot, "app", "kernel", "entry.go")
	absPath, err := filepath.Abs(entryPath)
	if err != nil {
		t.Fatal(err)
	}
	loaded, err := loader.LoadCompilePackages(absPath, nil, "ruraq.dev")
	if err != nil {
		t.Fatal(err)
	}
	sources := loader.NewSourcePackageMap(loaded)
	var app, rules *sourcePackage
	for _, source := range sources {
		if source.Module == nil {
			continue
		}
		switch source.PkgPath {
		case "example.com/importapp/kernel":
			app = source
		case "example.org/rules/policy":
			rules = source
		}
	}
	for name, source := range map[string]*sourcePackage{"app": app, "rules": rules} {
		if source == nil {
			t.Fatalf("%s package was not present in the loaded source graph", name)
		}
		for _, syntax := range source.Syntax {
			if _, ok := source.FileGoVersion(syntax); !ok {
				t.Errorf("%s package has no FileVersions entry for %s", name, source.Fset.Position(syntax.Pos()).Filename)
			}
		}
	}
	if app.ModuleGoVersion != "1.27.0" || app.Module.GoVersion != "1.27.0" {
		t.Errorf("app module Go version metadata = %q (module %q), want 1.27.0", app.ModuleGoVersion, app.Module.GoVersion)
	}
	if rules.ModuleGoVersion != "1.23.0" || rules.Module.GoVersion != "1.23.0" {
		t.Errorf("rules module Go version metadata = %q (module %q), want 1.23.0", rules.ModuleGoVersion, rules.Module.GoVersion)
	}
	if app.ModuleGoVersion == rules.ModuleGoVersion {
		t.Fatal("app and rules module Go versions were collapsed into one value")
	}
	for _, test := range []struct {
		name    string
		source  *sourcePackage
		version string
	}{{"app", app, "go1.27.0"}, {"rules", rules, "go1.23.0"}} {
		for _, syntax := range test.source.Syntax {
			got, ok := test.source.FileGoVersion(syntax)
			if !ok || got != test.version {
				t.Errorf("%s file language version = %q, present %v; want %q", test.name, got, ok, test.version)
			}
		}
	}
}

func TestCompileImportedMapUsesLoadedPackageSizesAndLayout(t *testing.T) {
	moduleRoot := materializeModule(t, "module_import_external")
	useModuleVariant(t, moduleRoot, "variants/kernel_layout_entry.go", "app/kernel/entry.go")
	useModuleVariant(t, moduleRoot, "variants/policy_layout.go", "rules/policy/policy.go")
	entryPath := filepath.Join(moduleRoot, "app", "kernel", "entry.go")
	result, err := compileSource(entryPath, "ImportedLayout", ebpf.TracePoint, true)
	if err != nil {
		t.Fatalf("compileSource() error = %v", err)
	}
	resource, ok := result.mapResources["LayoutEvents"]
	if !ok {
		t.Fatalf("map resources = %#v, want LayoutEvents", result.mapResources)
	}

	absPath, err := filepath.Abs(entryPath)
	if err != nil {
		t.Fatal(err)
	}
	loaded, err := loader.LoadCompilePackages(absPath, nil, "ruraq.dev")
	if err != nil {
		t.Fatal(err)
	}
	sources := loader.NewSourcePackageMap(loaded)
	var policy *sourcePackage
	for _, source := range sources {
		if source.PkgPath == "example.org/rules/policy" {
			policy = source
			break
		}
	}
	if policy == nil || policy.TypesSizes == nil {
		t.Fatal("loaded policy package or its TypesSizes are unavailable")
	}
	eventObject := policy.Types.Scope().Lookup("layoutEvent")
	if eventObject == nil {
		t.Fatal("loaded policy package has no layoutEvent type")
	}
	eventType := eventObject.Type()
	structure, ok := eventType.Underlying().(*types.Struct)
	if !ok {
		t.Fatalf("layoutEvent underlying type = %T, want struct", eventType.Underlying())
	}
	expectedSize := policy.TypesSizes.Sizeof(eventType)
	if resource.ValueSize != int(expectedSize) {
		t.Fatalf("ring buffer event size = %d, want loaded package size %d", resource.ValueSize, expectedSize)
	}
	fields := make([]*types.Var, structure.NumFields())
	for index := range fields {
		fields[index] = structure.Field(index)
	}
	fieldOffsets := policy.TypesSizes.Offsetsof(fields)
	// Collect stack-relative store spans to support folded [r10 + (base + fieldOffset)]
	// addressing and SLM-merged adjacent stores covering multiple narrow fields.
	type storeSpan struct {
		off  int64
		size int64
	}
	var stackStores []storeSpan
	for _, instruction := range result.program.Instructions {
		class := instruction.OpCode.Class()
		if (class == asm.StXClass || class == asm.StClass) && instruction.Dst == asm.R10 {
			stackStores = append(stackStores, storeSpan{
				off:  int64(instruction.Offset),
				size: int64(instruction.OpCode.Size().Sizeof()),
			})
		}
	}
	for _, expectedOffset := range fieldOffsets[1:] {
		var found bool
		for _, instruction := range result.program.Instructions {
			if instruction.OpCode.ALUOp() == asm.Add && instruction.OpCode.Source() == asm.ImmSource && instruction.Constant == expectedOffset {
				found = true
				break
			}
			class := instruction.OpCode.Class()
			if class == asm.LdXClass || class == asm.StXClass || class == asm.StClass {
				off := int64(instruction.Offset)
				sz := int64(instruction.OpCode.Size().Sizeof())
				if off == expectedOffset || (off >= 0 && off <= expectedOffset && expectedOffset < off+sz) {
					found = true
					break
				}
			}
		}
		if !found {
			for _, base := range stackStores {
				for _, span := range stackStores {
					rel := span.off - base.off
					if rel >= 0 && rel <= expectedOffset && expectedOffset < rel+span.size {
						found = true
						break
					}
				}
				if found {
					break
				}
			}
		}
		if !found {
			t.Errorf("compiled layout has no field address offset %d from loaded package TypesSizes", expectedOffset)
		}
	}
}

func TestExtractModuleArchive(t *testing.T) {
	tests := []struct {
		name    string
		files   []txtar.File
		wantErr string
	}{
		{name: "empty archive", wantErr: "archive has no files"},
		{name: "duplicate path", files: []txtar.File{{Name: "app/entry.go"}, {Name: "app/entry.go"}}, wantErr: "duplicate archive path"},
		{name: "absolute path", files: []txtar.File{{Name: "/tmp/entry.go"}}, wantErr: "unsafe archive path"},
		{name: "parent traversal", files: []txtar.File{{Name: "../entry.go"}}, wantErr: "unsafe archive path"},
		{name: "nested traversal", files: []txtar.File{{Name: "app/../../entry.go"}}, wantErr: "unsafe archive path"},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			err := extractModuleArchive(&txtar.Archive{Files: test.files}, t.TempDir(), "/repo")
			if err == nil || !strings.Contains(err.Error(), test.wantErr) {
				t.Fatalf("ExtractModuleArchive() error = %v, want substring %q", err, test.wantErr)
			}
		})
	}
}

func TestExtractModuleArchiveWritesNestedFilesAndSubstitutesRoot(t *testing.T) {
	root := t.TempDir()
	archive := &txtar.Archive{Files: []txtar.File{{
		Name: "app/kernel/entry.go",
		Data: []byte("replace ruraq.dev => __RURAQ_ROOT__\n"),
	}}}
	if err := extractModuleArchive(archive, root, "/repo/root"); err != nil {
		t.Fatal(err)
	}
	got, err := os.ReadFile(filepath.Join(root, "app", "kernel", "entry.go"))
	if err != nil {
		t.Fatal(err)
	}
	if want := "replace ruraq.dev => /repo/root\n"; string(got) != want {
		t.Fatalf("extracted source = %q, want %q", got, want)
	}
}

func TestMaterializeModuleArchives(t *testing.T) {
	for _, name := range []string{"module_build_context", "module_import_local", "module_import_external"} {
		t.Run(name, func(t *testing.T) {
			root := materializeModule(t, name)
			if _, err := os.Stat(filepath.Join(root, "app", "go.mod")); err != nil {
				t.Fatalf("application go.mod: %v", err)
			}
			if _, err := os.Stat(filepath.Join(root, "app", "go.sum")); err != nil {
				t.Fatalf("application go.sum: %v", err)
			}
		})
	}
}

func TestConstantRecursionEvaluatorUsesModuleIR(t *testing.T) {
	module := buildIRFixtureUnchecked(t, "testdata/control.go", "FactorialBoundedInput")
	var recursive *FunctionIR
	for _, function := range module.Functions {
		if function.Name == "factorialRecursive" {
			recursive = function
			break
		}
	}
	if recursive == nil || recursive.Source == nil || recursive.Source.TypesSizes == nil {
		t.Fatal("IR fixture has no factorialRecursive function with source type sizes")
	}

	results, err := check.EvalConstantRecursion(recursive, recursive.Source.TypesSizes, []constant.Value{constant.MakeUint64(5)})
	if err != nil {
		t.Fatalf("evaluate factorialRecursive(5) in IR: %v", err)
	}
	if len(results) != 1 {
		t.Fatalf("IR evaluation returned %d values, want one", len(results))
	}
	got, ok := constant.Uint64Val(results[0])
	if !ok || got != 120 {
		t.Fatalf("IR evaluation returned %v, want uint32(120)", results[0])
	}
}

func TestCompileConstantFiniteRecursion(t *testing.T) {
	for _, test := range []struct {
		file  string
		entry string
		kind  ebpf.ProgramType
	}{
		{file: "testdata/control.go", entry: "FactorialConstants", kind: ebpf.XDP},
		{file: "testdata/control.go", entry: "MutualRecursionConstants", kind: ebpf.XDP},
		{file: "testdata/control.go", entry: "FactorialBoundedInput", kind: ebpf.XDP},
		{file: "testdata/control.go", entry: "MutualRecursionBoundedInput", kind: ebpf.XDP},
		{file: "testdata/calls.go", entry: "ReachableMutualRecursion", kind: ebpf.TracePoint},
	} {
		t.Run(test.entry, func(t *testing.T) {
			program, err := testCompileFile(test.file, test.entry, test.kind)
			if err != nil || program == nil {
				t.Fatalf("CompileFile() = (%v, %v), want finite recursive source to compile", program, err)
			}
			if program.Type != test.kind {
				t.Fatalf("program type = %v, want %v", program.Type, test.kind)
			}
			for _, instruction := range program.Instructions {
				if instruction.IsFunctionCall() {
					t.Fatalf("constant-specialized entry retains BPF subprogram call %q", instruction.Reference())
				}
			}
		})
	}
}

func TestCompileRejectsUnboundedOrNonTerminatingRecursion(t *testing.T) {
	for _, entry := range []string{
		"UnboundedRecursiveInput", "UnboundedMutualRecursiveInput", "NonTerminatingConstantRecursion",
		"FactorialBeyondSpecializationLimit", "FactorialBeyondDepthBudget",
	} {
		t.Run(entry, func(t *testing.T) {
			program, err := testCompileFile("testdata/control.go", entry, ebpf.XDP)
			if err == nil || program != nil || !strings.Contains(err.Error(), "recursive calls are not supported") || !strings.Contains(err.Error(), "control.go:") {
				t.Fatalf("CompileFile() = (%v, %v), want source-located rejection of dynamic recursion", program, err)
			}
		})
	}
}

func TestCompileFiniteRecursionELFRoundTrip(t *testing.T) {
	for _, entry := range []string{"FactorialConstants", "MutualRecursionConstants", "FactorialBoundedInput", "MutualRecursionBoundedInput"} {
		t.Run(entry, func(t *testing.T) {
			object, err := testCompileObject("testdata/control.go", entry, ebpf.XDP, &Options{
				License:   "GPL",
				EnableBTF: true,
			})
			if err != nil {
				t.Fatalf("CompileObject() error = %v", err)
			}
			collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
			if err != nil {
				t.Fatalf("LoadCollectionSpecFromReader() error = %v", err)
			}
			if collection.Programs[entry] == nil {
				t.Fatalf("ELF object does not contain entry %q", entry)
			}
		})
	}
}

func TestFiniteRecursionFactorialHostReference(t *testing.T) {
	want := uint32(1)
	for n := uint32(0); n <= 15; n++ {
		if n > 1 {
			want *= n
		}
		if got := factorialReference(n); got != want {
			t.Fatalf("factorialReference(%d) = %d, want %d", n, got, want)
		}
	}
}

func TestFiniteRecursionMutualHostReference(t *testing.T) {
	for n, want := range []uint32{1, 0, 1, 0, 1, 0, 1, 0, 1} {
		if got := evenRecursiveReference(uint32(n)); got != want {
			t.Fatalf("evenRecursiveReference(%d) = %d, want %d", n, got, want)
		}
	}
}

func factorialReference(n uint32) uint32 {
	if n <= 1 {
		return 1
	}
	return n * factorialReference(n-1)
}

func evenRecursiveReference(n uint32) uint32 {
	if n == 0 {
		return 1
	}
	return oddRecursiveReference(n - 1)
}

func oddRecursiveReference(n uint32) uint32 {
	if n == 0 {
		return 0
	}
	return evenRecursiveReference(n - 1)
}

func TestSemanticValidationAllowsConstantMutualRecursion(t *testing.T) {
	spec, err := testCompileFile("testdata/calls.go", "ReachableMutualRecursion", ebpf.TracePoint)
	if err != nil || spec == nil {
		t.Fatalf("CompileFile() = (%v, %v), want constant mutual recursion to be specialized", spec, err)
	}
}

func TestMemoryRegionResolverPreservesPhiBackingAndRanges(t *testing.T) {
	t.Run("distinct backing objects remain distinct alternatives", func(t *testing.T) {
		module := buildIRFixtureFrom(t, "testdata/memory.go", "RegionDistinctPhiEntry")
		phi := firstPhiOfUnderlying(t, module.Entry, func(underlying types.Type) bool {
			_, ok := underlying.(*types.Pointer)
			return ok
		})
		ref := fixtureMemoryResolver(module).Reference(module.Entry, phi)
		if ref.Unknown || len(ref.Regions) != 2 {
			t.Fatalf("pointer Phi regions = %+v, unknown=%t; want two closed stack regions", ref.Regions, ref.Unknown)
		}
		for _, region := range ref.Regions {
			if region.Kind != RegionStack || region.Owner == nil {
				t.Errorf("pointer Phi region = %+v, want a stable stack allocation", region)
			}
		}
		left := MemoryRef{Regions: []MemoryRegion{ref.Regions[0]}}
		right := MemoryRef{Regions: []MemoryRegion{ref.Regions[1]}}
		if memoryRefsMayAlias(left, right) {
			t.Fatal("two distinct stack allocations in one Phi were treated as aliases")
		}
		if !memoryRefsMayAlias(ref, left) || !memoryRefsMayAlias(ref, right) {
			t.Fatal("a Phi reference must conservatively alias either incoming stack allocation")
		}
	})

	t.Run("shared backing retains identity but weakens a differing interval", func(t *testing.T) {
		module := buildIRFixtureFrom(t, "testdata/memory.go", "RegionSharedBackingPhiEntry")
		phi := firstPhiOfUnderlying(t, module.Entry, func(underlying types.Type) bool {
			_, ok := underlying.(*types.Slice)
			return ok
		})
		ref := fixtureMemoryResolver(module).Reference(module.Entry, phi)
		if ref.Unknown || len(ref.Regions) != 1 || ref.Regions[0].Kind != RegionStack {
			t.Fatalf("shared-backing slice Phi = %+v, unknown=%t; want one known stack region", ref, ref.Unknown)
		}
		if ref.PointerClass != VerifierStackPointer || ref.Lifetime.Kind != LifetimeFunction {
			t.Errorf("shared-backing Phi lost verifier/lifetime metadata: class=%v lifetime=%+v", ref.PointerClass, ref.Lifetime)
		}
		if ref.Range.OffsetKnown || ref.Range.SizeKnown || ref.Range.ToEnd {
			t.Errorf("different incoming slice intervals were incorrectly merged as %+v", ref.Range)
		}
	})
}

func TestMemoryRegionResolverPreservesNullableMapValueClass(t *testing.T) {
	module := buildIRFixtureFrom(t, "testdata/maps.go", "UncheckedLookup")
	function := module.Entry
	var lookup *InstructionIR
	for _, block := range function.Blocks {
		for _, instruction := range block.Instructions {
			if instruction.Operation == IROpLookup {
				lookup = instruction
			}
		}
	}
	if lookup == nil {
		t.Fatal("UncheckedLookup has no IR Lookup instruction")
	}
	ref := fixtureMemoryResolver(module).Reference(function, lookup.ID)
	if ref.Unknown || len(ref.Regions) != 1 || ref.Regions[0].Kind != RegionMapValue {
		t.Fatalf("Lookup result region = %+v, unknown=%t; want one map-value region", ref.Regions, ref.Unknown)
	}
	if ref.PointerClass != VerifierMapValuePointer || ref.Lifetime.Kind != LifetimeMapValue || !ref.Nullable || !ref.Mutable {
		t.Errorf("nullable map-value result metadata = class %v lifetime %+v nullable %t mutable %t", ref.PointerClass, ref.Lifetime, ref.Nullable, ref.Mutable)
	}
}

func TestMemoryRegionResolverClassifiesLargeLocalAsScratchpad(t *testing.T) {
	module := buildIRFixtureFrom(t, "testdata/memory.go", "LargeLocalScratchpad")
	var allocation ValueID
	for _, block := range module.Entry.Blocks {
		for _, instruction := range block.Instructions {
			if instruction.Operation != IROpAlloc {
				continue
			}
			pointer := types.Unalias(instruction.Type).Underlying().(*types.Pointer)
			if module.Entry.Source.TypesSizes.Sizeof(pointer.Elem()) > largeLocalStackThreshold {
				allocation = instruction.ID
			}
		}
	}
	if allocation == NoValue {
		t.Fatal("LargeLocalScratchpad has no large local allocation")
	}
	ref := fixtureMemoryResolver(module).Reference(module.Entry, allocation)
	if ref.Unknown || len(ref.Regions) != 1 || ref.Regions[0].Kind != RegionScratchpad {
		t.Fatalf("large local region = %+v, unknown=%t; want one scratchpad region", ref.Regions, ref.Unknown)
	}
	if ref.PointerClass != VerifierMapValuePointer || ref.Lifetime.Kind != LifetimeFunction || !ref.Mutable {
		t.Errorf("scratchpad region metadata = class %v lifetime %+v mutable %t", ref.PointerClass, ref.Lifetime, ref.Mutable)
	}
}

func TestMemoryRegionResolverDoesNotRecoverPointerAfterIntegerRoundTrip(t *testing.T) {
	module := buildIRFixtureFrom(t, "testdata/memory.go", "RegionUnsafeRoundTripEntry")
	var address ValueID
	for _, block := range module.Entry.Blocks {
		for _, instruction := range block.Instructions {
			if instruction.Operation != IROpStore || len(instruction.Args) < 2 {
				continue
			}
			stored := module.Entry.Value(instruction.Args[1])
			if stored != nil && types.Unalias(stored.Type).Underlying().(*types.Basic).Kind() == types.Uint32 {
				address = instruction.Args[0]
			}
		}
	}
	if address == NoValue {
		t.Fatal("unsafe pointer-roundtrip fixture has no uint32 store")
	}
	ref := fixtureMemoryResolver(module).Reference(module.Entry, address)
	if !ref.Unknown || len(ref.Regions) != 0 || ref.PointerClass != VerifierUnknownPointer {
		t.Fatalf("integer-roundtrip pointer provenance = %+v; want unknown without a fabricated verifier pointer", ref)
	}
}

func TestMemoryRegionResolverKeepsZeroLengthSliceBoundedToEmptyRange(t *testing.T) {
	module := buildIRFixtureFrom(t, "testdata/memory.go", "RegionZeroLengthSliceEntry")
	summary := module.Entry.Effects
	for access := range summary.WriteAccesses {
		if access.Region.Kind == RegionStack && access.Range.OffsetKnown && access.Range.Offset == 8 &&
			access.Range.SizeKnown && access.Range.Size == 0 && !access.Range.ToEnd {
			return
		}
	}
	t.Fatalf("clear of a zero-length slice did not retain its empty stack interval: %+v", summary.WriteAccesses)
}

func fixtureMemoryResolver(module *ModuleIR) memoryRegionResolver {
	sizes := types.Sizes(nil)
	if module != nil && module.Entry != nil && module.Entry.Source != nil {
		sizes = module.Entry.Source.TypesSizes
	}
	return memoryRegionResolver{Module: module, Sizes: sizes}
}

func firstPhiOfUnderlying(t *testing.T, function *FunctionIR, match func(types.Type) bool) ValueID {
	t.Helper()
	for _, block := range function.Blocks {
		for _, instruction := range block.Instructions {
			if instruction.Operation == IROpPhi && match(types.Unalias(instruction.Type).Underlying()) {
				return instruction.ID
			}
		}
	}
	t.Fatal("IR function has no matching Phi")
	return NoValue
}

func TestResolutionAdd32FourOrigins(t *testing.T) {
	root := materializeModule(t, "resolution_modules")
	appDir := filepath.Join(root, "app")
	for _, entry := range []string{"AddLocal", "AddSibling", "AddExternal", "AddStdlibAliased"} {
		t.Run(entry, func(t *testing.T) {
			objs, err := CompilePackageELFs(appDir, []string{"./add32"}, entry, &Options{License: "GPL"})
			if err != nil {
				t.Fatalf("compile %s: %v", entry, err)
			}
			if len(objs) != 1 || len(objs[0].Object) == 0 {
				t.Fatalf("compile %s produced %d objects", entry, len(objs))
			}
			spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(objs[0].Object))
			if err != nil {
				t.Fatalf("load ELF %s: %v", entry, err)
			}
			if spec.Programs[entry] == nil || len(spec.Programs[entry].Instructions) == 0 {
				t.Fatalf("ELF missing program %s", entry)
			}
		})
	}
}

func TestResolutionTrimPrefixOrdinaryBody(t *testing.T) {
	spec, err := testCompileFile("testdata/stdlib.go", "StdlibTrimPrefixBounded", ebpf.XDP)
	if err != nil {
		t.Fatalf("compile strings.TrimPrefix via ordinary body: %v", err)
	}
	if spec == nil || len(spec.Instructions) == 0 {
		t.Fatal("expected non-empty compiled program for StdlibTrimPrefixBounded")
	}

	// Verify strings.TrimPrefix and internal/stringslite.TrimPrefix were
	// resolved as ordinary FunctionIR bodies rather than catalog intrinsics.
	c := NewCompiler("ruraq.dev")
	loaded, err := c.loadPackage("testdata/stdlib.go", nil)
	if err != nil {
		t.Fatalf("loadPackage(testdata/stdlib.go): %v", err)
	}
	sources := loader.NewSourcePackageMap(loaded.Loaded)
	entryObj, ok := loaded.Root.Types.Scope().Lookup("StdlibTrimPrefixBounded").(*types.Func)
	if !ok || entryObj == nil {
		t.Fatal("missing StdlibTrimPrefixBounded function")
	}
	module, _, _, err := c.reachableModuleIR(loaded, entryObj, c.sourcePackagePath, sources)
	if err != nil {
		t.Fatalf("reachableModuleIR(StdlibTrimPrefixBounded): %v", err)
	}
	sawStringsTrimPrefix := false
	sawStringsliteTrimPrefix := false
	for _, fn := range module.Functions {
		if fn.Object == nil || fn.Object.Pkg() == nil {
			continue
		}
		switch fn.Object.Pkg().Path() + "." + fn.Object.Name() {
		case "strings.TrimPrefix":
			sawStringsTrimPrefix = true
		case "internal/stringslite.TrimPrefix":
			sawStringsliteTrimPrefix = true
		}
	}
	if !sawStringsTrimPrefix || !sawStringsliteTrimPrefix {
		t.Fatalf("expected ordinary FunctionIR bodies for strings.TrimPrefix (%v) and internal/stringslite.TrimPrefix (%v)", sawStringsTrimPrefix, sawStringsliteTrimPrefix)
	}
}

func TestResolutionBodylessExternalRejectedWithCallPath(t *testing.T) {
	root := materializeModule(t, "resolution_modules")
	_, err := CompilePackageELFs(filepath.Join(root, "app"), []string{"./bodyless"}, "Entry", &Options{License: "GPL"})
	if err == nil {
		t.Fatal("expected body-less external declaration to be rejected")
	}
	msg := err.Error()
	for _, want := range []string{"Entry", "helper", "externalAsmStub", "source body"} {
		if !strings.Contains(msg, want) {
			t.Fatalf("error = %q, want %q in call-path diagnostic", msg, want)
		}
	}
}

func TestResolutionIdentity(t *testing.T) {
	root := materializeModule(t, "resolution_modules")
	objs, err := CompilePackageELFs(filepath.Join(root, "app"), []string{"./identity"}, "Entry", &Options{License: "GPL"})
	if err != nil {
		t.Fatalf("compile identity test: %v", err)
	}
	if len(objs) != 1 || len(objs[0].Object) == 0 {
		t.Fatalf("expected 1 compiled object, got %d", len(objs))
	}
}

func TestResolutionEdges(t *testing.T) {
	c := NewCompiler("ruraq.dev")
	loaded, err := c.loadPackage("testdata/stdlib.go", nil)
	if err != nil {
		t.Fatal(err)
	}
	sources := loader.NewSourcePackageMap(loaded.Loaded)
	entryObj, ok := loaded.Root.Types.Scope().Lookup("StdlibBitsAdd32Edges").(*types.Func)
	if !ok || entryObj == nil {
		t.Fatal("missing StdlibBitsAdd32Edges function")
	}
	module, _, _, err := c.reachableModuleIR(loaded, entryObj, c.sourcePackagePath, sources)
	if err != nil {
		t.Fatalf("reachableModuleIR: %v", err)
	}
	foundBody := false
	for _, fn := range module.Functions {
		if fn != nil && fn.PkgPath == "math/bits" && fn.Name == "Add32" {
			foundBody = true
			break
		}
	}
	if !foundBody {
		t.Fatal("expected math/bits.Add32 to have a resolved FunctionIR body before inlining")
	}
	foundEdge := false
	for _, edge := range module.CallEdges {
		if edge != nil && edge.Callee != nil && edge.Callee.PkgPath == "math/bits" && edge.Callee.Name == "Add32" {
			foundEdge = true
			break
		}
	}
	if !foundEdge {
		t.Fatal("expected a valid CallEdgeIR to math/bits.Add32 before inlining")
	}
}

func TestResolutionEffects(t *testing.T) {
	if _, err := testCompileFile("testdata/memory.go", "EffectsDeferredMutation", ebpf.XDP); err != nil {
		t.Fatalf("compile effects test: %v", err)
	}
}

func TestResolutionEscape(t *testing.T) {
	if _, err := testCompileFile("testdata/memory.go", "EscapeSafeWriter", ebpf.XDP); err != nil {
		t.Fatalf("expected safe io.Writer implementation to compile: %v", err)
	}
	if _, err := testCompileFile("testdata/memory.go", "EscapeRetainingWriter", ebpf.XDP); err == nil {
		t.Fatal("expected retaining io.Writer implementation to be rejected")
	}
	if _, err := testCompileFile("testdata/memory.go", "EscapeMixedWriter", ebpf.XDP); err == nil {
		t.Fatal("expected mixed safe+retaining io.Writer call site to be conservatively rejected")
	}
}

func TestResolutionUnprovableStringSliceRuntimeChecked(t *testing.T) {
	prog, err := testCompileFile("testdata/memory.go", "UnprovableStringSliceBounds", ebpf.XDP)
	if err != nil {
		t.Fatalf("expected runtime-checked string slice s[n:] to compile: %v", err)
	}
	if prog == nil || len(prog.Instructions) == 0 {
		t.Fatalf("expected non-empty program for runtime-checked string slice")
	}
}

func TestResolutionTypedNil(t *testing.T) {
	if _, err := testCompileFile("testdata/calls.go", "TypedNilInterface", ebpf.XDP); err != nil {
		t.Fatalf("compile nil error check: %v", err)
	}
	if _, err := testCompileFile("testdata/calls.go", "TypedNilInterfaceRejected", ebpf.XDP); err == nil {
		t.Fatal("expected typed-nil error interface (*typedNilErr) to be rejected rather than silently treated as untyped nil")
	}
}

func TestResolutionContextCache(t *testing.T) {
	c := NewCompiler("ruraq.dev")
	for _, order := range [][2]struct {
		entry string
		kind  ebpf.ProgramType
	}{
		{{"SharedHelperContextXDP", ebpf.XDP}, {"SharedHelperContextTC", ebpf.SchedCLS}},
		{{"SharedHelperContextTC", ebpf.SchedCLS}, {"SharedHelperContextXDP", ebpf.XDP}},
	} {
		for _, item := range order {
			if _, err := c.CompileFile("testdata/network.go", item.entry, item.kind); err != nil {
				t.Fatalf("compile %s: %v", item.entry, err)
			}
		}
	}
}

func TestResolutionInit(t *testing.T) {
	root := materializeModule(t, "resolution_modules")
	appDir := filepath.Join(root, "app")
	if _, err := CompilePackageELFs(appDir, []string{"./constpkg"}, "ConstEntry", &Options{License: "GPL"}); err != nil {
		t.Fatalf("constant table entry failed: %v", err)
	}
	if _, err := CompilePackageELFs(appDir, []string{"./envpkg"}, "EnvEntry", &Options{License: "GPL"}); err == nil {
		t.Fatal("expected init-populated IO global to be rejected")
	}
}

func TestResolutionMandatoryBoundary(t *testing.T) {
	_, err := testCompileFile("testdata/network.go", "BadXDPContextBoundary", ebpf.XDP)
	if err == nil {
		t.Fatal("expected forbidden mandatory boundary call to be rejected")
	}
	if strings.Contains(err.Error(), "panic") {
		t.Fatalf("mandatory boundary fell back to host panic stub: %v", err)
	}
}

func TestResolutionReachability(t *testing.T) {
	if _, err := testCompileFile("testdata/calls.go", "ReachableCallGraphOnly", ebpf.XDP); err != nil {
		t.Fatalf("unreachable incompatible function should not block compilation: %v", err)
	}
}

func TestResolutionBorrowedViews(t *testing.T) {
	if _, err := testCompileFile("testdata/memory.go", "BorrowedValidView", ebpf.XDP); err != nil {
		t.Fatalf("BorrowedValidView failed: %v", err)
	}
	if _, err := testCompileFile("testdata/memory.go", "BorrowedInvalidatedView", ebpf.XDP); err == nil {
		t.Fatal("expected packet view used after AdjustHead invalidation to be rejected")
	}
}

type failingTestWriter struct{ err error }

func (w failingTestWriter) Write([]byte) (int, error) { return 0, w.err }

type shortTestWriter struct{}

func (shortTestWriter) Write(p []byte) (int, error) { return len(p) - 1, nil }

func telemetrySendNative(w io.Writer, pid, uid uint32) error {
	var b [8]byte
	binary.BigEndian.PutUint32(b[:4], pid)
	binary.BigEndian.PutUint32(b[4:], uid)
	n, err := w.Write(b[:])
	if err != nil {
		return err
	}
	if n != len(b) {
		return io.ErrShortWrite
	}
	return nil
}

func TestResolutionTelemetryWriterNative(t *testing.T) {
	var buf bytes.Buffer
	if err := telemetrySendNative(&buf, 42, 1000); err != nil {
		t.Fatalf("buffer send: %v", err)
	}
	want := make([]byte, 8)
	binary.BigEndian.PutUint32(want[:4], 42)
	binary.BigEndian.PutUint32(want[4:], 1000)
	if !bytes.Equal(buf.Bytes(), want) {
		t.Fatalf("payload = %x, want %x", buf.Bytes(), want)
	}
	boom := errors.New("boom")
	if err := telemetrySendNative(failingTestWriter{err: boom}, 1, 2); !errors.Is(err, boom) {
		t.Fatalf("failing writer err = %v, want %v", err, boom)
	}
	if err := telemetrySendNative(shortTestWriter{}, 1, 2); !errors.Is(err, io.ErrShortWrite) {
		t.Fatalf("short writer err = %v, want io.ErrShortWrite", err)
	}
}

func TestResolutionTelemetryWriterBPF(t *testing.T) {
	root := materializeModule(t, "resolution_modules")
	objs, err := CompilePackageELFs(filepath.Join(root, "app"), []string{"./telemetryapp"}, "EmitTelemetry", &Options{License: "GPL"})
	if err != nil {
		t.Fatalf("compile cross-module io.Writer telemetry package: %v", err)
	}
	if len(objs) != 1 || len(objs[0].Object) == 0 {
		t.Fatalf("expected 1 compiled object, got %d", len(objs))
	}
}

func TestCompileObjectMetricsMatchInstructionStream(t *testing.T) {
	const entry = "TracepointRingbufEvent"
	object, metrics, err := newCompiler().CompileObjectWithMetrics(
		"testdata/tracing.go",
		entry,
		ebpf.TracePoint,
		&Options{License: "GPL"},
	)
	if err != nil {
		t.Fatal(err)
	}
	collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("read measured object: %v", err)
	}
	program := collection.Programs[entry]
	if program == nil {
		t.Fatalf("measured object has no %s program", entry)
	}

	wide := false
	for _, instruction := range program.Instructions {
		if instruction.Size() > asm.InstructionSize {
			wide = true
			break
		}
	}
	if !wide {
		t.Fatal("measured instruction stream contains no wide instruction")
	}
	inspection, err := InspectELF(object)
	if err != nil {
		t.Fatal(err)
	}
	if len(inspection.Programs) != 1 || inspection.Programs[0].Name != entry {
		t.Fatalf("inspected programs = %+v, want only %s", inspection.Programs, entry)
	}
	inspected := inspection.Programs[0]

	var instructionCount, instructionSlots, registerMoves, stackLoads, stackStores int
	for _, function := range metrics {
		if function.Function == "" {
			t.Fatal("function metrics have no symbol")
		}
		if function.InstructionCount < 0 || function.InstructionSlots < 0 || function.StackBytes < 0 {
			t.Fatalf("negative metrics for %s: %+v", function.Function, function)
		}
		instructionCount += function.InstructionCount
		instructionSlots += function.InstructionSlots
		registerMoves += function.RegisterMoves
		stackLoads += function.StackLoads
		stackStores += function.StackStores
	}
	linkedCount := len(program.Instructions)
	if instructionCount != linkedCount || inspected.Instructions != linkedCount {
		t.Errorf("logical instructions = backend %d, inspection %d, linked stream %d", instructionCount, inspected.Instructions, linkedCount)
	}
	codeBytes := program.Instructions.Size()
	backendBytes := uint64(instructionSlots) * asm.InstructionSize
	inspectedBytes := inspected.InstructionSlots * asm.InstructionSize
	if backendBytes != codeBytes || inspectedBytes != codeBytes {
		t.Errorf("encoded bytes from instruction slots = backend %d, inspection %d, linked stream %d", backendBytes, inspectedBytes, codeBytes)
	}
	if inspected.RegisterMoves != registerMoves || inspected.FramePointerLoads != stackLoads || inspected.FramePointerStores != stackStores {
		t.Errorf("linked moves, frame-pointer loads and stores = %d, %d, %d; backend = %d, %d, %d",
			inspected.RegisterMoves, inspected.FramePointerLoads, inspected.FramePointerStores, registerMoves, stackLoads, stackStores)
	}

	for _, test := range []struct {
		name         string
		instructions asm.Instructions
		moves        int
		loads        int
		stores       int
	}{
		{
			name: "plain register moves",
			instructions: asm.Instructions{
				asm.Mov.Reg(asm.R0, asm.R1).WithSymbol("entry"),
				asm.Mov.Reg32(asm.R1, asm.R1),
				asm.Mov.Imm(asm.R0, 1),
				asm.MovSX8.Reg(asm.R0, asm.R1),
				asm.Add.Reg(asm.R0, asm.R1),
			},
			moves: 2,
		},
		{
			name: "direct frame-pointer loads",
			instructions: asm.Instructions{
				asm.LoadMem(asm.R0, asm.R10, -8, asm.DWord),
				asm.LoadMemSX(asm.R0, asm.R10, -8, asm.Word),
				asm.LoadAcquire(asm.R0, asm.R10, asm.Word, -8),
				asm.LoadMem(asm.R0, asm.R1, 0, asm.DWord),
				asm.LoadAcquire(asm.R0, asm.R1, asm.Word, 0),
				asm.LoadInd(asm.R0, asm.R10, 0, asm.Word),
			},
			loads: 3,
		},
		{
			name: "direct frame-pointer stores",
			instructions: asm.Instructions{
				asm.StoreMem(asm.R10, -8, asm.R1, asm.DWord),
				asm.StoreImm(asm.R10, -8, 0, asm.DWord),
				asm.CmpXchg.Mem(asm.R10, asm.R1, asm.DWord, -8),
				asm.StoreRelease(asm.R10, asm.R1, asm.Word, -8),
				asm.StoreMem(asm.R1, 0, asm.R10, asm.DWord),
				asm.StoreRelease(asm.R1, asm.R2, asm.Word, 0),
			},
			stores: 4,
		},
	} {
		t.Run(test.name, func(t *testing.T) {
			var info ELFProgramInfo
			info.MeasureInstructions(test.instructions)
			if info.RegisterMoves != test.moves || info.FramePointerLoads != test.loads || info.FramePointerStores != test.stores {
				t.Errorf("moves, frame-pointer loads and stores = %d, %d, %d, want %d, %d, %d",
					info.RegisterMoves, info.FramePointerLoads, info.FramePointerStores, test.moves, test.loads, test.stores)
			}
		})
	}
}

func TestPlanModuleResourcesPrecomputesSubprogramABIs(t *testing.T) {
	sizes := types.SizesFor("gc", "amd64")
	entryIR := testFunctionIR("Entry", testFunctionSignature(nil), nil)
	registerFunction := testFunctionIR("registerCall", testFunctionSignature(make([]*types.Var, 5)), resourceTestSource(sizes))
	frameParams := make([]*types.Var, 12)
	for index := range frameParams {
		frameParams[index] = types.NewVar(token.NoPos, nil, fmt.Sprintf("arg%d", index), types.Typ[types.Int])
	}
	frameFunction := testFunctionIR("frameCall", testFunctionSignature(frameParams), resourceTestSource(sizes))
	pointerFunction := testFunctionIR("pointerCall", testFunctionSignature([]*types.Var{
		types.NewVar(token.NoPos, nil, "value", types.NewPointer(types.Typ[types.Uint32])),
	}), resourceTestSource(sizes))

	module := &ModuleIR{
		Entry: entryIR,
		Functions: []*FunctionIR{
			entryIR,
			registerFunction,
			frameFunction,
			pointerFunction,
		},
	}

	plan, err := PlanModuleResources(module, ebpf.XDP, nil, nil, nil)
	if err != nil {
		t.Fatal(err)
	}

	registerPlan, ok := plan.FunctionPlans[module.Functions[1]]
	if !ok || !registerPlan.HasABI {
		t.Fatal("resource plan omitted register ABI")
	}
	if registerPlan.ABI.Kind != RegABI {
		t.Errorf("register ABI kind = %v, want RegABI", registerPlan.ABI.Kind)
	}
	framePlan, ok := plan.FunctionPlans[module.Functions[2]]
	if !ok || !framePlan.HasABI {
		t.Fatal("resource plan omitted frame ABI")
	}
	if framePlan.ABI.Kind != FrameABI || len(framePlan.ABI.Arguments.Fields) != 12 {
		t.Errorf("frame ABI = kind %v with %d argument fields, want FrameABI with 12", framePlan.ABI.Kind, len(framePlan.ABI.Arguments.Fields))
	}
	pointerPlan, ok := plan.FunctionPlans[module.Functions[3]]
	if !ok || !pointerPlan.HasABI {
		t.Fatal("resource plan omitted pointer-parameter ABI")
	}
	if pointerPlan.ABI.Kind != FrameABI || len(pointerPlan.ABI.Arguments.Fields) != 1 || !types.Identical(pointerPlan.ABI.Arguments.Fields[0].Storage, types.NewPointer(types.Typ[types.Uint32])) {
		t.Errorf("pointer ABI = %+v, want a one-field FrameABI with typed *uint32 storage", pointerPlan.ABI)
	}
	if pointerPlan.Function != module.Functions[3] || pointerPlan.Budget.StackLimit != maxStackBytes || pointerPlan.Budget.CallDepthLimit != maxCallDepth {
		t.Errorf("pointer FunctionPlan does not bind function and target limits: %+v", pointerPlan)
	}
	if len(pointerPlan.Proofs) != 1 || pointerPlan.Proofs[0].Rule != ProofSubprogramABI {
		t.Errorf("pointer FunctionPlan proofs = %+v, want its ABI proof", pointerPlan.Proofs)
	}
	if len(plan.Proofs) != 3 {
		t.Fatalf("ABI proof count = %d, want 3", len(plan.Proofs))
	}
	for _, proof := range plan.Proofs {
		if proof.Rule != ProofSubprogramABI {
			t.Errorf("proof rule = %v, want ProofSubprogramABI", proof.Rule)
		}
		if proof.Function == "" || proof.Subject == "" || proof.Reason == "" {
			t.Errorf("ABI proof is incomplete: %+v", proof)
		}
	}
}

func TestResourcePlanAccountsForSharedAndMeasuredResources(t *testing.T) {
	entryIR := testFunctionIR("Entry", testFunctionSignature(nil), nil)
	module := &ModuleIR{Entry: entryIR, Functions: []*FunctionIR{entryIR}}
	mapSpecs := map[string]*ebpf.MapSpec{
		"shared_state": {ValueSize: 8, MaxEntries: 32},
	}

	plan, err := PlanModuleResources(module, ebpf.XDP, nil, nil, mapSpecs)
	if err != nil {
		t.Fatal(err)
	}
	if plan.MapPayloadBytes != 8*32 || plan.MapEntries != 32 {
		t.Errorf("map commitments = (%d bytes, %d entries), want (256 bytes, 32 entries)", plan.MapPayloadBytes, plan.MapEntries)
	}
	if plan.Reentrancy != reentrancySharedState {
		t.Errorf("reentrancy class = %v, want shared state", plan.Reentrancy)
	}
	if plan.MaxCallDepth != 1 || plan.StackPeak != 0 || plan.LockIntervals != 0 || plan.ScratchSlots != 0 {
		t.Errorf("initial resource peaks = depth %d, stack %d, locks %d, scratch %d; want (1, 0, 0, 0)", plan.MaxCallDepth, plan.StackPeak, plan.LockIntervals, plan.ScratchSlots)
	}

	for index, function := range []*FunctionIR{entryIR} {
		if err := plan.RecordFunctionUsage(function, 48+index*8, 17+index); err != nil {
			t.Fatal(err)
		}
	}
	if err := plan.VerifyEmitted(23); err != nil {
		t.Fatal(err)
	}
	if plan.StackPeak != 48 || plan.InstructionEstimate != 23 {
		t.Errorf("measured resource peaks = stack %d, instruction count %d; want (48, 23)", plan.StackPeak, plan.InstructionEstimate)
	}
}

func TestResourcePlanChecksVerifierStackBoundary(t *testing.T) {
	for _, test := range []struct {
		stackBytes int
		wantErr    bool
	}{
		{stackBytes: 511},
		{stackBytes: 512},
		{stackBytes: 513, wantErr: true},
	} {
		t.Run(fmt.Sprintf("%d_bytes", test.stackBytes), func(t *testing.T) {
			entryIR := testFunctionIR("Entry", testFunctionSignature(nil), nil)
			module := &ModuleIR{Entry: entryIR, Functions: []*FunctionIR{entryIR}}
			plan, err := PlanModuleResources(module, ebpf.XDP, nil, nil, nil)
			if err != nil {
				t.Fatal(err)
			}
			err = plan.RecordFunctionUsage(entryIR, test.stackBytes, 1)
			if test.wantErr {
				if err == nil {
					t.Fatalf("RecordFunctionUsage accepted %d stack bytes above the target limit", test.stackBytes)
				}
				return
			}
			if err != nil {
				t.Fatalf("RecordFunctionUsage(%d): %v", test.stackBytes, err)
			}
			if err := plan.VerifyEmitted(1); err != nil {
				t.Fatalf("VerifyEmitted() at %d stack bytes: %v", test.stackBytes, err)
			}
			if plan.StackPeak != test.stackBytes {
				t.Fatalf("stack peak = %d, want %d", plan.StackPeak, test.stackBytes)
			}
		})
	}
}

func TestResourcePlanEnforcesCallDepthAtBoundary(t *testing.T) {
	for _, test := range []struct {
		depth   int
		wantErr bool
	}{
		{depth: maxCallDepth},
		{depth: maxCallDepth + 1, wantErr: true},
	} {
		t.Run(fmt.Sprintf("depth_%d", test.depth), func(t *testing.T) {
			functions := make([]*FunctionIR, test.depth)
			source := &sourcePackage{Package: &packages.Package{TypesSizes: types.SizesFor("gc", "amd64")}}
			for index := range functions {
				functions[index] = testFunctionIR(fmt.Sprintf("Depth%d", index), testFunctionSignature(nil), source)
			}
			for index := 0; index+1 < len(functions); index++ {
				functions[index].Calls = []*CallEdgeIR{{Caller: functions[index], Callee: functions[index+1], CallSite: &InstructionIR{Operation: IROpCall}}}
			}
			module := &ModuleIR{Entry: functions[0], Functions: functions}
			plan, err := PlanModuleResources(module, ebpf.XDP, nil, nil, nil)
			if test.wantErr {
				if err == nil {
					t.Fatalf("PlanModuleResources accepted call depth %d above limit %d", test.depth, maxCallDepth)
				}
				return
			}
			if err != nil {
				t.Fatalf("PlanModuleResources at call depth %d: %v", test.depth, err)
			}
			if plan.MaxCallDepth != test.depth {
				t.Fatalf("planned call depth = %d, want %d", plan.MaxCallDepth, test.depth)
			}
		})
	}
}

func TestFunctionPlanBindsIRSummariesProofsABIAndBudget(t *testing.T) {
	sizes := types.SizesFor("gc", "amd64")
	entryIR := testFunctionIR("Entry", testFunctionSignature(nil), nil)
	helperIR := testFunctionIR("helper", testFunctionSignature(nil), resourceTestSource(sizes))
	helperEffects := newEffectSummary()
	helperEffects.MayPanic = true
	helperEffects.ReadParameters[0] = struct{}{}
	helperIR.Effects = helperEffects
	callSite := &InstructionIR{Operation: IROpCall}
	entryIR.Calls = []*CallEdgeIR{{Caller: entryIR, Callee: helperIR, CallSite: callSite}}
	escapes := newEscapeSummary()
	escapes.Parameters[1] = struct{}{}
	escapes.Unknown = true
	moduleProof := ProofWitness{
		Rule: ProofMemoryRange, Function: qualifiedFunctionIR(helperIR),
		Subject: "helper input range", Reason: "range established by the IR proof pass",
	}
	module := &ModuleIR{
		Entry:           entryIR,
		Functions:       []*FunctionIR{entryIR, helperIR},
		CallEdges:       entryIR.Calls,
		EscapeSummaries: map[*FunctionIR]EscapeSummary{helperIR: escapes},
		Proofs:          []ProofWitness{moduleProof},
	}

	plan, err := PlanModuleResources(module, ebpf.XDP, nil, nil, nil)
	if err != nil {
		t.Fatal(err)
	}
	helperPlan, ok := plan.FunctionPlans[helperIR]
	if !ok {
		t.Fatal("resource plan omitted helper FunctionPlan")
	}
	if helperPlan.Function != helperIR || !helperPlan.Effects.MayPanic {
		t.Errorf("FunctionPlan lost its IR or effect summary: %+v", helperPlan)
	}
	entryPlan := plan.FunctionPlans[entryIR]
	if !entryPlan.Entry || helperPlan.Entry {
		t.Errorf("FunctionPlan entry classifications = entry %t/helper %t, want true/false", entryPlan.Entry, helperPlan.Entry)
	}
	if len(entryPlan.CallSites) != 1 || entryPlan.CallSites[0].CallSiteIR == nil || entryPlan.CallSites[0].CalleeIR != helperIR || entryPlan.CallSites[0].Layout.Kind != helperPlan.ABI.Kind {
		t.Errorf("entry FunctionPlan callsite = %+v, want planned helper ABI", entryPlan.CallSites)
	}
	if _, ok := helperPlan.Effects.ReadParameters[0]; !ok {
		t.Error("FunctionPlan lost the helper parameter read effect")
	}
	if !helperPlan.Escapes.Unknown {
		t.Error("FunctionPlan lost its conservative escape summary")
	}
	if !helperPlan.HasABI || helperPlan.ABI.Kind != RegABI {
		t.Errorf("helper FunctionPlan ABI = %+v, HasABI=%t; want planned RegABI", helperPlan.ABI, helperPlan.HasABI)
	}
	if helperPlan.Budget.CallDepth != 1 || entryPlan.Budget.CallDepth != 2 {
		t.Errorf("per-function call depths = entry %d/helper %d, want 2/1", entryPlan.Budget.CallDepth, helperPlan.Budget.CallDepth)
	}
	if !containsProof(helperPlan.Proofs, moduleProof) {
		t.Errorf("FunctionPlan omitted IR proof %+v from %+v", moduleProof, helperPlan.Proofs)
	}
	foundABIProof := false
	for _, proof := range helperPlan.Proofs {
		if proof.Rule == ProofSubprogramABI && proof.Function == qualifiedFunctionIR(helperIR) {
			foundABIProof = true
			break
		}
	}
	if !foundABIProof {
		t.Errorf("FunctionPlan omitted its ABI proof: %+v", helperPlan.Proofs)
	}

	helperEffects.MayPanic = false
	delete(helperEffects.ReadParameters, 0)
	escapes.Unknown = false
	delete(escapes.Parameters, 1)
	if !helperPlan.Effects.MayPanic || !helperPlan.Escapes.Unknown {
		t.Error("FunctionPlan summaries alias mutable analysis state")
	}
	if _, ok := helperPlan.Effects.ReadParameters[0]; !ok {
		t.Error("FunctionPlan effect summary aliases the source effect map")
	}
	if _, ok := helperPlan.Escapes.Parameters[1]; !ok {
		t.Error("FunctionPlan escape summary aliases the module summary map")
	}
	if err := plan.RecordFunctionUsage(entryIR, 32, 8); err != nil {
		t.Fatal(err)
	}
	if err := plan.RecordFunctionUsage(helperIR, 48, 9); err != nil {
		t.Fatal(err)
	}
	if err := plan.VerifyEmitted(17); err != nil {
		t.Fatal(err)
	}
	helperPlan = plan.FunctionPlans[helperIR]
	if !helperPlan.Budget.Measured || helperPlan.Budget.MeasuredStackBytes != 48 || helperPlan.Budget.MeasuredInstructionCount != 9 {
		t.Errorf("FunctionPlan measured budget = %+v", helperPlan.Budget)
	}
}

func TestResourcePlanCombinesMapAndLocalChannelStackReservations(t *testing.T) {
	entryIR := testFunctionIR("Entry", testFunctionSignature(nil), nil)
	module := &ModuleIR{Entry: entryIR, Functions: []*FunctionIR{entryIR}}
	goMaps := bpf.NewGoMapCompilationWithStackBytes(map[*FunctionIR]uint64{entryIR: 96})
	makeChannel := &InstructionIR{Operation: IROpMakeChan}
	channels := &channelCompilation{ByLocalIR: map[*InstructionIR]*localChannelResource{
		makeChannel: {IrFunction: entryIR, IrMake: makeChannel, Capacity: 2, ElementSize: 8},
	}}

	plan, err := PlanModuleResources(module, ebpf.XDP, channels, nil, nil, goMaps)
	if err != nil {
		t.Fatal(err)
	}
	functionPlan := plan.FunctionPlans[entryIR]
	wantCommitted := 96 + localChannelSlotsOffset + 2*8
	if functionPlan.Budget.CommittedStackBytes != wantCommitted {
		t.Fatalf("committed stack bytes = %d, want %d", functionPlan.Budget.CommittedStackBytes, wantCommitted)
	}
	if err := plan.RecordFunctionUsage(entryIR, wantCommitted-1, 10); err == nil {
		t.Fatal("resource plan accepted emitted stack below its static reservation")
	}
	if err := plan.RecordFunctionUsage(entryIR, wantCommitted, 10); err != nil {
		t.Fatalf("RecordFunctionUsage() at committed stack size: %v", err)
	}
	if err := plan.VerifyEmitted(10); err != nil {
		t.Fatal(err)
	}

	goMaps.StackBytesIR()[entryIR] = uint64(maxStackBytes - localChannelSlotsOffset - 2*8 + 1)
	if _, err := PlanModuleResources(module, ebpf.XDP, channels, nil, nil, goMaps); err == nil {
		t.Fatal("resource plan accepted combined map and channel reservations above the stack limit")
	}
}

func testFunctionSignature(parameters []*types.Var) *types.Signature {
	params := make([]*types.Var, len(parameters))
	copy(params, parameters)
	for index, parameter := range params {
		if parameter == nil {
			params[index] = types.NewVar(token.NoPos, nil, fmt.Sprintf("arg%d", index), types.Typ[types.Int])
		}
	}
	return types.NewSignatureType(nil, nil, nil, types.NewTuple(params...), types.NewTuple(), false)
}

func resourceTestSource(sizes types.Sizes) *sourcePackage {
	return &sourcePackage{Package: &packages.Package{TypesSizes: sizes}}
}

func testFunctionIR(name string, signature *types.Signature, source *sourcePackage) *FunctionIR {
	return &FunctionIR{Name: name, Signature: signature, Source: source.MIRSource()}
}

func TestSemanticPacketSliceUsesPacketBounds(t *testing.T) {
	program, err := testCompileFile("testdata/network.go", "XDPFilterMarker", ebpf.XDP)
	if err != nil {
		t.Fatalf("CompileFile(XDPFilterMarker) = %v, want packet slice bounds to be accepted", err)
	}
	if program == nil || len(program.Instructions) == 0 {
		t.Fatalf("CompileFile(XDPFilterMarker) = %#v, want a nonempty program", program)
	}
}

func TestCompileDirectClosures(t *testing.T) {
	for _, entry := range []string{
		"ClosureCapture", "ClosureCaptureAfterMutation",
		"ClosureMutatesCapture", "ClosureSharedCapture", "ClosureMutatesStruct", "ClosureSharedStruct",
		"ClosureMutatesArray", "ClosurePassedToFunctionParameter",
	} {
		t.Run(entry, func(t *testing.T) {
			program, err := compileTestProgram(t, "testdata/calls.go", entry, ebpf.XDP)
			if err != nil {
				t.Fatalf("CompileFile() error = %v", err)
			}
			if program == nil || len(program.Instructions) == 0 {
				t.Fatalf("CompileFile() = %#v, want a nonempty program", program)
			}
		})
	}
	program, err := testCompileFile("testdata/calls.go", "ClosureInvalidatesNonZeroProof", ebpf.XDP)
	if err == nil || program != nil || !strings.Contains(err.Error(), "division or remainder by zero is not proven unreachable") {
		t.Fatalf("CompileFile() = (%v, %v), want memory mutation to invalidate the divisor proof", program, err)
	}
	if got := closurePassedToFunctionParameterHostReference(5); got != 9 {
		t.Fatalf("native Go reference = %d, want 9", got)
	}
}

func closurePassedToFunctionParameterHostReference(input uint8) uint32 {
	base := uint32(input)
	read := func() uint32 { return base }
	base += 4
	consume := func(function func() uint32) uint32 { return function() }
	return consume(read)
}

func TestCompileStaticDefer(t *testing.T) {
	program, err := testCompileFile("testdata/async.go", "DeferLIFO", ebpf.XDP)
	if err != nil {
		t.Fatalf("CompileFile() error = %v", err)
	}
	if program == nil || len(program.Instructions) == 0 {
		t.Fatalf("CompileFile() = %#v, want a nonempty program", program)
	}
	program, err = testCompileFile("testdata/async.go", "DeferArgumentTiming", ebpf.XDP)
	if err != nil {
		t.Fatalf("CompileFile() for defer argument timing error = %v", err)
	}
	if program == nil || len(program.Instructions) == 0 {
		t.Fatalf("defer timing CompileFile() = %#v, want a nonempty program", program)
	}
	program, err = testCompileFile("testdata/async.go", "TCDeferStore", ebpf.SchedCLS)
	if err != nil {
		t.Fatalf("CompileFile() for a deferred TC packet store error = %v", err)
	}
	if program == nil || len(program.Instructions) == 0 {
		t.Fatalf("TC CompileFile() = %#v, want a nonempty program", program)
	}
	for _, entry := range []string{"DeferInBranch", "DeferConditionalOrder", "DeferMultipleReturns"} {
		t.Run(entry, func(t *testing.T) {
			program, err := testCompileFile("testdata/async.go", entry, ebpf.XDP)
			if err != nil {
				t.Fatalf("CompileFile() error = %v", err)
			}
			if program == nil || len(program.Instructions) == 0 {
				t.Fatalf("CompileFile() = %#v, want a nonempty program", program)
			}
		})
	}
	t.Run("DeferInLoop", func(t *testing.T) {
		program, err := compileTestProgram(t, "testdata/async.go", "DeferInLoop", ebpf.XDP)
		if err != nil {
			t.Fatalf("CompileFile() error = %v", err)
		}
		if len(program.Instructions) == 0 {
			t.Fatal("CompileFile() returned an empty program")
		}
	})
	t.Run("DeferEightCalls", func(t *testing.T) {
		program, err := compileTestProgram(t, "testdata/async.go", "DeferEightCalls", ebpf.XDP)
		if err != nil {
			t.Fatalf("CompileFile() error = %v", err)
		}
		if len(program.Instructions) == 0 {
			t.Fatal("CompileFile() returned an empty program")
		}
	})
	program, err = testCompileFile("testdata/async.go", "DeferLoopOverCapacityRejected", ebpf.XDP)
	if err == nil || program != nil || !strings.Contains(err.Error(), "defer requires a statically ordered normal-return path") {
		t.Fatalf("CompileFile() = (%v, %v), want rejection for more than eight deferred invocations", program, err)
	}
}

func TestCompileStaticallyResolvedInterfaceCalls(t *testing.T) {
	for _, entry := range []string{
		"StaticInterfaceCall", "StaticInterfaceCallAfterMutation", "StaticInterfacePhiCall", "DynamicInterfaceTarget", "StaticPointerInterfaceCall",
	} {
		t.Run(entry, func(t *testing.T) {
			program, err := compileTestProgram(t, "testdata/calls.go", entry, ebpf.XDP)
			if err != nil {
				t.Fatalf("CompileFile() error = %v", err)
			}
			if program == nil || len(program.Instructions) == 0 {
				t.Fatalf("CompileFile() = %#v, want a nonempty program", program)
			}
		})
	}
	program, err := compileTestProgram(t, "testdata/calls.go", "DynamicInterfaceTarget", ebpf.XDP)
	if err != nil || program == nil || len(program.Instructions) == 0 {
		t.Fatalf("CompileFile(DynamicInterfaceTarget) = (%v, %v), want a statically dispatched multi-target interface call", program, err)
	}
	var dispatchBranch bool
	methodCalls := 0
	for _, instruction := range program.Instructions {
		if instruction.OpCode.Class().IsJump() && instruction.OpCode.JumpOp() == asm.JEq && instruction.Reference() != "" {
			dispatchBranch = true
		}
		if instruction.OpCode.Class().IsJump() && instruction.OpCode.JumpOp() == asm.Call && instruction.Reference() != "" {
			methodCalls++
		}
	}
	if !dispatchBranch || methodCalls < 2 {
		t.Fatalf("multi-target interface lowering has dispatch=%v method calls=%d; want one tag branch and both concrete targets", dispatchBranch, methodCalls)
	}
	program, err = testCompileFile("testdata/calls.go", "NilPointerInterfaceCall", ebpf.XDP)
	if err == nil || program != nil || !strings.Contains(err.Error(), "pointer receiver must reference proven non-nil local stack storage") {
		t.Fatalf("CompileFile() = (%v, %v), want an unproved nil interface receiver rejection", program, err)
	}
	program, err = testCompileFile("testdata/calls.go", "OpenInterfaceTargetRejected", ebpf.XDP)
	if err == nil || program != nil || !strings.Contains(err.Error(), "interface-valued subprogram parameters require call-site specialization over a closed concrete type set") {
		t.Fatalf("CompileFile(OpenInterfaceTargetRejected) = (%v, %v), want a source-located open-world interface ABI rejection", program, err)
	}
}

func TestCompileFileRejectsLoops(t *testing.T) {
	for _, entry := range []string{"LoopEarlyReturn", "LoopMutatedBound", "LoopAddressedBound", "LoopLEQAtMaximum", "LoopGotoBypassesPost"} {
		t.Run(entry, func(t *testing.T) {
			spec, err := testCompileFile("testdata/control.go", entry, ebpf.TracePoint)
			if err == nil || spec != nil || !strings.Contains(err.Error(), "cannot prove loop termination") {
				t.Fatalf("CompileFile() = (%v, %v), want loop proof error", spec, err)
			}
		})
	}
}

func TestCompileXDPBoundedLoopControlFlow(t *testing.T) {
	program, err := compileTestProgram(t, "testdata/control.go", "LoopControl", ebpf.XDP)
	if err != nil {
		t.Fatalf("CompileFile() error = %v", err)
	}
	if program == nil || len(program.Instructions) == 0 {
		t.Fatalf("CompileFile() = %#v, want nonempty program", program)
	}
	swap, err := compileTestProgram(t, "testdata/control.go", "LoopCarriedSwap", ebpf.XDP)
	if err != nil {
		t.Fatalf("CompileFile(LoopCarriedSwap) error = %v", err)
	}
	var savedPhiCycle bool
	for _, instruction := range swap.Instructions {
		if instruction.OpCode == asm.LoadMemOp(asm.DWord) && instruction.Dst == asm.R5 && instruction.Src == asm.R10 {
			savedPhiCycle = true
			break
		}
	}
	if !savedPhiCycle {
		t.Fatal("loop swap did not exercise a parallel Phi-copy cycle")
	}

	for _, test := range []struct {
		file  string
		entry string
	}{
		{file: "testdata/control.go", entry: "LabeledLoop"},
		{file: "testdata/control.go", entry: "LabeledContinue"},
		{file: "testdata/control.go", entry: "FallthroughSwitch"},
		{file: "testdata/control.go", entry: "NestedLoops"},
		{file: "testdata/control.go", entry: "DynamicBoundedLoop"},
		{file: "testdata/control.go", entry: "DynamicForLoopBoundCompileOnly"},
		{file: "testdata/control.go", entry: "SignedNonzeroStartLoop"},
		{file: "testdata/control.go", entry: "DynamicIntegerRange"},
	} {
		labeled, err := compileTestProgram(t, test.file, test.entry, ebpf.XDP)
		if err != nil || labeled == nil || len(labeled.Instructions) == 0 {
			t.Fatalf("CompileFile(%s) = (%v, %v), want compiled control flow", test.entry, labeled, err)
		}
	}
}

func TestFormatError(t *testing.T) {
	err := FormatError("program %q has %d instructions", "probe", 42)
	var diagnostic *diagnosticError
	if !errors.As(err, &diagnostic) {
		t.Fatalf("FormatError() returns %T, want *diagnosticError", err)
	}
	if want := `program "probe" has 42 instructions`; err.Error() != want {
		t.Errorf("FormatError() = %q, want %q", err, want)
	}
	if cause := errors.Unwrap(err); cause != nil {
		t.Errorf("errors.Unwrap(FormatError()) = %v, want nil", cause)
	}
}

func TestDiagnosticWrapping(t *testing.T) {
	fset := token.NewFileSet()
	file := fset.AddFile("probe.go", -1, 16)
	file.AddLine(6)
	pos := file.Pos(8)
	cause := &fs.PathError{Op: "open", Path: "missing.go", Err: fs.ErrNotExist}
	const (
		location = "probe.go:2:3"
		message  = "ruraq: open missing.go: file does not exist"
		suffix   = " (cannot be proven safe)"
	)
	tests := []struct {
		name     string
		err      error
		want     string
		position string
	}{
		{
			name: "operation",
			err:  WrapError("ruraq", cause),
			want: message,
		},
		{
			name:     "source with position",
			err:      wrapSourceError(fset, pos, cause),
			want:     location + ": " + message,
			position: location,
		},
		{
			name: "source without position",
			err:  wrapSourceError(fset, token.NoPos, cause),
			want: message,
		},
		{
			name:     "semantic with position",
			err:      wrapSemanticError(fset, pos, rejectProof, cause),
			want:     location + ": " + message + suffix,
			position: location,
		},
		{
			name: "semantic without position",
			err:  wrapSemanticError(fset, token.NoPos, rejectProof, cause),
			want: message + suffix,
		},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			if test.err == nil {
				t.Fatalf("wrapped error is nil, want %q", test.want)
			}
			if got := test.err.Error(); got != test.want {
				t.Errorf("diagnostic = %q, want %q", got, test.want)
			}
			var diagnostic *diagnosticError
			if !errors.As(test.err, &diagnostic) {
				t.Fatalf("diagnostic = %T, want *diagnosticError", test.err)
			}
			var position string
			if diagnostic.Position.IsValid() || diagnostic.Position.Filename != "" {
				position = diagnostic.Position.String()
			}
			if position != test.position || diagnostic.Operation != "ruraq" {
				t.Errorf("position and operation = (%q, %q), want (%q, ruraq)", position, diagnostic.Operation, test.position)
			}
			if got := errors.Unwrap(test.err); got != cause { //nolint:errorlint // intentionally verifies direct unwrap identity
				t.Errorf("errors.Unwrap() = %v, want original cause %v", got, cause)
			}
			if !errors.Is(test.err, fs.ErrNotExist) {
				t.Errorf("errors.Is(%v, fs.ErrNotExist) = false, want true", test.err)
			}
			var pathErr *fs.PathError
			if !errors.As(test.err, &pathErr) || pathErr != cause {
				t.Errorf("unwrapped path error = %p, want original %p", pathErr, cause)
			}
		})
	}
}

func TestSemanticValidationRejectsRuntimeOperations(t *testing.T) {
	tests := []struct {
		entry string
		want  string
	}{
		{entry: "ReachableGoroutine", want: "asynchronous work requires an XDP or TC entry"},
		{entry: "ReachableChannelReceive", want: "channel receive may block unless a local buffered channel has proven queued data or closed state"},
		{entry: "ReachableSelect", want: "blocking select requires channel suspension"},
		{entry: "ReachablePanic", want: "panic requires Go panic and recovery semantics"},
		{entry: "ReachablePrint", want: "print supports at most three integer arguments"},
		{entry: "ReachablePrintln", want: "print supports only constant strings and integers"},
		{entry: "ReachableDynamicInterface", want: "dynamic interface operation requires Go runtime type semantics"},
	}
	for _, test := range tests {
		t.Run(test.entry, func(t *testing.T) {
			spec, err := testCompileFile("testdata/calls.go", test.entry, ebpf.TracePoint)
			if err == nil || spec != nil || !strings.Contains(err.Error(), test.want) {
				t.Fatalf("CompileFile() = (%v, %v), want error containing %q", spec, err, test.want)
			}
			if !strings.Contains(err.Error(), "calls.go:") {
				t.Fatalf("error %q does not identify a source position", err)
			}
		})
	}
}

func TestSemanticValidationIgnoresUnreachableRuntimeOperations(t *testing.T) {
	for _, entry := range []string{"ReachableEntryOnly", "SameNameAsIntrinsic", "ConstantDeadGoroutine", "ConstantComparisonDeadGoroutine"} {
		t.Run(entry, func(t *testing.T) {
			if _, err := testCompileFile("testdata/calls.go", entry, ebpf.TracePoint); err != nil {
				t.Fatalf("CompileFile() error = %v, want success", err)
			}
		})
	}
}

func TestSemanticValidationDiagnosticIsDeterministic(t *testing.T) {
	var first string
	for attempt := 0; attempt < 2; attempt++ {
		_, err := testCompileFile("testdata/calls.go", "ReachableDynamicInterface", ebpf.TracePoint)
		if err == nil {
			t.Fatal("CompileFile() error = nil, want unsupported-interface error")
		}
		if attempt == 0 {
			first = err.Error()
			continue
		}
		if got := err.Error(); got != first {
			t.Fatalf("second diagnostic = %q, want %q", got, first)
		}
	}
}

func TestNoGlobalLoggerOrPrintInInternal(t *testing.T) {
	t.Parallel()

	files, err := os.ReadDir(".")
	if err != nil {
		t.Fatal(err)
	}
	for _, file := range files {
		name := file.Name()
		if file.IsDir() || !strings.HasSuffix(name, ".go") || strings.HasSuffix(name, "_test.go") {
			continue
		}
		parsed, err := parser.ParseFile(token.NewFileSet(), name, nil, parser.ParseComments)
		if err != nil {
			t.Fatalf("parse %s: %v", name, err)
		}
		ast.Inspect(parsed, func(node ast.Node) bool {
			call, ok := node.(*ast.CallExpr)
			if !ok {
				return true
			}
			selector, ok := call.Fun.(*ast.SelectorExpr)
			if !ok {
				return true
			}
			pkg, ok := selector.X.(*ast.Ident)
			if !ok {
				return true
			}
			method := selector.Sel.Name
			banned := false
			switch pkg.Name {
			case "slog":
				switch method {
				case "Default", "Info", "Debug", "Warn", "Error":
					banned = true
				}
			case "log":
				banned = strings.HasPrefix(method, "Print") || strings.HasPrefix(method, "Fatal")
			case "fmt":
				banned = method == "Print" || method == "Printf" || method == "Println"
			}
			if banned {
				t.Errorf("%s uses package-level %s.%s; use an injected logger or return an error", filepath.Base(name), pkg.Name, method)
			}
			return true
		})
	}
}

func TestDiagnosticLogValuerAndHandlers(t *testing.T) {
	t.Parallel()

	diagnostic := &diagnosticError{
		Position:    token.Position{Filename: "filter.go", Line: 18, Column: 14},
		PackagePath: "example/filter",
		Phase:       PhaseAnalyze,
		Code:        "safety-unproven",
		Message:     "index is not bounded",
	}
	if got := DiagnosticCode(fmt.Errorf("wrapped: %w", diagnostic)); got != "safety-unproven" {
		t.Fatalf("DiagnosticCode() = %q, want safety-unproven", got)
	}
	fields := make(map[string]slog.Value)
	for _, attr := range diagnostic.LogValue().Group() {
		fields[attr.Key] = attr.Value
	}
	if fields["phase"].String() != string(PhaseAnalyze) || fields["code"].String() != "safety-unproven" || fields["package"].String() != "example/filter" || fields["pos"].String() != "filter.go:18:14" {
		t.Fatalf("diagnostic LogValue fields = %#v", fields)
	}

	var out bytes.Buffer
	logger := NewLogger(&out, slog.LevelDebug, false, PhaseAnalyze)
	logger.With(slog.String("phase", string(PhaseLower))).Debug("ignored")
	logger.With(slog.String("phase", string(PhaseAnalyze))).Debug("kept")
	if !strings.Contains(out.String(), "kept") || strings.Contains(out.String(), "ignored") {
		t.Fatalf("phase-filtered logger output = %q", out.String())
	}
	_ = context.Background()
	_ = time.Time{}
}

var floatArithmeticEntries = [...]string{
	"Float32Add",
	"Float32Subtract",
	"Float32Multiply",
	"Float32Divide",
	"Float64Add",
	"Float64Subtract",
	"Float64Multiply",
	"Float64Divide",
}

type floatArithmeticInput struct {
	name        string
	left, right uint64
}

var float32ArithmeticInputs = [...]floatArithmeticInput{
	{name: "positive zeros", left: 0, right: 0},
	{name: "negative zeros", left: 0x80000000, right: 0x80000000},
	{name: "opposite zeros", left: 0x80000000, right: 0},
	{name: "minimum subnormals", left: 1, right: 1},
	{name: "subnormal cancellation", left: 0x800002, right: 0x800001},
	{name: "normal and subnormal", left: 0x00800000, right: 1},
	{name: "finite and negative", left: 0x3fc00000, right: 0xc0000000},
	{name: "minimum subnormal times or divided by one half", left: 1, right: 0x3f000000},
	{name: "three subnormals times or divided by one half", left: 3, right: 0x3f000000},
	{name: "minimum normal times or divided by one half", left: 0x00800000, right: 0x3f000000},
	{name: "finite and zero", left: 0x3f800000, right: 0},
	{name: "zero and zero", left: 0, right: 0},
	{name: "infinity and zero", left: 0x7f800000, right: 0},
	{name: "zero and infinity", left: 0, right: 0x7f800000},
	{name: "round tie even", left: 0x3f800000, right: 0x33800000},
	{name: "round tie odd", left: 0x3f800001, right: 0x33800000},
	{name: "negative cancellation", left: 0xbf800000, right: 0x3f800000},
	{name: "large exponent gap", left: 0x7e800000, right: 1},
	{name: "overflow", left: 0x7f7fffff, right: 0x7f7fffff},
	{name: "finite overflow boundary", left: 0x7f7fffff, right: 0x40000000},
	{name: "same infinities", left: 0x7f800000, right: 0x7f800000},
	{name: "opposite infinities", left: 0x7f800000, right: 0xff800000},
	{name: "quiet NaN", left: 0x7fc12345, right: 0x3f800000},
	{name: "signaling NaN", left: 0x7f812345, right: 0x3f800000},
}

var float64ArithmeticInputs = [...]floatArithmeticInput{
	{name: "positive zeros", left: 0, right: 0},
	{name: "negative zeros", left: 0x8000000000000000, right: 0x8000000000000000},
	{name: "opposite zeros", left: 0x8000000000000000, right: 0},
	{name: "minimum subnormals", left: 1, right: 1},
	{name: "subnormal cancellation", left: 0x000fffffffffffff, right: 0x000ffffffffffffe},
	{name: "normal and subnormal", left: 0x0010000000000000, right: 1},
	{name: "finite and negative", left: 0x3ff8000000000000, right: 0xc000000000000000},
	{name: "minimum subnormal times or divided by one half", left: 1, right: 0x3fe0000000000000},
	{name: "three subnormals times or divided by one half", left: 3, right: 0x3fe0000000000000},
	{name: "minimum normal times or divided by one half", left: 0x0010000000000000, right: 0x3fe0000000000000},
	{name: "finite and zero", left: 0x3ff0000000000000, right: 0},
	{name: "zero and zero", left: 0, right: 0},
	{name: "infinity and zero", left: 0x7ff0000000000000, right: 0},
	{name: "zero and infinity", left: 0, right: 0x7ff0000000000000},
	{name: "round tie even", left: 0x3ff0000000000000, right: 0x3ca0000000000000},
	{name: "round tie odd", left: 0x3ff0000000000001, right: 0x3ca0000000000000},
	{name: "negative cancellation", left: 0xbff0000000000000, right: 0x3ff0000000000000},
	{name: "large exponent gap", left: 0x7fd0000000000000, right: 1},
	{name: "float32-derived exponent extremes", left: 0x47efffffe0000000, right: 0x36a0000000000000},
	{name: "overflow", left: 0x7fefffffffffffff, right: 0x7fefffffffffffff},
	{name: "finite overflow boundary", left: 0x7fefffffffffffff, right: 0x4000000000000000},
	{name: "same infinities", left: 0x7ff0000000000000, right: 0x7ff0000000000000},
	{name: "opposite infinities", left: 0x7ff0000000000000, right: 0xfff0000000000000},
	{name: "quiet NaN", left: 0x7ff8123456789abc, right: 0x3ff0000000000000},
	{name: "signaling NaN", left: 0x7ff0123456789abc, right: 0x3ff0000000000000},
}

func TestCompileFloatArithmeticBTFELFRoundTrip(t *testing.T) {
	for _, entry := range floatArithmeticEntries {
		entry := entry
		t.Run(entry, func(t *testing.T) {
			object, err := testCompileObject("testdata/numeric.go", entry, ebpf.XDP,
				&Options{License: "GPL", EnableBTF: true})
			if err != nil {
				t.Fatalf("compile %s BTF object: %v", entry, err)
			}
			collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
			if err != nil {
				t.Fatalf("parse %s BTF object: %v", entry, err)
			}
			program := collection.Programs[entry]
			if program == nil || len(program.Instructions) == 0 {
				t.Fatalf("BTF object has no executable %s program", entry)
			}
			hasFunction, hasPrototype := false, false
			for btfType, err := range collection.Types.All() {
				if err != nil {
					t.Fatalf("iterate %s BTF types: %v", entry, err)
				}
				switch btfType.(type) {
				case *btf.Func:
					hasFunction = true
				case *btf.FuncProto:
					hasPrototype = true
				}
			}
			if !hasFunction || !hasPrototype {
				t.Fatalf("BTF object for %s has function=%t prototype=%t, want both", entry, hasFunction, hasPrototype)
			}
		})
	}
}

func TestFloatArithmeticExpectedValuesMatchGo(t *testing.T) {
	for _, test := range float32ArithmeticInputs {
		left, right := math.Float32frombits(uint32(test.left)), math.Float32frombits(uint32(test.right))
		checkFloat32Result(t, "add", uint32(test.left), uint32(test.right), bpf.SoftFloatAdd32(uint32(test.left), uint32(test.right)), math.Float32bits(left+right))
		checkFloat32Result(t, "subtract", uint32(test.left), uint32(test.right), bpf.SoftFloatSub32(uint32(test.left), uint32(test.right)), math.Float32bits(left-right))
		checkFloat32Result(t, "multiply", uint32(test.left), uint32(test.right), bpf.SoftFloatMul32(uint32(test.left), uint32(test.right)), math.Float32bits(left*right))
		checkFloat32Result(t, "divide", uint32(test.left), uint32(test.right), bpf.SoftFloatDiv32(uint32(test.left), uint32(test.right)), math.Float32bits(left/right))
	}
	for _, test := range float64ArithmeticInputs {
		left, right := math.Float64frombits(test.left), math.Float64frombits(test.right)
		checkFloat64Result(t, "add", test.left, test.right, bpf.SoftFloatAdd64(test.left, test.right), math.Float64bits(left+right))
		checkFloat64Result(t, "subtract", test.left, test.right, bpf.SoftFloatSub64(test.left, test.right), math.Float64bits(left-right))
		checkFloat64Result(t, "multiply", test.left, test.right, bpf.SoftFloatMul64(test.left, test.right), math.Float64bits(left*right))
		checkFloat64Result(t, "divide", test.left, test.right, bpf.SoftFloatDiv64(test.left, test.right), math.Float64bits(left/right))
	}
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

func externalFunctionForTest(t *testing.T, packagePath, name string) *ExternalFunc {
	t.Helper()
	pkg, err := importer.Default().Import(packagePath)
	if err != nil {
		t.Fatalf("import %s: %v", packagePath, err)
	}
	object, ok := pkg.Scope().Lookup(name).(*types.Func)
	if !ok {
		t.Fatalf("%s.%s is not a function", packagePath, name)
	}
	signature, ok := object.Type().(*types.Signature)
	if !ok {
		t.Fatalf("%s.%s has no signature", packagePath, name)
	}
	return &ExternalFunc{PkgPath: packagePath, Name: name, Signature: signature, Object: object}
}

func externalMethodForTest(t *testing.T, packagePath, typeName, methodName string) *ExternalFunc {
	t.Helper()
	pkg, err := importer.Default().Import(packagePath)
	if err != nil {
		t.Fatalf("import %s: %v", packagePath, err)
	}
	typeNameObject, ok := pkg.Scope().Lookup(typeName).(*types.TypeName)
	if !ok {
		t.Fatalf("%s.%s is not a type", packagePath, typeName)
	}
	selection := types.NewMethodSet(typeNameObject.Type()).Lookup(pkg, methodName)
	if selection == nil {
		t.Fatalf("%s.%s has no method %s", packagePath, typeName, methodName)
	}
	object, ok := selection.Obj().(*types.Func)
	if !ok {
		t.Fatalf("%s.%s.%s is not a function", packagePath, typeName, methodName)
	}
	signature, ok := object.Type().(*types.Signature)
	if !ok {
		t.Fatalf("%s.%s.%s has no signature", packagePath, typeName, methodName)
	}
	return &ExternalFunc{PkgPath: packagePath, Name: methodName, Signature: signature, Object: object}
}

func TestStandardLibraryResolversUseExternalFunction(t *testing.T) {
	randFn := externalFunctionForTest(t, "math/rand/v2", "IntN")
	if res := resolveCallTarget(randFn, "ruraq.dev", false); res.Contract != exactContractMathRandV2 {
		t.Fatalf("resolveCallTarget(math/rand/v2.IntN) = %+v, want exactContractMathRandV2", res)
	}
	// Pure Go stdlib functions (math/bits, strings, encoding/binary) MUST
	// resolve as ordinary Go bodies rather than compiler contracts.
	bitsFn := externalFunctionForTest(t, "math/bits", "LeadingZeros32")
	if res := resolveCallTarget(bitsFn, "ruraq.dev", true); res.Contract != exactContractNone || res.Kind != callResolveOrdinaryBody {
		t.Fatalf("resolveCallTarget(math/bits.LeadingZeros32) = %+v, want ordinary body", res)
	}
	strFn := externalFunctionForTest(t, "strings", "HasPrefix")
	if res := resolveCallTarget(strFn, "ruraq.dev", true); res.Contract != exactContractNone || res.Kind != callResolveOrdinaryBody {
		t.Fatalf("resolveCallTarget(strings.HasPrefix) = %+v, want ordinary body", res)
	}
}

func TestStandardLibraryResolverIRCoverage(t *testing.T) {
	tests := []struct {
		name     string
		function *ExternalFunc
		resolve  func(*ExternalFunc) bool
	}{
		{
			name:     "random bounded call",
			function: externalFunctionForTest(t, "math/rand/v2", "IntN"),
			resolve: func(function *ExternalFunc) bool {
				name, bounded, signed, ok := bpf.ResolveMathRandV2DetailsIR(function)
				return ok && name == "IntN" && bounded && signed
			},
		},
		{
			name:     "time constructor",
			function: externalFunctionForTest(t, "time", "Now"),
			resolve: func(function *ExternalFunc) bool {
				operation, ok := bpf.ResolveTimeStdlibOperationCodeIR(function)
				return ok && operation == check.TimeStdlibNow
			},
		},
		{
			name:     "time method",
			function: externalMethodForTest(t, "time", "Time", "Sub"),
			resolve: func(function *ExternalFunc) bool {
				operation, ok := bpf.ResolveTimeStdlibOperationCodeIR(function)
				return ok && operation == check.TimeStdlibSub
			},
		},
		{
			name:     "netip constructor",
			function: externalFunctionForTest(t, "net/netip", "MustParsePrefix"),
			resolve: func(function *ExternalFunc) bool {
				operation, ok := bpf.ResolveNetipOperationCodeIR(function)
				return ok && operation == check.NetipOpParse
			},
		},
		{
			name:     "slog call",
			function: externalFunctionForTest(t, "log/slog", "LogAttrs"),
			resolve:  bpf.ResolveSlogLogAttrsIR,
		},
		{
			name:     "slog constructor",
			function: externalFunctionForTest(t, "log/slog", "Group"),
			resolve:  isSlogAttrConstructorIR,
		},
		{
			name:     "fnv constructor",
			function: externalFunctionForTest(t, "hash/fnv", "New64a"),
			resolve: func(function *ExternalFunc) bool {
				return fnvWidthIR(function) == 64
			},
		},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			if !test.resolve(test.function) {
				t.Fatalf("resolver rejected %s.%s", test.function.PkgPath, test.function.Name)
			}
		})
	}
}

func TestSlogIRConstantPlanning(t *testing.T) {
	function := &FunctionIR{Values: []*ValueIR{nil}}
	messageID := function.NewConst(constant.MakeString("packet dropped"), types.Typ[types.String])
	levelID := function.NewConst(constant.MakeInt64(4), types.Typ[types.Int])
	convertedLevelID := ValueID(len(function.Values))
	convertedLevel := &ValueIR{
		ID: convertedLevelID, Kind: ValInstr, Type: types.Typ[types.Int32], Function: function,
	}
	convertedLevel.Def = &InstructionIR{Operation: IROpConvert, Args: []ValueID{levelID}}
	function.Values = append(function.Values, convertedLevel)
	if message, ok := slogConstantStringIR(function.Value(messageID)); !ok || message != "packet dropped" {
		t.Fatalf("slogConstantStringIR() = (%q, %v), want constant message", message, ok)
	}
	if level, ok := slogConstantIntIR(function.Value(convertedLevelID)); !ok || level != 4 {
		t.Fatalf("slogConstantIntIR() = (%d, %v), want 4", level, ok)
	}
	if _, ok := slogConstantStringIR(function.Value(levelID)); ok {
		t.Fatal("slogConstantStringIR accepted a non-string constant")
	}
}

func TestNetipIRConstantPlanning(t *testing.T) {
	module := buildIRFixtureFrom(t, "testdata/stdlib.go", "StdlibPrefixValid")
	for _, function := range module.Functions {
		for _, block := range function.Blocks {
			for _, instruction := range block.Instructions {
				if instruction.Operation != IROpCall || instruction.Call == nil {
					continue
				}
				operation, supported := bpf.ResolveNetipOperationCodeIR(instruction.Call.ExternalFunction())
				if !supported || operation != check.NetipOpParse || instruction.Call.ExternalFunction().Name != "MustParsePrefix" {
					continue
				}
				value, err := parseNetipConstantIR(instruction)
				if err != nil {
					t.Fatalf("parseNetipConstantIR(): %v", err)
				}
				prefix, ok := value.(netip.Prefix)
				if !ok || prefix.String() != "2001:db8::/32" {
					t.Fatalf("parsed prefix = %#v, want 2001:db8::/32", value)
				}
				return
			}
		}
	}
	t.Fatal("fixture has no netip.MustParsePrefix call in module IR")
}

func TestSlogPlanningUsesInstructionIR(t *testing.T) {
	for _, test := range []struct {
		entry      string
		wantFields []string
	}{
		{entry: "StdlibSlogScalar", wantFields: []string{"length", "cpu"}},
		{entry: "StdlibSlogGroup", wantFields: []string{"length"}},
		{entry: "StdlibSlogLogAttrs", wantFields: []string{"length"}},
	} {
		t.Run(test.entry, func(t *testing.T) {
			module := buildIRFixtureFrom(t, "testdata/stdlib.go", test.entry)
			var function *FunctionIR
			var call *InstructionIR
			for _, candidate := range module.Functions {
				for _, block := range candidate.Blocks {
					for _, instruction := range block.Instructions {
						if instruction.Operation != IROpCall || instruction.Call == nil {
							continue
						}
						if _, supported := bpf.ResolveSlogOperationIR(instruction.Call.ExternalFunction()); supported {
							function, call = candidate, instruction
							break
						}
					}
					if call != nil {
						break
					}
				}
				if call != nil {
					break
				}
			}
			if call == nil {
				t.Fatal("fixture has no structured logging call in module IR")
			}
			operation, _ := bpf.ResolveSlogOperationIR(call.Call.ExternalFunction())
			analysis := &functionAnalysis{IrFunction: function, PackagePath: module.SourcePackagePath}
			site, fieldRefs, err := bpf.PlanSlogCallSiteIR(call, operation, analysis)
			if err != nil {
				t.Fatalf("planSlogCallIR(): %v", err)
			}
			if len(site.Fields) != len(test.wantFields) {
				t.Fatalf("planned fields = %+v; want keys %v", site.Fields, test.wantFields)
			}
			for index, key := range test.wantFields {
				if site.Fields[index].Key != key {
					t.Errorf("field %d key = %q, want %q", index, site.Fields[index].Key, key)
				}
				if fieldRefs[index].ValueID == NoValue || fieldRefs[index].Function != function {
					t.Errorf("field %q does not retain a function-local ValueID", key)
				}
			}
		})
	}
}

func TestCompileStdlibSlogBinaryRecord(t *testing.T) {
	object, err := testCompileObject("testdata/stdlib.go", "StdlibSlogScalar", ebpf.XDP, &Options{License: "GPL"})
	if err != nil {
		t.Fatalf("compile slog object: %v", err)
	}
	sites, err := ParseSlogSites(object)
	if err != nil {
		t.Fatalf("parse slog note: %v", err)
	}
	if len(sites) != 1 {
		t.Fatalf("slog sites = %#v, want one static site", sites)
	}
	site := sites[0]
	if site.Message != "packet dropped" || site.RecordSize <= 16 || len(site.Fields) != 2 {
		t.Fatalf("slog schema = %+v, want message and two fields", site)
	}
	if site.Fields[0].Key != "length" || site.Fields[1].Key != "cpu" {
		t.Fatalf("slog field schema = %+v, want length and cpu", site.Fields)
	}
	spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("read slog object: %v", err)
	}
	if ring := spec.Maps[".ruraq.slog"]; ring == nil || ring.Type != ebpf.RingBuf || ring.MaxEntries != 256<<10 {
		t.Fatalf("slog ring map = %+v, want 256 KiB ring buffer", ring)
	}
	if _, exists := spec.Maps[".rodata"]; exists {
		t.Fatalf("slog call-site strings leaked into a BPF string-data map")
	}
	for _, name := range []string{".rodata.slog", ".bss"} {
		if spec.Maps[name] == nil {
			t.Errorf("missing synthesized global data map %q", name)
		}
	}
	program := spec.Programs["StdlibSlogScalar"]
	if program == nil {
		t.Fatalf("slog program is missing")
	}
	wantHelpers := map[asm.BuiltinFunc]bool{
		asm.FnRingbufReserve:    false,
		asm.FnRingbufSubmit:     false,
		asm.FnKtimeGetNs:        false,
		asm.FnGetSmpProcessorId: false,
	}
	for _, instruction := range program.Instructions {
		if instruction.IsBuiltinCall() {
			if _, ok := wantHelpers[asm.BuiltinFunc(instruction.Constant)]; ok {
				wantHelpers[asm.BuiltinFunc(instruction.Constant)] = true
			}
		}
	}
	for helper := range wantHelpers {
		if !wantHelpers[helper] {
			t.Errorf("generated slog program does not call %s; instructions:\n%v", helper, program.Instructions)
		}
	}
}

func TestCompileStdlibSlogGroupsAndLogAttrs(t *testing.T) {
	for _, entry := range []string{"StdlibSlogGroup", "StdlibSlogLogAttrs", "StdlibSlogBackground"} {
		t.Run(entry, func(t *testing.T) {
			object, err := testCompileObject("testdata/stdlib.go", entry, ebpf.XDP, &Options{License: "GPL"})
			if err != nil {
				t.Fatalf("compile slog object: %v", err)
			}
			sites, err := ParseSlogSites(object)
			if err != nil || len(sites) != 1 {
				t.Fatalf("slog sites = %#v, error %v", sites, err)
			}
			fields := sites[0].Fields
			if len(fields) != 1 || fields[0].Key != "length" {
				t.Fatalf("slog fields = %+v, want one length field", fields)
			}
			if entry == "StdlibSlogGroup" && (len(fields[0].GroupPath) != 1 || fields[0].GroupPath[0] != "network") {
				t.Fatalf("group path = %v, want [network]", fields[0].GroupPath)
			}
			if (entry == "StdlibSlogLogAttrs" || entry == "StdlibSlogBackground") && sites[0].Level != 0 {
				t.Fatalf("LogAttrs level = %d, want Info (0)", sites[0].Level)
			}
		})
	}
}

func TestCompileStdlibSlogAttributeKinds(t *testing.T) {
	object, err := testCompileObject("testdata/stdlib.go", "StdlibSlogAllAttributeKinds", ebpf.TracePoint, &Options{License: "GPL"})
	if err != nil {
		t.Fatalf("compile slog attribute kinds: %v", err)
	}
	sites, err := ParseSlogSites(object)
	if err != nil || len(sites) != 1 {
		t.Fatalf("slog sites = %#v, error %v", sites, err)
	}
	want := []string{"bool", "int64", "int64", "uint64", "string", "duration", "comm"}
	fields := sites[0].Fields
	if len(fields) != len(want) {
		t.Fatalf("slog fields = %+v, want kinds %v", fields, want)
	}
	for i, kind := range want {
		if fields[i].Kind != kind {
			t.Errorf("slog field %q kind = %q, want %q", fields[i].Key, fields[i].Kind, kind)
		}
	}
}

func TestCompileStdlibWithoutSlogHasNoLoggingResources(t *testing.T) {
	object, err := testCompileObject("testdata/stdlib.go", "StdlibBitsLeadingZeros32", ebpf.XDP, &Options{License: "GPL"})
	if err != nil {
		t.Fatalf("compile non-slog object: %v", err)
	}
	sites, err := ParseSlogSites(object)
	if err != nil {
		t.Fatalf("parse slog sites: %v", err)
	}
	if len(sites) != 0 {
		t.Fatalf("non-slog object has slog schemas: %+v", sites)
	}
	elfFile, err := elf.NewFile(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("parse non-slog ELF: %v", err)
	}
	defer func() { _ = elfFile.Close() }()
	for _, sec := range elfFile.Sections {
		if sec.Type == elf.SHT_NOTE {
			t.Errorf("non-slog object unexpectedly contains SHT_NOTE section %q", sec.Name)
		}
	}
	spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("read non-slog object: %v", err)
	}
	for _, name := range []string{".ruraq.slog", ".rodata.slog", ".bss"} {
		if _, exists := spec.Maps[name]; exists && name != ".bss" {
			t.Errorf("non-slog object unexpectedly has map %q", name)
		}
	}
	for _, name := range []string{"ruraq_slog_level", "ruraq_slog_dropped"} {
		if spec.Variables[name] != nil {
			t.Errorf("non-slog object unexpectedly has variable %q", name)
		}
	}
}

func TestCompileStdlibSlogRejectsUnsupportedContracts(t *testing.T) {
	tests := []struct {
		entry string
		kind  ebpf.ProgramType
		want  string
	}{
		{"StdlibSlogDynamicMessage", ebpf.TracePoint, "message must be a compile-time string constant"},
		{"StdlibSlogDynamicKey", ebpf.TracePoint, "attribute keys must be compile-time string constants"},
		{"StdlibSlogUnbalanced", ebpf.XDP, "key-value arguments must be balanced"},
		{"StdlibSlogBadContext", ebpf.XDP, "context must be nil or context.Background()"},
		{"StdlibSlogBadLevel", ebpf.XDP, "level must be a compile-time int32 constant"},
		{"StdlibSlogBadValue", ebpf.XDP, "unsupported type"},
		{"StdlibSlogBadLogger", ebpf.XDP, "panic requires Go panic and recovery semantics"},
		{"StdlibSlogBadSetDefault", ebpf.XDP, "log/slog.SetDefault mutates process-wide runtime state; use a local logger from slog.New"},
		{"StdlibSlogUnsuppressedTime", ebpf.XDP, "time.Time formatting requires userspace timezone tables; omit slog.TimeKey via slog.HandlerOptions.ReplaceAttr or pass zero time.Time{} in slog.NewRecord"},
		{"StdlibSlogAnyUnsupportedStruct", ebpf.XDP, "encoding/json serialization requires Go runtime reflection"},
		{"StdlibSlogUnboundedString", ebpf.XDP, "cannot be proven safe"},
		{"StdlibSlogBadFormattedPrint", ebpf.XDP, "fmt.Printf requires Go runtime semantics"},
		{"StdlibSlogOversized", ebpf.XDP, "maximum is 4096 bytes"},
		{"StdlibSlogUnderSpinLock", ebpf.XDP, "calls are not allowed while a BPF spin lock is held"},
	}
	for _, test := range tests {
		t.Run(test.entry, func(t *testing.T) {
			_, err := testCompileObject("testdata/stdlib.go", test.entry, test.kind, &Options{License: "GPL"})
			if err == nil || !strings.Contains(err.Error(), test.want) {
				t.Fatalf("compile error = %v, want substring %q", err, test.want)
			}
		})
	}
}

func TestCompileKsockSlogExport(t *testing.T) {
	btfPath := WriteSyntheticKsockBTF(t)
	for _, entry := range []string{"KsockSlogJSONExport", "KsockSlogTextExport"} {
		t.Run(entry, func(t *testing.T) {
			obj, err := testCompileObject("testdata/ksock.go", entry, ebpf.Syscall, &Options{
				License:    "GPL",
				EnableBTF:  true,
				EnableCORE: true,
				KernelBTF:  btfPath,
			})
			if err != nil {
				t.Fatalf("CompileObject(ksock.go, %s): %v", entry, err)
			}
			if len(obj) == 0 {
				t.Fatalf("CompileObject(ksock.go, %s) returned empty ELF", entry)
			}
		})
	}
}

func TestCompileStdlibBinaryEndianAccess(t *testing.T) {
	for _, entry := range []string{"StdlibBinaryRead", "StdlibBinaryWrite"} {
		t.Run(entry, func(t *testing.T) {
			collection, err := testCompileCollection("testdata/stdlib.go", entry, ebpf.XDP)
			if err != nil {
				t.Fatalf("compile %s: %v", entry, err)
			}
			program := collection.Programs[entry]
			if program == nil || len(program.Instructions) == 0 {
				t.Fatalf("compiled program = %#v, want nonempty XDP program", program)
			}
		})
	}
}

func TestStdlibBinaryEndianHostReferences(t *testing.T) {
	input := []byte{0xa5, 0x12, 0x34, 0x56, 0x78, 0x9a, 0xbc, 0xde, 0xf0}
	tests := []struct {
		name  string
		order binary.ByteOrder
		width int
		want  uint64
	}{
		{name: "little-endian uint16 read", order: binary.LittleEndian, width: 2, want: 0x3412},
		{name: "big-endian uint16 read", order: binary.BigEndian, width: 2, want: 0x1234},
		{name: "little-endian uint32 read", order: binary.LittleEndian, width: 4, want: 0x78563412},
		{name: "big-endian uint32 read", order: binary.BigEndian, width: 4, want: 0x12345678},
		{name: "little-endian uint64 read", order: binary.LittleEndian, width: 8, want: 0xf0debc9a78563412},
		{name: "big-endian uint64 read", order: binary.BigEndian, width: 8, want: 0x123456789abcdef0},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			var got uint64
			switch test.width {
			case 2:
				got = uint64(test.order.Uint16(input[1:]))
			case 4:
				got = uint64(test.order.Uint32(input[1:]))
			case 8:
				got = test.order.Uint64(input[1:])
			}
			if got != test.want {
				t.Fatalf("host result = %#016x, want %#016x", got, test.want)
			}
		})
	}
	for _, test := range []struct {
		name  string
		order binary.ByteOrder
		width int
		want  uint64
	}{
		{name: "little-endian uint16 write", order: binary.LittleEndian, width: 2, want: 0xefcd000000000000},
		{name: "big-endian uint16 write", order: binary.BigEndian, width: 2, want: 0xcdef000000000000},
		{name: "little-endian uint32 write", order: binary.LittleEndian, width: 4, want: 0xefcdab8900000000},
		{name: "big-endian uint32 write", order: binary.BigEndian, width: 4, want: 0x89abcdef00000000},
		{name: "little-endian uint64 write", order: binary.LittleEndian, width: 8, want: 0xefcdab8967452301},
		{name: "big-endian uint64 write", order: binary.BigEndian, width: 8, want: 0x0123456789abcdef},
	} {
		t.Run(test.name, func(t *testing.T) {
			backing := [9]byte{}
			switch test.width {
			case 2:
				test.order.PutUint16(backing[1:], 0xcdef)
			case 4:
				test.order.PutUint32(backing[1:], 0x89abcdef)
			case 8:
				test.order.PutUint64(backing[1:], 0x0123456789abcdef)
			}
			got := uint64(backing[1])<<56 | uint64(backing[2])<<48 | uint64(backing[3])<<40 | uint64(backing[4])<<32 |
				uint64(backing[5])<<24 | uint64(backing[6])<<16 | uint64(backing[7])<<8 | uint64(backing[8])
			if got != test.want {
				t.Fatalf("host bytes encode as %#016x, want %#016x", got, test.want)
			}
		})
	}
}

func TestCompileStdlibBinaryRejectsUnsupportedAndUnprovedCases(t *testing.T) {
	if prog, err := compileTestProgram(t, "testdata/stdlib.go", "StdlibBinaryAppendOutsideSubset", ebpf.XDP); err != nil || prog == nil || len(prog.Instructions) == 0 {
		t.Fatalf("compile StdlibBinaryAppendOutsideSubset = (%v, %v), want compiled XDP program via provenance inlining", prog, err)
	}
	tests := []struct {
		entry string
		want  string
	}{
		{entry: "StdlibBinaryShortBufferRejected", want: "not proven within its backing"},
	}
	for _, test := range tests {
		t.Run(test.entry, func(t *testing.T) {
			_, err := compileTestProgram(t, "testdata/stdlib.go", test.entry, ebpf.XDP)
			if err == nil || !strings.Contains(err.Error(), test.want) {
				t.Fatalf("compile error = %v, want substring %q", err, test.want)
			}
		})
	}
}

func TestCompileStdlibByteSliceComparisons(t *testing.T) {
	for _, entry := range []string{
		"StdlibBytesEqual",
		"StdlibBytesCompare",
		"StdlibBytesNilEmpty",
	} {
		t.Run(entry, func(t *testing.T) {
			collection, err := testCompileCollection("testdata/stdlib.go", entry, ebpf.XDP)
			if err != nil {
				t.Fatalf("compile %s: %v", entry, err)
			}
			program := collection.Programs[entry]
			if program == nil || len(program.Instructions) == 0 {
				t.Fatalf("compiled program = %#v, want nonempty XDP program", program)
			}
		})
	}
}

func TestCompileStdlibBoundedStrings(t *testing.T) {
	for _, test := range []struct {
		entry string
		kind  ebpf.ProgramType
	}{
		{entry: "StdlibStringsBounded", kind: ebpf.XDP},
		{entry: "StdlibStringsComm", kind: ebpf.TracePoint},
		{entry: "StdlibStringsCutPrefix", kind: ebpf.XDP},
		{entry: "StdlibStringsCutSuffix", kind: ebpf.XDP},
	} {
		t.Run(test.entry, func(t *testing.T) {
			program, err := compileTestProgram(t, "testdata/stdlib.go", test.entry, test.kind)
			if err != nil {
				t.Fatalf("compile %s: %v", test.entry, err)
			}
			if program == nil || len(program.Instructions) == 0 {
				t.Fatalf("compiled program = %#v, want nonempty program", program)
			}
		})
	}
}

func TestStdlibByteSliceComparisonHostReferences(t *testing.T) {
	left := []byte{'a', 0, 0x7f, 0x80, 0xff}
	right := []byte{0, 0x7f, 0x80, 0xff}
	unequal := append([]byte(nil), right...)
	unequal[2]++
	var nilBytes []byte
	tests := []struct {
		name string
		got  int
		want int
	}{
		{name: "equal with NUL and high bytes", got: boolInt(bytes.Equal(left[1:], right)), want: 1},
		{name: "different interior byte", got: boolInt(bytes.Equal(left[1:], unequal)), want: 0},
		{name: "equal lengths", got: bytes.Compare(left[1:], right), want: 0},
		{name: "first differing byte less", got: bytes.Compare([]byte{0x7f, 0xff}, []byte{0x80, 0}), want: -1},
		{name: "first differing byte greater", got: bytes.Compare([]byte{0x80, 0}, []byte{0x7f, 0xff}), want: 1},
		{name: "left prefix", got: bytes.Compare([]byte{'a', 0}, []byte{'a', 0, 1}), want: -1},
		{name: "right prefix", got: bytes.Compare([]byte{'a', 0, 1}, []byte{'a', 0}), want: 1},
		{name: "nil equals empty", got: boolInt(bytes.Equal(nilBytes, []byte{})), want: 1},
		{name: "nil compares equal to empty", got: bytes.Compare(nilBytes, []byte{}), want: 0},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			if test.got != test.want {
				t.Fatalf("host result = %d, want literal %d", test.got, test.want)
			}
		})
	}
}

func TestCompileStdlibBytesRejectsOtherOperations(t *testing.T) {
	_, err := compileTestProgram(t, "testdata/stdlib.go", "StdlibBytesUppercaseOutsideSubset", ebpf.XDP)
	if err == nil {
		t.Fatalf("compile unsupported bytes operation succeeded, want error")
	}
}

func boolInt(value bool) int {
	if value {
		return 1
	}
	return 0
}

func TestCompileMathBitsComputationalSubset(t *testing.T) {
	for _, entry := range []string{
		"StdlibBitsLeadingZeros32",
		"StdlibBitsTrailingZeros64",
		"StdlibBitsLen16",
		"StdlibBitsOnesCount32",
		"StdlibBitsRotateLeft8",
		"StdlibBitsReverse16",
		"StdlibBitsReverseBytes32",
	} {
		t.Run(entry, func(t *testing.T) {
			collection, err := testCompileCollection("testdata/stdlib.go", entry, ebpf.XDP)
			if err != nil {
				t.Fatalf("compile %s: %v", entry, err)
			}
			program := collection.Programs[entry]
			if program == nil || len(program.Instructions) == 0 {
				t.Fatalf("compiled program = %#v, want nonempty XDP program", program)
			}
		})
	}
}

func TestMathBitsHostReferenceLiterals(t *testing.T) {
	tests := []struct {
		name string
		got  uint64
		want uint64
	}{
		{name: "leading zeros", got: uint64(bits.LeadingZeros32(0x00102000)), want: 11},
		{name: "leading zeros zero", got: uint64(bits.LeadingZeros32(0)), want: 32},
		{name: "leading zeros high bit", got: uint64(bits.LeadingZeros32(0x80000000)), want: 0},
		{name: "trailing zeros", got: uint64(bits.TrailingZeros64(0x00102000)), want: 13},
		{name: "trailing zeros zero", got: uint64(bits.TrailingZeros64(0)), want: 64},
		{name: "trailing zeros one", got: uint64(bits.TrailingZeros64(1)), want: 0},
		{name: "bit length", got: uint64(bits.Len16(0x0401)), want: 11},
		{name: "bit length zero", got: uint64(bits.Len16(0)), want: 0},
		{name: "bit length full", got: uint64(bits.Len16(0xffff)), want: 16},
		{name: "population count", got: uint64(bits.OnesCount32(0xf0f00f0f)), want: 16},
		{name: "population count zero", got: uint64(bits.OnesCount32(0)), want: 0},
		{name: "population count full", got: uint64(bits.OnesCount32(0xffffffff)), want: 32},
		{name: "rotate left negative", got: uint64(bits.RotateLeft8(0x96, -3)), want: 0xd2},
		{name: "rotate left positive", got: uint64(bits.RotateLeft8(0x96, 3)), want: 0xb4},
		{name: "rotate left width", got: uint64(bits.RotateLeft8(0x96, 8)), want: 0x96},
		{name: "rotate left wrapped", got: uint64(bits.RotateLeft8(0x96, 11)), want: 0xb4},
		{name: "reverse bits", got: uint64(bits.Reverse16(0x1234)), want: 0x2c48},
		{name: "reverse bits zero", got: uint64(bits.Reverse16(0)), want: 0},
		{name: "reverse bits one", got: uint64(bits.Reverse16(1)), want: 0x8000},
		{name: "reverse bytes", got: uint64(bits.ReverseBytes32(0x12345678)), want: 0x78563412},
		{name: "reverse bytes zero", got: uint64(bits.ReverseBytes32(0)), want: 0},
	}
	for _, test := range tests {
		if test.got != test.want {
			t.Errorf("%s = %#x, want %#x", test.name, test.got, test.want)
		}
	}
}

func TestCompileMathBitsAdd32ViaOrdinaryBody(t *testing.T) {
	program, err := compileTestProgram(t, "testdata/stdlib.go", "StdlibBitsAddOutsideSubset", ebpf.XDP)
	if err != nil {
		t.Fatalf("compile math/bits.Add32 via ordinary Go body: %v", err)
	}
	if program == nil || len(program.Instructions) == 0 {
		t.Fatal("expected non-empty compiled program for math/bits.Add32")
	}
}

func TestStdlibPrefix(t *testing.T) {
	for _, tc := range []struct {
		entry, want string
		kind        ebpf.ProgramType
	}{{"StdlibPrefixValid", "", ebpf.XDP}, {"StdlibPrefixInvalid", "ParsePrefix", ebpf.TracePoint}, {"StdlibPrefixDynamic", "constant string", ebpf.TracePoint}} {
		_, err := testCompileFile("testdata/stdlib.go", tc.entry, tc.kind)
		if err == nil && tc.want != "" || err != nil && (tc.want == "" || !strings.Contains(err.Error(), tc.want)) {
			t.Errorf("%s = %v, want %q", tc.entry, err, tc.want)
		}
	}
}

func TestStdlibBoundedSequences(t *testing.T) {
	for _, entry := range []string{"StdlibSequencesBytes", "StdlibSequencesSlices"} {
		if _, err := testCompileCollection("testdata/stdlib.go", entry, ebpf.XDP); err != nil {
			t.Errorf("%s: %v", entry, err)
		}
	}
}

func TestStdlibFNV(t *testing.T) {
	for _, tc := range []struct {
		entry string
		kind  ebpf.ProgramType
	}{{"StdlibFNVValid", ebpf.XDP}, {"StdlibFNVEscape", ebpf.TracePoint}, {"StdlibFNVReturn", ebpf.TracePoint}, {"StdlibFNVUnbounded", ebpf.XDP}} {
		_, err := testCompileCollection("testdata/stdlib.go", tc.entry, tc.kind)
		if (err == nil) != (tc.entry == "StdlibFNVValid") {
			t.Errorf("%s: %v", tc.entry, err)
		}
	}
}

func TestStdlibStringsRejectsUnboundedArguments(t *testing.T) {
	function := &FunctionIR{Values: []*ValueIR{nil}}
	prefixID := function.NewConst(constant.MakeString("prefix"), types.Typ[types.String])
	parameterID := ValueID(len(function.Values))
	function.Values = append(function.Values, &ValueIR{
		ID: parameterID, Kind: ValParam, Name: "dynamic", Type: types.Typ[types.String], Function: function,
	})
	block := &BlockIR{Function: function}
	function.Blocks = []*BlockIR{block}
	call := &InstructionIR{
		Operation: IROpCall,
		Type:      types.Typ[types.Bool],
		Block:     block,
		Call: &CallCommonIR{
			StaticExt: externalFunctionForTest(t, "strings", "HasPrefix"),
			Args:      []ValueID{prefixID, parameterID},
		},
	}
	block.Instructions = []*InstructionIR{call}
	err := validateStringSequenceCallIR(call, &functionAnalysis{IrFunction: function})
	if err == nil || !strings.Contains(err.Error(), "strings.HasPrefix argument 2 has no fixed, live string bound") {
		t.Fatalf("validateStringSequenceCallIR() = %v, want an unbounded-argument error", err)
	}
}

// ClassifyStdlibAuditError maps a structured compiler diagnostic to its closed
// (stdlib.outcome, stdlib.reason) pair without ad-hoc regexes.
func ClassifyStdlibAuditError(err error) (outcome, reason string) {
	if err == nil {
		return "compiled_only", ""
	}
	var diag *diagnosticError
	code, msg := "", err.Error()
	if errors.As(err, &diag) && diag != nil {
		code = diag.Code
		msg = diag.Message
	}
	lower := strings.ToLower(msg)
	switch code {
	case "runtime-semantics":
		switch {
		case strings.Contains(lower, "heap"):
			return "out_of_scope", "heap"
		case strings.Contains(lower, "reflect"):
			return "out_of_scope", "reflect"
		case strings.Contains(lower, "goroutine") || strings.Contains(lower, "channel") || strings.Contains(lower, "concurren"):
			return "out_of_scope", "concurrency"
		case strings.Contains(lower, "syscall"):
			return "out_of_scope", "syscall"
		default:
			return "out_of_scope", "runtime"
		}
	case "target-unsupported":
		switch {
		case strings.Contains(lower, "syscall"):
			return "out_of_scope", "syscall"
		case strings.Contains(lower, "assembly") || strings.Contains(lower, "bodyless") || strings.Contains(lower, "unavailable"):
			return "out_of_scope", "assembly"
		default:
			return "out_of_scope", "runtime"
		}
	case "safety-unproven":
		switch {
		case strings.Contains(lower, "pull iterators require go runtime"):
			return "out_of_scope", "runtime"
		case strings.Contains(lower, "syscall.") || strings.Contains(lower, "os.readlink") ||
			strings.Contains(lower, "os.executable") || strings.Contains(lower, "os.istimeout") ||
			strings.Contains(lower, "net.lookup") || strings.Contains(lower, "crypto/rand."):
			return "out_of_scope", "syscall"
		case strings.Contains(lower, "sync.doslow") || strings.Contains(lower, "runtime.") ||
			strings.Contains(lower, "testing.") || strings.Contains(lower, "mime.typebyextension"):
			return "out_of_scope", "runtime"
		case strings.Contains(lower, "loop"):
			return "compiler_gap", "loop_bound"
		case strings.Contains(lower, "bound") || strings.Contains(lower, "range") || strings.Contains(lower, "length"):
			return "compiler_gap", "bounds_proof"
		default:
			return "compiler_gap", "other"
		}
	case "compiler-unsupported":
		switch {
		case strings.Contains(lower, "pull iterators require go runtime"):
			return "out_of_scope", "runtime"
		case strings.Contains(lower, "simd"):
			return "out_of_scope", "assembly"
		case strings.Contains(lower, "source body") && strings.Contains(lower, "unavailable"):
			if strings.Contains(lower, "syscall") {
				return "out_of_scope", "syscall"
			}
			if strings.Contains(lower, "runtime") {
				return "out_of_scope", "runtime"
			}
			return "out_of_scope", "assembly"
		case strings.Contains(lower, "syscall.") || strings.Contains(lower, "os."):
			return "out_of_scope", "syscall"
		case strings.Contains(lower, "rodata") || strings.Contains(lower, "global") || strings.Contains(lower, "ordinary package variable"):
			return "compiler_gap", "rodata"
		case strings.Contains(lower, "generic") || strings.Contains(lower, "type param"):
			return "compiler_gap", "generics"
		case strings.Contains(lower, "layout") || strings.Contains(lower, "size") || strings.Contains(lower, "align") || strings.Contains(lower, "stack frame"):
			return "compiler_gap", "type_layout"
		case strings.Contains(lower, "statement"):
			return "compiler_gap", "unsupported_stmt"
		case strings.Contains(lower, "expression") || strings.Contains(lower, "conversion") || strings.Contains(lower, "operator") || strings.Contains(lower, "pointer"):
			return "compiler_gap", "unsupported_expr"
		default:
			return "compiler_gap", "other"
		}
	default:
		switch {
		case strings.Contains(lower, "source body") && strings.Contains(lower, "unavailable"):
			if strings.Contains(lower, "syscall") {
				return "out_of_scope", "syscall"
			}
			if strings.Contains(lower, "runtime") {
				return "out_of_scope", "runtime"
			}
			return "out_of_scope", "assembly"
		case strings.Contains(lower, "heap allocation"):
			return "out_of_scope", "heap"
		case strings.Contains(lower, "reflect"):
			return "out_of_scope", "reflect"
		case strings.Contains(lower, "os.openfile") || strings.Contains(lower, "os.getenv") ||
			strings.Contains(lower, "os.lstat") || strings.Contains(lower, "syscall.environ") ||
			strings.Contains(lower, "internal/syscall"):
			return "out_of_scope", "syscall"
		case strings.Contains(lower, "net.systemconf") || strings.Contains(lower, "crypto/rand.reader") ||
			strings.Contains(lower, "internal/poll"):
			return "out_of_scope", "runtime"
		case strings.Contains(lower, "resource plan abi"):
			return "compiler_gap", "type_layout"
		case strings.Contains(lower, "goroutine") || strings.Contains(lower, "channel"):
			return "out_of_scope", "concurrency"
		case strings.Contains(lower, "is not supported by the selected ebpf") || strings.Contains(lower, "requires a task context"):
			return "out_of_scope", "runtime"
		case strings.Contains(lower, "ordinary package variable") || strings.Contains(lower, "global storage") || strings.Contains(lower, "rodata"):
			return "compiler_gap", "rodata"
		case strings.Contains(lower, "cannot prove loop") || strings.Contains(lower, "loop bound") || strings.Contains(lower, "loop termination"):
			return "compiler_gap", "loop_bound"
		case strings.Contains(lower, "bound") || strings.Contains(lower, "range") || strings.Contains(lower, "length") || strings.Contains(lower, "slice"):
			return "compiler_gap", "bounds_proof"
		case strings.Contains(lower, "generic") || strings.Contains(lower, "type param"):
			return "compiler_gap", "generics"
		case strings.Contains(lower, "layout") || strings.Contains(lower, "size") || strings.Contains(lower, "align") || strings.Contains(lower, "stack frame"):
			return "compiler_gap", "type_layout"
		case strings.Contains(lower, "statement"):
			return "compiler_gap", "unsupported_stmt"
		case strings.Contains(lower, "expression") || strings.Contains(lower, "conversion") || strings.Contains(lower, "operator") || strings.Contains(lower, "pointer"):
			return "compiler_gap", "unsupported_expr"
		default:
			return "compiler_gap", "other"
		}
	}
}

func collectInterfaceTerms(iface *types.Interface, out *[]*types.Term) bool {
	if iface == nil || iface.NumMethods() > 0 {
		return false
	}
	for i := range iface.NumEmbeddeds() {
		emb := types.Unalias(iface.EmbeddedType(i))
		switch e := emb.(type) {
		case *types.Union:
			for j := range e.Len() {
				*out = append(*out, e.Term(j))
			}
		case *types.Interface:
			if !collectInterfaceTerms(e, out) {
				return false
			}
		default:
			*out = append(*out, types.NewTerm(false, e))
		}
	}
	return true
}

func resolveTypeParamArgs(sig *types.Signature) (map[*types.TypeParam]types.Type, []types.Type, bool) {
	tparams := sig.TypeParams()
	n := tparams.Len()
	if n == 0 {
		return nil, nil, true
	}
	resolved := make(map[*types.TypeParam]types.Type, n)
	for range n + 1 {
		progressed := false
		for i := range n {
			tp := tparams.At(i)
			if _, ok := resolved[tp]; ok {
				continue
			}
			iface, ok := tp.Constraint().Underlying().(*types.Interface)
			if !ok || iface.NumMethods() > 0 {
				return nil, nil, false
			}
			if iface.NumEmbeddeds() == 0 {
				resolved[tp] = types.Typ[types.Uint32]
				progressed = true
				continue
			}
			var terms []*types.Term
			if !collectInterfaceTerms(iface, &terms) || len(terms) == 0 {
				return nil, nil, false
			}
			var chosen types.Type
			waiting := false
			for _, term := range terms {
				tt := types.Unalias(term.Type())
				switch u := tt.(type) {
				case *types.Basic:
					if u.Info()&types.IsInteger != 0 {
						if u.Kind() == types.Uint32 {
							chosen = types.Typ[types.Uint32]
						} else if chosen == nil {
							chosen = u
						}
					} else if u.Info()&(types.IsFloat|types.IsComplex|types.IsString) != 0 && chosen == nil {
						chosen = u
					}
				case *types.Slice:
					elem := types.Unalias(u.Elem())
					if etp, isTP := elem.(*types.TypeParam); isTP {
						if concrete, ready := resolved[etp]; ready {
							if chosen == nil {
								chosen = types.NewSlice(concrete)
							}
						} else {
							waiting = true
						}
					} else if isEBpfCompatibleType(elem, resolved, 0) {
						if chosen == nil {
							chosen = types.NewSlice(elem)
						}
					}
				}
			}
			if chosen != nil {
				resolved[tp] = chosen
				progressed = true
			} else if !waiting {
				return nil, nil, false
			}
		}
		if len(resolved) == n {
			break
		}
		if !progressed {
			return nil, nil, false
		}
	}
	if len(resolved) != n {
		return nil, nil, false
	}
	ordered := make([]types.Type, n)
	for i := range n {
		ordered[i] = resolved[tparams.At(i)]
	}
	return resolved, ordered, true
}

func substituteTypeParam(typ types.Type, resolved map[*types.TypeParam]types.Type) types.Type {
	if typ == nil || len(resolved) == 0 {
		return typ
	}
	switch t := types.Unalias(typ).(type) {
	case *types.TypeParam:
		if concrete, ok := resolved[t]; ok {
			return concrete
		}
		return t
	case *types.Slice:
		return types.NewSlice(substituteTypeParam(t.Elem(), resolved))
	case *types.Array:
		return types.NewArray(substituteTypeParam(t.Elem(), resolved), t.Len())
	default:
		return typ
	}
}

func isContextInterfaceType(typ types.Type) bool {
	named, ok := types.Unalias(typ).(*types.Named)
	return ok && named.Obj() != nil && named.Obj().Pkg() != nil &&
		named.Obj().Pkg().Path() == "context" && named.Obj().Name() == "Context"
}

func isEBpfCompatibleType(typ types.Type, resolved map[*types.TypeParam]types.Type, depth int) bool {
	if typ == nil || depth > 4 {
		return false
	}
	typ = substituteTypeParam(typ, resolved)
	switch t := types.Unalias(typ).(type) {
	case *types.Basic:
		info := t.Info()
		return info&(types.IsBoolean|types.IsInteger|types.IsFloat|types.IsComplex|types.IsString) != 0
	case *types.Array:
		return isEBpfCompatibleType(t.Elem(), resolved, depth+1)
	case *types.Slice:
		return isEBpfCompatibleType(t.Elem(), resolved, depth+1)
	case *types.Struct:
		for i := range t.NumFields() {
			if !isEBpfCompatibleType(t.Field(i).Type(), resolved, depth+1) {
				return false
			}
		}
		return true
	case *types.Named:
		if t.Obj() != nil && t.Obj().Pkg() == nil && t.Obj().Name() == "error" {
			return true
		}
		return isEBpfCompatibleType(t.Underlying(), resolved, depth+1)
	default:
		return false
	}
}

func isEBpfCompatibleCallback(sig *types.Signature, resolved map[*types.TypeParam]types.Type) bool {
	if sig == nil || sig.Recv() != nil || sig.Variadic() {
		return false
	}
	if sig.Params().Len() == 0 && sig.Results().Len() == 0 {
		return true
	}
	if sig.Params().Len() == 0 && sig.Results().Len() == 1 {
		rt := substituteTypeParam(sig.Results().At(0).Type(), resolved)
		rb, ok := types.Unalias(rt.Underlying()).(*types.Basic)
		return ok && rb.Info()&(types.IsBoolean|types.IsInteger|types.IsFloat|types.IsString) != 0
	}
	if sig.Params().Len() < 1 || sig.Params().Len() > 2 || sig.Results().Len() != 1 {
		return false
	}
	for i := range sig.Params().Len() {
		pt := substituteTypeParam(sig.Params().At(i).Type(), resolved)
		b, ok := types.Unalias(pt.Underlying()).(*types.Basic)
		if !ok || b.Info()&(types.IsBoolean|types.IsInteger|types.IsFloat|types.IsString) == 0 {
			return false
		}
	}
	rt := substituteTypeParam(sig.Results().At(0).Type(), resolved)
	rb, ok := types.Unalias(rt.Underlying()).(*types.Basic)
	if !ok || rb.Info()&(types.IsBoolean|types.IsInteger|types.IsFloat) == 0 {
		return false
	}
	if rb.Info()&types.IsBoolean != 0 {
		return true
	}
	if rb.Kind() == types.Int && sig.Params().Len() == 2 {
		return types.Identical(
			substituteTypeParam(sig.Params().At(0).Type(), resolved),
			substituteTypeParam(sig.Params().At(1).Type(), resolved),
		)
	}
	if sig.Params().Len() == 1 {
		return types.Identical(rt, substituteTypeParam(sig.Params().At(0).Type(), resolved))
	}
	return false
}

func isEBpfCompatibleParamType(typ types.Type, resolved map[*types.TypeParam]types.Type) bool {
	if isEBpfCompatibleType(typ, resolved, 0) {
		return true
	}
	typ = substituteTypeParam(typ, resolved)
	if isContextInterfaceType(typ) {
		return true
	}
	switch t := types.Unalias(typ).(type) {
	case *types.Pointer:
		return isEBpfCompatibleType(t.Elem(), resolved, 1)
	case *types.Signature:
		return isEBpfCompatibleCallback(t, resolved)
	}
	return false
}

func isEBpfCompatibleResultType(typ types.Type, resolved map[*types.TypeParam]types.Type) bool {
	if isEBpfCompatibleType(typ, resolved, 0) {
		return true
	}
	typ = substituteTypeParam(typ, resolved)
	if named, ok := types.Unalias(typ).(*types.Named); ok && named.Obj() != nil && named.Obj().Exported() {
		if _, isStruct := named.Underlying().(*types.Struct); isStruct {
			return true
		}
	}
	return false
}

// ClassifyStdlibSignature reports whether a standard library function signature
// belongs to the eBPF-compatible scalar/slice/struct/pointer/callback subset.
func ClassifyStdlibSignature(sig *types.Signature) bool {
	return classifyStdlibSignature(sig, false)
}

// ClassifyStdlibFunc reports whether fn can be probed by the synthetic stdlib
// audit harness. Functions recognized as explicit compiler contracts may omit
// unsupported variadic arguments and discard opaque result types.
func ClassifyStdlibFunc(pkgPath string, fn *types.Func) bool {
	if fn == nil {
		return false
	}
	sig, ok := fn.Type().(*types.Signature)
	if !ok {
		return false
	}
	return classifyStdlibSignature(sig, isStdlibContractFunc(pkgPath, fn))
}

func classifyStdlibSignature(sig *types.Signature, allowOpaqueResults bool) bool {
	if sig == nil || sig.Recv() != nil {
		return false
	}
	resolved, _, ok := resolveTypeParamArgs(sig)
	if !ok {
		return false
	}
	for i := range sig.Params().Len() {
		pt := sig.Params().At(i).Type()
		if sig.Variadic() && i == sig.Params().Len()-1 {
			// A variadic parameter can always be omitted at the call site when
			// its element type is outside the scalar probe subset (for example
			// ...any or ...slog.Attr).
			continue
		}
		if !isEBpfCompatibleParamType(pt, resolved) {
			return false
		}
	}
	if !allowOpaqueResults {
		for i := range sig.Results().Len() {
			if !isEBpfCompatibleResultType(sig.Results().At(i).Type(), resolved) {
				return false
			}
		}
	}
	return true
}

// StdlibProbeOptions controls how BuildStdlibAuditProbeWithOptions synthesizes
// an entry hook and call arguments for a standard library function.
type StdlibProbeOptions struct {
	// ProgramType selects the entry hook signature. Supported values are
	// ebpf.XDP (default when unspecified), ebpf.TracePoint, and ebpf.Syscall.
	ProgramType ebpf.ProgramType
	// ConstArgs synthesizes compile-time constant literals for scalar and
	// string parameters instead of reading dynamic bytes from packet input.
	ConstArgs bool
	// ConstZeroInts uses 0 instead of 1 for constant integer arguments when
	// ConstArgs is set.
	ConstZeroInts bool
}

type probeASTBuilder struct {
	pkgPath       string
	resolved      map[*types.TypeParam]types.Type
	imports       map[string]string
	needBinary    bool
	hasPacket     bool
	constArgs     bool
	constZeroInts bool
	off           int
	varSeq        int
	globals       []ast.Decl
	stmts         []ast.Stmt
}

func (p *probeASTBuilder) importAlias(path string) string {
	if alias, ok := p.imports[path]; ok {
		return alias
	}
	alias := "dep" + strconv.Itoa(len(p.imports))
	p.imports[path] = alias
	return alias
}

func (p *probeASTBuilder) nextVar(prefix string) string {
	p.varSeq++
	return prefix + strconv.Itoa(p.varSeq)
}

func (p *probeASTBuilder) nextOff(size int) int {
	if p.off+size > 64 {
		p.off %= 56
	}
	o := p.off
	p.off = (p.off + size) % 56
	return o
}

func (p *probeASTBuilder) typeExpr(typ types.Type) (ast.Expr, bool) {
	typ = substituteTypeParam(typ, p.resolved)
	switch t := types.Unalias(typ).(type) {
	case *types.Basic:
		if t.Info()&(types.IsBoolean|types.IsInteger|types.IsFloat|types.IsComplex|types.IsString) == 0 {
			return nil, false
		}
		return ast.NewIdent(t.Name()), true
	case *types.Slice:
		elem, ok := p.typeExpr(t.Elem())
		if !ok {
			return nil, false
		}
		return &ast.ArrayType{Elt: elem}, true
	case *types.Array:
		if t.Len() < 0 || t.Len() > 256 {
			return nil, false
		}
		elem, ok := p.typeExpr(t.Elem())
		if !ok {
			return nil, false
		}
		return &ast.ArrayType{
			Len: &ast.BasicLit{Kind: token.INT, Value: strconv.FormatInt(t.Len(), 10)},
			Elt: elem,
		}, true
	case *types.Named:
		obj := t.Obj()
		if obj == nil {
			return nil, false
		}
		if obj.Pkg() == nil {
			return ast.NewIdent(obj.Name()), true
		}
		if !obj.Exported() {
			return nil, false
		}
		alias := p.importAlias(obj.Pkg().Path())
		var base ast.Expr = &ast.SelectorExpr{X: ast.NewIdent(alias), Sel: ast.NewIdent(obj.Name())}
		if targs := t.TypeArgs(); targs != nil && targs.Len() > 0 {
			args := make([]ast.Expr, targs.Len())
			for i := range targs.Len() {
				ae, ok := p.typeExpr(targs.At(i))
				if !ok {
					return nil, false
				}
				args[i] = ae
			}
			if len(args) == 1 {
				base = &ast.IndexExpr{X: base, Index: args[0]}
			} else {
				base = &ast.IndexListExpr{X: base, Indices: args}
			}
		}
		return base, true
	default:
		return nil, false
	}
}

func (p *probeASTBuilder) pktSliceExpr(off, width int) ast.Expr {
	return &ast.SliceExpr{
		X:    ast.NewIdent("pkt"),
		Low:  &ast.BasicLit{Kind: token.INT, Value: strconv.Itoa(off)},
		High: &ast.BasicLit{Kind: token.INT, Value: strconv.Itoa(off + width)},
	}
}

func (p *probeASTBuilder) binaryReadExpr(method string, width int) ast.Expr {
	p.needBinary = true
	off := p.nextOff(width)
	return &ast.CallExpr{
		Fun: &ast.SelectorExpr{
			X:   &ast.SelectorExpr{X: ast.NewIdent("binary"), Sel: ast.NewIdent("LittleEndian")},
			Sel: ast.NewIdent(method),
		},
		Args: []ast.Expr{p.pktSliceExpr(off, width)},
	}
}

func (p *probeASTBuilder) synthBasicExpr(b *types.Basic) (ast.Expr, bool) {
	if p.constArgs || !p.hasPacket {
		switch b.Kind() {
		case types.Bool:
			return ast.NewIdent("true"), true
		case types.Uint8, types.Int8, types.Uint16, types.Int16,
			types.Uint32, types.Int32, types.Uint64, types.Int64,
			types.Uint, types.Int, types.Uintptr:
			lit := "1"
			if p.constZeroInts {
				lit = "0"
			}
			return &ast.CallExpr{
				Fun:  ast.NewIdent(b.Name()),
				Args: []ast.Expr{&ast.BasicLit{Kind: token.INT, Value: lit}},
			}, true
		case types.Float32, types.Float64:
			return &ast.CallExpr{
				Fun:  ast.NewIdent(b.Name()),
				Args: []ast.Expr{&ast.BasicLit{Kind: token.FLOAT, Value: "1.5"}},
			}, true
		case types.Complex64:
			return &ast.CallExpr{
				Fun: ast.NewIdent("complex"),
				Args: []ast.Expr{
					&ast.CallExpr{Fun: ast.NewIdent("float32"), Args: []ast.Expr{&ast.BasicLit{Kind: token.FLOAT, Value: "1.5"}}},
					&ast.CallExpr{Fun: ast.NewIdent("float32"), Args: []ast.Expr{&ast.BasicLit{Kind: token.FLOAT, Value: "0.5"}}},
				},
			}, true
		case types.Complex128:
			return &ast.CallExpr{
				Fun: ast.NewIdent("complex"),
				Args: []ast.Expr{
					&ast.CallExpr{Fun: ast.NewIdent("float64"), Args: []ast.Expr{&ast.BasicLit{Kind: token.FLOAT, Value: "1.5"}}},
					&ast.CallExpr{Fun: ast.NewIdent("float64"), Args: []ast.Expr{&ast.BasicLit{Kind: token.FLOAT, Value: "0.5"}}},
				},
			}, true
		case types.String:
			if p.constArgs {
				return &ast.BasicLit{Kind: token.STRING, Value: strconv.Quote("probe")}, true
			}
			name := p.nextVar("b")
			p.stmts = append(p.stmts, &ast.DeclStmt{
				Decl: &ast.GenDecl{
					Tok: token.VAR,
					Specs: []ast.Spec{&ast.ValueSpec{
						Names: []*ast.Ident{ast.NewIdent(name)},
						Type:  &ast.ArrayType{Len: &ast.BasicLit{Kind: token.INT, Value: "16"}, Elt: ast.NewIdent("byte")},
					}},
				},
			})
			p.stmts = append(p.stmts, &ast.AssignStmt{
				Lhs: []ast.Expr{&ast.IndexExpr{X: ast.NewIdent(name), Index: &ast.BasicLit{Kind: token.INT, Value: "0"}}},
				Tok: token.ASSIGN,
				Rhs: []ast.Expr{&ast.BasicLit{Kind: token.CHAR, Value: "'a'"}},
			})
			return &ast.CallExpr{
				Fun:  ast.NewIdent("string"),
				Args: []ast.Expr{&ast.SliceExpr{X: ast.NewIdent(name)}},
			}, true
		default:
			return nil, false
		}
	}
	switch b.Kind() {
	case types.Bool:
		off := p.nextOff(1)
		return &ast.BinaryExpr{
			X:  &ast.IndexExpr{X: ast.NewIdent("pkt"), Index: &ast.BasicLit{Kind: token.INT, Value: strconv.Itoa(off)}},
			Op: token.NEQ,
			Y:  &ast.BasicLit{Kind: token.INT, Value: "0"},
		}, true
	case types.Uint8:
		off := p.nextOff(1)
		return &ast.IndexExpr{X: ast.NewIdent("pkt"), Index: &ast.BasicLit{Kind: token.INT, Value: strconv.Itoa(off)}}, true
	case types.Int8:
		off := p.nextOff(1)
		return &ast.CallExpr{
			Fun:  ast.NewIdent("int8"),
			Args: []ast.Expr{&ast.IndexExpr{X: ast.NewIdent("pkt"), Index: &ast.BasicLit{Kind: token.INT, Value: strconv.Itoa(off)}}},
		}, true
	case types.Uint16:
		return p.binaryReadExpr("Uint16", 2), true
	case types.Int16:
		return &ast.CallExpr{Fun: ast.NewIdent("int16"), Args: []ast.Expr{p.binaryReadExpr("Uint16", 2)}}, true
	case types.Uint32:
		return p.binaryReadExpr("Uint32", 4), true
	case types.Int32, types.Uint, types.Int:
		return &ast.CallExpr{Fun: ast.NewIdent(b.Name()), Args: []ast.Expr{p.binaryReadExpr("Uint32", 4)}}, true
	case types.Uint64:
		return p.binaryReadExpr("Uint64", 8), true
	case types.Int64, types.Uintptr:
		return &ast.CallExpr{Fun: ast.NewIdent(b.Name()), Args: []ast.Expr{p.binaryReadExpr("Uint64", 8)}}, true
	case types.Float32:
		return &ast.CallExpr{Fun: ast.NewIdent("float32"), Args: []ast.Expr{p.binaryReadExpr("Uint32", 4)}}, true
	case types.Float64:
		return &ast.CallExpr{Fun: ast.NewIdent("float64"), Args: []ast.Expr{p.binaryReadExpr("Uint64", 8)}}, true
	case types.Complex64:
		return &ast.CallExpr{
			Fun: ast.NewIdent("complex"),
			Args: []ast.Expr{
				&ast.CallExpr{Fun: ast.NewIdent("float32"), Args: []ast.Expr{p.binaryReadExpr("Uint32", 4)}},
				&ast.CallExpr{Fun: ast.NewIdent("float32"), Args: []ast.Expr{p.binaryReadExpr("Uint32", 4)}},
			},
		}, true
	case types.Complex128:
		return &ast.CallExpr{
			Fun: ast.NewIdent("complex"),
			Args: []ast.Expr{
				&ast.CallExpr{Fun: ast.NewIdent("float64"), Args: []ast.Expr{p.binaryReadExpr("Uint64", 8)}},
				&ast.CallExpr{Fun: ast.NewIdent("float64"), Args: []ast.Expr{p.binaryReadExpr("Uint64", 8)}},
			},
		}, true
	case types.String:
		name := p.nextVar("b")
		p.stmts = append(p.stmts, &ast.DeclStmt{
			Decl: &ast.GenDecl{
				Tok: token.VAR,
				Specs: []ast.Spec{&ast.ValueSpec{
					Names: []*ast.Ident{ast.NewIdent(name)},
					Type:  &ast.ArrayType{Len: &ast.BasicLit{Kind: token.INT, Value: "16"}, Elt: ast.NewIdent("byte")},
				}},
			},
		})
		off := p.nextOff(1)
		p.stmts = append(p.stmts, &ast.AssignStmt{
			Lhs: []ast.Expr{&ast.IndexExpr{X: ast.NewIdent(name), Index: &ast.BasicLit{Kind: token.INT, Value: "0"}}},
			Tok: token.ASSIGN,
			Rhs: []ast.Expr{&ast.IndexExpr{X: ast.NewIdent("pkt"), Index: &ast.BasicLit{Kind: token.INT, Value: strconv.Itoa(off)}}},
		})
		return &ast.CallExpr{
			Fun:  ast.NewIdent("string"),
			Args: []ast.Expr{&ast.SliceExpr{X: ast.NewIdent(name)}},
		}, true
	default:
		return nil, false
	}
}

func (p *probeASTBuilder) synthArg(typ types.Type, depth int) (ast.Expr, bool) {
	if depth > 4 {
		return nil, false
	}
	typ = substituteTypeParam(typ, p.resolved)
	switch t := types.Unalias(typ).(type) {
	case *types.Pointer:
		elem := substituteTypeParam(t.Elem(), p.resolved)
		elemExpr, ok := p.typeExpr(elem)
		if !ok {
			return nil, false
		}
		if _, isTP := types.Unalias(elem).(*types.TypeParam); !isTP {
			if sz := types.SizesFor("gc", "amd64"); sz != nil && sz.Sizeof(elem) > 64 {
				name := p.nextVar("probeSlot")
				p.globals = append(p.globals, &ast.GenDecl{
					Tok: token.VAR,
					Specs: []ast.Spec{&ast.ValueSpec{
						Names: []*ast.Ident{ast.NewIdent(name)},
						Type:  elemExpr,
					}},
				})
				return &ast.UnaryExpr{Op: token.AND, X: ast.NewIdent(name)}, true
			}
		}
		initVal, ok := p.synthArg(elem, depth+1)
		if !ok {
			return nil, false
		}
		name := p.nextVar("p")
		p.stmts = append(p.stmts, &ast.DeclStmt{
			Decl: &ast.GenDecl{
				Tok: token.VAR,
				Specs: []ast.Spec{&ast.ValueSpec{
					Names:  []*ast.Ident{ast.NewIdent(name)},
					Type:   elemExpr,
					Values: []ast.Expr{initVal},
				}},
			},
		})
		return &ast.UnaryExpr{Op: token.AND, X: ast.NewIdent(name)}, true
	case *types.Signature:
		return p.synthCallbackExpr(t)
	case *types.Basic:
		return p.synthBasicExpr(t)
	case *types.Slice:
		elemTypeExpr, ok := p.typeExpr(t.Elem())
		if !ok {
			return nil, false
		}
		elemVal, ok := p.synthArg(t.Elem(), depth+1)
		if !ok {
			return nil, false
		}
		name := p.nextVar("b")
		p.stmts = append(p.stmts, &ast.DeclStmt{
			Decl: &ast.GenDecl{
				Tok: token.VAR,
				Specs: []ast.Spec{&ast.ValueSpec{
					Names: []*ast.Ident{ast.NewIdent(name)},
					Type:  &ast.ArrayType{Len: &ast.BasicLit{Kind: token.INT, Value: "32"}, Elt: elemTypeExpr},
				}},
			},
		})
		p.stmts = append(p.stmts, &ast.AssignStmt{
			Lhs: []ast.Expr{&ast.IndexExpr{X: ast.NewIdent(name), Index: &ast.BasicLit{Kind: token.INT, Value: "0"}}},
			Tok: token.ASSIGN,
			Rhs: []ast.Expr{elemVal},
		})
		return &ast.SliceExpr{X: ast.NewIdent(name), High: &ast.BasicLit{Kind: token.INT, Value: "4"}}, true
	case *types.Array:
		if t.Len() < 0 || t.Len() > 256 {
			return nil, false
		}
		arrTypeExpr, ok := p.typeExpr(t)
		if !ok {
			return nil, false
		}
		name := p.nextVar("a")
		p.stmts = append(p.stmts, &ast.DeclStmt{
			Decl: &ast.GenDecl{
				Tok: token.VAR,
				Specs: []ast.Spec{&ast.ValueSpec{
					Names: []*ast.Ident{ast.NewIdent(name)},
					Type:  arrTypeExpr,
				}},
			},
		})
		if t.Len() > 0 {
			elemVal, ok := p.synthArg(t.Elem(), depth+1)
			if !ok {
				return nil, false
			}
			p.stmts = append(p.stmts, &ast.AssignStmt{
				Lhs: []ast.Expr{&ast.IndexExpr{X: ast.NewIdent(name), Index: &ast.BasicLit{Kind: token.INT, Value: "0"}}},
				Tok: token.ASSIGN,
				Rhs: []ast.Expr{elemVal},
			})
		}
		return ast.NewIdent(name), true
	case *types.Named:
		obj := t.Obj()
		if obj == nil {
			return nil, false
		}
		if obj.Pkg() == nil && obj.Name() == "error" {
			return ast.NewIdent("nil"), true
		}
		if isContextInterfaceType(t) {
			alias := p.importAlias("context")
			return &ast.CallExpr{
				Fun: &ast.SelectorExpr{X: ast.NewIdent(alias), Sel: ast.NewIdent("Background")},
			}, true
		}
		if !obj.Exported() {
			return nil, false
		}
		namedExpr, ok := p.typeExpr(t)
		if !ok {
			return nil, false
		}
		switch u := types.Unalias(t.Underlying()).(type) {
		case *types.Basic, *types.Slice:
			inner, ok := p.synthArg(u, depth+1)
			if !ok {
				return nil, false
			}
			return &ast.CallExpr{Fun: namedExpr, Args: []ast.Expr{inner}}, true
		case *types.Array:
			if u.Len() < 0 || u.Len() > 256 {
				return nil, false
			}
			name := p.nextVar("a")
			p.stmts = append(p.stmts, &ast.DeclStmt{
				Decl: &ast.GenDecl{
					Tok:   token.VAR,
					Specs: []ast.Spec{&ast.ValueSpec{Names: []*ast.Ident{ast.NewIdent(name)}, Type: namedExpr}},
				},
			})
			if u.Len() > 0 {
				if elemVal, ok := p.synthArg(u.Elem(), depth+1); ok {
					p.stmts = append(p.stmts, &ast.AssignStmt{
						Lhs: []ast.Expr{&ast.IndexExpr{X: ast.NewIdent(name), Index: &ast.BasicLit{Kind: token.INT, Value: "0"}}},
						Tok: token.ASSIGN,
						Rhs: []ast.Expr{elemVal},
					})
				}
			}
			return ast.NewIdent(name), true
		case *types.Struct:
			name := p.nextVar("s")
			p.stmts = append(p.stmts, &ast.DeclStmt{
				Decl: &ast.GenDecl{
					Tok:   token.VAR,
					Specs: []ast.Spec{&ast.ValueSpec{Names: []*ast.Ident{ast.NewIdent(name)}, Type: namedExpr}},
				},
			})
			for i := range u.NumFields() {
				f := u.Field(i)
				if !f.Exported() {
					continue
				}
				if b, isBasic := types.Unalias(f.Type().Underlying()).(*types.Basic); isBasic && b.Info()&(types.IsBoolean|types.IsInteger) != 0 {
					if fv, ok := p.synthArg(f.Type(), depth+1); ok {
						p.stmts = append(p.stmts, &ast.AssignStmt{
							Lhs: []ast.Expr{&ast.SelectorExpr{X: ast.NewIdent(name), Sel: ast.NewIdent(f.Name())}},
							Tok: token.ASSIGN,
							Rhs: []ast.Expr{fv},
						})
						break
					}
				}
			}
			return ast.NewIdent(name), true
		default:
			return nil, false
		}
	default:
		return nil, false
	}
}

func (p *probeASTBuilder) synthCallbackExpr(sig *types.Signature) (ast.Expr, bool) {
	if !isEBpfCompatibleCallback(sig, p.resolved) {
		return nil, false
	}
	if sig.Params().Len() == 0 && sig.Results().Len() == 0 {
		return &ast.FuncLit{
			Type: &ast.FuncType{Params: &ast.FieldList{}},
			Body: &ast.BlockStmt{},
		}, true
	}
	if sig.Params().Len() == 0 && sig.Results().Len() == 1 {
		rt := substituteTypeParam(sig.Results().At(0).Type(), p.resolved)
		re, ok := p.typeExpr(rt)
		if !ok {
			return nil, false
		}
		rb, ok := types.Unalias(rt.Underlying()).(*types.Basic)
		if !ok {
			return nil, false
		}
		var retVal ast.Expr
		switch {
		case rb.Info()&types.IsBoolean != 0:
			retVal = ast.NewIdent("true")
		case rb.Info()&types.IsString != 0:
			retVal = &ast.BasicLit{Kind: token.STRING, Value: strconv.Quote("probe")}
		case rb.Info()&types.IsFloat != 0:
			retVal = &ast.BasicLit{Kind: token.FLOAT, Value: "1.5"}
		default:
			retVal = &ast.BasicLit{Kind: token.INT, Value: "1"}
		}
		return &ast.FuncLit{
			Type: &ast.FuncType{
				Params:  &ast.FieldList{},
				Results: &ast.FieldList{List: []*ast.Field{{Type: re}}},
			},
			Body: &ast.BlockStmt{List: []ast.Stmt{&ast.ReturnStmt{Results: []ast.Expr{retVal}}}},
		}, true
	}
	params := make([]*ast.Field, sig.Params().Len())
	paramNames := make([]string, sig.Params().Len())
	for i := range sig.Params().Len() {
		pt := substituteTypeParam(sig.Params().At(i).Type(), p.resolved)
		pe, ok := p.typeExpr(pt)
		if !ok {
			return nil, false
		}
		pname := "p" + strconv.Itoa(i)
		paramNames[i] = pname
		params[i] = &ast.Field{Names: []*ast.Ident{ast.NewIdent(pname)}, Type: pe}
	}
	rt := substituteTypeParam(sig.Results().At(0).Type(), p.resolved)
	re, ok := p.typeExpr(rt)
	if !ok {
		return nil, false
	}
	rb, ok := types.Unalias(rt.Underlying()).(*types.Basic)
	if !ok {
		return nil, false
	}
	var body []ast.Stmt
	if rb.Info()&types.IsBoolean != 0 {
		if len(paramNames) == 2 {
			body = []ast.Stmt{&ast.ReturnStmt{Results: []ast.Expr{&ast.BinaryExpr{
				X: ast.NewIdent(paramNames[0]), Op: token.EQL, Y: ast.NewIdent(paramNames[1]),
			}}}}
		} else {
			p0b, ok := types.Unalias(substituteTypeParam(sig.Params().At(0).Type(), p.resolved).Underlying()).(*types.Basic)
			if !ok {
				return nil, false
			}
			var cond ast.Expr
			switch {
			case p0b.Info()&types.IsBoolean != 0:
				cond = &ast.UnaryExpr{Op: token.NOT, X: ast.NewIdent(paramNames[0])}
			case p0b.Info()&types.IsString != 0:
				cond = &ast.BinaryExpr{X: ast.NewIdent(paramNames[0]), Op: token.EQL, Y: &ast.BasicLit{Kind: token.STRING, Value: `""`}}
			default:
				cond = &ast.BinaryExpr{X: ast.NewIdent(paramNames[0]), Op: token.EQL, Y: &ast.BasicLit{Kind: token.INT, Value: "0"}}
			}
			body = []ast.Stmt{&ast.ReturnStmt{Results: []ast.Expr{cond}}}
		}
	} else if rb.Kind() == types.Int && len(paramNames) == 2 {
		body = []ast.Stmt{
			&ast.IfStmt{
				Cond: &ast.BinaryExpr{X: ast.NewIdent(paramNames[0]), Op: token.LSS, Y: ast.NewIdent(paramNames[1])},
				Body: &ast.BlockStmt{List: []ast.Stmt{&ast.ReturnStmt{Results: []ast.Expr{&ast.UnaryExpr{Op: token.SUB, X: &ast.BasicLit{Kind: token.INT, Value: "1"}}}}}},
			},
			&ast.IfStmt{
				Cond: &ast.BinaryExpr{X: ast.NewIdent(paramNames[0]), Op: token.GTR, Y: ast.NewIdent(paramNames[1])},
				Body: &ast.BlockStmt{List: []ast.Stmt{&ast.ReturnStmt{Results: []ast.Expr{&ast.BasicLit{Kind: token.INT, Value: "1"}}}}},
			},
			&ast.ReturnStmt{Results: []ast.Expr{&ast.BasicLit{Kind: token.INT, Value: "0"}}},
		}
	} else {
		body = []ast.Stmt{&ast.ReturnStmt{Results: []ast.Expr{ast.NewIdent(paramNames[0])}}}
	}
	return &ast.FuncLit{
		Type: &ast.FuncType{
			Params:  &ast.FieldList{List: params},
			Results: &ast.FieldList{List: []*ast.Field{{Type: re}}},
		},
		Body: &ast.BlockStmt{List: body},
	}, true
}

func (p *probeASTBuilder) foldResult(id ast.Expr, typ types.Type) (ast.Stmt, bool) {
	typ = substituteTypeParam(typ, p.resolved)
	if named, ok := types.Unalias(typ).(*types.Named); ok && named.Obj() != nil && named.Obj().Pkg() == nil && named.Obj().Name() == "error" {
		return &ast.IfStmt{
			Cond: &ast.BinaryExpr{X: id, Op: token.NEQ, Y: ast.NewIdent("nil")},
			Body: &ast.BlockStmt{List: []ast.Stmt{&ast.AssignStmt{
				Lhs: []ast.Expr{ast.NewIdent("acc")},
				Tok: token.XOR_ASSIGN,
				Rhs: []ast.Expr{&ast.BasicLit{Kind: token.INT, Value: "1"}},
			}}},
		}, true
	}
	switch u := types.Unalias(typ.Underlying()).(type) {
	case *types.Basic:
		switch {
		case u.Info()&types.IsInteger != 0:
			return &ast.AssignStmt{
				Lhs: []ast.Expr{ast.NewIdent("acc")},
				Tok: token.XOR_ASSIGN,
				Rhs: []ast.Expr{&ast.CallExpr{Fun: ast.NewIdent("uint64"), Args: []ast.Expr{id}}},
			}, true
		case u.Info()&types.IsBoolean != 0:
			return &ast.IfStmt{
				Cond: id,
				Body: &ast.BlockStmt{List: []ast.Stmt{&ast.AssignStmt{
					Lhs: []ast.Expr{ast.NewIdent("acc")},
					Tok: token.XOR_ASSIGN,
					Rhs: []ast.Expr{&ast.BasicLit{Kind: token.INT, Value: "1"}},
				}}},
			}, true
		case u.Info()&types.IsFloat != 0:
			return &ast.IfStmt{
				Cond: &ast.BinaryExpr{X: id, Op: token.NEQ, Y: &ast.BasicLit{Kind: token.INT, Value: "0"}},
				Body: &ast.BlockStmt{List: []ast.Stmt{&ast.AssignStmt{
					Lhs: []ast.Expr{ast.NewIdent("acc")},
					Tok: token.XOR_ASSIGN,
					Rhs: []ast.Expr{&ast.BasicLit{Kind: token.INT, Value: "1"}},
				}}},
			}, true
		case u.Info()&types.IsComplex != 0:
			return &ast.IfStmt{
				Cond: &ast.BinaryExpr{
					X:  &ast.CallExpr{Fun: ast.NewIdent("real"), Args: []ast.Expr{id}},
					Op: token.NEQ,
					Y:  &ast.BasicLit{Kind: token.INT, Value: "0"},
				},
				Body: &ast.BlockStmt{List: []ast.Stmt{&ast.AssignStmt{
					Lhs: []ast.Expr{ast.NewIdent("acc")},
					Tok: token.XOR_ASSIGN,
					Rhs: []ast.Expr{&ast.BasicLit{Kind: token.INT, Value: "1"}},
				}}},
			}, true
		case u.Info()&types.IsString != 0:
			return &ast.AssignStmt{
				Lhs: []ast.Expr{ast.NewIdent("acc")},
				Tok: token.XOR_ASSIGN,
				Rhs: []ast.Expr{&ast.CallExpr{Fun: ast.NewIdent("uint64"), Args: []ast.Expr{&ast.CallExpr{Fun: ast.NewIdent("len"), Args: []ast.Expr{id}}}}},
			}, true
		}
	case *types.Slice:
		return &ast.AssignStmt{
			Lhs: []ast.Expr{ast.NewIdent("acc")},
			Tok: token.XOR_ASSIGN,
			Rhs: []ast.Expr{&ast.CallExpr{Fun: ast.NewIdent("uint64"), Args: []ast.Expr{&ast.CallExpr{Fun: ast.NewIdent("len"), Args: []ast.Expr{id}}}}},
		}, true
	case *types.Array:
		if u.Len() > 0 {
			elemExpr := &ast.IndexExpr{X: id, Index: &ast.BasicLit{Kind: token.INT, Value: "0"}}
			if stmt, used := p.foldResult(elemExpr, u.Elem()); used {
				return stmt, true
			}
		}
	case *types.Struct:
		for i := range u.NumFields() {
			f := u.Field(i)
			if !f.Exported() {
				continue
			}
			sel := &ast.SelectorExpr{X: id, Sel: ast.NewIdent(f.Name())}
			if stmt, used := p.foldResult(sel, f.Type()); used {
				return stmt, true
			}
		}
	}
	return &ast.AssignStmt{Lhs: []ast.Expr{ast.NewIdent("_")}, Tok: token.ASSIGN, Rhs: []ast.Expr{id}}, false
}

// BuildStdlibAuditProbe builds a typed go/ast XDP probe for fn and formats it
// with go/format.Node (zero string templates).
func BuildStdlibAuditProbe(pkgPath string, fn *types.Func) ([]byte, bool) {
	return BuildStdlibAuditProbeWithOptions(pkgPath, fn, StdlibProbeOptions{ProgramType: ebpf.XDP})
}

// These contracts require valid constant strings even for the first attempt
// with otherwise packet-derived arguments.
var netipProbeInputs = map[string]string{
	"MustParseAddr":     "192.0.2.1",
	"MustParsePrefix":   "192.0.2.0/24",
	"MustParseAddrPort": "192.0.2.1:443",
}

// BuildStdlibAuditProbeWithOptions builds a typed go/ast probe for fn using
// the requested entry hook and argument synthesis mode.
func BuildStdlibAuditProbeWithOptions(pkgPath string, fn *types.Func, opts StdlibProbeOptions) ([]byte, bool) {
	if fn == nil || !fn.Exported() {
		return nil, false
	}
	sig, ok := fn.Type().(*types.Signature)
	if !ok || sig.Recv() != nil {
		return nil, false
	}
	resolved, typeArgs, ok := resolveTypeParamArgs(sig)
	if !ok {
		return nil, false
	}

	progType := opts.ProgramType
	if progType == ebpf.UnspecifiedProgram {
		progType = ebpf.XDP
	}
	hasPacket := progType == ebpf.XDP

	p := &probeASTBuilder{
		pkgPath:       pkgPath,
		resolved:      resolved,
		imports:       map[string]string{pkgPath: "target"},
		hasPacket:     hasPacket,
		constArgs:     opts.ConstArgs,
		constZeroInts: opts.ConstZeroInts,
	}

	if hasPacket {
		// pkt := x.Bytes()
		p.stmts = append(p.stmts, &ast.AssignStmt{
			Lhs: []ast.Expr{ast.NewIdent("pkt")},
			Tok: token.DEFINE,
			Rhs: []ast.Expr{&ast.CallExpr{Fun: &ast.SelectorExpr{X: ast.NewIdent("x"), Sel: ast.NewIdent("Bytes")}}},
		})
		// if len(pkt) < 64 { return ruraq.Drop }
		p.stmts = append(p.stmts, &ast.IfStmt{
			Cond: &ast.BinaryExpr{
				X:  &ast.CallExpr{Fun: ast.NewIdent("len"), Args: []ast.Expr{ast.NewIdent("pkt")}},
				Op: token.LSS,
				Y:  &ast.BasicLit{Kind: token.INT, Value: "64"},
			},
			Body: &ast.BlockStmt{List: []ast.Stmt{&ast.ReturnStmt{
				Results: []ast.Expr{&ast.SelectorExpr{X: ast.NewIdent("ruraq"), Sel: ast.NewIdent("Drop")}},
			}}},
		})
	}

	params := sig.Params()
	args := make([]ast.Expr, 0, params.Len())
	for i := range params.Len() {
		pt := params.At(i).Type()
		if pkgPath == "net/netip" && i == 0 {
			if literal, ok := netipProbeInputs[fn.Name()]; ok {
				args = append(args, &ast.BasicLit{Kind: token.STRING, Value: strconv.Quote(literal)})
				continue
			}
		}
		if sig.Variadic() && i == params.Len()-1 {
			sl, ok := types.Unalias(substituteTypeParam(pt, resolved)).(*types.Slice)
			if !ok {
				return nil, false
			}
			elem := sl.Elem()
			if !isEBpfCompatibleParamType(elem, resolved) {
				// Omit unsupported variadic elements (for example ...any or ...slog.Attr).
				continue
			}
			ae, ok := p.synthArg(elem, 0)
			if !ok {
				continue
			}
			args = append(args, ae)
			continue
		}
		ae, ok := p.synthArg(pt, 0)
		if !ok {
			return nil, false
		}
		args = append(args, ae)
	}

	var callee ast.Expr = &ast.SelectorExpr{X: ast.NewIdent("target"), Sel: ast.NewIdent(fn.Name())}
	if len(typeArgs) > 0 {
		taExprs := make([]ast.Expr, len(typeArgs))
		for i, ta := range typeArgs {
			te, ok := p.typeExpr(ta)
			if !ok {
				return nil, false
			}
			taExprs[i] = te
		}
		if len(taExprs) == 1 {
			callee = &ast.IndexExpr{X: callee, Index: taExprs[0]}
		} else {
			callee = &ast.IndexListExpr{X: callee, Indices: taExprs}
		}
	}
	call := &ast.CallExpr{Fun: callee, Args: args}

	results := sig.Results()
	if results.Len() == 0 {
		p.stmts = append(p.stmts, &ast.ExprStmt{X: call})
	} else {
		var foldStmts []ast.Stmt
		usedAcc := false
		for i := range results.Len() {
			fs, used := p.foldResult(ast.NewIdent("r"+strconv.Itoa(i)), results.At(i).Type())
			if used {
				usedAcc = true
			}
			foldStmts = append(foldStmts, fs)
		}
		if !usedAcc {
			blanks := make([]ast.Expr, results.Len())
			for i := range results.Len() {
				blanks[i] = ast.NewIdent("_")
			}
			p.stmts = append(p.stmts, &ast.AssignStmt{Lhs: blanks, Tok: token.ASSIGN, Rhs: []ast.Expr{call}})
		} else {
			lhs := make([]ast.Expr, results.Len())
			for i := range results.Len() {
				lhs[i] = ast.NewIdent("r" + strconv.Itoa(i))
			}
			p.stmts = append(p.stmts, &ast.AssignStmt{Lhs: lhs, Tok: token.DEFINE, Rhs: []ast.Expr{call}})
			p.stmts = append(p.stmts, &ast.DeclStmt{
				Decl: &ast.GenDecl{
					Tok:   token.VAR,
					Specs: []ast.Spec{&ast.ValueSpec{Names: []*ast.Ident{ast.NewIdent("acc")}, Type: ast.NewIdent("uint64")}},
				},
			})
			p.stmts = append(p.stmts, foldStmts...)
			if hasPacket {
				p.stmts = append(p.stmts, &ast.IfStmt{
					Cond: &ast.BinaryExpr{X: ast.NewIdent("acc"), Op: token.EQL, Y: &ast.BasicLit{Kind: token.INT, Value: "0"}},
					Body: &ast.BlockStmt{List: []ast.Stmt{&ast.ReturnStmt{
						Results: []ast.Expr{&ast.SelectorExpr{X: ast.NewIdent("ruraq"), Sel: ast.NewIdent("Drop")}},
					}}},
				})
			} else {
				p.stmts = append(p.stmts, &ast.AssignStmt{
					Lhs: []ast.Expr{ast.NewIdent("_")},
					Tok: token.ASSIGN,
					Rhs: []ast.Expr{ast.NewIdent("acc")},
				})
			}
		}
	}

	var funcType *ast.FuncType
	switch progType {
	case ebpf.TracePoint:
		funcType = &ast.FuncType{
			Params: &ast.FieldList{List: []*ast.Field{{
				Names: []*ast.Ident{ast.NewIdent("_")},
				Type:  &ast.StarExpr{X: &ast.SelectorExpr{X: ast.NewIdent("ruraq"), Sel: ast.NewIdent("Tracepoint")}},
			}}},
		}
	case ebpf.Syscall:
		p.stmts = append(p.stmts, &ast.ReturnStmt{Results: []ast.Expr{ast.NewIdent("nil")}})
		funcType = &ast.FuncType{
			Params: &ast.FieldList{List: []*ast.Field{{
				Names: []*ast.Ident{ast.NewIdent("_")},
				Type:  &ast.StarExpr{X: &ast.SelectorExpr{X: ast.NewIdent("ruraq"), Sel: ast.NewIdent("Syscall")}},
			}}},
			Results: &ast.FieldList{List: []*ast.Field{{Type: ast.NewIdent("error")}}},
		}
	default:
		p.stmts = append(p.stmts, &ast.ReturnStmt{
			Results: []ast.Expr{&ast.SelectorExpr{X: ast.NewIdent("ruraq"), Sel: ast.NewIdent("Pass")}},
		})
		funcType = &ast.FuncType{
			Params: &ast.FieldList{List: []*ast.Field{{
				Names: []*ast.Ident{ast.NewIdent("x")},
				Type:  &ast.StarExpr{X: &ast.SelectorExpr{X: ast.NewIdent("ruraq"), Sel: ast.NewIdent("XDP")}},
			}}},
			Results: &ast.FieldList{List: []*ast.Field{{
				Type: &ast.SelectorExpr{X: ast.NewIdent("ruraq"), Sel: ast.NewIdent("Verdict")},
			}}},
		}
	}

	type importEntry struct {
		alias string
		path  string
	}
	var impList []importEntry
	if p.needBinary {
		impList = append(impList, importEntry{path: "encoding/binary"})
	}
	impList = append(impList, importEntry{path: "ruraq.dev"})
	for path, alias := range p.imports {
		impList = append(impList, importEntry{alias: alias, path: path})
	}
	sort.Slice(impList, func(i, j int) bool {
		if impList[i].path == impList[j].path {
			return impList[i].alias < impList[j].alias
		}
		return impList[i].path < impList[j].path
	})
	impSpecs := make([]ast.Spec, 0, len(impList))
	for _, ie := range impList {
		spec := &ast.ImportSpec{Path: &ast.BasicLit{Kind: token.STRING, Value: strconv.Quote(ie.path)}}
		if ie.alias != "" {
			spec.Name = ast.NewIdent(ie.alias)
		}
		impSpecs = append(impSpecs, spec)
	}

	decls := make([]ast.Decl, 0, 2+len(p.globals))
	decls = append(decls, &ast.GenDecl{Tok: token.IMPORT, Specs: impSpecs})
	decls = append(decls, p.globals...)
	decls = append(decls, &ast.FuncDecl{
		Name: ast.NewIdent("Probe"),
		Type: funcType,
		Body: &ast.BlockStmt{List: p.stmts},
	})
	file := &ast.File{
		Name:  ast.NewIdent("auditprobe"),
		Decls: decls,
	}

	var buf bytes.Buffer
	if err := format.Node(&buf, token.NewFileSet(), file); err != nil {
		return nil, false
	}
	return buf.Bytes(), true
}

// CompileStdlibAuditProbe compiles a synthetic probe source buffer into an XDP
// ELF object with -tags=purego enabled.
func CompileStdlibAuditProbe(src []byte, entry string, opts *Options) ([]byte, error) {
	return CompileStdlibAuditProbeForType(src, entry, ebpf.XDP, opts)
}

type stdlibProbeModSpec struct {
	goMod []byte
	goSum string
}

var loadStdlibProbeModSpec = sync.OnceValues(func() (stdlibProbeModSpec, error) {
	root, err := filepath.Abs("..")
	if err != nil {
		return stdlibProbeModSpec{}, err
	}
	rootMod, err := os.ReadFile(filepath.Join(root, "go.mod"))
	if err != nil {
		return stdlibProbeModSpec{}, err
	}
	var modLines []string
	for line := range strings.SplitSeq(string(rootMod), "\n") {
		trimmed := strings.TrimSpace(line)
		if strings.HasPrefix(trimmed, "module ") {
			modLines = append(modLines, "module auditprobe")
			continue
		}
		if strings.HasPrefix(trimmed, "tool ") {
			continue
		}
		modLines = append(modLines, line)
	}
	modLines = append(modLines, "", "require ruraq.dev v0.0.0", fmt.Sprintf("replace ruraq.dev => %s", root), "")
	return stdlibProbeModSpec{
		goMod: []byte(strings.Join(modLines, "\n")),
		goSum: filepath.Join(root, "go.sum"),
	}, nil
})

type stdlibProbeWorkspace struct {
	dir       string
	probePath string
}

var stdlibProbeWorkspacePool sync.Pool

func acquireStdlibProbeWorkspace() (*stdlibProbeWorkspace, error) {
	if pooled, ok := stdlibProbeWorkspacePool.Get().(*stdlibProbeWorkspace); ok && pooled != nil {
		return pooled, nil
	}
	spec, err := loadStdlibProbeModSpec()
	if err != nil {
		return nil, err
	}
	dir, err := os.MkdirTemp("", "ruraq-auditprobe-*")
	if err != nil {
		return nil, err
	}
	if err := os.WriteFile(filepath.Join(dir, "go.mod"), spec.goMod, 0o600); err != nil {
		_ = os.RemoveAll(dir)
		return nil, err
	}
	if err := os.Symlink(spec.goSum, filepath.Join(dir, "go.sum")); err != nil {
		_ = os.RemoveAll(dir)
		return nil, err
	}
	ws := &stdlibProbeWorkspace{
		dir:       dir,
		probePath: filepath.Join(dir, "probe.go"),
	}
	runtime.AddCleanup(ws, func(d string) { _ = os.RemoveAll(d) }, dir)
	return ws, nil
}

func releaseStdlibProbeWorkspace(ws *stdlibProbeWorkspace) {
	if ws != nil {
		stdlibProbeWorkspacePool.Put(ws)
	}
}

// CompileStdlibAuditProbeForType compiles a synthetic probe source buffer for
// the given BPF program type with -tags=purego enabled.
func CompileStdlibAuditProbeForType(src []byte, entry string, progType ebpf.ProgramType, opts *Options) ([]byte, error) {
	ws, err := acquireStdlibProbeWorkspace()
	if err != nil {
		return nil, err
	}
	defer func() { releaseStdlibProbeWorkspace(ws) }()

	if err := os.WriteFile(ws.probePath, src, 0o600); err != nil {
		ws = nil
		return nil, err
	}

	var cfg Options
	if opts != nil {
		cfg = *opts
	}
	if !slices.Contains(cfg.BuildTags, "purego") {
		cfg.BuildTags = append(append([]string(nil), cfg.BuildTags...), "purego")
	}
	if progType == ebpf.UnspecifiedProgram {
		progType = ebpf.XDP
	}
	return newCompiler().CompileObject(ws.probePath, entry, progType, &cfg)
}

func TestBuildStdlibAuditProbe(t *testing.T) {
	imp := importer.Default()
	cases := []struct {
		pkg        string
		sym        string
		wantSubstr []string
		wantNoBin  bool
	}{
		{"math/bits", "Add32", []string{"binary.LittleEndian.Uint32", "target.Add32("}, false},
		{"bytes", "Equal", []string{"target.Equal(", "b1[:4]", "b2[:4]"}, true},
		{"strings", "HasPrefix", []string{"string(b1[:])", "target.HasPrefix("}, true},
		{"slices", "Equal", []string{"target.Equal[[]uint32, uint32]("}, false},
		{"cmp", "Or", []string{"target.Or[uint32]("}, false},
		{"time", "Sleep", []string{"target.Duration(", "target.Sleep("}, false},
	}
	for _, tc := range cases {
		t.Run(tc.pkg+"/"+tc.sym, func(t *testing.T) {
			pkg, err := imp.Import(tc.pkg)
			if err != nil {
				t.Fatalf("import %s: %v", tc.pkg, err)
			}
			fn, ok := pkg.Scope().Lookup(tc.sym).(*types.Func)
			if !ok {
				t.Fatalf("%s.%s is not *types.Func", tc.pkg, tc.sym)
			}
			src, ok := BuildStdlibAuditProbe(tc.pkg, fn)
			if !ok {
				t.Fatalf("BuildStdlibAuditProbe(%s.%s) returned ok=false", tc.pkg, tc.sym)
			}
			if _, err := parser.ParseFile(token.NewFileSet(), "probe.go", src, parser.AllErrors); err != nil {
				t.Fatalf("generated probe for %s.%s failed to parse: %v\n%s", tc.pkg, tc.sym, err, src)
			}
			formatted, err := format.Source(src)
			if err != nil {
				t.Fatalf("format.Source(%s.%s): %v", tc.pkg, tc.sym, err)
			}
			if !bytes.Equal(src, formatted) {
				t.Fatalf("generated probe for %s.%s is not gofmt-clean", tc.pkg, tc.sym)
			}
			text := string(src)
			if tc.wantNoBin && strings.Contains(text, `"encoding/binary"`) {
				t.Fatalf("probe for %s.%s imported unused encoding/binary:\n%s", tc.pkg, tc.sym, text)
			}
			for _, sub := range tc.wantSubstr {
				if !strings.Contains(text, sub) {
					t.Fatalf("probe for %s.%s missing %q:\n%s", tc.pkg, tc.sym, sub, text)
				}
			}
		})
	}
}

func TestClassifyStdlibAuditError(t *testing.T) {
	cases := []struct {
		name        string
		err         error
		wantOutcome string
		wantReason  string
	}{
		{"nil", nil, "compiled_only", ""},
		{"heap", &diagnosticError{Code: "runtime-semantics", Phase: PhaseAnalyze, Message: "heap allocation"}, "out_of_scope", "heap"},
		{"reflect", &diagnosticError{Code: "runtime-semantics", Phase: PhaseAnalyze, Message: "reflect.TypeOf requires runtime metadata"}, "out_of_scope", "reflect"},
		{"concurrency", &diagnosticError{Code: "runtime-semantics", Phase: PhaseAnalyze, Message: "goroutine scheduling"}, "out_of_scope", "concurrency"},
		{"runtime", &diagnosticError{Code: "runtime-semantics", Phase: PhaseAnalyze, Message: "general panic unwinding"}, "out_of_scope", "runtime"},
		{"syscall", &diagnosticError{Code: "target-unsupported", Phase: PhaseLower, Message: "syscall not available"}, "out_of_scope", "syscall"},
		{"assembly", &diagnosticError{Code: "compiler-unsupported", Phase: PhaseLoad, Message: "source body for internal/bytealg.Count is unavailable"}, "out_of_scope", "assembly"},
		{"wrapped_syscall_unavailable", fmt.Errorf("ruraq: source body for syscall.runtime_entersyscall is unavailable"), "out_of_scope", "syscall"},
		{"wrapped_runtime_unavailable", fmt.Errorf("ruraq: source body for runtime.getg is unavailable"), "out_of_scope", "runtime"},
		{"wrapped_loop_termination", fmt.Errorf("ruraq: cannot prove loop termination for this loop"), "compiler_gap", "loop_bound"},
		{"wrapped_slice_bounds", fmt.Errorf("ruraq: slice indexing requires proven bounds"), "compiler_gap", "bounds_proof"},
		{"wrapped_global_storage", fmt.Errorf("ruraq: ordinary package variable CaseRanges has unsupported global storage type []unicode.CaseRange"), "compiler_gap", "rodata"},
		{"wrapped_pointer_expr", fmt.Errorf("ruraq: pointer arithmetic is not supported"), "compiler_gap", "unsupported_expr"},
		{"loop_bound", &diagnosticError{Code: "safety-unproven", Phase: PhaseAnalyze, Message: "loop bound cannot be proven"}, "compiler_gap", "loop_bound"},
		{"bounds_proof", &diagnosticError{Code: "safety-unproven", Phase: PhaseAnalyze, Message: "slice bounds not proven"}, "compiler_gap", "bounds_proof"},
		{"rodata", &diagnosticError{Code: "compiler-unsupported", Phase: PhaseLower, Message: "rodata table layout"}, "compiler_gap", "rodata"},
		{"generics", &diagnosticError{Code: "compiler-unsupported", Phase: PhaseMIR, Message: "generic instantiation unsupported"}, "compiler_gap", "generics"},
		{"type_layout", &diagnosticError{Code: "compiler-unsupported", Phase: PhaseLower, Message: "unsupported struct size and alignment"}, "compiler_gap", "type_layout"},
		{"unsupported_expr", &diagnosticError{Code: "compiler-unsupported", Phase: PhaseLower, Message: "conversion outside subset"}, "compiler_gap", "unsupported_expr"},
		{"unsupported_stmt", &diagnosticError{Code: "compiler-unsupported", Phase: PhaseLower, Message: "unsupported statement form"}, "compiler_gap", "unsupported_stmt"},
		{"fallback", fmt.Errorf("unexpected error"), "compiler_gap", "other"},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			outcome, reason := ClassifyStdlibAuditError(tc.err)
			if outcome != tc.wantOutcome || reason != tc.wantReason {
				t.Fatalf("ClassifyStdlibAuditError(%v) = (%q, %q), want (%q, %q)", tc.err, outcome, reason, tc.wantOutcome, tc.wantReason)
			}
		})
	}
}

func TestBoundedStringLengthFromFunctionIR(t *testing.T) {
	function := &FunctionIR{Values: []*ValueIR{nil}}
	left := function.NewConst(constant.MakeString("native "), types.Typ[types.String])
	right := function.NewConst(constant.MakeString("IR"), types.Typ[types.String])
	id := ValueID(len(function.Values))
	instruction := &InstructionIR{
		ID: id, Operation: IROpBinOp, Token: token.ADD, Args: []ValueID{left, right},
	}
	value := &ValueIR{ID: id, Kind: ValInstr, Type: types.Typ[types.String], Function: function, Def: instruction}
	function.Values = append(function.Values, value)

	got, ok := boundedStringLengthIR(value, nil, make(map[*ValueIR]bool))
	if !ok || got != int64(len("native IR")) {
		t.Fatalf("boundedStringLengthIR() = (%d, %v), want (%d, true)", got, ok, len("native IR"))
	}
}

func TestBoundedStringHostReferences(t *testing.T) {
	stringRangeFingerprint := func(value string) uint32 {
		var result uint32
		for index, character := range value {
			result += uint32(index+1) * uint32(character)
		}
		return result
	}
	boundaryFingerprint := func(value string, indexes ...int) uint32 {
		result := uint32(len(value))
		for _, index := range indexes {
			if len(value) > index {
				result = result*33 + uint32(value[index])
			}
		}
		return result
	}
	byteDigest := func(value string) uint32 {
		hash := fnv.New32a()
		_, _ = hash.Write([]byte(value))
		return hash.Sum32()
	}
	boundaryValue := func(length int) string {
		backing := make([]byte, length)
		for index := range backing {
			backing[index] = byte(index*7 + 3)
		}
		return string(backing)
	}

	byteSource := []byte{'a', 0, 0xc3, 0xa9}
	byteString := string(byteSource)
	byteSource[0] = 'z'
	stringSource := "A\x00é"
	mutable := []byte(stringSource)
	mutable[0] = 'Z'
	stringDestination := [6]byte{0, 0, 0, 0, 0x55, 0x66}
	stringCopyCount := copy(stringDestination[:], "A\x00é")
	shortDestination := [2]byte{0xff, 0xff}
	shortCopyCount := copy(shortDestination[:], "A\x00é")
	invalid := string([]byte{'a', 0xff, 0xc3, 0xa9})
	widths := "A¢€🌍"
	runeBytes := []byte(string(rune(0x1f30d)))
	negativeRune, largeRune := string(rune(-1)), string(rune(0x110000))
	left, right := "go\x00", "lang"
	joined := left + right
	indexed := "Aé\x00Z"
	hostStringIdentity := func(value string) string { return value }
	leftSelection := hostStringIdentity("left")
	selected := hostStringIdentity("right\x00")
	var spectrum [4]string
	for index := range spectrum {
		var value []byte
		for byteValue := index * 64; byteValue < (index+1)*64; byteValue++ {
			value = append(value, byte(byteValue))
		}
		spectrum[index] = string(value)
	}

	tests := []struct {
		name string
		got  uint32
		want uint32
	}{
		{name: "byte length includes NUL and UTF-8 bytes", got: uint32(len("a\x00é")), want: 4},
		{name: "byte slice to string copies", got: uint32(byteString[0])*100 + uint32(len(byteString)), want: 9704},
		{name: "range invalid UTF-8 uses RuneError", got: stringRangeFingerprint(invalid), want: 131862},
		{name: "concatenation preserves NUL", got: func() uint32 {
			if joined == "go\x00lang" {
				return uint32(len(joined))
			}
			return 0
		}(), want: 7},
		{name: "index and slice are byte based", got: func() uint32 {
			part := indexed[1:3]
			result := uint32(indexed[1])<<24 | uint32(indexed[2])<<16 | uint32(len(part))<<8
			if part == "é" {
				result |= 1
			}
			return result
		}(), want: 0xc3a90201},
		{name: "range reports UTF-8 byte starts", got: stringRangeFingerprint(widths), want: 928144},
		{name: "rune to UTF-8", got: uint32(runeBytes[0])<<24 | uint32(runeBytes[1])<<16 | uint32(runeBytes[2])<<8 | uint32(runeBytes[3]), want: 0xf09f8c8d},
		{name: "invalid rune replacement", got: uint32(negativeRune[0])<<24 | uint32(negativeRune[1])<<16 | uint32(negativeRune[2])<<8 | uint32(largeRune[2]), want: 0xefbfbdbd},
		{name: "string to bytes returns independent mutable storage", got: uint32(len(mutable))*10000 + uint32(stringSource[0])*100 + uint32(mutable[0]), want: 46590},
		{name: "copy from string preserves destination tail", got: uint32(stringCopyCount)<<24 | uint32(stringDestination[0])<<16 | uint32(stringDestination[1])<<8 | uint32(stringDestination[2]), want: 0x044100c3},
		{name: "copy from string truncates to destination", got: uint32(shortCopyCount)<<16 | uint32(shortDestination[0])<<8 | uint32(shortDestination[1]), want: 0x024100},
		{name: "string min and max use byte order", got: func() uint32 {
			if min("\xff", "\x00x") == "\x00x" && max("\xff", "\x00x") == "\xff" {
				return 1
			}
			return 0
		}(), want: 1},
		{name: "helper preserves selected trailing NUL", got: func() uint32 {
			forwarded := selected
			result := uint32(len(forwarded))<<24 | uint32(forwarded[0])<<16 | uint32(forwarded[5])<<8
			if forwarded == selected {
				result |= 1
			}
			return result
		}(), want: 0x06720001},
		{name: "helper preserves left phi arm", got: uint32(len(leftSelection))<<24 | uint32(leftSelection[0])<<16 | uint32(leftSelection[3])<<8 | 1, want: 0x046c7401},
		{name: "32 byte boundary", got: boundaryFingerprint(boundaryValue(32), 31), want: 1276},
		{name: "64 byte boundaries", got: boundaryFingerprint(boundaryValue(64), 31, 32, 63), want: 2547227},
		{name: "128 byte boundaries", got: boundaryFingerprint(boundaryValue(128), 31, 32, 63, 64, 127), want: 983634618},
		{name: "byte spectrum 0", got: byteDigest(spectrum[0]), want: 1832519941},
		{name: "byte spectrum 1", got: byteDigest(spectrum[1]), want: 2310673669},
		{name: "byte spectrum 2", got: byteDigest(spectrum[2]), want: 2480027397},
		{name: "byte spectrum 3", got: byteDigest(spectrum[3]), want: 1740003589},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			if test.got != test.want {
				t.Fatalf("native Go reference = %#x, want %#x", test.got, test.want)
			}
		})
	}
}

func TestCompileBoundedStringOperations(t *testing.T) {
	for _, entry := range []string{
		"StringLiteralLength",
		"StringBytesConversionCopies",
		"StringRangeInvalidUTF8",
		"StringConcatAndCompare",
		"StringIndexAndSlice",
		"StringRangeUTF8Widths",
		"StringRuneToUTF8",
		"StringInvalidRuneReplacement",
		"StringToBytesCopies",
		"StringCopyFromString",
		"StringCopyTruncatesToDestination",
		"StringLexicographicMinMax",
		"StringCallAndPhi",
		"StringBoundary32",
		"StringBoundary64",
		"StringBoundary128",
		"StringByteSpectrum0",
		"StringByteSpectrum1",
		"StringByteSpectrum2",
		"StringByteSpectrum3",
	} {
		t.Run(entry, func(t *testing.T) {
			program, err := testCompileFile("testdata/slices.go", entry, ebpf.XDP)
			if err != nil {
				t.Fatalf("compile bounded string entry: %v", err)
			}
			if program == nil || program.Type != ebpf.XDP || len(program.Instructions) == 0 {
				t.Fatalf("program = %#v, want nonempty XDP program", program)
			}
		})
	}
}

func TestCompileBoundedStringELFRoundTrip(t *testing.T) {
	for _, entry := range []string{
		"StringLiteralLength",
		"StringBytesConversionCopies",
		"StringRangeInvalidUTF8",
		"StringConcatAndCompare",
		"StringIndexAndSlice",
		"StringRangeUTF8Widths",
		"StringRuneToUTF8",
		"StringInvalidRuneReplacement",
		"StringToBytesCopies",
		"StringCopyFromString",
		"StringCopyTruncatesToDestination",
		"StringLexicographicMinMax",
		"StringCallAndPhi",
		"StringBoundary32",
		"StringBoundary64",
		"StringBoundary128",
		"StringByteSpectrum0",
		"StringByteSpectrum1",
		"StringByteSpectrum2",
		"StringByteSpectrum3",
	} {
		t.Run(entry, func(t *testing.T) {
			object, err := testCompileObject("testdata/slices.go", entry, ebpf.XDP, &Options{License: "GPL", EnableBTF: true})
			if err != nil {
				t.Fatalf("compile bounded string BTF ELF: %v", err)
			}
			collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
			if err != nil {
				t.Fatalf("parse bounded string ELF: %v", err)
			}
			if len(collection.Programs) != 1 || collection.Programs[entry] == nil {
				t.Fatalf("ELF programs = %v, want only %q", collection.Programs, entry)
			}
		})
	}
}

func TestCompileStringRejectsUnsafeBoundsAndLifetimes(t *testing.T) {
	tests := []struct {
		entry string
		want  string
	}{
		{entry: "StringOutOfBoundsIndexRejected", want: "string byte index is not proven within the runtime byte length"},
		{entry: "StringUnprovenIndexRejected", want: "string byte index is not proven within the runtime byte length"},
		{entry: "StringReturnLocalBackingRejected", want: "returned string must have bounded storage whose backing outlives the callee"},
	}
	for _, test := range tests {
		t.Run(test.entry, func(t *testing.T) {
			program, err := testCompileFile("testdata/slices.go", test.entry, ebpf.XDP)
			if err == nil || program != nil || !strings.Contains(err.Error(), test.want) || !strings.Contains(err.Error(), "slices.go:") {
				t.Fatalf("CompileFile() = (%v, %v), want source-located error containing %q", program, err, test.want)
			}
		})
	}
}

func TestNativeCallLicense(t *testing.T) {
	for _, instruction := range []asm.Instruction{
		kfuncCall(bpfWQInitKfunc), kfuncCall(taskAcquireKfunc),
		asm.FnTracePrintk.Call(), asm.FnGetCurrentTaskBtf.Call(), asm.FnTimerStart.Call(),
	} {
		instructions := asm.Instructions{instruction}
		if err := validateKernelHelperLicense(instructions, nil, "Proprietary"); err == nil ||
			!strings.Contains(err.Error(), "requires a GPL-compatible") {
			t.Errorf("non-GPL %s = %v, want license diagnostic", instruction, err)
		}
		if err := validateKernelHelperLicense(instructions, nil, "Dual BSD/GPL"); err != nil {
			t.Errorf("dual-licensed %s = %v", instruction, err)
		}
	}
	if err := validateKernelHelperLicense(asm.Instructions{asm.FnMapLookupElem.Call()}, nil, "Proprietary"); err != nil {
		t.Errorf("non-GPL map lookup = %v", err)
	}
}

func TestCompileCallABI(t *testing.T) {
	first, err := testCompileCollection("testdata/calls.go", "CallABIRegisters", ebpf.TracePoint)
	if err != nil {
		t.Fatal(err)
	}
	second, err := testCompileCollection("testdata/calls.go", "CallABIRegisters", ebpf.TracePoint)
	if err != nil {
		t.Fatal(err)
	}
	program := first.Programs["CallABIRegisters"]
	if program == nil {
		t.Fatal("CompileCollection() omitted CallABIRegisters")
	}
	secondProgram := second.Programs["CallABIRegisters"]
	if secondProgram == nil {
		t.Fatal("second CompileCollection() omitted CallABIRegisters")
	}
	if len(first.Maps) != 2 || first.Maps["CallABIResults"] == nil || first.Maps[".rodata"] == nil {
		t.Fatalf("CompileCollection() maps = %v, want CallABIResults and the Printk string data section", mapKeys(first.Maps))
	}
	mapSpec := first.Maps["CallABIResults"]
	if mapSpec.Type != ebpf.Array || mapSpec.KeySize != 4 || mapSpec.ValueSize != 4 || mapSpec.MaxEntries != 1 {
		t.Fatalf("CallABIResults map = %+v, want one-entry uint32 array", mapSpec)
	}
	if !reflect.DeepEqual(program.Instructions, secondProgram.Instructions) {
		t.Fatal("repeated call ABI compilation returned different instructions")
	}

	var taskPIDCall, printkCall, subprogramCall, mapUpdateCall int
	var mapReference bool
	taskPIDCallIndex, printkIndex, subprogramIndex := -1, -1, -1
	for index, instruction := range program.Instructions {
		mapReference = mapReference || (instruction.IsLoadFromMap() && instruction.Reference() == "CallABIResults")
		if !instruction.IsBuiltinCall() {
			if instruction.OpCode.JumpOp() == asm.Call && instruction.Reference() != "" {
				subprogramCall++
				subprogramIndex = index
				calleeStart := -1
				for candidate, calleeInstruction := range program.Instructions {
					if calleeInstruction.Symbol() == instruction.Reference() {
						calleeStart = candidate
						break
					}
				}
				if calleeStart < 0 {
					t.Fatalf("subprogram target %q has no prologue", instruction.Reference())
				}
				prologueEnd := min(calleeStart+40, len(program.Instructions))
				for argument := range 5 {
					incoming := asm.Register(int(asm.R1) + argument)
					if !storesOrMovesArgument(program.Instructions[calleeStart:prologueEnd], incoming) {
						t.Errorf("parameter %d is not captured from %s in the subprogram prologue", argument+1, incoming)
					}
				}
				for argument := range 5 {
					argRegister := asm.Register(int(asm.R1) + argument)
					if !writesRegister(program.Instructions[max(0, index-40):index], argRegister) {
						t.Errorf("argument %d is not prepared in %s before the subprogram call", argument+1, argRegister)
					}
				}
				resultEnd := min(index+1+len(calleeSavedRegisters)+4, len(program.Instructions))
				if !storesOrMovesArgument(program.Instructions[index+1:resultEnd], currentBPF.Subprogram.ResultRegister) {
					t.Errorf("subprogram result %s is not preserved after the call", currentBPF.Subprogram.ResultRegister)
				}
			}
			continue
		}
		switch instruction.Constant {
		case int64(asm.FnGetCurrentPidTgid):
			taskPIDCall++
			taskPIDCallIndex = index
		case int64(asm.FnTracePrintk):
			printkCall++
			printkIndex = index
			if index < 3 || program.Instructions[index-3].Dst != currentBPF.Helper.ArgumentRegisters[0] ||
				program.Instructions[index-1].Dst != currentBPF.Helper.ArgumentRegisters[1] {
				t.Errorf("Printk arguments were not prepared in R1 and R2")
			}
		case int64(asm.FnMapUpdateElem):
			mapUpdateCall++
		}
	}
	if taskPIDCall != 1 || printkCall != 1 || subprogramCall != 1 || mapUpdateCall != 1 || !mapReference {
		t.Fatalf("calls/references: task PID=%d Printk=%d subprogram=%d MapUpdate=%d map=%v; want one of each and CallABIResults", taskPIDCall, printkCall, subprogramCall, mapUpdateCall, mapReference)
	}
	pidSaved, pidRegister, pidSlot := findSavedCallResult(program.Instructions[taskPIDCallIndex+1:printkIndex], currentBPF.Helper.ResultRegister)
	if !pidSaved {
		t.Error("task PID result was not preserved from R0 across the helper call")
	}
	if pidRegister != 0 {
		if !readsRegister(program.Instructions[printkIndex+1:subprogramIndex], pidRegister) ||
			!readsRegister(program.Instructions[subprogramIndex+2:], pidRegister) {
			t.Errorf("pid value in callee-saved register %s was not live across both calls", pidRegister)
		}
	} else if !hasStackLoadAtOffset(program.Instructions[printkIndex+1:subprogramIndex], pidSlot) ||
		!hasStackLoadAtOffset(program.Instructions[subprogramIndex+2:], pidSlot) {
		t.Error("pid value was not reloaded from its stack slot after calls")
	}
}

func storesOrMovesArgument(instructions []asm.Instruction, incoming asm.Register) bool {
	for _, instruction := range instructions {
		if (instruction.OpCode == asm.StoreMemOp(asm.DWord) && instruction.Src == incoming && instruction.Dst == asm.R10) ||
			(isRegisterMove(instruction) && instruction.Src == incoming &&
				instruction.Dst >= asm.R6 && instruction.Dst <= asm.R9) {
			return true
		}
	}
	return false
}

func writesRegister(instructions []asm.Instruction, register asm.Register) bool {
	for _, instruction := range instructions {
		if instruction.Dst == register && instruction.OpCode.Class() != asm.JumpClass && instruction.OpCode.Class() != asm.Jump32Class {
			return true
		}
	}
	return false
}

func readsRegister(instructions []asm.Instruction, register asm.Register) bool {
	for _, instruction := range instructions {
		if instruction.Src == register {
			return true
		}
	}
	return false
}

func findSavedCallResult(instructions []asm.Instruction, result asm.Register) (bool, asm.Register, int16) {
	for _, instruction := range instructions {
		if instruction.OpCode == asm.StoreMemOp(asm.DWord) && instruction.Dst == asm.R10 && instruction.Src == result {
			return true, 0, instruction.Offset
		}
		if isRegisterMove(instruction) && instruction.Src == result &&
			instruction.Dst >= asm.R6 && instruction.Dst <= asm.R9 {
			return true, instruction.Dst, 0
		}
	}
	return false, 0, 0
}

func isRegisterMove(instruction asm.Instruction) bool {
	return instruction.OpCode.Class() == asm.ALU64Class && instruction.OpCode.ALUOp() == asm.Mov &&
		instruction.OpCode.Source() == asm.RegSource
}

func TestCompileRejectsUnsupportedSubprogramSignatures(t *testing.T) {
	tests := []struct {
		entry string
		want  string
	}{
		{entry: "UnsupportedPointerResults", want: "multiple return values must be supported scalars, fixed aggregates, or bounded strings"},
	}
	for _, test := range tests {
		t.Run(test.entry, func(t *testing.T) {
			program, err := testCompileFile("testdata/calls.go", test.entry, ebpf.TracePoint)
			if err == nil || program != nil || !strings.Contains(err.Error(), test.want) {
				t.Fatalf("CompileFile() = (%v, %v), want error containing %q", program, err, test.want)
			}
			if strings.Contains(test.entry, "MultipleResults") && !strings.Contains(err.Error(), "abi.go:") {
				t.Errorf("CompileFile() error = %v, want a source-located multiple-result diagnostic", err)
			}
		})
	}
}

func TestCompileFrameABICases(t *testing.T) {
	for _, test := range []struct {
		file  string
		entry string
		kind  ebpf.ProgramType
	}{
		{file: "testdata/calls.go", entry: "CallABISixArguments", kind: ebpf.TracePoint},
		{file: "testdata/calls.go", entry: "MultipleResultsExceedArgumentRegisters", kind: ebpf.TracePoint},
		{file: "testdata/calls.go", entry: "ABIFrameTwelveArguments", kind: ebpf.XDP},
		{file: "testdata/calls.go", entry: "ABIFrameMixedTuple", kind: ebpf.XDP},
		{file: "testdata/calls.go", entry: "ABIFrameZeroArguments", kind: ebpf.XDP},
		{file: "testdata/calls.go", entry: "ABIFrameOneArgument", kind: ebpf.XDP},
		{file: "testdata/calls.go", entry: "ABIFrameTwoArguments", kind: ebpf.XDP},
		{file: "testdata/calls.go", entry: "ABIFrameFourArguments", kind: ebpf.XDP},
		{file: "testdata/calls.go", entry: "ABIFrameFiveArguments", kind: ebpf.XDP},
		{file: "testdata/calls.go", entry: "ABIFrameSixArguments", kind: ebpf.XDP},
		{file: "testdata/calls.go", entry: "ABIFrameFiveResults", kind: ebpf.XDP},
		{file: "testdata/calls.go", entry: "ABIFrameNestedCall", kind: ebpf.XDP},
		{file: "testdata/calls.go", entry: "ABIFramePointerAlias", kind: ebpf.XDP},
		{file: "testdata/calls.go", entry: "VariadicZeroArguments", kind: ebpf.XDP},
		{file: "testdata/calls.go", entry: "VariadicZeroArgumentsIsNil", kind: ebpf.XDP},
		{file: "testdata/calls.go", entry: "VariadicPackedArguments", kind: ebpf.XDP},
		{file: "testdata/calls.go", entry: "VariadicPackedValues", kind: ebpf.XDP},
		{file: "testdata/calls.go", entry: "VariadicSliceSpread", kind: ebpf.XDP},
		{file: "testdata/calls.go", entry: "VariadicSliceSpreadPreservesBacking", kind: ebpf.XDP},
		{file: "testdata/calls.go", entry: "VariadicEmptyNonNilSpread", kind: ebpf.XDP},
		{file: "testdata/calls.go", entry: "VariadicPrefixAndSpread", kind: ebpf.XDP},
		{file: "testdata/calls.go", entry: "VariadicArgumentsEvaluatedLeftToRight", kind: ebpf.XDP},
		{file: "testdata/calls.go", entry: "VariadicNamedElementType", kind: ebpf.XDP},
	} {
		entry := test.entry
		t.Run(entry, func(t *testing.T) {
			program, err := testCompileFile(test.file, entry, test.kind)
			if err != nil {
				t.Fatalf("CompileFile() error = %v", err)
			}
			if program == nil || len(program.Instructions) == 0 {
				t.Fatalf("CompileFile() = %#v, want nonempty frame-ABI program", program)
			}
		})
	}
}

func TestCompileFrameABIDoesNotStackPromoteAnEscapingAlias(t *testing.T) {
	program, err := testCompileFile("testdata/calls.go", "ABIFramePointerEscapeRejected", ebpf.XDP)
	if err == nil || program != nil || !strings.Contains(err.Error(), "heap allocation") {
		t.Fatalf("CompileFile() = (%v, %v), want an explicit rejection for a pointer alias retained beyond the call", program, err)
	}
}

func TestCompileSubprogramMultipleResults(t *testing.T) {
	program, err := testCompileFile("testdata/calls.go", "CallABIMultipleResults", ebpf.TracePoint)
	if err != nil {
		t.Fatalf("CompileFile() error = %v", err)
	}
	if program == nil || program.Type != ebpf.TracePoint || len(program.Instructions) == 0 {
		t.Fatalf("CompileFile() = %#v, want nonempty tracepoint program", program)
	}
}

func TestSubprogramCallPreservesAllocatedRegisters(t *testing.T) {
	collection, err := testCompileCollection("testdata/calls.go", "CallABIRegisters", ebpf.TracePoint)
	if err != nil {
		t.Fatal(err)
	}
	program := collection.Programs["CallABIRegisters"]
	if program == nil {
		t.Fatal("CompileCollection() omitted CallABIRegisters")
	}
	callIndex := -1
	for index, instruction := range program.Instructions {
		if instruction.OpCode.JumpOp() == asm.Call && instruction.Reference() != "" {
			callIndex = index
			break
		}
	}
	if callIndex < 0 {
		t.Fatal("program has no subprogram call")
	}
	// Ordinary BPF subprogram calls preserve R6..R9 in the callee frame, so
	// callers must not emit a redundant 4-slot manual save/restore bracket.
	if callIndex >= len(calleeSavedRegisters) && callIndex+len(calleeSavedRegisters) < len(program.Instructions) {
		savedAll := true
		for index, register := range calleeSavedRegisters {
			store := program.Instructions[callIndex-len(calleeSavedRegisters)+index]
			load := program.Instructions[callIndex+1+index]
			if store.OpCode != asm.StoreMemOp(asm.DWord) || store.Dst != asm.R10 || store.Src != register ||
				load.OpCode != asm.LoadMemOp(asm.DWord) || load.Dst != register || load.Src != asm.R10 || load.Offset != store.Offset {
				savedAll = false
				break
			}
		}
		if savedAll {
			t.Errorf("caller emitted redundant manual R6..R9 save/restore sequence around subprogram call")
		}
	}
	target := program.Instructions[callIndex].Reference()
	start := -1
	for index, instruction := range program.Instructions {
		if instruction.Symbol() == target {
			start = index
			break
		}
	}
	if start < 0 || start+len(calleeSavedRegisters) >= len(program.Instructions) {
		t.Fatalf("subprogram %q has no register initialization", target)
	}
	for index, register := range calleeSavedRegisters {
		instruction := program.Instructions[start+index]
		if instruction.OpCode != asm.Mov.Imm(register, 0).OpCode || instruction.Dst != register || instruction.Constant != 0 {
			t.Errorf("subprogram must initialize %s before reading it", register)
		}
	}
}

func hasStackLoadAtOffset(instructions asm.Instructions, offset int16) bool {
	for _, instruction := range instructions {
		if instruction.OpCode == asm.LoadMemOp(asm.DWord) && instruction.Src == asm.R10 && instruction.Offset == offset {
			return true
		}
	}
	return false
}

func TestCompileFileRejectsUnsupportedProgramType(t *testing.T) {
	spec, err := testCompileFile("testdata/tracing.go", "TracepointRingbufEvent", ebpf.ProgramType(1<<31))
	if err == nil || spec != nil || !strings.Contains(err.Error(), "not supported") {
		t.Fatalf("CompileFile() = (%v, %v), want unsupported-type error", spec, err)
	}
}

func TestVerifyObjectRejectsMissingEntry(t *testing.T) {
	if _, err := VerifyObject(nil, "Entry", nil); err == nil || !strings.Contains(err.Error(), "non-empty ELF") {
		t.Fatalf("VerifyObject(nil, Entry, nil) error = %v, want empty-object diagnostic", err)
	}
	if _, err := VerifyObject([]byte("not an ELF"), "", nil); err == nil || !strings.Contains(err.Error(), "entry name") {
		t.Fatalf("VerifyObject(raw, '', nil) error = %v, want empty-entry diagnostic", err)
	}
	if _, err := VerifyObject([]byte("not an ELF"), "Entry", nil); err == nil || !strings.Contains(err.Error(), "parse ELF") {
		t.Fatalf("VerifyObject(invalid, Entry, nil) error = %v, want ELF parse diagnostic", err)
	}
	object, err := testCompileObject("testdata/network.go", "XDPFilterMarker", ebpf.XDP, &Options{License: "GPL"})
	if err != nil {
		t.Fatalf("compile XDPFilterMarker: %v", err)
	}
	if _, err := VerifyObject(object, "MissingEntry", nil); err == nil || !strings.Contains(err.Error(), "absent from the ELF") {
		t.Fatalf("VerifyObject(object, MissingEntry, nil) error = %v, want missing-entry diagnostic", err)
	}
}

func TestVerifyObjectOfflineBTF(t *testing.T) {
	object, err := testCompileObject("testdata/network.go", "XDPFilterMarker", ebpf.XDP, &Options{License: "GPL", EnableBTF: true})
	if err != nil {
		t.Fatalf("compile XDPFilterMarker: %v", err)
	}
	builder, err := btf.NewBuilder([]btf.Type{&btf.Int{Name: "int", Size: 4, Encoding: btf.Signed}}, nil)
	if err != nil {
		t.Fatalf("btf.NewBuilder: %v", err)
	}
	rawBTF, err := builder.Marshal(nil, nil)
	if err != nil {
		t.Fatalf("marshal synthetic BTF: %v", err)
	}
	refSpec, err := btf.LoadSpecFromReader(bytes.NewReader(rawBTF))
	if err != nil {
		t.Fatalf("LoadSpecFromReader: %v", err)
	}
	res, err := VerifyObject(object, "XDPFilterMarker", refSpec)
	if err != nil {
		t.Fatalf("VerifyObject offline BTF: %v", err)
	}
	if res.Entry != "XDPFilterMarker" || res.ProgramType != "xdp" || res.Mode != "btf" {
		t.Fatalf("VerifyObject result = %+v, want entry=XDPFilterMarker type=xdp mode=btf", res)
	}
}

func TestCompileHelperCalls(t *testing.T) {
	t.Run("scalars and comm", func(t *testing.T) {
		obj, err := testCompileObject("testdata/tracing.go", "TracepointScalarAndCommHelpers", ebpf.TracePoint, &Options{License: "GPL", EnableBTF: true})
		if err != nil {
			t.Fatalf("CompileObject: %v", err)
		}
		spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(obj))
		if err != nil {
			t.Fatalf("LoadCollectionSpecFromReader: %v", err)
		}
		prog := spec.Programs["TracepointScalarAndCommHelpers"]
		if prog == nil {
			t.Fatal("missing compiled program")
		}
		seen := make(map[asm.BuiltinFunc]bool)
		for _, ins := range prog.Instructions {
			if ins.IsBuiltinCall() {
				seen[asm.BuiltinFunc(ins.Constant)] = true
			}
		}
		for _, want := range []asm.BuiltinFunc{
			asm.FnKtimeGetNs, asm.FnGetSmpProcessorId, asm.FnGetCurrentUidGid, asm.FnGetPrandomU32, asm.FnGetCurrentComm,
		} {
			if !seen[want] {
				t.Errorf("missing expected helper call %v", want)
			}
		}
	})

	t.Run("math rand v2 bounded and 64-bit", func(t *testing.T) {
		obj, err := testCompileObject("testdata/tracing.go", "TracepointRandomSamples", ebpf.TracePoint, &Options{License: "GPL", EnableBTF: true})
		if err != nil {
			t.Fatalf("CompileObject: %v", err)
		}
		spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(obj))
		if err != nil {
			t.Fatalf("LoadCollectionSpecFromReader: %v", err)
		}
		prog := spec.Programs["TracepointRandomSamples"]
		if prog == nil {
			t.Fatal("missing compiled program")
		}
		var randomCalls int
		for _, ins := range prog.Instructions {
			if ins.IsBuiltinCall() && asm.BuiltinFunc(ins.Constant) == asm.FnGetPrandomU32 {
				randomCalls++
			}
		}
		if randomCalls != 4 {
			t.Fatalf("random helper calls = %d, want 4", randomCalls)
		}
	})

	t.Run("reject zero math rand bound", func(t *testing.T) {
		_, err := testCompileObject("testdata/tracing.go", "TracepointRandomZeroRejected", ebpf.TracePoint, &Options{License: "GPL", EnableBTF: true})
		if err == nil || !strings.Contains(err.Error(), "bound must be statically proven positive") {
			t.Fatalf("CompileObject error = %v, want positive-bound diagnostic", err)
		}
	})

	t.Run("task storage of monotonic time", func(t *testing.T) {
		obj, err := testCompileObject("testdata/tracing.go", "TracepointTaskTime", ebpf.RawTracepoint, &Options{License: "GPL", EnableBTF: true, EnableCORE: true})
		if err != nil {
			t.Fatalf("CompileObject: %v", err)
		}
		spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(obj))
		if err != nil {
			t.Fatalf("LoadCollectionSpecFromReader: %v", err)
		}
		if mapSpec := spec.Maps["StartTimes"]; mapSpec == nil || mapSpec.Type != ebpf.TaskStorage || mapSpec.ValueSize != 8 {
			t.Fatalf("TaskStorage time map = %+v, want 8-byte monotonic values", mapSpec)
		}
	})

	t.Run("hash map of monotonic time", func(t *testing.T) {
		obj, err := testCompileObject("testdata/tracing.go", "TracepointHashTime", ebpf.TracePoint, &Options{License: "GPL", EnableBTF: true})
		if err != nil {
			t.Fatalf("CompileObject: %v", err)
		}
		spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(obj))
		if err != nil {
			t.Fatalf("LoadCollectionSpecFromReader: %v", err)
		}
		if mapSpec := spec.Maps["HashStartTimes"]; mapSpec == nil || mapSpec.Type != ebpf.Hash || mapSpec.ValueSize != 8 {
			t.Fatalf("HashMap time map = %+v, want 8-byte monotonic values", mapSpec)
		}
	})

	t.Run("probe read kernel and user", func(t *testing.T) {
		obj, err := testCompileObject("testdata/tracing.go", "TracepointProbeReadHelpers", ebpf.TracePoint, &Options{License: "GPL", EnableBTF: true})
		if err != nil {
			t.Fatalf("CompileObject: %v", err)
		}
		spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(obj))
		if err != nil {
			t.Fatalf("LoadCollectionSpecFromReader: %v", err)
		}
		prog := spec.Programs["TracepointProbeReadHelpers"]
		seen := make(map[asm.BuiltinFunc]bool)
		for _, ins := range prog.Instructions {
			if ins.IsBuiltinCall() {
				seen[asm.BuiltinFunc(ins.Constant)] = true
			}
		}
		for _, want := range []asm.BuiltinFunc{asm.FnProbeReadKernel, asm.FnProbeReadUser} {
			if !seen[want] {
				t.Errorf("missing expected helper call %v", want)
			}
		}
	})

	t.Run("XDP adjust head and tail", func(t *testing.T) {
		obj, err := testCompileObject("testdata/network.go", "XDPAdjustHeadTail", ebpf.XDP, &Options{License: "GPL", EnableBTF: true})
		if err != nil {
			t.Fatalf("CompileObject: %v", err)
		}
		spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(obj))
		if err != nil {
			t.Fatalf("LoadCollectionSpecFromReader: %v", err)
		}
		prog := spec.Programs["XDPAdjustHeadTail"]
		seen := make(map[asm.BuiltinFunc]bool)
		for _, ins := range prog.Instructions {
			if ins.IsBuiltinCall() {
				seen[asm.BuiltinFunc(ins.Constant)] = true
			}
		}
		for _, want := range []asm.BuiltinFunc{asm.FnXdpAdjustHead, asm.FnXdpAdjustTail} {
			if !seen[want] {
				t.Errorf("missing expected helper call %v", want)
			}
		}
	})
}

func TestCompileRejectsInvalidHelperContracts(t *testing.T) {
	tests := []struct {
		name    string
		file    string
		entry   string
		kind    ebpf.ProgramType
		license string
		want    string
	}{
		{name: "println requires GPL", file: "testdata/tracing.go", entry: "TracepointProcessEvent", kind: ebpf.TracePoint, license: "Apache-2.0", want: "GPL-compatible"},
		{name: "probe read bool rejected", file: "testdata/tracing.go", entry: "TracepointProbeReadBoolRejected", kind: ebpf.TracePoint, license: "GPL", want: "without booleans or pointers"},
		{name: "probe read requires GPL", file: "testdata/tracing.go", entry: "TracepointProbeReadHelpers", kind: ebpf.TracePoint, license: "Apache-2.0", want: "GPL-compatible"},
	}
	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			obj, err := testCompileObject(tc.file, tc.entry, tc.kind, &Options{License: tc.license, EnableBTF: true})
			if err == nil || obj != nil || !strings.Contains(err.Error(), tc.want) {
				t.Fatalf("CompileObject(%s) = (%d bytes, %v), want error containing %q", tc.entry, len(obj), err, tc.want)
			}
		})
	}
}

func TestCompileCommName(t *testing.T) {
	if _, err := testCompileFile("testdata/tracing.go", "TracepointCommName", ebpf.TracePoint); err != nil {
		t.Fatal(err)
	}
}

func TestSocketEndpoints(t *testing.T) {
	for _, tc := range []struct {
		entry, section string
		kind           ebpf.ProgramType
		offsets        []int16
	}{
		{"Connect6Endpoint", "cgroup/connect6", ebpf.CGroupSockAddr, []int16{8, 12, 16, 20, 24, 28, 36}},
		{"CgroupConnectPolicy", "cgroup/connect4", ebpf.CGroupSockAddr, []int16{24}},
		{"DenySocketLookup", "sk_lookup", ebpf.SkLookup, []int16{60}},
	} {
		t.Run(tc.entry, func(t *testing.T) {
			obj, err := testCompileObject("testdata/network.go", tc.entry, tc.kind, &Options{License: "GPL", Section: tc.section})
			if err != nil {
				t.Fatal(err)
			}
			spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(obj))
			if err != nil {
				t.Fatal(err)
			}
			loads := make(map[int16]bool)
			for _, ins := range spec.Programs[tc.entry].Instructions {
				if ins.OpCode == asm.LoadMemOp(asm.Word) && ins.Src == asm.R1 {
					loads[ins.Offset] = true
				}
			}
			for _, off := range tc.offsets {
				if !loads[off] {
					t.Errorf("missing context word at offset %d in %v", off, loads)
				}
			}
		})
	}
}

func TestRecoverOutsideDeferReturnsNil(t *testing.T) {
	program, err := testCompileFile("testdata/async.go", "RecoverOutsideDefer", ebpf.XDP)
	if err != nil {
		t.Fatalf("CompileFile(RecoverOutsideDefer) error = %v", err)
	}
	if program == nil || len(program.Instructions) == 0 {
		t.Fatalf("CompileFile(RecoverOutsideDefer) = %#v, want a nonempty XDP program", program)
	}
	if got := recoverOutsideDeferHostReference(); got != 42 {
		t.Fatalf("native Go reference = %d, want 42", got)
	}
}

func TestRecoverOutsideDeferCommaOkReturnsZeroAndFalse(t *testing.T) {
	program, err := testCompileFile("testdata/async.go", "RecoverOutsideDeferCommaOk", ebpf.XDP)
	if err != nil {
		t.Fatalf("CompileFile(RecoverOutsideDeferCommaOk) error = %v", err)
	}
	if program == nil || len(program.Instructions) == 0 {
		t.Fatalf("CompileFile(RecoverOutsideDeferCommaOk) = %#v, want a nonempty XDP program", program)
	}
	if got := recoverOutsideDeferCommaOkHostReference(); got != 42 {
		t.Fatalf("native Go reference = %d, want 42", got)
	}
}

func TestRecoverExplicitPanicReturnsDeferredNamedResult(t *testing.T) {
	program, err := testCompileFile("testdata/async.go", "RecoverExplicitPanic", ebpf.XDP)
	if err != nil {
		t.Fatalf("CompileFile(RecoverExplicitPanic) error = %v", err)
	}
	if program == nil || len(program.Instructions) == 0 {
		t.Fatalf("CompileFile(RecoverExplicitPanic) = %#v, want a nonempty XDP program", program)
	}
	if got := recoverExplicitPanicHostReference(); got != 42 {
		t.Fatalf("native Go reference = %d, want deferred named result 42", got)
	}
}

func TestMIRExplicitPanicRecoveryPlanUsesIR(t *testing.T) {
	module := buildIRFixtureFrom(t, "testdata/async.go", "RecoverExplicitPanic")
	var helper *FunctionIR
	for _, function := range module.Functions {
		if function.Name == "recoverExplicitPanic" {
			helper = function
			break
		}
	}
	if helper == nil {
		t.Fatal("existing unwind fixture has no recoverExplicitPanic helper in ModuleIR")
	}
	panicInst, recoverInst, defers, hasResult, ok := bpf.PlanExplicitPanicRecoveryDetailsIR(helper, helper.Blocks)
	if !ok {
		t.Fatal("MIR planner rejected the existing bounded explicit-recovery fixture")
	}
	if panicInst == nil || recoverInst == nil || len(defers) != 1 || !hasResult {
		t.Fatalf("MIR recovery plan is incomplete: panic=%v recover=%v defers=%d result=%v", panicInst, recoverInst, len(defers), hasResult)
	}
}

func TestMIRRepeatedDeferPlanUsesValueIDs(t *testing.T) {
	module := buildIRFixtureFrom(t, "testdata/async.go", "DeferInLoop")
	function := module.Entry
	if function == nil || function.Source == nil {
		t.Fatal("compiled module has no source-backed entry FunctionIR")
	}
	plans := bpf.PlanRepeatedDeferArgsIR(function, function.Source.TypesInfo, function.Blocks, function.Source.TypesSizes, function.PkgPath)
	if len(plans) != 1 {
		t.Fatalf("MIR repeated-defer plans = %d, want 1", len(plans))
	}
	for _, plan := range plans {
		if plan.MaxCalls <= 0 || len(plan.Arguments) != 1 {
			t.Fatalf("MIR repeated-defer plan has maxCalls=%d and %d arguments, want a bounded call with one dynamic argument", plan.MaxCalls, len(plan.Arguments))
		}
		if plan.Arguments[0] == NoValue || function.Value(plan.Arguments[0]) == nil {
			t.Fatalf("MIR repeated-defer argument ID %d is not defined in the entry function", plan.Arguments[0])
		}
	}
}

func TestMIRClosedChannelRecoveryPlanUsesIR(t *testing.T) {
	module := buildIRFixtureFrom(t, "testdata/channels.go", "ChannelSendClosedRecovered")
	var helper *FunctionIR
	for _, function := range module.Functions {
		if function.Name == "recoverClosedLocalChannelSend" {
			helper = function
			break
		}
	}
	if helper == nil {
		t.Fatal("existing channel fixture has no recovery helper in ModuleIR")
	}
	var send *InstructionIR
	for _, block := range helper.Blocks {
		for _, instruction := range block.Instructions {
			if instruction.Operation == IROpSend {
				send = instruction
			}
		}
	}
	sendInst, recoverInst, defers, ok := bpf.PlanClosedChannelSendRecoveryDetailsIR(helper, helper.Blocks, send)
	if !ok || sendInst != send || recoverInst == nil || len(defers) != 1 {
		t.Fatalf("MIR closed-channel recovery plan = (%v, %v, %d, %t), want the send, one defer, and recover", sendInst, recoverInst, len(defers), ok)
	}
}

func TestRecoverExplicitPanicThreeDefersPreserveLIFO(t *testing.T) {
	program, err := testCompileFile("testdata/async.go", "RecoverExplicitPanicThreeDefers", ebpf.XDP)
	if err != nil {
		t.Fatalf("CompileFile(RecoverExplicitPanicThreeDefers) error = %v", err)
	}
	if program == nil || len(program.Instructions) == 0 {
		t.Fatalf("CompileFile(RecoverExplicitPanicThreeDefers) = %#v, want a nonempty XDP program", program)
	}
	if got := recoverExplicitPanicThreeDefersHostReference(); got != 321 {
		t.Fatalf("native Go reference = %d, want 321 from LIFO deferred effects", got)
	}
}

func TestRecoverExplicitPanicConditionalBranchesMatchGo(t *testing.T) {
	object, err := testCompileFile("testdata/async.go", "RecoverExplicitPanicConditional", ebpf.XDP)
	if err != nil {
		t.Fatalf("CompileFile(RecoverExplicitPanicConditional) error = %v", err)
	}
	if object == nil || len(object.Instructions) == 0 {
		t.Fatalf("CompileFile(RecoverExplicitPanicConditional) = %#v, want a nonempty XDP program", object)
	}
	for _, test := range []struct {
		panicNow bool
		want     uint32
	}{{panicNow: false, want: 31}, {panicNow: true, want: 30}} {
		if got := recoverConditionalPanicHostReference(test.panicNow); got != test.want {
			t.Errorf("native Go reference with panicNow=%t = %d, want %d", test.panicNow, got, test.want)
		}
	}
	elf, err := testCompileObject("testdata/async.go", "RecoverExplicitPanicConditional", ebpf.XDP, &Options{License: "GPL", EnableBTF: true})
	if err != nil {
		t.Fatalf("CompileObject(RecoverExplicitPanicConditional) error = %v", err)
	}
	collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(elf))
	if err != nil {
		t.Fatalf("parse conditional-recovery BTF/ELF: %v", err)
	}
	if len(collection.Programs) != 1 || collection.Programs["RecoverExplicitPanicConditional"] == nil {
		t.Fatalf("ELF programs = %v, want only RecoverExplicitPanicConditional", collection.Programs)
	}
}

func TestRecoverConditionalDeferMustCoverEveryPanicPath(t *testing.T) {
	program, err := testCompileFile("testdata/async.go", "RecoverConditionalDeferWithoutCoverageRejected", ebpf.XDP)
	if err == nil || program != nil {
		t.Fatalf("CompileFile() = (%v, %v), want a rejection and no program", program, err)
	}
	for _, want := range []string{"async.go:", "panic requires Go panic and recovery semantics"} {
		if !strings.Contains(err.Error(), want) {
			t.Errorf("CompileFile() error = %q, want it to contain %q", err, want)
		}
	}
}

func TestRecoverExplicitPanicFourDefersRemainRejected(t *testing.T) {
	program, err := testCompileFile("testdata/async.go", "RecoverExplicitPanicFourDefersRejected", ebpf.XDP)
	if err == nil || program != nil {
		t.Fatalf("CompileFile() = (%v, %v), want rejection and no program", program, err)
	}
	if !strings.Contains(err.Error(), "async.go:") ||
		!strings.Contains(err.Error(), "panic requires Go panic and recovery semantics") {
		t.Fatalf("CompileFile() error = %q, want source-located rejection beyond the three-defer bound", err)
	}
}

func TestRecoverExplicitPanicPayloadUseRemainsRejected(t *testing.T) {
	program, err := testCompileFile("testdata/async.go", "RecoverExplicitPanicPayloadObservedRejected", ebpf.XDP)
	if err == nil || program != nil {
		t.Fatalf("CompileFile() = (%v, %v), want rejection and no program", program, err)
	}
	if !strings.Contains(err.Error(), "async.go:") ||
		!strings.Contains(err.Error(), "panic requires Go panic and recovery semantics") {
		t.Fatalf("CompileFile() error = %q, want source-located rejection for payload-dependent recovery", err)
	}
}

func recoverOutsideDeferHostReference() uint32 {
	if recover() != nil {
		return uint32(testenv.XDPDrop)
	}
	return 42
}

func recoverOutsideDeferCommaOkHostReference() uint32 {
	value, ok := recover().(uint32)
	if ok || value != 0 {
		return uint32(testenv.XDPDrop)
	}
	return 42
}

func recoverExplicitPanicHostReference() (result uint32) {
	defer func() {
		result = 42
		_ = recover()
	}()
	panic("caught")
}

func recoverExplicitPanicThreeDefersHostReference() (result uint32) {
	defer func() { result = result*10 + 1 }()
	defer func() { result = result*10 + 2 }()
	defer func() {
		result = result*10 + 3
		_ = recover()
	}()
	panic("three defers")
}

func recoverConditionalPanicHostReference(panicNow bool) (result uint32) {
	defer func() {
		result += 10
		_ = recover()
	}()
	result = 20
	if panicNow {
		panic("conditional panic")
	}
	result++
	return result
}

func TestRecoverInsideDeferredFunctionRemainsRejected(t *testing.T) {
	program, err := testCompileFile("testdata/async.go", "RecoverInsideDeferredFunctionRejected", ebpf.XDP)
	if err == nil || program != nil {
		t.Fatalf("CompileFile() = (%v, %v), want rejection and no program", program, err)
	}
	if !strings.Contains(err.Error(), "async.go:") || !strings.Contains(err.Error(), "recover requires Go panic and recovery semantics") {
		t.Fatalf("CompileFile() error = %q, want source-located recovery diagnostic", err)
	}
}

func TestRecoverOutsideDeferSingleResultAssertionRemainsRejected(t *testing.T) {
	program, err := testCompileFile("testdata/async.go", "RecoverOutsideDeferSingleResultAssertionRejected", ebpf.XDP)
	if err == nil || program != nil {
		t.Fatalf("CompileFile() = (%v, %v), want rejection and no program", program, err)
	}
	if !strings.Contains(err.Error(), "async.go:") ||
		!strings.Contains(err.Error(), "single-result type assertion on recover outside a deferred function always panics") {
		t.Fatalf("CompileFile() error = %q, want source-located assertion panic diagnostic", err)
	}
}

func TestExplicitPanicInReachableHelperRemainsRejected(t *testing.T) {
	program, err := testCompileFile("testdata/async.go", "ExplicitPanicInHelperRejected", ebpf.XDP)
	if err == nil || program != nil {
		t.Fatalf("CompileFile() = (%v, %v), want rejection and no program", program, err)
	}
	for _, want := range []string{
		"async.go:",
		"panic requires Go panic and recovery semantics",
		"call chain",
		"ExplicitPanicInHelperRejected",
	} {
		if !strings.Contains(err.Error(), want) {
			t.Fatalf("CompileFile() error = %q, want it to contain %q", err, want)
		}
	}
}

func TestSemanticValidationAcceptsDirectDefer(t *testing.T) {
	spec, err := testCompileFile("testdata/calls.go", "ReachableDefer", ebpf.TracePoint)
	if err != nil {
		t.Fatalf("CompileFile() error = %v", err)
	}
	if spec == nil || len(spec.Instructions) == 0 {
		t.Fatalf("CompileFile() = %#v, want nonempty program", spec)
	}
}

func TestCompileDeferMutatesNamedResultThroughClosures(t *testing.T) {
	path, err := filepath.Abs("testdata/async.go")
	if err != nil {
		t.Fatal(err)
	}
	compiled, err := compileSource(path, "DeferNamedResultClosures", ebpf.XDP, true)
	if err != nil {
		t.Fatalf("compile named-result deferred closures: %v", err)
	}
	program := compiled.program
	if program == nil || len(program.Instructions) == 0 {
		t.Fatalf("program = %#v, want a nonempty XDP entry", program)
	}
	var closureABI CallLayout
	foundClosure := false
	for _, function := range compiled.moduleIR.Functions {
		if function.Name != "deferredNamedResult$1" {
			continue
		}
		if functionPlan, ok := compiled.resourcePlan.FunctionPlans[function]; ok && functionPlan.HasABI {
			closureABI, foundClosure = functionPlan.ABI, true
		}
		break
	}
	if !foundClosure {
		t.Fatal("resource plan omitted the first deferred closure")
	}
	if closureABI.Kind != FrameABI || len(closureABI.Arguments.Fields) != 7 {
		t.Fatalf("deferred closure ABI = kind %v with %d fields, want FrameABI with seven captures", closureABI.Kind, len(closureABI.Arguments.Fields))
	}
	for index, field := range closureABI.Arguments.Fields {
		if _, ok := types.Unalias(field.SourceType).Underlying().(*types.Pointer); !ok {
			t.Errorf("deferred closure capture %d has source type %s, want a typed pointer", index, field.SourceType)
		}
	}
}

func TestCompileDeferRejectsOpaqueContextCapture(t *testing.T) {
	program, err := testCompileFile("testdata/async.go", "DeferOpaqueContextCaptureRejected", ebpf.XDP)
	if err == nil || program != nil || !strings.Contains(err.Error(), "closure") || !strings.Contains(err.Error(), "async.go:") {
		t.Fatalf("CompileFile() = (%v, %v), want source-located rejection of an opaque context capture", program, err)
	}
}

func TestSemanticValidationAllowsRecoverOutsidePanic(t *testing.T) {
	spec, err := testCompileFile("testdata/calls.go", "ReachableRecover", ebpf.TracePoint)
	if err != nil {
		t.Fatalf("CompileFile(ReachableRecover) error = %v", err)
	}
	if spec == nil {
		t.Fatal("CompileFile(ReachableRecover) returned a nil program")
	}
	if len(spec.Instructions) == 0 {
		t.Fatalf("CompileFile(ReachableRecover) program = %#v, want nonempty instructions because recover outside a panic returns nil", spec)
	}
}

func TestPublicAPISurfaceInvariants(t *testing.T) {
	t.Parallel()
	cfg := &packages.Config{
		Dir:  "..",
		Mode: packages.NeedName | packages.NeedTypes | packages.NeedTypesInfo,
	}
	pkgs, err := packages.Load(cfg, "ruraq.dev")
	if err != nil {
		t.Fatalf("packages.Load(ruraq.dev): %v", err)
	}
	if len(pkgs) != 1 || pkgs[0].Types == nil {
		t.Fatalf("loaded %d packages, want 1 typed package", len(pkgs))
	}
	pkg := pkgs[0].Types
	scope := pkg.Scope()

	retiredMethods := map[string]bool{
		"SocketType":         true,
		"OptVal":             true,
		"OptLen":             true,
		"SetOptVal":          true,
		"Packet":             true,
		"PacketLen":          true,
		"SetIPv4Flow":        true,
		"SyscallNumber":      true,
		"SyscallResult":      true,
		"SetStatus":          true,
		"InstructionPointer": true,
	}
	opaqueTypes := map[string]bool{
		"Task":             true,
		"Socket":           true,
		"BinaryParameters": true,
	}
	zeroMethodTypes := map[string]bool{
		"Socket":  true,
		"Syscall": true,
	}

	ioPkgs, err := packages.Load(&packages.Config{Mode: packages.NeedTypes}, "io")
	if err != nil || len(ioPkgs) != 1 || ioPkgs[0].Types == nil {
		t.Fatalf("load io package: %v", err)
	}
	readerAtObj := ioPkgs[0].Types.Scope().Lookup("ReaderAt")
	if readerAtObj == nil {
		t.Fatal("io.ReaderAt not found")
	}
	readerAtIface := readerAtObj.Type().Underlying().(*types.Interface)

	for _, name := range scope.Names() {
		obj := scope.Lookup(name)
		tn, ok := obj.(*types.TypeName)
		if !ok || !tn.Exported() {
			continue
		}
		named, ok := tn.Type().(*types.Named)
		if !ok {
			continue
		}
		if st, ok := named.Underlying().(*types.Struct); ok {
			// No exported fields promoted from unexported embedded structs.
			for field := range st.Fields() {
				if field.Embedded() && !field.Exported() {
					if embStruct, ok := field.Type().Underlying().(*types.Struct); ok {
						for ef := range embStruct.Fields() {
							if ef.Exported() {
								t.Errorf("exported struct %s embeds unexported %s containing exported field %s", name, field.Name(), ef.Name())
							}
						}
					}
				}
				// Opaque kernel handles must expose zero exported fields.
				if opaqueTypes[name] && field.Exported() {
					t.Errorf("opaque handle %s exposes exported field %s", name, field.Name())
				}
			}
		}

		// No retired methods on any exported type (value or pointer method set).
		mset := types.NewMethodSet(types.NewPointer(named))
		for sel := range mset.Methods() {
			mname := sel.Obj().Name()
			if retiredMethods[mname] {
				t.Errorf("type *%s still exports retired method %s", name, mname)
			}
		}

		// Zero-method handle/context types.
		if zeroMethodTypes[name] && mset.Len() != 0 {
			var methods []string
			for sel := range mset.Methods() {
				methods = append(methods, sel.Obj().Name())
			}
			t.Errorf("type *%s must have zero exported methods, got %v", name, methods)
		}
	}

	// XDP, Netfilter, and BinaryParameters must satisfy io.ReaderAt.
	for _, name := range []string{"XDP", "Netfilter", "BinaryParameters"} {
		obj := scope.Lookup(name)
		if obj == nil {
			t.Errorf("missing exported type %s", name)
			continue
		}
		if !types.Implements(types.NewPointer(obj.Type()), readerAtIface) {
			t.Errorf("*%s does not implement io.ReaderAt", name)
		}
	}

	// AST invariants across root non-test *.go files.
	rootEntries, err := os.ReadDir("..")
	if err != nil {
		t.Fatalf("os.ReadDir(..): %v", err)
	}
	fset := token.NewFileSet()
	errIntrinsicDecls := 0
	kernelIntrinsics := map[string]bool{
		"CurrentCPU":                      true,
		"CurrentCgroupID":                 true,
		"CgroupFromID":                    true,
		"TaskFromVPID":                    true,
		"Tasks":                           true,
		"KmemCaches":                      true,
		"DMABufs":                         true,
		"TracedFuncIP":                    true,
		"FieldExists":                     true,
		"TypeMatches":                     true,
		"TAITime":                         true,
		"(*Tracing).FuncArgCount":         true,
		"(*Tracing).FuncArg":              true,
		"(*Tracing).FuncRet":              true,
		"(*Task).ReadUser":                true,
		"(*Task).UnderCgroup":             true,
		"(*Task).Threads":                 true,
		"(*Task).VMAs":                    true,
		"(*Task).Schedule":                true,
		"(*Task).Signal":                  true,
		"(*Cgroup).Tasks":                 true,
		"(*Cgroup).Descendants":           true,
		"ProbeReadKernel":                 true,
		"ProbeReadUser":                   true,
		"(*Task).Registers":               true,
		"(*Task).Comm":                    true,
		"(*BinaryParameters).ReadAt":      true,
		"(Arena).Alloc":                   true,
		"(Arena).Free":                    true,
		"(CPUMap).Redirect":               true,
		"(XSKMap).Redirect":               true,
		"(*RawTracepoint).Arg":            true,
		"(*TC).MetadataBytes":             true,
		"(*Probe).Registers":              true,
		"(*Probe).FuncIP":                 true,
		"(*RetProbe).ReturnValue":         true,
		"(*PerfEvent).SamplePeriod":       true,
		"(*TaskIter).Task":                true,
		"(*LIRCMode2).Sample":             true,
		"(*networkNamespace).NetnsCookie": true,
		"(*attachment).Cookie":            true,
		"(*socketOptions).SockOpt":        true,
		"(*socketOptions).SetSockOpt":     true,
	}
	hostTypes := map[string]bool{
		"Verdict":       true,
		"XDP":           true,
		"TC":            true,
		"Netfilter":     true,
		"CgroupSKB":     true,
		"SocketFilter":  true,
		"LWT":           true,
		"SKSKB":         true,
		"FlowDissector": true,
		"ReusePort":     true,
		"SocketMessage": true,
		"Sock":          true,
		"SockAddr":      true,
		"SockOpt":       true,
		"SockOps":       true,
		"SocketLookup":  true,
		"CgroupDevice":  true,
		"Sysctl":        true,
	}
	seenKernelIntrinsics := make(map[string]bool)

	recvKey := func(fn *ast.FuncDecl) (recvType, fullKey string) {
		if fn.Recv == nil || len(fn.Recv.List) == 0 {
			return "", fn.Name.Name
		}
		switch rt := fn.Recv.List[0].Type.(type) {
		case *ast.StarExpr:
			if id, ok := rt.X.(*ast.Ident); ok {
				return id.Name, "(*" + id.Name + ")." + fn.Name.Name
			}
		case *ast.Ident:
			return rt.Name, "(" + rt.Name + ")." + fn.Name.Name
		}
		return "", fn.Name.Name
	}
	isKfuncStub := func(fn *ast.FuncDecl) bool {
		if fn.Doc == nil {
			return false
		}
		for _, c := range fn.Doc.List {
			if strings.HasPrefix(strings.TrimSpace(c.Text), "//ruraq:kfunc") {
				return true
			}
		}
		return false
	}
	isPanicErrIntrinsicBody := func(body *ast.BlockStmt) bool {
		if body == nil || len(body.List) != 1 {
			return false
		}
		es, ok := body.List[0].(*ast.ExprStmt)
		if !ok {
			return false
		}
		call, ok := es.X.(*ast.CallExpr)
		if !ok || len(call.Args) != 1 {
			return false
		}
		fnID, ok := call.Fun.(*ast.Ident)
		argID, argOK := call.Args[0].(*ast.Ident)
		return ok && argOK && fnID.Name == "panic" && argID.Name == "errIntrinsic"
	}

	for _, entry := range rootEntries {
		name := entry.Name()
		if entry.IsDir() || !strings.HasSuffix(name, ".go") || strings.HasSuffix(name, "_test.go") {
			continue
		}
		file, err := parser.ParseFile(fset, filepath.Join("..", name), nil, parser.ParseComments)
		if err != nil {
			t.Fatalf("parse %s: %v", name, err)
		}
		// Track which string literal belongs to const errIntrinsic.
		errIntrinsicLits := make(map[*ast.BasicLit]bool)
		for _, decl := range file.Decls {
			gd, ok := decl.(*ast.GenDecl)
			if !ok || gd.Tok != token.CONST {
				continue
			}
			for _, spec := range gd.Specs {
				vs, ok := spec.(*ast.ValueSpec)
				if !ok {
					continue
				}
				for i, id := range vs.Names {
					if id.Name == "errIntrinsic" {
						errIntrinsicDecls++
						if i < len(vs.Values) {
							if lit, ok := vs.Values[i].(*ast.BasicLit); ok {
								errIntrinsicLits[lit] = true
							}
						}
					}
				}
			}
		}
		ast.Inspect(file, func(n ast.Node) bool {
			lit, ok := n.(*ast.BasicLit)
			if !ok || lit.Kind != token.STRING || errIntrinsicLits[lit] {
				return true
			}
			if unq, err := strconv.Unquote(lit.Value); err == nil && strings.Contains(unq, "compiler intrinsic") {
				t.Errorf("%s: string literal %s must not duplicate %q; use errIntrinsic", name, lit.Value, "compiler intrinsic")
			}
			return true
		})

		for _, decl := range file.Decls {
			fn, ok := decl.(*ast.FuncDecl)
			if !ok {
				continue
			}
			rt, key := recvKey(fn)
			if kernelIntrinsics[key] || isKfuncStub(fn) {
				seenKernelIntrinsics[key] = true
				if !isPanicErrIntrinsicBody(fn.Body) {
					t.Errorf("%s: kernel intrinsic %s must have body { panic(errIntrinsic) }", name, key)
				}
				continue
			}
			if key == "Compile" || (hostTypes[rt] && fn.Name.IsExported()) {
				ast.Inspect(fn.Body, func(n ast.Node) bool {
					call, ok := n.(*ast.CallExpr)
					if !ok {
						return true
					}
					if id, ok := call.Fun.(*ast.Ident); ok && id.Name == "panic" {
						t.Errorf("%s: host-executable %s must not call panic", name, key)
					}
					return true
				})
			}
		}
	}
	if errIntrinsicDecls != 1 {
		t.Errorf("found %d declarations of const errIntrinsic in root package, want 1", errIntrinsicDecls)
	}
	for key := range kernelIntrinsics {
		if !seenKernelIntrinsics[key] {
			t.Errorf("expected kernel intrinsic %s was not found in root package", key)
		}
	}
}

func TestCompileSockOptBytesAndSetBytes(t *testing.T) {
	object, err := testCompileObject("testdata/network.go", "CgroupSetSockOptBytes", ebpf.CGroupSockopt, &Options{
		License: "GPL",
		Section: "cgroup/setsockopt",
	})
	if err != nil {
		t.Fatalf("CompileObject(CgroupSetSockOptBytes): %v", err)
	}
	spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("LoadCollectionSpecFromReader: %v", err)
	}
	prog := spec.Programs["CgroupSetSockOptBytes"]
	if prog == nil || len(prog.Instructions) == 0 {
		t.Fatalf("compiled CgroupSetSockOptBytes program = %#v, want non-empty instructions", prog)
	}
}

func TestPackageObjectMetadata(t *testing.T) {
	t.Run("Directives", func(t *testing.T) {
		got := Directives()
		want := []string{"export", "kfunc", "ksym", "map", "section", "structopstable"}
		if !slices.Equal(got, want) {
			t.Fatalf("Directives() = %v, want %v", got, want)
		}
		got[0] = "mutated"
		if again := Directives(); !slices.Equal(again, want) {
			t.Fatalf("Directives() after caller mutation = %v, want %v", again, want)
		}
	})

	t.Run("UserspaceImportsExcludedAndSplitParity", func(t *testing.T) {
		repoRoot, err := filepath.Abs("..")
		if err != nil {
			t.Fatalf("resolve repo root: %v", err)
		}
		dir := t.TempDir()
		rawMod, err := os.ReadFile(filepath.Join(repoRoot, "go.mod"))
		if err != nil {
			t.Fatalf("read go.mod: %v", err)
		}
		var modOut strings.Builder
		for _, line := range strings.Split(string(rawMod), "\n") {
			trimmed := strings.TrimSpace(line)
			switch {
			case strings.HasPrefix(trimmed, "module "):
				modOut.WriteString("module example.com/metatest\n")
			case strings.HasPrefix(trimmed, "tool "):
				continue
			default:
				modOut.WriteString(line)
				modOut.WriteByte('\n')
			}
		}
		modOut.WriteString("\nrequire ruraq.dev v0.0.0\n")
		fmt.Fprintf(&modOut, "replace ruraq.dev => %s\n", filepath.ToSlash(repoRoot))
		if err := os.WriteFile(filepath.Join(dir, "go.mod"), []byte(modOut.String()), 0o600); err != nil {
			t.Fatal(err)
		}
		if sumBytes, err := os.ReadFile(filepath.Join(repoRoot, "go.sum")); err == nil {
			if err := os.WriteFile(filepath.Join(dir, "go.sum"), sumBytes, 0o600); err != nil {
				t.Fatal(err)
			}
		}

		mainSrc := readTestdataCase(t, "packages", "metadata/main.go")
		bpfSrc := readTestdataCase(t, "packages", "metadata/bpf.go")
		if err := os.WriteFile(filepath.Join(dir, "main.go"), []byte(mainSrc), 0o600); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(dir, "bpf.go"), []byte(bpfSrc), 0o600); err != nil {
			t.Fatal(err)
		}

		opts := &Options{License: "GPL", EnableBTF: true, EnableCORE: true}
		groupedPkgs, err := newCompiler().CompilePackages(dir, []string{"."}, "", false, opts)
		if err != nil {
			t.Fatalf("CompilePackages(split=false): %v", err)
		}
		if len(groupedPkgs) != 1 || len(groupedPkgs[0].Objects) != 1 {
			t.Fatalf("grouped objects = %d, want 1", len(groupedPkgs))
		}
		obj := groupedPkgs[0].Objects[0]

		if len(obj.Programs) != 2 {
			t.Fatalf("Programs = %+v, want 2 entries", obj.Programs)
		}
		if obj.Programs[0].Entry != "EntryA" || obj.Programs[1].Entry != "EntryB" {
			t.Fatalf("Programs not sorted by Entry: %+v", obj.Programs)
		}
		for _, p := range obj.Programs {
			if p.ProgramType != ebpf.XDP || p.Section != "xdp" || p.Instructions <= 0 {
				t.Errorf("unexpected Program metadata: %+v", p)
			}
		}
		wantMaps := []string{"Hash", "PerCPUArray"}
		if !slices.Equal(obj.Maps, wantMaps) {
			t.Errorf("Maps = %v, want %v", obj.Maps, wantMaps)
		}
		if !slices.Contains(obj.Features, "atomic-cas") || !slices.Contains(obj.Features, "multi-prog") {
			t.Errorf("Features = %v, want atomic-cas and multi-prog", obj.Features)
		}
		for _, wantPkg := range []string{"encoding/binary", "math/bits", "sync/atomic", "time"} {
			if !slices.Contains(obj.Stdlib, wantPkg) {
				t.Errorf("Stdlib = %v, missing %q", obj.Stdlib, wantPkg)
			}
		}
		for _, forbidden := range []string{"context", "flag", "fmt", "os", "os/signal", "syscall"} {
			if slices.Contains(obj.Stdlib, forbidden) {
				t.Errorf("Stdlib = %v, must not include userspace-only package %q", obj.Stdlib, forbidden)
			}
		}

		// Verify split == true populates all 4 fields per entry accurately.
		splitPkgs, err := newCompiler().CompilePackages(dir, []string{"."}, "", true, opts)
		if err != nil {
			t.Fatalf("CompilePackages(split=true): %v", err)
		}
		if len(splitPkgs) != 1 || len(splitPkgs[0].Objects) != 2 {
			t.Fatalf("split objects = %d, want 2", len(splitPkgs[0].Objects))
		}
		byEntry := make(map[string]PackageObject, 2)
		for _, splitObj := range splitPkgs[0].Objects {
			byEntry[splitObj.Entry] = splitObj
		}
		objA := byEntry["EntryA"]
		if len(objA.Programs) != 1 || objA.Programs[0].Entry != "EntryA" || objA.Programs[0].Section != "xdp" || objA.Programs[0].Instructions <= 0 {
			t.Errorf("split EntryA Programs = %+v", objA.Programs)
		}
		if !slices.Equal(objA.Maps, []string{"Hash"}) {
			t.Errorf("split EntryA Maps = %v, want [Hash]", objA.Maps)
		}
		if !slices.Contains(objA.Features, "atomic-cas") || slices.Contains(objA.Features, "multi-prog") {
			t.Errorf("split EntryA Features = %v, want atomic-cas and no multi-prog", objA.Features)
		}
		for _, wantPkg := range []string{"encoding/binary", "sync/atomic", "time"} {
			if !slices.Contains(objA.Stdlib, wantPkg) {
				t.Errorf("split EntryA Stdlib = %v, missing %q", objA.Stdlib, wantPkg)
			}
		}
		if slices.Contains(objA.Stdlib, "math/bits") {
			t.Errorf("split EntryA Stdlib = %v, should not include EntryB's math/bits", objA.Stdlib)
		}

		objB := byEntry["EntryB"]
		if len(objB.Programs) != 1 || objB.Programs[0].Entry != "EntryB" || objB.Programs[0].Section != "xdp" || objB.Programs[0].Instructions <= 0 {
			t.Errorf("split EntryB Programs = %+v", objB.Programs)
		}
		if !slices.Equal(objB.Maps, []string{"PerCPUArray"}) {
			t.Errorf("split EntryB Maps = %v, want [PerCPUArray]", objB.Maps)
		}
		if slices.Contains(objB.Features, "atomic-cas") || slices.Contains(objB.Features, "multi-prog") {
			t.Errorf("split EntryB Features = %v, should not include atomic-cas or multi-prog", objB.Features)
		}
		if !slices.Contains(objB.Stdlib, "math/bits") {
			t.Errorf("split EntryB Stdlib = %v, missing math/bits", objB.Stdlib)
		}
	})

	t.Run("All16Examples", func(t *testing.T) {
		examplesDir := filepath.Join("..", "examples")
		entries, err := os.ReadDir(examplesDir)
		if err != nil {
			t.Fatalf("read examples dir: %v", err)
		}
		var verbs []string
		for _, e := range entries {
			if e.IsDir() && !strings.HasPrefix(e.Name(), ".") {
				verbs = append(verbs, e.Name())
			}
		}
		sort.Strings(verbs)
		if len(verbs) != 16 {
			t.Fatalf("found %d example directories (%v), want 16", len(verbs), verbs)
		}

		orthoMatrix := make(map[string]map[string]bool, len(verbs))
		for _, verb := range verbs {
			dir := filepath.Join(examplesDir, verb)
			objs, err := CompilePackageELFs(dir, []string{"."}, "", &Options{
				License:    "GPL",
				EnableBTF:  true,
				EnableCORE: true,
			})
			if err != nil {
				t.Fatalf("CompilePackageELFs(examples/%s): %v", verb, err)
			}
			pluginDir := filepath.Join(dir, "plugin")
			if info, statErr := os.Stat(pluginDir); statErr == nil && info.IsDir() && len(objs) > 0 {
				baseBTF, btfErr := btf.LoadSpecFromReader(bytes.NewReader(objs[0].Object))
				if btfErr != nil {
					t.Fatalf("load base BTF for examples/%s/plugin: %v", verb, btfErr)
				}
				pluginObjs, plugErr := CompilePackageELFs(pluginDir, []string{"."}, "", &Options{
					License:    "GPL",
					EnableBTF:  true,
					EnableCORE: true,
					KernelBTF:  baseBTF,
				})
				if plugErr != nil {
					t.Fatalf("CompilePackageELFs(examples/%s/plugin): %v", verb, plugErr)
				}
				objs = append(objs, pluginObjs...)
			}

			ortho := make(map[string]bool)
			var allProgs []PackageObjectProgram
			allMaps := make(map[string]bool)
			allFeats := make(map[string]bool)
			allStdlib := make(map[string]bool)

			for _, obj := range objs {
				// Cross-check Programs and Maps directly against the emitted ELF.
				spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(obj.Object))
				if err != nil {
					t.Fatalf("examples/%s: parse ELF: %v", verb, err)
				}
				if len(obj.Programs) != len(spec.Programs) {
					t.Errorf("examples/%s: len(Programs) = %d, ELF has %d", verb, len(obj.Programs), len(spec.Programs))
				}
				for i, p := range obj.Programs {
					if i > 0 && obj.Programs[i-1].Entry >= p.Entry {
						t.Errorf("examples/%s: Programs not sorted: %+v", verb, obj.Programs)
					}
					elfProg := spec.Programs[p.Entry]
					if elfProg == nil {
						t.Errorf("examples/%s: program %q missing from ELF", verb, p.Entry)
						continue
					}
					if p.ProgramType != elfProg.Type || p.Section != elfProg.SectionName || p.Instructions != len(elfProg.Instructions) {
						t.Errorf("examples/%s.%s: metadata (%v, %q, %d) != ELF (%v, %q, %d)",
							verb, p.Entry, p.ProgramType, p.Section, p.Instructions,
							elfProg.Type, elfProg.SectionName, len(elfProg.Instructions))
					}
					ortho["prog:"+p.ProgramType.String()] = true
					allProgs = append(allProgs, p)
				}

				elfMapSet := make(map[string]bool)
				for name, m := range spec.Maps {
					if strings.HasPrefix(name, ".") {
						continue
					}
					elfMapSet[m.Type.String()] = true
				}
				var wantMaps []string
				for m := range elfMapSet {
					wantMaps = append(wantMaps, m)
				}
				sort.Strings(wantMaps)
				if !slices.Equal(obj.Maps, wantMaps) {
					t.Errorf("examples/%s: Maps = %v, ELF non-internal maps = %v", verb, obj.Maps, wantMaps)
				}
				for _, m := range obj.Maps {
					ortho["map:"+m] = true
					allMaps[m] = true
				}
				if !slices.IsSorted(obj.Features) {
					t.Errorf("examples/%s: Features not sorted: %v", verb, obj.Features)
				}
				for _, f := range obj.Features {
					ortho["feat:"+f] = true
					allFeats[f] = true
				}
				if !slices.IsSorted(obj.Stdlib) {
					t.Errorf("examples/%s: Stdlib not sorted: %v", verb, obj.Stdlib)
				}
				for _, pkg := range obj.Stdlib {
					if pkg == "" || pkg[0] < 'a' || pkg[0] > 'z' || strings.Contains(pkg, "internal") || strings.Contains(strings.Split(pkg, "/")[0], ".") {
						t.Errorf("examples/%s: invalid Stdlib entry %q", verb, pkg)
					}
					for _, userspaceOnly := range []string{"fmt", "flag", "os/signal", "testing"} {
						if pkg == userspaceOnly {
							t.Errorf("examples/%s: Stdlib includes userspace-only package %q", verb, pkg)
						}
					}
					ortho["stdlib:"+pkg] = true
					allStdlib[pkg] = true
				}
			}
			orthoMatrix[verb] = ortho
			t.Logf("examples/%-8s progs=%d maps=%v features=%v stdlib=%v",
				verb, len(allProgs), sortedKeys(allMaps), sortedKeys(allFeats), sortedKeys(allStdlib))

			wantFeaturesByExample := map[string][]string{
				"audit":    {"channels", "multi-prog", "queue-stack", "raw_tp_syscalls"},
				"enforce":  {"binary-reader", "channels", "multi-prog", "ringbuf"},
				"extend":   {"fmod_ret", "freplace", "multi-prog", "rodata-embed", "tail-call"},
				"forward":  {"multi-prog", "reuseport", "srv6"},
				"measure":  {"atomic-cas", "multi-prog"},
				"offload":  {"atomic-cas", "bpf_wq", "channels", "slog", "timers"},
				"redirect": {"multi-prog", "slog"},
				"rewrite":  {"map-in-map", "multi-prog"},
				"schedule": {"CO-RE", "multi-prog", "struct_ops"},
				"share":    {"arena", "kptr", "multi-prog"},
				"steer":    {"atomic-cas", "multi-prog", "spin-lock"},
				"trace":    {"CO-RE", "fentry-fexit", "field-exists", "multi-prog"},
			}
			for _, wantFeat := range wantFeaturesByExample[verb] {
				if !allFeats[wantFeat] {
					t.Errorf("examples/%s: missing expected feature %q (got %v)", verb, wantFeat, sortedKeys(allFeats))
				}
			}
		}

		// Verify orthogonality across all 16 examples.
		for _, verb := range verbs {
			own := orthoMatrix[verb]
			others := make(map[string]bool)
			for _, other := range verbs {
				if other == verb {
					continue
				}
				for k := range orthoMatrix[other] {
					others[k] = true
				}
			}
			hasUnique := false
			for k := range own {
				if !others[k] {
					hasUnique = true
					break
				}
			}
			if !hasUnique {
				t.Errorf("examples/%s is not orthogonal against other examples (features=%v)", verb, sortedKeys(own))
			}
		}
	})
}

func sortedKeys(m map[string]bool) []string {
	out := make([]string, 0, len(m))
	for k := range m {
		out = append(out, k)
	}
	sort.Strings(out)
	return out
}

func TestCompileIterNumHybridSelection(t *testing.T) {
	t.Parallel()

	// Build a synthetic Linux >= 6.4 BTF spec providing struct bpf_iter_num (8 bytes)
	// and bpf_iter_num_{new,next,destroy}.
	builder64, err := btf.NewBuilder(bpf.IterNumKfuncBTFTypes(), nil)
	if err != nil {
		t.Fatalf("btf.NewBuilder(6.4): %v", err)
	}
	btf64, err := builder64.Spec()
	if err != nil {
		t.Fatalf("builder64.Spec(): %v", err)
	}

	// Build a synthetic portable BTF spec lacking bpf_iter_num.
	portableBuilder, err := btf.NewBuilder([]btf.Type{
		&btf.Int{Name: "int", Size: 4, Encoding: btf.Signed},
	}, nil)
	if err != nil {
		t.Fatalf("btf.NewBuilder: %v", err)
	}
	portableBTF, err := portableBuilder.Spec()
	if err != nil {
		t.Fatalf("portableBuilder.Spec(): %v", err)
	}

	srcPath := filepath.Join("testdata", "control.go")

	referencedKfuncs := func(t *testing.T, raw []byte, entry string) []string {
		t.Helper()
		spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(raw))
		if err != nil {
			t.Fatalf("LoadCollectionSpecFromReader(%s): %v", entry, err)
		}
		prog := spec.Programs[entry]
		if prog == nil {
			t.Fatalf("compiled ELF missing program %q", entry)
		}
		return obj.ReferencedKfuncNames(prog.Instructions)
	}

	t.Run("large_constant_loop_uses_iter_num_on_6_4_btf", func(t *testing.T) {
		raw, err := CompileObject(srcPath, "IterNumLargeConstantLoop", ebpf.XDP, &Options{
			License:   "GPL",
			KernelBTF: btf64,
		})
		if err != nil {
			t.Fatalf("CompileObject(IterNumLargeConstantLoop, 6.4): %v", err)
		}
		kfuncs := referencedKfuncs(t, raw, "IterNumLargeConstantLoop")
		for _, want := range []string{mir.BPFIterNumNewKfunc, mir.BPFIterNumNextKfunc, mir.BPFIterNumDestroyKfunc} {
			if !slices.Contains(kfuncs, want) {
				t.Fatalf("LargeConstantLoop kfuncs = %v, missing %q", kfuncs, want)
			}
		}

		// Verify emitted .BTF carries struct bpf_iter_num and extern kfunc funcs.
		btfSpec, _, err := btf.LoadSpecAndExtInfosFromReader(bytes.NewReader(raw))
		if err != nil {
			t.Fatalf("btf.LoadSpecAndExtInfosFromReader: %v", err)
		}
		var iterStruct *btf.Struct
		if err := btfSpec.TypeByName(mir.BPFIterNumStructName, &iterStruct); err != nil || iterStruct.Size != 8 {
			t.Fatalf("emitted .BTF struct bpf_iter_num = (%+v, %v), want size 8", iterStruct, err)
		}
		for _, sym := range []string{mir.BPFIterNumNewKfunc, mir.BPFIterNumNextKfunc, mir.BPFIterNumDestroyKfunc} {
			var fn *btf.Func
			if err := btfSpec.TypeByName(sym, &fn); err != nil || fn.Linkage != btf.ExternFunc {
				t.Fatalf("emitted .BTF func %q = (%+v, %v), want ExternFunc", sym, fn, err)
			}
		}

		if _, err := VerifyObject(raw, "IterNumLargeConstantLoop", btf64); err != nil {
			t.Fatalf("VerifyObject(IterNumLargeConstantLoop, 6.4): %v", err)
		}

		if bpftoolPath, lookErr := exec.LookPath("bpftool"); lookErr == nil {
			objPath := filepath.Join(t.TempDir(), "large_loop.bpf.o")
			if err := os.WriteFile(objPath, raw, 0o600); err != nil {
				t.Fatalf("write %s: %v", objPath, err)
			}
			out, err := exec.Command(bpftoolPath, "btf", "dump", "file", objPath).CombinedOutput()
			if err != nil {
				t.Fatalf("bpftool btf dump: %v\n%s", err, out)
			}
			for _, want := range []string{mir.BPFIterNumStructName, mir.BPFIterNumNewKfunc, mir.BPFIterNumNextKfunc, mir.BPFIterNumDestroyKfunc} {
				if !strings.Contains(string(out), want) {
					t.Errorf("bpftool btf dump missing %q:\n%s", want, out)
				}
			}
		}
	})

	t.Run("dynamic_bounded_loop_uses_iter_num_on_6_4_btf", func(t *testing.T) {
		raw, err := CompileObject(srcPath, "IterNumDynamicBoundedLoop", ebpf.XDP, &Options{
			License:   "GPL",
			KernelBTF: btf64,
		})
		if err != nil {
			t.Fatalf("CompileObject(IterNumDynamicBoundedLoop, 6.4): %v", err)
		}
		kfuncs := referencedKfuncs(t, raw, "IterNumDynamicBoundedLoop")
		for _, want := range []string{mir.BPFIterNumNewKfunc, mir.BPFIterNumNextKfunc, mir.BPFIterNumDestroyKfunc} {
			if !slices.Contains(kfuncs, want) {
				t.Fatalf("IterNumDynamicBoundedLoop kfuncs = %v, missing %q", kfuncs, want)
			}
		}
		if _, err := VerifyObject(raw, "IterNumDynamicBoundedLoop", btf64); err != nil {
			t.Fatalf("VerifyObject(IterNumDynamicBoundedLoop, 6.4): %v", err)
		}
	})

	t.Run("break_and_defer_loop_uses_iter_num_on_6_4_btf", func(t *testing.T) {
		raw, err := CompileObject(srcPath, "IterNumBreakDeferLoop", ebpf.XDP, &Options{
			License:   "GPL",
			KernelBTF: btf64,
		})
		if err != nil {
			t.Fatalf("CompileObject(IterNumBreakDeferLoop, 6.4): %v", err)
		}
		kfuncs := referencedKfuncs(t, raw, "IterNumBreakDeferLoop")
		for _, want := range []string{mir.BPFIterNumNewKfunc, mir.BPFIterNumNextKfunc, mir.BPFIterNumDestroyKfunc} {
			if !slices.Contains(kfuncs, want) {
				t.Fatalf("IterNumBreakDeferLoop kfuncs = %v, missing %q", kfuncs, want)
			}
		}
		if _, err := VerifyObject(raw, "IterNumBreakDeferLoop", btf64); err != nil {
			t.Fatalf("VerifyObject(IterNumBreakDeferLoop, 6.4): %v", err)
		}
	})

	t.Run("small_constant_loop_stays_classic_on_6_4_btf", func(t *testing.T) {
		raw, err := CompileObject(srcPath, "IterNumSmallConstantLoop", ebpf.XDP, &Options{
			License:   "GPL",
			KernelBTF: btf64,
		})
		if err != nil {
			t.Fatalf("CompileObject(IterNumSmallConstantLoop, 6.4): %v", err)
		}
		kfuncs := referencedKfuncs(t, raw, "IterNumSmallConstantLoop")
		for _, name := range kfuncs {
			if strings.HasPrefix(name, "bpf_iter_num_") {
				t.Fatalf("IterNumSmallConstantLoop unexpectedly emitted %q (kfuncs=%v)", name, kfuncs)
			}
		}
	})

	t.Run("legacy_5_15_btf_keeps_small_classic_and_rejects_unfeasible", func(t *testing.T) {
		raw, err := CompileObject(srcPath, "IterNumSmallConstantLoop", ebpf.XDP, &Options{
			License:   "GPL",
			KernelBTF: portableBTF,
		})
		if err != nil {
			t.Fatalf("CompileObject(IterNumSmallConstantLoop, 5.15): %v", err)
		}
		kfuncs := referencedKfuncs(t, raw, "IterNumSmallConstantLoop")
		for _, name := range kfuncs {
			if strings.HasPrefix(name, "bpf_iter_num_") {
				t.Fatalf("IterNumSmallConstantLoop on 5.15 unexpectedly emitted %q", name)
			}
		}

		for _, entry := range []string{"IterNumLargeConstantLoop", "IterNumDynamicBoundedLoop"} {
			_, err := CompileObject(srcPath, entry, ebpf.XDP, &Options{
				License:   "GPL",
				KernelBTF: portableBTF,
			})
			if err == nil {
				t.Fatalf("CompileObject(%s, 5.15) succeeded, want error requiring constant bound or Linux >= 6.4 -kernel-btf", entry)
			}
			msg := err.Error()
			if !strings.Contains(msg, "constant bound") || !strings.Contains(msg, "-kernel-btf") {
				t.Fatalf("CompileObject(%s, 5.15) error = %q, want mention of constant bound and -kernel-btf", entry, msg)
			}
		}
	})
}

var (
	cachedPackagesTxtar = sync.OnceValues(func() (map[string]string, error) {
		return parseTxtarMap(filepath.Join("testdata", "packages.txtar"))
	})
	cachedRejectionsTxtar = sync.OnceValues(func() (map[string]string, error) {
		return parseTxtarMap(filepath.Join("testdata", "rejections.txtar"))
	})
)

func parseTxtarMap(path string) (map[string]string, error) {
	ar, err := txtar.ParseFile(path)
	if err != nil {
		return nil, err
	}
	files := make(map[string]string, len(ar.Files))
	for _, f := range ar.Files {
		files[f.Name] = string(f.Data)
	}
	return files, nil
}

// overlaySinglePackageCase masks all on-disk .go files in internal/testdata with
// an empty package clause and injects virtualFiles onto existing .go filenames
// in memory so os.Stat succeeds while avoiding t.TempDir() and reusing GOCACHE.
func overlaySinglePackageCase(t testing.TB, pkgName string, virtualFiles map[string]string) (string, map[string][]byte) {
	t.Helper()
	absDir, err := filepath.Abs("testdata")
	if err != nil {
		t.Fatalf("resolve testdata dir: %v", err)
	}
	entries, err := os.ReadDir(absDir)
	if err != nil {
		t.Fatalf("read testdata dir: %v", err)
	}
	stub := []byte("package " + pkgName + "\n")
	var existingGo []string
	ov := make(map[string][]byte, len(entries))
	for _, e := range entries {
		if name := e.Name(); filepath.Ext(name) == ".go" {
			full := filepath.Join(absDir, name)
			existingGo = append(existingGo, full)
			ov[full] = stub
		}
	}
	slices.Sort(existingGo)
	vNames := make([]string, 0, len(virtualFiles))
	for name := range virtualFiles {
		vNames = append(vNames, name)
	}
	slices.Sort(vNames)
	if len(vNames) > len(existingGo) {
		t.Fatalf("overlaySinglePackageCase: %d virtual files exceed %d existing .go slots", len(vNames), len(existingGo))
	}
	for i, name := range vNames {
		ov[existingGo[i]] = []byte(virtualFiles[name])
	}
	return absDir, ov
}

func readTestdataCase(t testing.TB, archiveName, fileName string) string {
	t.Helper()
	var (
		files map[string]string
		err   error
	)
	switch archiveName {
	case "packages":
		files, err = cachedPackagesTxtar()
	case "rejections":
		files, err = cachedRejectionsTxtar()
	default:
		files, err = parseTxtarMap(filepath.Join("testdata", archiveName+".txtar"))
	}
	if err != nil {
		t.Fatalf("read testdata archive %q: %v", archiveName, err)
	}
	data, ok := files[fileName]
	if !ok {
		t.Fatalf("testdata archive %q missing file %q", archiveName, fileName)
	}
	return data
}

func TestPortableHelperAndKsymBaseline(t *testing.T) {
	t.Parallel()
	// Verify iter/tcp, iter/udp, iter/unix contracts exist in mir.ContractSpecs.
	for _, sec := range []string{"iter/tcp", "iter/udp", "iter/unix"} {
		spec, ok := mir.LookupContractBySection(sec)
		if !ok {
			t.Fatalf("missing ContractSpec for %q", sec)
		}
		if spec.ProgType != ebpf.Tracing || spec.AttachType != ebpf.AttachTraceIter {
			t.Fatalf("%s contract = (%v, %v), want (Tracing, AttachTraceIter)", sec, spec.ProgType, spec.AttachType)
		}
	}

	// Compile the portable baseline fixture via in-memory overlay.
	dir, ov := overlaySinglePackageCase(t, "portable", map[string]string{
		"portable.go": readTestdataCase(t, "packages", "portable/portable.go"),
	})
	c := newCompiler()
	pkgs, err := c.CompilePackages(dir, []string{"."}, "", false, &Options{
		License:    "Dual BSD/GPL",
		EnableCORE: true,
		Overlay:    ov,
	})
	if err != nil {
		t.Fatalf("CompilePackages(portable): %v", err)
	}
	if len(pkgs) != 1 || len(pkgs[0].Objects) != 1 {
		t.Fatalf("unexpected compiled package count: %d", len(pkgs))
	}
	elfBytes := pkgs[0].Objects[0].Object

	// Verify ELF .symtab has STB_WEAK optional_kernel_flag and .BTF has .ksyms ExternVar.
	ef, err := elf.NewFile(bytes.NewReader(elfBytes))
	if err != nil {
		t.Fatalf("elf.NewFile: %v", err)
	}
	defer func() { _ = ef.Close() }()
	syms, err := ef.Symbols()
	if err != nil {
		t.Fatalf("elf.Symbols: %v", err)
	}
	foundWeak := false
	for _, s := range syms {
		if s.Name == "optional_kernel_flag" {
			foundWeak = true
			if elf.ST_BIND(s.Info) != elf.STB_WEAK {
				t.Fatalf("optional_kernel_flag bind = %v, want STB_WEAK", elf.ST_BIND(s.Info))
			}
		}
	}
	if !foundWeak {
		t.Fatalf("optional_kernel_flag missing from ELF .symtab")
	}

	// Verify Cilium CollectionSpec loads cleanly and maps/helpers are emitted.
	spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(elfBytes))
	if err != nil {
		t.Fatalf("LoadCollectionSpecFromReader: %v", err)
	}
	if m := spec.Maps["unixSockMap"]; m == nil || m.Type != ebpf.SockMap {
		t.Fatalf("unixSockMap = %#v, want SockMap", m)
	}
	if m := spec.Maps["unixSockHash"]; m == nil || m.Type != ebpf.SockHash {
		t.Fatalf("unixSockHash = %#v, want SockHash", m)
	}
	wantHelper := func(progName string, fn asm.BuiltinFunc) {
		t.Helper()
		p := spec.Programs[progName]
		if p == nil {
			t.Fatalf("missing program %s", progName)
		}
		for _, ins := range p.Instructions {
			if ins.IsBuiltinCall() && asm.BuiltinFunc(ins.Constant) == fn {
				return
			}
		}
		t.Fatalf("program %s missing helper call %s", progName, fn)
	}
	wantHelper("KprobeCookieAndIP", asm.FnGetAttachCookie)
	wantHelper("KprobeCookieAndIP", asm.FnGetFuncIp)
	wantHelper("TracepointCookieAndTaskRegs", asm.FnGetAttachCookie)
	wantHelper("TracepointCookieAndTaskRegs", asm.FnTaskPtRegs)
	wantHelper("PerfEventCookie", asm.FnGetAttachCookie)
	wantHelper("CgroupNetnsCookie", asm.FnGetNetnsCookie)
	wantHelper("SockOpsNetnsAndOpt", asm.FnGetNetnsCookie)
	wantHelper("SockOpsNetnsAndOpt", asm.FnGetsockopt)
	wantHelper("SockOpsNetnsAndOpt", asm.FnSetsockopt)
	wantHelper("SockOptDelegate", asm.FnGetNetnsCookie)
	wantHelper("SockOptDelegate", asm.FnGetsockopt)
	wantHelper("SockOptDelegate", asm.FnSetsockopt)
	wantHelper("SKRedirectUnix", asm.FnSkRedirectHash)
	wantHelper("SKRedirectUnix", asm.FnSkRedirectMap)
	wantHelper("TraceCharPrint", asm.FnTracePrintk)

	// Verify .BTF contains .ksyms Datasec with ExternVar optional_kernel_flag.
	btfSec := ef.Section(".BTF")
	if btfSec == nil {
		t.Fatalf("missing .BTF section")
	}
	btfRaw, err := btfSec.Data()
	if err != nil {
		t.Fatalf("read .BTF: %v", err)
	}
	btfSpec, err := btf.LoadSpecFromReader(bytes.NewReader(btfRaw))
	if err != nil {
		t.Fatalf("btf.LoadSpecFromReader: %v", err)
	}
	var ksymsDS *btf.Datasec
	if err := btfSpec.TypeByName(".ksyms", &ksymsDS); err != nil {
		t.Fatalf("missing .ksyms Datasec in .BTF: %v", err)
	}
	foundExternVar := false
	for _, v := range ksymsDS.Vars {
		if bv, ok := v.Type.(*btf.Var); ok && bv.Name == "optional_kernel_flag" && bv.Linkage == btf.ExternVar {
			foundExternVar = true
		}
	}
	if !foundExternVar {
		t.Fatalf(".ksyms Datasec missing ExternVar optional_kernel_flag")
	}

	// Verify VMContext simulates AttachCookie in InterpretObject.
	cookieOut, err := isa.InterpretObject(elfBytes, "PerfEventCookie", &isa.VMContext{
		AttachCookie: 0xdeadbeef,
		Maps: map[string]*isa.VMMap{
			"cookieResults": {Type: ebpf.Hash, KeySize: 4, ValueSize: 8, Data: map[string][]byte{}},
		},
	})
	if err != nil {
		t.Fatalf("InterpretObject(PerfEventCookie): %v", err)
	}
	_ = cookieOut

	// Negative and edge cases.
	for _, tc := range []struct {
		file string
		want string
	}{
		{file: "task_regs_xdp.go", want: "not supported in xdp hooks"},
		{file: "sockopt_empty.go", want: "non-empty byte slice"},
		{file: "char_print_too_many.go", want: "at most three integer arguments"},
	} {
		t.Run("reject_"+tc.file, func(t *testing.T) {
			badSrc := readTestdataCase(t, "rejections", "portable/"+tc.file)
			badDir, badOv := overlaySinglePackageCase(t, "testpkg", map[string]string{tc.file: badSrc})
			_, err := newCompiler().CompilePackages(badDir, []string{"."}, "", false, &Options{
				License: "Dual BSD/GPL",
				Overlay: badOv,
			})
			if err == nil || !strings.Contains(err.Error(), tc.want) {
				t.Fatalf("CompilePackages(%s) err = %v, want substring %q", tc.file, err, tc.want)
			}
		})
	}
}

func syntheticLoopAndRingBufBTFSpec(t *testing.T) *btf.Spec {
	t.Helper()
	builder, err := btf.NewBuilder([]btf.Type{
		&btf.Enum{Name: "bpf_func_id", Size: 4, Values: []btf.EnumValue{{Name: "BPF_FUNC_loop", Value: 181}}},
		&btf.Enum{Name: "bpf_map_type", Size: 4, Values: []btf.EnumValue{{Name: "BPF_MAP_TYPE_USER_RINGBUF", Value: 31}}},
		&btf.Enum{Name: "test_enum64", Size: 8, Signed: true, Values: []btf.EnumValue{{Name: "E0", Value: 0}}},
		&btf.Struct{Name: "btf_kfunc_id_set", Size: 8},
	}, nil)
	if err != nil {
		t.Fatalf("btf.NewBuilder: %v", err)
	}
	raw, err := builder.Marshal(nil, nil)
	if err != nil {
		t.Fatalf("btf.Marshal: %v", err)
	}
	spec, err := btf.LoadSpecFromReader(bytes.NewReader(raw))
	if err != nil {
		t.Fatalf("btf.LoadSpecFromReader: %v", err)
	}
	return spec
}

func TestCompileAndInterpretBPFLoop(t *testing.T) {
	capBTF := syntheticLoopAndRingBufBTFSpec(t)
	elfBytes, err := testCompileObject("testdata/control.go", "BPFLoopLargeSum", ebpf.XDP, &Options{
		License:   "GPL",
		EnableBTF: true,
		KernelBTF: capBTF,
	})
	if err != nil {
		t.Fatalf("CompileObject(BPFLoopLargeSum): %v", err)
	}
	spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(elfBytes))
	if err != nil {
		t.Fatalf("LoadCollectionSpecFromReader: %v", err)
	}
	prog := spec.Programs["BPFLoopLargeSum"]
	if prog == nil {
		t.Fatalf("missing BPFLoopLargeSum program")
	}
	sawLoop := false
	for _, ins := range prog.Instructions {
		if ins.IsBuiltinCall() && asm.BuiltinFunc(ins.Constant) == asm.FnLoop {
			sawLoop = true
			break
		}
	}
	if !sawLoop {
		t.Fatalf("expected asm.FnLoop helper call in BPFLoopLargeSum instructions")
	}

	// Execute in strict VM: limit=200, stop=999 -> sum(0..199) = 19900.
	pkt := make([]byte, 16)
	binary.LittleEndian.PutUint32(pkt[0:4], 200)
	binary.LittleEndian.PutUint32(pkt[4:8], 999)
	ret, err := isa.InterpretObject(elfBytes, "BPFLoopLargeSum", &isa.VMContext{Data: pkt, MaxSteps: 50000})
	if err != nil {
		t.Fatalf("InterpretObject(full 200): %v", err)
	}
	if ret != 2 { // XDP_PASS
		t.Fatalf("ret = %d, want 2 (XDP_PASS)", ret)
	}
	if got := binary.LittleEndian.Uint32(pkt[8:12]); got != 19900 {
		t.Fatalf("sum(0..199) = %d, want 19900", got)
	}

	// Execute with early break: limit=200, stop=10 -> sum(0..9) = 45.
	pkt2 := make([]byte, 16)
	binary.LittleEndian.PutUint32(pkt2[0:4], 200)
	binary.LittleEndian.PutUint32(pkt2[4:8], 10)
	if _, err := isa.InterpretObject(elfBytes, "BPFLoopLargeSum", &isa.VMContext{Data: pkt2, MaxSteps: 50000}); err != nil {
		t.Fatalf("InterpretObject(break at 10): %v", err)
	}
	if got := binary.LittleEndian.Uint32(pkt2[8:12]); got != 45 {
		t.Fatalf("sum(0..9) = %d, want 45", got)
	}
}

func TestCompileUserRingBufDrain(t *testing.T) {
	capBTF := syntheticLoopAndRingBufBTFSpec(t)
	elfBytes, err := testCompileObject("testdata/maps.go", "DrainUserCommands", ebpf.XDP, &Options{
		License:   "GPL",
		EnableBTF: true,
		KernelBTF: capBTF,
	})
	if err != nil {
		t.Fatalf("CompileObject(DrainUserCommands): %v", err)
	}
	spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(elfBytes))
	if err != nil {
		t.Fatalf("LoadCollectionSpecFromReader: %v", err)
	}
	m := spec.Maps["UserCommands"]
	if m == nil || m.Type != ebpf.UserRingbuf || m.KeySize != 0 || m.ValueSize != 0 || m.MaxEntries == 0 || m.MaxEntries%4096 != 0 {
		t.Fatalf("UserCommands map spec = %#v, want UserRingbuf with page-aligned MaxEntries and 0 key/val size", m)
	}
	prog := spec.Programs["DrainUserCommands"]
	if prog == nil {
		t.Fatalf("missing DrainUserCommands program")
	}
	var sawDrain, sawDynptrRead bool
	for _, ins := range prog.Instructions {
		if ins.IsBuiltinCall() {
			switch asm.BuiltinFunc(ins.Constant) {
			case asm.FnUserRingbufDrain:
				sawDrain = true
			case asm.FnDynptrRead:
				sawDynptrRead = true
			}
		}
	}
	if !sawDrain || !sawDynptrRead {
		t.Fatalf("DrainUserCommands missing expected helpers: sawDrain=%v sawDynptrRead=%v", sawDrain, sawDynptrRead)
	}
}

func TestTAITimeVprintkFlowDissectorAndKfuncCatalog(t *testing.T) {
	capBTF := syntheticLoopAndRingBufBTFSpec(t)

	// TAITime + bpf_trace_vprintk (>3 integer args) compile when target supports bpf_loop/vprintk.
	elfBytes, err := testCompileObject("testdata/tracing.go", "TraceTAITimeAndVprintk", ebpf.XDP, &Options{
		License:   "GPL",
		EnableBTF: true,
		KernelBTF: capBTF,
	})
	if err != nil {
		t.Fatalf("CompileObject(TraceTAITimeAndVprintk): %v", err)
	}
	spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(elfBytes))
	if err != nil {
		t.Fatalf("LoadCollectionSpecFromReader: %v", err)
	}
	var sawTAI, sawVprintk bool
	for _, ins := range spec.Programs["TraceTAITimeAndVprintk"].Instructions {
		if ins.IsBuiltinCall() {
			switch asm.BuiltinFunc(ins.Constant) {
			case asm.FnKtimeGetTaiNs:
				sawTAI = true
			case asm.FnTraceVprintk:
				sawVprintk = true
			}
		}
	}
	if !sawTAI || !sawVprintk {
		t.Fatalf("TraceTAITimeAndVprintk helpers: sawTAI=%v sawVprintk=%v", sawTAI, sawVprintk)
	}

	// Negative case: >3 integer print args must remain rejected on default portable target.
	if _, err := testCompileObject("testdata/tracing.go", "TraceTAITimeAndVprintk", ebpf.XDP, &Options{
		License: "GPL",
	}); err == nil || !strings.Contains(err.Error(), "at most three integer arguments") {
		t.Fatalf("default portable target err = %v, want at most three integer arguments", err)
	}

	// Flow dissector Continue verdict ABI lowering (BPF_FLOW_DISSECTOR_CONTINUE = 129).
	fdSpec, ok := mir.LookupContractBySection("flow_dissector")
	if !ok {
		t.Fatal("missing flow_dissector contract")
	}
	for _, tc := range []struct {
		v    uint8
		want int32
	}{
		{0, 0},   // Drop
		{1, 1},   // Pass
		{6, 129}, // Continue
	} {
		got, allowed := mir.VerdictABIValue(fdSpec, tc.v)
		if !allowed || got != tc.want {
			t.Fatalf("VerdictABIValue(flow_dissector, %d) = (%d, %v), want (%d, true)", tc.v, got, allowed, tc.want)
		}
	}

	// Security and conntrack/syncookie kfunc catalog coverage.
	for _, kfunc := range []string{
		"bpf_lookup_user_key", "bpf_lookup_system_key", "bpf_key_put", "bpf_verify_pkcs7_signature",
		"bpf_tcp_raw_gen_syncookie_ipv4", "bpf_tcp_raw_check_syncookie_ipv4",
		"bpf_tcp_raw_gen_syncookie_ipv6", "bpf_tcp_raw_check_syncookie_ipv6",
		"bpf_xdp_ct_lookup", "bpf_xdp_ct_alloc", "bpf_skb_ct_lookup", "bpf_skb_ct_alloc",
		"bpf_ct_insert_entry", "bpf_ct_release",
		"bpf_ct_set_timeout", "bpf_ct_change_timeout", "bpf_ct_set_status", "bpf_ct_change_status", "bpf_ct_set_nat_info",
	} {
		if _, ok := mir.LookupOpByKfunc(kfunc); !ok {
			t.Fatalf("missing kfunc %q in mir.OpSpec catalog", kfunc)
		}
	}
}

const (
	AsyncWorkItemCount = asyncWorkItemCount
	AsyncMapNamePrefix = asyncMapNamePrefix
	TaskAcquireKfunc   = taskAcquireKfunc
	TaskReleaseKfunc   = taskReleaseKfunc
)

type (
	AsyncKfuncIDs                         = asyncKfuncIDs
	FloatConversionVector                 = floatConversionVector
	LocalChannelOracleRecord              = localChannelOracleRecord
	LocalChannelOracleValue[T comparable] = localChannelOracleValue[T]
)

var (
	BoolToUint32                        = boolToUint32
	CachedTestCompiler                  = cachedTestCompiler
	ChannelDiagnosticsMap               = channelDiagnosticsMap
	DeniedKernelKfunc                   = deniedKernelKfunc
	DeniedKernelKfuncLog                = deniedKernelKfuncLog
	ExtractModuleArchive                = extractModuleArchive
	Float32ToInt32                      = float32ToInt32
	Float32ToInt64                      = float32ToInt64
	Float32ToUint32                     = float32ToUint32
	Float64ToInt32                      = float64ToInt32
	Float64ToInt64                      = float64ToInt64
	Float64ToUint32                     = float64ToUint32
	FloatConversionVectors              = floatConversionVectors
	FloatNumericConversionEntries       = floatNumericConversionEntries
	FloatToSmallIntegerCases            = floatToSmallIntegerCases
	FormatInteger                       = formatInteger
	InspectedSectionSize                = inspectedSectionSize
	IntegerToFloat32Cases               = integerToFloat32Cases
	IntegerToFloat64Cases               = integerToFloat64Cases
	KfuncCall                           = kfuncCall
	LocalChannelMultipleReadyIsValid    = localChannelMultipleReadyIsValid
	MapsNames                           = mapsNames
	MaterializeModule                   = materializeModule
	NativeBoundedDynamicLocalChannel    = nativeBoundedDynamicLocalChannel
	NativeLocalChannelCloseDrain        = nativeLocalChannelCloseDrain
	NativeLocalChannelLengthCapacity    = nativeLocalChannelLengthCapacity
	NativeLocalChannelRangeClosedEmpty  = nativeLocalChannelRangeClosedEmpty
	NativeLocalChannelRangeClosedValues = nativeLocalChannelRangeClosedValues
	NativeRecoveredClosedChannelSend    = nativeRecoveredClosedChannelSend
	OverlaySinglePackageCase            = overlaySinglePackageCase
	ParseTxtarMap                       = parseTxtarMap
	ReadTestdataCase                    = readTestdataCase
	ResolveAsyncKfuncCalls              = resolveAsyncKfuncCalls
	ResolveAsyncKfuncIDs                = resolveAsyncKfuncIDs
	SmallIntegerToFloatCases            = smallIntegerToFloatCases
	StructOpsMapName                    = structOpsMapName
	TestCompileFile                     = testCompileFile
	VerifierHasUntypedArenaReturn       = verifierHasUntypedArenaReturn
	WriteTempRuraqModule                = writeTempRuraqModule
	WriteSyntheticKsockBTF              = writeSyntheticKsockBTF
	WriteSyntheticFileReaderBTF         = writeSyntheticFileReaderBTF
	XDPFilterPackets                    = xdpFilterPackets
)

func MapKeys[V any](values map[string]V) []string {
	return mapKeys(values)
}

func NativeLocalChannelRoundTrip[T comparable](source T, mutate func(*T)) LocalChannelOracleValue[T] {
	return nativeLocalChannelRoundTrip(source, mutate)
}

// CheckCPUv4Arith checks the instructions emitted for CPUv4ArithAndSwap.
func CheckCPUv4Arith(t *testing.T, insns asm.Instructions, want isa.ProbedFeatures) {
	t.Helper()
	var movsx, memsx, bswap, sdiv, smod bool
	for _, ins := range insns {
		class := ins.OpCode.Class()
		switch class {
		case asm.LdXClass:
			memsx = memsx || ins.OpCode.Mode() == asm.MemSXMode
		case asm.ALUClass, asm.ALU64Class:
			switch ins.OpCode.ALUOp() {
			case asm.MovSX8, asm.MovSX16, asm.MovSX32:
				movsx = true
			case asm.Swap:
				bswap = bswap || class == asm.ALU64Class
			case asm.SDiv:
				sdiv = true
			case asm.SMod:
				smod = true
			}
		case asm.Jump32Class:
			if ins.OpCode.JumpOp() == asm.Ja && !want.HasGOTOL {
				t.Fatal("unexpected long jump on portable target")
			}
		}
	}
	// Packet reads in this fixture are unsigned, with signed conversions
	// afterwards. MEMSX is optional when permitted and forbidden otherwise.
	if movsx != want.HasMOVSX || memsx && !want.HasMEMSX || bswap != want.HasBSWAP || sdiv != want.HasSDIV || smod != want.HasSDIV {
		t.Fatalf("CPUv4ArithAndSwap emitted movsx=%v memsx=%v bswap=%v sdiv=%v smod=%v for %+v", movsx, memsx, bswap, sdiv, smod, want)
	}
}

func TestCPUv4CodegenAndMapElemCount(t *testing.T) {
	t.Parallel()

	// Build a minimal synthetic BTF exposing bpf_dynptr_slice + bpf_map_sum_elem_count.
	voidProto := &btf.FuncProto{Return: &btf.Void{}}
	builder, err := btf.NewBuilder([]btf.Type{
		&btf.Func{Name: "bpf_dynptr_slice", Type: voidProto},
		&btf.Func{Name: "bpf_map_sum_elem_count", Type: voidProto},
	}, nil)
	if err != nil {
		t.Fatalf("btf.NewBuilder: %v", err)
	}
	rawBTF, err := builder.Marshal(nil, nil)
	if err != nil {
		t.Fatalf("builder.Marshal: %v", err)
	}
	mapBTF, err := btf.LoadSpecFromReader(bytes.NewReader(rawBTF))
	if err != nil {
		t.Fatalf("btf.LoadSpecFromReader: %v", err)
	}

	// Reuse the compiler and BTF to ensure each compilation has its own features.
	compiler := NewCompiler("ruraq.dev")
	compile := func(features isa.ProbedFeatures) []byte {
		t.Helper()
		const entry = "CPUv4ArithAndSwap"
		obj, err := compiler.CompileObject("testdata/numeric.go", entry, ebpf.XDP, &Options{
			License:        "Dual BSD/GPL",
			KernelBTF:      mapBTF,
			ProbedFeatures: features,
		})
		if err != nil {
			t.Fatal(err)
		}
		spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(obj))
		if err != nil {
			t.Fatal(err)
		}
		CheckCPUv4Arith(t, spec.Programs[entry].Instructions, features)
		return obj
	}
	objBytes := compile(isa.ProbedFeatures{HasMOVSX: true, HasMEMSX: true, HasBSWAP: true, HasSDIV: true, HasGOTOL: true})
	compile(isa.ProbedFeatures{HasSDIV: true})
	compile(isa.ProbedFeatures{HasSleepableSpinLock: true})
	compile(isa.ProbedFeatures{})

	// Verify VM execution of CPUv4 ELF matches edge case MinInt32/-1 and MinInt64/-1.
	pkt := make([]byte, 40)
	v8, v16 := int8(-128), int16(-32768)
	v32, d32 := int32(math.MinInt32), int32(-1)
	v64, d64 := int64(math.MinInt64), int64(-1)
	pkt[0] = byte(v8)
	binary.LittleEndian.PutUint16(pkt[2:4], uint16(v16))
	binary.LittleEndian.PutUint32(pkt[4:8], uint32(v32))
	binary.LittleEndian.PutUint32(pkt[8:12], uint32(d32))
	binary.LittleEndian.PutUint64(pkt[12:20], uint64(v64))
	binary.LittleEndian.PutUint64(pkt[20:28], uint64(d64))
	vmCtx := &isa.VMContext{Data: pkt}
	ret, err := isa.InterpretObject(objBytes, "CPUv4ArithAndSwap", vmCtx)
	if err != nil {
		t.Fatalf("InterpretObject(CPUv4ArithAndSwap): %v", err)
	}
	if ret != 2 { // XDP_PASS
		t.Fatalf("InterpretObject ret = %d, want 2", ret)
	}
	if got := binary.LittleEndian.Uint32(vmCtx.Data[8:12]); got != 0 {
		t.Fatalf("MinInt32 %% -1 = %d, want 0", got)
	}
	if got := binary.LittleEndian.Uint64(vmCtx.Data[12:20]); got != 0 {
		t.Fatalf("MinInt64 %% -1 = %d, want 0", got)
	}

	// len(m) on persistent hash map emits bpf_map_sum_elem_count when supported,
	// and rejects with a capability error on portable targets without it.
	if _, err := CompileObject("testdata/maps.go", "HashMapElemCount", ebpf.XDP, &Options{License: "Dual BSD/GPL"}); err == nil {
		t.Fatal("CompileObject(HashMapElemCount portable) succeeded, want capability error")
	}
	cntBytes, err := CompileObject("testdata/maps.go", "HashMapElemCount", ebpf.XDP, &Options{
		License:   "Dual BSD/GPL",
		KernelBTF: mapBTF,
	})
	if err != nil {
		t.Fatalf("CompileObject(HashMapElemCount): %v", err)
	}
	cntSpec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(cntBytes))
	if err != nil {
		t.Fatalf("LoadCollectionSpecFromReader(HashMapElemCount): %v", err)
	}
	foundSumKfunc := false
	for _, ins := range cntSpec.Programs["HashMapElemCount"].Instructions {
		if ins.IsKfuncCall() && ins.Reference() == "bpf_map_sum_elem_count" {
			foundSumKfunc = true
		}
	}
	if !foundSumKfunc {
		t.Fatal("HashMapElemCount did not emit bpf_map_sum_elem_count kfunc call")
	}

	// CurrentCgroupID lowers to asm.FnGetCurrentCgroupId.
	cgBytes, err := CompileObject("testdata/maps.go", "CurrentCgroupIDRead", ebpf.XDP, &Options{License: "Dual BSD/GPL"})
	if err != nil {
		t.Fatalf("CompileObject(CurrentCgroupIDRead): %v", err)
	}
	cgSpec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(cgBytes))
	if err != nil {
		t.Fatalf("LoadCollectionSpecFromReader(CurrentCgroupIDRead): %v", err)
	}
	foundCgHelper := false
	for _, ins := range cgSpec.Programs["CurrentCgroupIDRead"].Instructions {
		if ins.IsBuiltinCall() && asm.BuiltinFunc(ins.Constant) == asm.FnGetCurrentCgroupId {
			foundCgHelper = true
		}
	}
	if !foundCgHelper {
		t.Fatal("CurrentCgroupIDRead did not emit FnGetCurrentCgroupId helper call")
	}

	// uprobe.multi.s and uretprobe.multi.s contracts are sleepable AttachTraceUprobeMulti.
	for _, sec := range []string{"uprobe.multi.s/bin/sh:main", "uretprobe.multi.s/bin/sh:main"} {
		c, ok := mir.LookupContractBySection(sec)
		if !ok {
			t.Fatalf("LookupContractBySection(%q) not found", sec)
		}
		if c.ProgType != ebpf.Kprobe || c.AttachType != ebpf.AttachTraceUprobeMulti || c.Flags&mir.ContractSleepable == 0 {
			t.Fatalf("LookupContractBySection(%q) = %+v, want Kprobe + AttachTraceUprobeMulti + ContractSleepable", sec, c)
		}
	}

	// kprobe.session contract uses AttachTraceKprobeSession.
	sess, ok := mir.LookupContractBySection("kprobe.session/do_sys_openat2")
	if !ok {
		t.Fatal("LookupContractBySection(kprobe.session/do_sys_openat2) not found")
	}
	if sess.ProgType != ebpf.Kprobe || sess.AttachType != ebpf.AttachTraceKprobeSession {
		t.Fatalf("LookupContractBySection(kprobe.session) = %+v, want Kprobe + AttachTraceKprobeSession", sess)
	}

	// IsNullableBTFParamName detects __nullable suffix on tp_btf parameters.
	if !check.IsNullableBTFParamName("skb__nullable") || check.IsNullableBTFParamName("skb") {
		t.Fatal("IsNullableBTFParamName mismatch")
	}

	// uprobe.session contract uses AttachTraceUprobeMulti and allows target slashes.
	upSess, ok := mir.LookupContractBySection("uprobe.session/bin/sh:main")
	if !ok {
		t.Fatal("LookupContractBySection(uprobe.session/bin/sh:main) not found")
	}
	if upSess.ProgType != ebpf.Kprobe || upSess.AttachType != ebpf.AttachTraceUprobeMulti {
		t.Fatalf("LookupContractBySection(uprobe.session) = %+v, want Kprobe + AttachTraceUprobeMulti", upSess)
	}

	// Verify tracing/sleepable contracts and extended data sections.
	for _, tc := range []struct {
		sec    string
		prog   ebpf.ProgramType
		attach ebpf.AttachType
	}{
		{"fsession/do_sys_openat2", ebpf.Tracing, ebpf.AttachTraceFSession},
		{"fentry.multi/do_sys_openat2", ebpf.Tracing, ebpf.AttachTraceFEntry},
		{"fexit.multi/do_sys_openat2", ebpf.Tracing, ebpf.AttachTraceFExit},
		{"fsession.multi/do_sys_openat2", ebpf.Tracing, ebpf.AttachTraceFSession},
		{"tracepoint.s/sched/sched_switch", ebpf.TracePoint, ebpf.AttachNone},
		{"raw_tp.s/sched_switch", ebpf.RawTracepoint, ebpf.AttachNone},
	} {
		c, ok := mir.LookupContractBySection(tc.sec)
		if !ok {
			t.Fatalf("LookupContractBySection(%q) not found", tc.sec)
		}
		if c.ProgType != tc.prog || c.AttachType != tc.attach {
			t.Fatalf("LookupContractBySection(%q) = (%v, %v), want (%v, %v)", tc.sec, c.ProgType, c.AttachType, tc.prog, tc.attach)
		}
	}
	for _, sec := range []string{".percpu.data", ".percpu.bss", ".arena.data", ".data.rel.ro", ".rodata.str"} {
		if !obj.ValidDataSectionName(sec) {
			t.Fatalf("ValidDataSectionName(%q) = false, want true", sec)
		}
	}
}

func TestRingPayloadForwarding(t *testing.T) {
	for _, tc := range []struct {
		entry    string
		min, max int
	}{
		{"RingPayloadSend", 0, 4},   // Only the 16-byte comm snapshot may be copied.
		{"RingPayloadReused", 6, 6}, // Reused storage keeps the full copy.
		{"RingWordsSend", 0, 0},
	} {
		t.Run(tc.entry, func(t *testing.T) {
			spec, err := testCompileCollection("testdata/maps.go", tc.entry, ebpf.XDP)
			if err != nil {
				t.Fatal(err)
			}
			reserved, loads, submits := false, 0, 0
			for _, ins := range spec.Programs[tc.entry].Instructions {
				if ins.IsBuiltinCall() {
					switch asm.BuiltinFunc(ins.Constant) {
					case asm.FnRingbufReserve:
						reserved = true
					case asm.FnRingbufSubmit:
						reserved = false
						submits++
					}
				}
				if reserved && ins.OpCode.Class() == asm.LdXClass {
					loads++
				}
			}
			if submits != 1 || loads < tc.min || loads > tc.max {
				t.Fatalf("submits=%d payload loads=%d, want 1 and [%d,%d]", submits, loads, tc.min, tc.max)
			}
		})
	}
}

func TestCompilePackageELFsKeepsPrivateStringPoolsSeparate(t *testing.T) {
	dir := filepath.Join(materializeModule(t, "private_strings"), "app", "kernel")
	objects, err := CompilePackageELFs(dir, nil, "", &Options{License: "GPL"})
	if err != nil {
		t.Fatal(err)
	}
	spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(objects[0].Object))
	if err != nil {
		t.Fatal(err)
	}
	for _, tc := range []struct{ entry, literal string }{{"First", "abc"}, {"Second", "xyz"}} {
		found := false
		for name, m := range spec.Maps {
			if !strings.HasPrefix(name, ".rodata.") || !referencesMap(spec.Programs[tc.entry].Instructions, name) {
				continue
			}
			if len(m.Contents) == 1 && bytes.Equal(m.Contents[0].Value.([]byte), []byte(tc.literal+"\x00")) {
				found = true
			}
		}
		if !found || !referencesMap(spec.Programs[tc.entry].Instructions, "Output") {
			t.Fatalf("%s: lost private literal or shared output map", tc.entry)
		}
	}
}

func TestCompileCommLargeFrame(t *testing.T) {
	spec, err := testCompileCollection("testdata/objects.go", "TaskCommLargeFrame", ebpf.Syscall)
	if err != nil {
		t.Fatal(err)
	}
	for name, m := range spec.Maps {
		if m.Type == ebpf.PerCPUArray {
			t.Fatalf("sleepable local was promoted to shared scratch: %s", name)
		}
	}
}

func TestFrameAccountingReconcilesAcrossCompileObjects(t *testing.T) {
	reqs := compileBenchmarkRequests(t)
	comp := newCompiler()
	for _, item := range reqs {
		plain, err := comp.compileObject(item.path, item.entry, item.kind, item.opts)
		if err != nil {
			t.Fatalf("compileObject(%s): %v", item.entry, err)
		}
		measured, fns, err := comp.compileObjectWithMetrics(item.path, item.entry, item.kind, item.opts)
		if err != nil {
			t.Fatalf("compileObjectWithMetrics(%s): %v", item.entry, err)
		}
		if !bytes.Equal(plain, measured) {
			t.Fatalf("%s: diagnostics altered emitted ELF bytes (%d vs %d)", item.entry, len(plain), len(measured))
		}
		for _, fn := range fns {
			if err := fn.Frame.Reconcile(); err != nil {
				t.Fatalf("%s/%s: %v", item.entry, fn.Function, err)
			}
			if fn.Frame.FinalBytes != fn.StackBytes {
				t.Fatalf("%s/%s: frame final %d != StackBytes %d", item.entry, fn.Function, fn.Frame.FinalBytes, fn.StackBytes)
			}
		}
	}
}

func TestErrnoReturnPropagation(t *testing.T) {
	btfSpec := writeSyntheticKsockBTF(t)
	src := `package sample

import (
	"io"
	"net"
	"net/netip"
	"syscall"

	"ruraq.dev"
)

func DialExplicitEINVAL(_ *ruraq.Syscall) error {
	var invalid netip.AddrPort
	conn, err := net.DialUDP("udp", nil, net.UDPAddrFromAddrPort(invalid))
	if err != nil {
		return syscall.EINVAL
	}
	conn.Close()
	return nil
}

func DialReturnErr(_ *ruraq.Syscall) error {
	var invalid netip.AddrPort
	conn, err := net.DialUDP("udp", nil, net.UDPAddrFromAddrPort(invalid))
	if err != nil {
		return err
	}
	conn.Close()
	return nil
}

func DialReturnErrWithDefer(_ *ruraq.Syscall) error {
	var invalid netip.AddrPort
	conn, err := net.DialUDP("udp", nil, net.UDPAddrFromAddrPort(invalid))
	if err != nil {
		return err
	}
	defer conn.Close()
	return nil
}

func DialLocalCopyAndJoin(_ *ruraq.Syscall) error {
	var invalid netip.AddrPort
	var out error
	conn, err := net.DialUDP("udp", nil, net.UDPAddrFromAddrPort(invalid))
	if err != nil {
		out = err
	} else {
		conn.Close()
		out = syscall.EAGAIN
	}
	return out
}

func ProbeReadUserReturnErr(_ *ruraq.Syscall) error {
	_, err := ruraq.ProbeReadUser[uint64](0)
	if err != nil {
		return err
	}
	return nil
}

func WriteReturnErr(_ *ruraq.Syscall) error {
	var invalid netip.AddrPort
	conn, err := net.DialUDP("udp", nil, net.UDPAddrFromAddrPort(invalid))
	if err != nil {
		return syscall.EIO
	}
	var buf [4]byte
	_, werr := conn.Write(buf[:])
	conn.Close()
	if werr != nil {
		return werr
	}
	return nil
}

func MixedSafeFirstThenEOF(_ *ruraq.Syscall) error {
	var invalid netip.AddrPort
	conn, err := net.DialUDP("udp", nil, net.UDPAddrFromAddrPort(invalid))
	if err != nil {
		return err
	}
	conn.Close()
	return io.EOF
}

func MixedSafeAndWritePhiA(_ *ruraq.Syscall) error {
	var invalid netip.AddrPort
	conn, err := net.DialUDP("udp", nil, net.UDPAddrFromAddrPort(invalid))
	var out error
	if err != nil {
		out = err
	} else {
		var buf [4]byte
		_, werr := conn.Write(buf[:])
		conn.Close()
		out = werr
	}
	return out
}

func MixedSafeAndWritePhiB(_ *ruraq.Syscall) error {
	var invalid netip.AddrPort
	conn, err := net.DialUDP("udp", nil, net.UDPAddrFromAddrPort(invalid))
	var out error
	if err == nil {
		var buf [4]byte
		_, werr := conn.Write(buf[:])
		conn.Close()
		out = werr
	} else {
		out = err
	}
	return out
}

func OutOfRangeErrno(_ *ruraq.Syscall) error {
	return syscall.Errno(4096)
}

func EOFReturnErr(_ *ruraq.Syscall) error {
	return io.EOF
}

func LeakedConnWithValidErr(_ *ruraq.Syscall) error {
	var invalid netip.AddrPort
	conn, err := net.DialUDP("udp", nil, net.UDPAddrFromAddrPort(invalid))
	if err != nil {
		return err
	}
	_ = conn
	return nil
}

func TaskCommReturnErr(_ *ruraq.Syscall, task *ruraq.Task) error {
	if task == nil {
		return nil
	}
	_, err := task.Comm()
	if err != nil {
		return err
	}
	return nil
}

func TaskReadUserSentinelErr(_ *ruraq.Syscall, task *ruraq.Task) error {
	if task == nil {
		return nil
	}
	var buf [8]byte
	if err := task.ReadUser(buf[:], 0); err != nil {
		return err
	}
	return nil
}

func EscapedLocalSlotErr(_ *ruraq.Syscall) error {
	var invalid netip.AddrPort
	var out error
	p := &out
	conn, err := net.DialUDP("udp", nil, net.UDPAddrFromAddrPort(invalid))
	if err != nil {
		*p = err
	} else {
		conn.Close()
	}
	var escape *error
	if invalid.IsValid() {
		escape = p
	}
	if escape != nil {
		return *escape
	}
	return out
}

func NonErrnoHookWithValidErr(_ *ruraq.XDP) error {
	_, err := ruraq.ProbeReadUser[uint64](0)
	if err != nil {
		return err
	}
	return nil
}

//ruraq:section lsm/mmap_addr
func LSMOverridePriorWithValidErr(_ uint64, prev int32) error {
	_, err := ruraq.ProbeReadUser[uint64](0)
	if err != nil {
		return err
	}
	if prev != 0 {
		return syscall.Errno(-prev)
	}
	return nil
}

//ruraq:section lsm/mmap_addr
func LSMPreservePriorThenValidErr(_ uint64, prev int32) error {
	if prev != 0 {
		return syscall.Errno(-prev)
	}
	_, err := ruraq.ProbeReadUser[uint64](0)
	if err != nil {
		return err
	}
	return nil
}
`
	modDir := writeTempRuraqModule(t, map[string]string{"errno.go": src})
	srcPath := filepath.Join(modDir, "errno.go")

	lsmRef := entryABIReference(t, &btf.Func{
		Name: "bpf_lsm_mmap_addr", Linkage: btf.GlobalFunc,
		Type: &btf.FuncProto{
			Params: []btf.FuncParam{{Name: "addr", Type: &btf.Int{Name: "unsigned long", Size: 8, Encoding: btf.Unsigned}}},
			Return: &btf.Int{Name: "int", Size: 4, Encoding: btf.Signed},
		},
	})
	opts := &Options{License: "GPL", KernelBTF: btfSpec}
	lsmOpts := &Options{License: "GPL", KernelBTF: lsmRef, Section: "lsm/mmap_addr"}
	for _, name := range []string{
		"DialExplicitEINVAL",
		"DialReturnErr",
		"DialReturnErrWithDefer",
		"DialLocalCopyAndJoin",
		"ProbeReadUserReturnErr",
		"TaskCommReturnErr",
	} {
		if _, err := newCompiler().CompileObject(srcPath, name, ebpf.Syscall, opts); err != nil {
			t.Fatalf("%s compile failed: %v", name, err)
		}
	}
	if _, err := newCompiler().CompileObject(srcPath, "LSMPreservePriorThenValidErr", ebpf.LSM, lsmOpts); err != nil {
		t.Fatalf("LSMPreservePriorThenValidErr compile failed: %v", err)
	}

	negCases := []struct {
		name     string
		progType ebpf.ProgramType
		opts     *Options
		want     string
	}{
		{"WriteReturnErr", ebpf.Syscall, opts, "UDPConn.Write may contain io.ErrShortWrite"},
		{"TaskReadUserSentinelErr", ebpf.Syscall, opts, "Task.ReadUser may contain unavailable"},
		{"MixedSafeFirstThenEOF", ebpf.Syscall, opts, "entry error must be nil or syscall.Errno"},
		{"MixedSafeAndWritePhiA", ebpf.Syscall, opts, "UDPConn.Write may contain io.ErrShortWrite"},
		{"MixedSafeAndWritePhiB", ebpf.Syscall, opts, "UDPConn.Write may contain io.ErrShortWrite"},
		{"OutOfRangeErrno", ebpf.Syscall, opts, "outside the proven range 0..4095"},
		{"EOFReturnErr", ebpf.Syscall, opts, "entry error must be nil or syscall.Errno"},
		{"EscapedLocalSlotErr", ebpf.Syscall, opts, "entry error must be nil or syscall.Errno"},
		{"LeakedConnWithValidErr", ebpf.Syscall, opts, "release"},
		{"NonErrnoHookWithValidErr", ebpf.XDP, opts, "XDP entry must be"},
		{"LSMOverridePriorWithValidErr", ebpf.LSM, lsmOpts, "previous decision"},
	}
	for _, tc := range negCases {
		_, err := newCompiler().CompileObject(srcPath, tc.name, tc.progType, tc.opts)
		if err == nil || !strings.Contains(err.Error(), tc.want) {
			t.Fatalf("%s compile err = %v, want substring %q", tc.name, err, tc.want)
		}
	}

	// Verify the analyzer path makes the exact same accept/reject decisions.
	anSrc := `package sample

import (
	"io"
	"net"
	"net/netip"
	"syscall"

	"ruraq.dev"
)

func DialExplicitEINVAL(_ *ruraq.Syscall) error {
	var invalid netip.AddrPort
	conn, err := net.DialUDP("udp", nil, net.UDPAddrFromAddrPort(invalid))
	if err != nil {
		return syscall.EINVAL
	}
	conn.Close()
	return nil
}

func DialReturnErr(_ *ruraq.Syscall) error {
	var invalid netip.AddrPort
	conn, err := net.DialUDP("udp", nil, net.UDPAddrFromAddrPort(invalid))
	if err != nil {
		return err
	}
	conn.Close()
	return nil
}

func ProbeReadUserReturnErr(_ *ruraq.Syscall) error {
	_, err := ruraq.ProbeReadUser[uint64](0)
	if err != nil {
		return err
	}
	return nil
}

func WriteReturnErr(_ *ruraq.Syscall) error {
	var invalid netip.AddrPort
	conn, err := net.DialUDP("udp", nil, net.UDPAddrFromAddrPort(invalid))
	if err != nil {
		return syscall.EIO
	}
	var buf [4]byte
	_, werr := conn.Write(buf[:])
	conn.Close()
	if werr != nil {
		return werr // want "result 1 of UDPConn.Write may contain io.ErrShortWrite"
	}
	return nil
}

func EOFReturnErr(_ *ruraq.Syscall) error {
	return io.EOF // want "entry error must be nil or syscall.Errno"
}
`
	anDir := writeTempRuraqModule(t, map[string]string{"errno.go": anSrc})
	analysistest.Run(t, anDir, Analyzer, ".")
}

func TestErrnoReturnPropagationInterprocedural(t *testing.T) {
	btfSpec := writeSyntheticKsockBTF(t)
	src := `package sample

import (
	"io"
	"net"
	"net/netip"
	"syscall"

	"ruraq.dev"
)

//go:noinline
func forwardNoInline(err error) error {
	return err
}

//go:noinline
func twoLevelNoInline(err error) error {
	return forwardNoInline(err)
}

//go:noinline
func paramOrEINVALNoInline(err error) error {
	if err != nil {
		return err
	}
	return syscall.EINVAL
}

func readSwapped() (error, uint64) {
	v, err := ruraq.ProbeReadUser[uint64](0)
	return err, v
}

func DirectWrapperNoInline(_ *ruraq.Syscall) error {
	var invalid netip.AddrPort
	conn, err := net.DialUDP("udp", nil, net.UDPAddrFromAddrPort(invalid))
	if err != nil {
		return forwardNoInline(err)
	}
	conn.Close()
	return nil
}

func TwoLevelWrapperNoInline(_ *ruraq.Syscall) error {
	_, err := ruraq.ProbeReadUser[uint64](0)
	if err != nil {
		return twoLevelNoInline(err)
	}
	return nil
}

func ParamOrEINVALWrapperNoInline(_ *ruraq.Syscall) error {
	_, err := ruraq.ProbeReadUser[uint64](0)
	return paramOrEINVALNoInline(err)
}

func ReorderedTupleWrapper(_ *ruraq.Syscall) error {
	err, _ := readSwapped()
	if err != nil {
		return err
	}
	return nil
}

func ForwardUnsafeEOFNoInline(_ *ruraq.Syscall) error {
	return forwardNoInline(io.EOF)
}

func ForwardUnsafeWriteNoInline(_ *ruraq.Syscall) error {
	var invalid netip.AddrPort
	conn, err := net.DialUDP("udp", nil, net.UDPAddrFromAddrPort(invalid))
	if err != nil {
		return syscall.EIO
	}
	var buf [4]byte
	_, werr := conn.Write(buf[:])
	conn.Close()
	if werr != nil {
		return forwardNoInline(werr)
	}
	return nil
}

func ParamOrEINVALWithEOFNoInline(_ *ruraq.Syscall) error {
	return paramOrEINVALNoInline(io.EOF)
}
`
	modDir := writeTempRuraqModule(t, map[string]string{"wrap.go": src})
	srcPath := filepath.Join(modDir, "wrap.go")
	opts := &Options{License: "GPL", KernelBTF: btfSpec}

	for _, name := range []string{
		"DirectWrapperNoInline",
		"TwoLevelWrapperNoInline",
		"ParamOrEINVALWrapperNoInline",
		"ReorderedTupleWrapper",
	} {
		if _, err := newCompiler().CompileObject(srcPath, name, ebpf.Syscall, opts); err != nil {
			t.Fatalf("%s compile failed: %v", name, err)
		}
	}

	for _, tc := range []struct {
		name string
		want string
	}{
		{"ForwardUnsafeEOFNoInline", "entry error must be nil or syscall.Errno"},
		{"ForwardUnsafeWriteNoInline", "UDPConn.Write may contain io.ErrShortWrite"},
		{"ParamOrEINVALWithEOFNoInline", "entry error must be nil or syscall.Errno"},
	} {
		_, err := newCompiler().CompileObject(srcPath, tc.name, ebpf.Syscall, opts)
		if err == nil || !strings.Contains(err.Error(), tc.want) {
			t.Fatalf("%s compile err = %v, want substring %q", tc.name, err, tc.want)
		}
	}

	// Verify Analyzer (which runs without inlining) makes identical decisions
	// including call-site isolation when forward() is called with both safe and
	// unsafe arguments in the same package.
	anSrc := `package sample

import (
	"io"
	"net"
	"net/netip"
	"syscall"

	"ruraq.dev"
)

func forward(err error) error { return err }

func twoLevel(err error) error { return forward(err) }

func readSwapped() (error, uint64) {
	v, err := ruraq.ProbeReadUser[uint64](0)
	return err, v
}

func SafeForward(_ *ruraq.Syscall) error {
	_, err := ruraq.ProbeReadUser[uint64](0)
	if err != nil {
		return twoLevel(err)
	}
	return nil
}

func SafeReordered(_ *ruraq.Syscall) error {
	err, _ := readSwapped()
	if err != nil {
		return err
	}
	return nil
}

func UnsafeForwardEOF(_ *ruraq.Syscall) error {
	return forward(io.EOF) // want "entry error must be nil or syscall.Errno"
}

func UnsafeForwardWrite(_ *ruraq.Syscall) error {
	var invalid netip.AddrPort
	conn, err := net.DialUDP("udp", nil, net.UDPAddrFromAddrPort(invalid))
	if err != nil {
		return syscall.EIO
	}
	var buf [4]byte
	_, werr := conn.Write(buf[:])
	conn.Close()
	if werr != nil {
		return forward(werr) // want "result 1 of UDPConn.Write may contain io.ErrShortWrite"
	}
	return nil
}
`
	anDir := writeTempRuraqModule(t, map[string]string{"wrap.go": anSrc})
	analysistest.Run(t, anDir, Analyzer, ".")
}

func TestErrnoReturnPropagationVMHarness(t *testing.T) {
	btfSpec := writeSyntheticKsockBTF(t)
	src := `package sample

import (
	"net"
	"net/netip"
	"sync/atomic"

	"ruraq.dev"
)

type Destination struct {
	IP   [4]byte
	Port uint16
}

type Slot struct {
	Conn atomic.Pointer[net.UDPConn]
}

var (
	Dst    [1]Destination
	Socket [1]Slot
)

//go:noinline
func forwardErr(err error) error {
	return err
}

func Setup(_ *ruraq.Syscall) error {
	dst := Dst[0]
	addr := netip.AddrPortFrom(netip.AddrFrom4(dst.IP), dst.Port)
	conn, err := net.DialUDP("udp", nil, net.UDPAddrFromAddrPort(addr))
	if err != nil {
		return err
	}
	if old := Socket[0].Conn.Swap(conn); old != nil {
		old.Close()
	}
	return nil
}

func SetupWrapped(_ *ruraq.Syscall) error {
	dst := Dst[0]
	addr := netip.AddrPortFrom(netip.AddrFrom4(dst.IP), dst.Port)
	conn, err := net.DialUDP("udp", nil, net.UDPAddrFromAddrPort(addr))
	if err != nil {
		return forwardErr(err)
	}
	if old := Socket[0].Conn.Swap(conn); old != nil {
		old.Close()
	}
	return nil
}
`
	modDir := writeTempRuraqModule(t, map[string]string{"setup.go": src})
	srcPath := filepath.Join(modDir, "setup.go")
	opts := &Options{License: "GPL", KernelBTF: btfSpec}

	setupELF, err := newCompiler().CompileObject(srcPath, "Setup", ebpf.Syscall, opts)
	if err != nil {
		t.Fatalf("compile Setup: %v", err)
	}
	wrappedELF, err := newCompiler().CompileObject(srcPath, "SetupWrapped", ebpf.Syscall, opts)
	if err != nil {
		t.Fatalf("compile SetupWrapped: %v", err)
	}

	makeMaps := func(ip [4]byte, port uint16, initialSlot uint64) map[string]*isa.VMMap {
		dstRaw := make([]byte, 8)
		copy(dstRaw[0:4], ip[:])
		binary.LittleEndian.PutUint16(dstRaw[4:6], port)
		sockRaw := make([]byte, 8)
		binary.LittleEndian.PutUint64(sockRaw[0:8], initialSlot)
		return map[string]*isa.VMMap{
			"Dst":    {Type: ebpf.Array, KeySize: 4, ValueSize: 8, MaxEntries: 1, Raw: dstRaw},
			"Socket": {Type: ebpf.Array, KeySize: 4, ValueSize: 8, MaxEntries: 1, Raw: sockRaw},
		}
	}

	// Synthetic VM test double for bpf_ksock_create/connect/release verifying
	// dynamic kernel error propagation, single release, and slot preservation.
	t.Run("CreateFailsENOMEM", func(t *testing.T) {
		maps := makeMaps([4]byte{127, 0, 0, 1}, 5140, 0x1111)
		var connectCalls int
		var released []uint64
		ctx := &isa.VMContext{
			Maps: maps,
			Kfunc: func(name string, r1, r2, r3, r4, r5 uint64, mem func(uint64, int) ([]byte, bool)) (uint64, bool) {
				switch name {
				case "bpf_ksock_create":
					b, ok := mem(r3, 4)
					if !ok {
						t.Fatalf("bpf_ksock_create err_out memory unresolvable")
					}
					v := int32(-12) // -ENOMEM
					binary.LittleEndian.PutUint32(b, uint32(v))
					return 0, true
				case "bpf_ksock_connect":
					connectCalls++
					return 0, true
				case "bpf_ksock_release":
					released = append(released, r1)
					return 0, true
				}
				return 0, false
			},
		}
		ret, err := isa.InterpretObject(setupELF, "Setup", ctx)
		if err != nil {
			t.Fatalf("InterpretObject(Setup): %v", err)
		}
		if got, want := int32(ret), int32(-12); got != want {
			t.Fatalf("Setup() = %d, want %d (-ENOMEM)", got, want)
		}
		if connectCalls != 0 {
			t.Fatalf("bpf_ksock_connect calls = %d, want 0", connectCalls)
		}
		if len(released) != 0 {
			t.Fatalf("bpf_ksock_release calls = %v, want none", released)
		}
		if got := binary.LittleEndian.Uint64(maps["Socket"].Raw); got != 0x1111 {
			t.Fatalf("Socket[0].Conn = %#x, want unchanged 0x1111", got)
		}
	})

	t.Run("ConnectFailsENETUNREACHReleasesOnceAndPreservesSlot", func(t *testing.T) {
		maps := makeMaps([4]byte{127, 0, 0, 1}, 5140, 0x1111)
		const newHandle = uint64(0x2222)
		var released []uint64
		ctx := &isa.VMContext{
			Maps: maps,
			Kfunc: func(name string, r1, r2, r3, r4, r5 uint64, mem func(uint64, int) ([]byte, bool)) (uint64, bool) {
				switch name {
				case "bpf_ksock_create":
					return newHandle, true
				case "bpf_ksock_connect":
					if r1 != newHandle {
						t.Fatalf("bpf_ksock_connect handle = %#x, want %#x", r1, newHandle)
					}
					v := int64(-101) // -ENETUNREACH
					return uint64(v), true
				case "bpf_ksock_release":
					released = append(released, r1)
					return 0, true
				}
				return 0, false
			},
		}
		ret, err := isa.InterpretObject(setupELF, "Setup", ctx)
		if err != nil {
			t.Fatalf("InterpretObject(Setup): %v", err)
		}
		if got, want := int32(ret), int32(-101); got != want {
			t.Fatalf("Setup() = %d, want %d (-ENETUNREACH)", got, want)
		}
		if len(released) != 1 || released[0] != newHandle {
			t.Fatalf("bpf_ksock_release calls = %#x, want [%#x]", released, newHandle)
		}
		if got := binary.LittleEndian.Uint64(maps["Socket"].Raw); got != 0x1111 {
			t.Fatalf("Socket[0].Conn = %#x, want unchanged 0x1111", got)
		}
	})

	t.Run("SuccessfulReplacementPublishesOnceAndReleasesPrevious", func(t *testing.T) {
		maps := makeMaps([4]byte{127, 0, 0, 1}, 5140, 0x1111)
		const newHandle = uint64(0x3333)
		var released []uint64
		ctx := &isa.VMContext{
			Maps: maps,
			Kfunc: func(name string, r1, r2, r3, r4, r5 uint64, mem func(uint64, int) ([]byte, bool)) (uint64, bool) {
				switch name {
				case "bpf_ksock_create":
					return newHandle, true
				case "bpf_ksock_connect":
					return 0, true
				case "bpf_ksock_release":
					released = append(released, r1)
					return 0, true
				}
				return 0, false
			},
		}
		ret, err := isa.InterpretObject(setupELF, "Setup", ctx)
		if err != nil {
			t.Fatalf("InterpretObject(Setup): %v", err)
		}
		if int32(ret) != 0 {
			t.Fatalf("Setup() = %d, want 0", int32(ret))
		}
		if got := binary.LittleEndian.Uint64(maps["Socket"].Raw); got != newHandle {
			t.Fatalf("Socket[0].Conn = %#x, want %#x", got, newHandle)
		}
		if len(released) != 1 || released[0] != 0x1111 {
			t.Fatalf("bpf_ksock_release calls = %#x, want [0x1111]", released)
		}
	})

	t.Run("NoInlineSubprogramPreservesErrnoAcrossCallBoundary", func(t *testing.T) {
		maps := makeMaps([4]byte{127, 0, 0, 1}, 5140, 0x1111)
		const newHandle = uint64(0x4444)
		var released []uint64
		ctx := &isa.VMContext{
			Maps: maps,
			Kfunc: func(name string, r1, r2, r3, r4, r5 uint64, mem func(uint64, int) ([]byte, bool)) (uint64, bool) {
				switch name {
				case "bpf_ksock_create":
					return newHandle, true
				case "bpf_ksock_connect":
					v := int64(-101) // -ENETUNREACH
					return uint64(v), true
				case "bpf_ksock_release":
					released = append(released, r1)
					return 0, true
				}
				return 0, false
			},
		}
		ret, err := isa.InterpretObject(wrappedELF, "SetupWrapped", ctx)
		if err != nil {
			t.Fatalf("InterpretObject(SetupWrapped): %v", err)
		}
		if got, want := int32(ret), int32(-101); got != want {
			t.Fatalf("SetupWrapped() = %d, want %d (-ENETUNREACH)", got, want)
		}
		if len(released) != 1 || released[0] != newHandle {
			t.Fatalf("bpf_ksock_release calls = %#x, want [%#x]", released, newHandle)
		}
		if got := binary.LittleEndian.Uint64(maps["Socket"].Raw); got != 0x1111 {
			t.Fatalf("Socket[0].Conn = %#x, want unchanged 0x1111", got)
		}
	})
}

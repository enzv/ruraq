// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package internal

import (
	"bytes"
	"context"
	"encoding/binary"
	"encoding/json"
	"errors"
	"fmt"
	"go/types"
	goversion "go/version"
	"io"
	"net"
	"os"
	"os/exec"
	"path/filepath"
	"reflect"
	"runtime"
	"strings"
	"sync"
	"testing"
	"time"
	"unsafe"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/asm"
	"github.com/cilium/ebpf/btf"

	"ruraq.dev/internal/mir"
	"github.com/cilium/ebpf/features"
	"github.com/cilium/ebpf/link"
	"github.com/cilium/ebpf/ringbuf"
	"golang.org/x/sys/unix"
	"golang.org/x/tools/go/analysis/analysistest"
	"golang.org/x/tools/txtar"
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
		{"unsupported variant", ebpf.RawTracepoint, "raw_tp.s/sys_enter", `ruraq: section "raw_tp.s/sys_enter" is incompatible with raw_tracepoint programs`},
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
	const source = "testdata/tracepoint.go"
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
		{source: "testdata/tc.go", entry: "TCPolicy"},
		{source: "testdata/tc.go", entry: "TCDNAT"},
		{source: "testdata/tc.go", entry: "TCReverseNAT"},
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
	hook, err := testCompileCollection("testdata/tc.go", "TCHook", ebpf.SchedCLS)
	if err != nil {
		t.Fatal(err)
	}
	if hook.Maps["TCHookHits"] == nil || hook.Maps["TCHookHits"].Type != ebpf.Array {
		t.Fatalf("TC hook map = %#v", hook.Maps)
	}
}

func TestCompileFileIsDeterministic(t *testing.T) {
	first, err := CompileFile("testdata/control_flow.go", "ParallelAssignmentCycle", ebpf.XDP)
	if err != nil {
		t.Fatal(err)
	}
	second, err := CompileFile("testdata/control_flow.go", "ParallelAssignmentCycle", ebpf.XDP)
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
	first, err := CompileCollection("testdata/bpf_maps.go", "EmitEvent", ebpf.TracePoint)
	if err != nil {
		t.Fatal(err)
	}
	second, err := CompileCollection("testdata/bpf_maps.go", "EmitEvent", ebpf.TracePoint)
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
			_, err := CompileCollection("testdata/tracepoint.go", "TracepointRingbufEvent", ebpf.TracePoint)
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
		{source: "testdata/semantic.go", entry: "ContextDereference", want: "pointer dereferences are not supported"},
		{source: "testdata/semantic.go", entry: "DynamicPrintk", want: "print requires a constant string"},
		{source: "testdata/recursion.go", entry: "RecursiveCall", want: "recursive calls are not supported"},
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
	first, err := testCompileFile("testdata/xdp.go", "XDPFilterMarker", ebpf.XDP)
	if err != nil {
		t.Fatal(err)
	}
	second, err := testCompileFile("testdata/xdp.go", "XDPFilterMarker", ebpf.XDP)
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
	program, err := testCompileFile("testdata/tracepoint.go", "TracepointRingbufEvent", ebpf.XDP)
	if err == nil || program != nil || !strings.Contains(err.Error(), "not requested program type XDP") {
		t.Fatalf("CompileFile() = (%v, %v), want XDP signature error", program, err)
	}
}

func TestCompileFileRequiresEntryInNamedFile(t *testing.T) {
	spec, err := testCompileFile("testdata/tracepoint.go", "TracepointProcessEvent", ebpf.TracePoint)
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
			path:  "testdata/tracepoint.go",
			entry: "TracepointRingbufEvent",
			kind:  ebpf.TracePoint,
			opts:  &Options{License: "GPL"},
		},
		{
			name:  "XDP",
			path:  "testdata/xdp.go",
			entry: "XDPFilterMarker",
			kind:  ebpf.XDP,
			opts:  &Options{License: "GPL"},
		},
		{
			name:  "TC",
			path:  "testdata/tc.go",
			entry: "TCPolicy",
			kind:  ebpf.SchedCLS,
			opts:  &Options{License: "GPL"},
		},
		{
			name:  "implicit map BTF",
			path:  "testdata/bpf_maps.go",
			entry: "ArrayUpdate",
			kind:  ebpf.TracePoint,
			opts:  &Options{License: "GPL"},
		},
		{
			name:  "CO-RE map output",
			path:  "testdata/core_task_portability.go",
			entry: "CoreTaskPortability",
			kind:  ebpf.TracePoint,
			opts:  &Options{License: "GPL", EnableCORE: true},
		},
		{
			name:  "generic signed instance",
			path:  "testdata/generics.go",
			entry: "GenericMaxSigned",
			kind:  ebpf.XDP,
			opts:  &Options{License: "GPL"},
		},
		{
			name:  "generic unsigned instance",
			path:  "testdata/generics.go",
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

	if _, err := compiler.CompileObject("testdata/tracepoint.go", "TracepointProcessEvent", ebpf.TracePoint, &Options{License: "GPL"}); err == nil || !strings.Contains(err.Error(), "not declared") {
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
		{name: "BTF map relocations", source: "testdata/bpf_maps.go", entry: "ArrayUpdate", program: ebpf.TracePoint},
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
		{path: "testdata/tracepoint.go", entry: "TracepointRingbufEvent", kind: ebpf.TracePoint, opts: &Options{License: "GPL"}},
		{path: "testdata/xdp.go", entry: "XDPFilterMarker", kind: ebpf.XDP, opts: &Options{License: "GPL"}},
		{path: "testdata/control_flow.go", entry: "DynamicBoundedLoop", kind: ebpf.XDP, opts: &Options{License: "GPL"}},
		{path: "testdata/control_flow.go", entry: "DynamicForLoopBoundCompileOnly", kind: ebpf.XDP, opts: &Options{License: "GPL"}},
		{path: "testdata/bpf_maps.go", entry: "ArrayUpdate", kind: ebpf.TracePoint, opts: &Options{License: "GPL"}},
		{path: "testdata/core_task_portability.go", entry: "CoreTaskPortability", kind: ebpf.TracePoint, opts: &Options{License: "GPL", EnableCORE: true}},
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

func TestKernel_ELF_TracepointAttach(t *testing.T) {
	subject(t, subjectProgramTracepoint)
	requireKernelTests(t)

	object, err := kernelTestObject(t, kernelProgramArtifact{
		source: "internal/testdata/tracepoint.go",
		entry:  "TracepointRingbufEvent",
		kind:   ebpf.TracePoint,
	}, &Options{
		License: "GPL",
		Section: "tracepoint/sched/sched_process_exec",
	})
	if err != nil {
		t.Fatal(err)
	}
	spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("load ELF object through Cilium: %v", err)
	}
	collection, err := ebpf.NewCollection(spec)
	recordKernelVerifierOutcome(t, err)
	if permissionUnavailable(err) {
		t.Fatalf("kernel program loading is unavailable in the enabled integration job: %v", err)
	}
	if err != nil {
		t.Fatalf("load recovered collection: %v", err)
	}
	t.Cleanup(func() { collection.Close() })

	attachment, err := link.Tracepoint("syscalls", "sys_enter_execve", collection.Programs["TracepointRingbufEvent"], nil)
	if permissionUnavailable(err) || errors.Is(err, unix.ENOENT) || errors.Is(err, unix.EOPNOTSUPP) {
		t.Fatalf("tracepoint attachment is unavailable in the enabled integration job: %v", err)
	}
	if err != nil {
		t.Fatal(err)
	}
	defer attachment.Close()

	reader, err := ringbuf.NewReader(collection.Maps["HelloEvents"])
	if permissionUnavailable(err) {
		t.Fatalf("tracepoint event reading is unavailable in the enabled integration job: %v", err)
	}
	if err != nil {
		t.Fatal(err)
	}
	defer reader.Close()

	command := exec.Command("true")
	if err := command.Start(); err != nil {
		t.Fatalf("start tracepoint trigger: %v", err)
	}
	wantPID := uint32(command.Process.Pid)
	if err := command.Wait(); err != nil {
		t.Fatalf("wait for tracepoint trigger: %v", err)
	}
	readSingleKernelTraceEvent(t, reader, kernelTraceEvent{PID: wantPID, Kind: 2, Value: 0x48454c4c4f})
}

func kernelTestCLIObject(t *testing.T) ([]byte, error) {
	t.Helper()
	const source = "internal/testdata/xdp.go"
	const entry = "XDPFilterMarker"
	path := filepath.Join(t.TempDir(), "filter.bpf.o")
	root, err := kernelRepositoryRoot()
	if err != nil {
		return nil, err
	}
	started := time.Now()
	command := exec.CommandContext(t.Context(), "go", "tool", "ruraq", "build",
		"-elf-only", "-entry="+entry, "-o="+path, "./"+source)
	command.Dir = root
	if output, err := command.CombinedOutput(); err != nil {
		recordCompileOutcome(t, compileOutcomeError)
		return nil, &diagnosticError{Message: fmt.Sprintf("run go tool ruraq build: %v\n%s", err, output), Cause: err}
	}
	recordCompileOutcome(t, compileOutcomeAccepted)
	logKernelPhase(t, "cli-compile", entry, time.Since(started))
	object, err := os.ReadFile(path)
	if err != nil {
		return nil, WrapError(fmt.Sprintf("read %s CLI ELF", entry), err)
	}
	recordKernelObject(t, object, entry)
	recordKernelObjectRoute(t, "cli")
	recordKernelObjectSource(t, source)
	return object, nil
}

func TestKernel_ELF_XDPSourceParity(t *testing.T) {
	subject(t, subjectProgramXDP)
	requireKernelTests(t)

	artifact, err := kernelTestCLIObject(t)
	if err != nil {
		t.Fatal(err)
	}
	collectionSpec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(artifact))
	if err != nil {
		t.Fatalf("read XDP artifact: %v", err)
	}
	recordCollection(t, collectionSpec)
	artifactSpec := collectionSpec.Programs["XDPFilterMarker"]
	if artifactSpec == nil {
		t.Fatal("XDP artifact has no XDPFilterMarker program")
	}
	artifactProgram, err := ebpf.NewProgram(artifactSpec)
	recordKernelVerifierOutcome(t, err)
	if err != nil {
		t.Fatalf("load XDP artifact: %v", err)
	}
	t.Cleanup(func() { _ = artifactProgram.Close() })

	sourceSpec, err := testCompileFile("testdata/xdp.go", "XDPFilterMarker", ebpf.XDP)
	if err != nil {
		t.Fatalf("compile XDP source: %v", err)
	}
	sourceSpec.License = "GPL"
	sourceProgram, err := ebpf.NewProgram(sourceSpec)
	recordKernelVerifierOutcome(t, err)
	if err != nil {
		t.Fatalf("load direct source program: %v", err)
	}
	t.Cleanup(func() { _ = sourceProgram.Close() })

	matching := make([]byte, 18)
	binary.LittleEndian.PutUint32(matching[14:], 0x12345678)
	for _, test := range []struct {
		name   string
		packet []byte
		want   uint32
	}{
		{name: "truncated", packet: make([]byte, 14), want: testXDPDrop},
		{name: "matching marker", packet: matching, want: testXDPPass},
	} {
		t.Run(test.name, func(t *testing.T) {
			artifactAction, artifactOutput, err := kernelProgramTest(t, artifactProgram, networkTestRunPacket(test.packet))
			if err != nil {
				t.Fatalf("run AOT artifact: %v", err)
			}
			sourceAction, sourceOutput, err := kernelProgramTest(t, sourceProgram, networkTestRunPacket(test.packet))
			if err != nil {
				t.Fatalf("run direct source: %v", err)
			}
			if artifactAction != test.want || sourceAction != test.want || artifactAction != sourceAction {
				t.Errorf("AOT/source actions = %d/%d, want %d", artifactAction, sourceAction, test.want)
			}
			wantPacket := networkTestRunPacket(test.packet)
			if !bytes.Equal(artifactOutput, wantPacket) || !bytes.Equal(sourceOutput, wantPacket) {
				t.Errorf("AOT/source packet output = %x/%x, want unchanged %x", artifactOutput, sourceOutput, wantPacket)
			}
		})
	}
}

func TestKernel_Hooks_TracepointEvents(t *testing.T) {
	subject(t, subjectProgramTracepoint)
	requireKernelTests(t)

	// Tracepoint return values are not exposed by test-run. These entries have
	// observable event effects checked by the map and ring-buffer tests below.
	tests := []struct {
		file  string
		entry string
	}{
		{file: "internal/testdata/tracepoint.go", entry: "TracepointRingbufEvent"},
		{file: "internal/testdata/tracepoint_process.go", entry: "TracepointProcessEvent"},
	}
	programs := make(map[string]*ebpf.Program, len(tests))
	var processCollection *ebpf.Collection
	for _, test := range tests {
		var program *ebpf.Program
		var err error
		if test.entry == "TracepointRingbufEvent" || test.entry == "TracepointProcessEvent" {
			collection, loadErr := kernelTestCollection(t, test.file, test.entry, ebpf.TracePoint)
			err = loadErr
			if err == nil {
				program = collection.Programs[test.entry]
			}
			if test.entry == "TracepointProcessEvent" {
				processCollection = collection
			}
		} else {
			program, err = kernelTestProgram(t, test.file, test.entry, ebpf.TracePoint, ebpf.ProgramOptions{})
		}
		if permissionUnavailable(err) {
			t.Fatalf("kernel program loading is unavailable in the enabled integration job: %v", err)
		}
		if err != nil {
			t.Fatalf("prepare %s: %v", test.entry, err)
		}
		programs[test.entry] = program
	}

	attachment, err := link.Tracepoint("syscalls", "sys_enter_execve", programs["TracepointProcessEvent"], nil)
	if permissionUnavailable(err) || errors.Is(err, unix.ENOENT) || errors.Is(err, unix.EOPNOTSUPP) {
		t.Fatalf("tracepoint attachment is unavailable in the enabled integration job: %v", err)
	}
	if err != nil {
		t.Fatal(err)
	}
	defer attachment.Close()
	reader, err := ringbuf.NewReader(processCollection.Maps["ProcessEvents"])
	if permissionUnavailable(err) {
		t.Fatalf("tracepoint event reading is unavailable in the enabled integration job: %v", err)
	}
	if err != nil {
		t.Fatal(err)
	}
	defer reader.Close()

	command := exec.Command("true")
	if err := command.Start(); err != nil {
		t.Fatalf("start tracepoint trigger: %v", err)
	}
	wantPID := uint32(command.Process.Pid)
	if err := command.Wait(); err != nil {
		t.Fatalf("wait for tracepoint trigger: %v", err)
	}
	readSingleKernelTraceEvent(t, reader, kernelTraceEvent{PID: wantPID, Kind: 3, Value: 0x50524f43455353})
}

func TestCompileRawTracepointSyscallNumber(t *testing.T) {
	const source = "testdata/tracepoint_process.go"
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
	const source = "testdata/tracepoint_process.go"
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
	const source = "testdata/tracepoint_process.go"
	for _, test := range []struct {
		name    string
		entry   string
		section string
		want    string
	}{
		{
			name:    "different target",
			entry:   "TracepointSyscallNumber",
			section: "raw_tp/sys_exit",
			want:    "raw_tp/sys_exit",
		},
		{
			name:    "unproven receiver",
			entry:   "TracepointUnprovenRawContext",
			section: "raw_tp/sys_enter",
			want:    "SyscallNumber requires the entry RawTracepoint",
		},
		{
			name:  "forwarded context",
			entry: "TracepointForwardsRawContext",
			want:  "pointer argument must reference proven non-nil local stack storage",
		},
		{
			name:  "tracepoint context",
			entry: "TracepointProcessEvent",
			want:  "uses *ruraq.Tracepoint (tracepoint), not requested program type RawTracepoint",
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
	object, err := testCompileObject("testdata/tracepoint_process.go", "TracepointCompilerManagedLocal", ebpf.RawTracepoint, &Options{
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
	const source, entry = "testdata/tracepoint_process.go", "TracepointTestFinish"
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

func TestKernel_Hooks_WritableRawTracepoint(t *testing.T) {
	subject(t, subjectProgramTracepoint)
	requireKernelTests(t)
	if err := features.HaveProgramType(ebpf.RawTracepointWritable); err != nil {
		if errors.Is(err, ebpf.ErrNotSupported) {
			skipUnsupported(t, "raw_tp.w/bpf_test_finish", "writable raw tracepoints are unavailable: %v", err)
		}
		t.Fatal(err)
	}
	const entry = "TracepointTestFinish"
	collection, err := kernelTestCollection(t, "internal/testdata/tracepoint_process.go", entry, ebpf.RawTracepointWritable)
	if err != nil {
		t.Fatal(err)
	}
	filter, err := kernelTestProgram(t, "internal/testdata/tc.go", "SocketTrim", ebpf.SocketFilter, ebpf.ProgramOptions{})
	if err != nil {
		t.Fatal(err)
	}
	packet := tcUDPFrame([4]byte{127, 0, 0, 1}, 7777, [4]byte{127, 0, 0, 1}, 8888)
	run := func(wantStatus int) {
		t.Helper()
		// The test prefix of union bpf_attr ends at duration. Calling SYS_BPF
		// directly preserves a positive syscall return separately from Retval.
		attr := struct {
			ProgFD, Retval, DataSizeIn, DataSizeOut uint32
			DataIn, DataOut                         uint64
			Repeat, Duration                        uint32
		}{ProgFD: uint32(filter.FD()), DataSizeIn: uint32(len(packet)), DataIn: pointerValue(packet), Repeat: 1}
		status, err := bpfSyscall(unix.BPF_PROG_TEST_RUN, unsafe.Pointer(&attr), unsafe.Sizeof(attr))
		runtime.KeepAlive(packet)
		if err != nil || status != wantStatus {
			t.Errorf("BPF_PROG_TEST_RUN status = %d, error = %v, want %d", status, err, wantStatus)
		}
		// SocketTrim returns half of the 28-byte IP packet.
		if attr.Retval != 14 {
			t.Errorf("socket filter returned %d, want 14", attr.Retval)
		}
	}
	run(0)
	attachment, err := link.AttachRawTracepoint(link.RawTracepointOptions{
		Name: "bpf_test_finish", Program: collection.Programs[entry],
	})
	if errors.Is(err, ebpf.ErrNotSupported) || errors.Is(err, unix.ENOENT) {
		skipUnsupported(t, "raw_tp.w/bpf_test_finish", "writable bpf_test_finish is unavailable: %v", err)
	}
	if err != nil {
		t.Fatal(err)
	}
	run(40 + (os.Getpid() & 7))
	if err := attachment.Close(); err != nil {
		t.Fatal(err)
	}
	run(0)
}

func TestKernel_Hooks_RawTracepointSyscallNumber(t *testing.T) {
	subject(t, subjectProgramTracepoint)
	requireKernelTests(t)

	const entry = "TracepointSyscallNumber"
	collection, err := kernelTestCollection(t, "internal/testdata/tracepoint_process.go", entry, ebpf.RawTracepoint)
	if err != nil {
		t.Fatalf("load raw tracepoint: %v", err)
	}
	samples := collection.Maps["SyscallSamples"]
	if samples == nil {
		t.Fatal("raw tracepoint collection lacks SyscallSamples")
	}
	if err := samples.Put(uint32(0), int64(os.Getpid())); err != nil {
		t.Fatalf("set raw tracepoint PID filter: %v", err)
	}

	attachment, err := link.AttachRawTracepoint(link.RawTracepointOptions{
		Name:    "sys_enter",
		Program: collection.Programs[entry],
	})
	if errors.Is(err, ebpf.ErrNotSupported) || errors.Is(err, unix.ENOENT) {
		skipUnsupported(t, "raw_tp/sys_enter", "raw syscall tracepoint is unavailable: %v", err)
	}
	if err != nil {
		t.Fatalf("attach raw sys_enter tracepoint: %v", err)
	}
	t.Cleanup(func() {
		if err := attachment.Close(); err != nil {
			t.Errorf("detach raw sys_enter tracepoint: %v", err)
		}
	})

	for _, test := range []struct {
		name   string
		number uintptr
	}{
		{name: "getpid", number: unix.SYS_GETPID},
		{name: "getpgid", number: unix.SYS_GETPGID},
	} {
		t.Run(test.name, func(t *testing.T) {
			const notObserved int64 = -1
			if err := samples.Put(uint32(1), int64(test.number)); err != nil {
				t.Fatalf("set syscall number filter: %v", err)
			}
			if err := samples.Put(uint32(2), notObserved); err != nil {
				t.Fatalf("reset observed syscall number: %v", err)
			}

			if _, _, errno := unix.RawSyscall(unix.SYS_GETPPID, 0, 0, 0); errno != 0 {
				t.Fatalf("trigger unrelated getppid syscall: %v", errno)
			}
			var observed int64
			if err := samples.Lookup(uint32(2), &observed); err != nil {
				t.Fatalf("read sample after unrelated syscall: %v", err)
			}
			if observed != notObserved {
				t.Fatalf("sample after unrelated syscall = %d, want %d", observed, notObserved)
			}

			if _, _, errno := unix.RawSyscall(test.number, 0, 0, 0); errno != 0 {
				t.Fatalf("trigger %s syscall: %v", test.name, errno)
			}
			if err := samples.Lookup(uint32(2), &observed); err != nil {
				t.Fatalf("read sample after %s: %v", test.name, err)
			}
			if observed != int64(test.number) {
				t.Errorf("observed syscall number = %d, want %d", observed, test.number)
			}
		})
	}
}

func TestKernel_Hooks_RawTracepointSyscallResult(t *testing.T) {
	subject(t, subjectProgramTracepoint)
	requireKernelTests(t)
	const entry = "TracepointSyscallResult"
	collection, err := kernelTestCollection(t, "internal/testdata/tracepoint_process.go", entry, ebpf.RawTracepoint,
		&Options{Section: "raw_tp/sys_exit", License: "GPL"})
	if err != nil {
		t.Fatal(err)
	}
	samples := collection.Maps["SyscallSamples"]
	for key, value := range []int64{int64(os.Getpid()), -int64(unix.EBADF), 1} {
		if err := samples.Put(uint32(key), value); err != nil {
			t.Fatal(err)
		}
	}
	attachment, err := link.AttachRawTracepoint(link.RawTracepointOptions{Name: "sys_exit", Program: collection.Programs[entry]})
	if errors.Is(err, ebpf.ErrNotSupported) || errors.Is(err, unix.ENOENT) {
		skipUnsupported(t, "raw_tp/sys_exit", "attach raw sys_exit tracepoint: %v", err)
	}
	if err != nil {
		t.Fatal(err)
	}
	defer attachment.Close()
	if err := unix.Close(0x0cb0f123); !errors.Is(err, unix.EBADF) {
		t.Fatalf("close returned %v, want EBADF", err)
	}
	var observed int64
	if err := samples.Lookup(uint32(2), &observed); err != nil {
		t.Fatal(err)
	}
	if want := -int64(unix.EBADF); observed != want {
		t.Errorf("sys_exit result = %d, want %d", observed, want)
	}
}

func TestKernel_Hooks_TCXNetworkNamespace(t *testing.T) {
	subject(t, subjectProgramTC)
	requireKernelTests(t)

	// Network namespaces are per-thread. Keep this goroutine on the isolated
	// thread until its cleanup has closed the TCX link and collection.
	runtime.LockOSThread()
	if err := unix.Unshare(unix.CLONE_NEWNET); err != nil {
		t.Fatalf("create isolated network namespace: %v", err)
	}
	if err := exec.Command("ip", "link", "set", "lo", "up").Run(); err != nil {
		t.Fatalf("bring up isolated loopback: %v", err)
	}

	collection, err := kernelTestCollection(t, "internal/testdata/tc.go", "TCHook", ebpf.SchedCLS)
	if err != nil {
		t.Fatalf("load TC hook collection: %v", err)
	}

	attachment, err := link.AttachTCX(link.TCXOptions{
		Program:   collection.Programs["TCHook"],
		Attach:    ebpf.AttachTCXIngress,
		Interface: 1,
	})
	if errors.Is(err, ebpf.ErrNotSupported) || errors.Is(err, unix.EOPNOTSUPP) || errors.Is(err, unix.ENOTSUP) {
		skipUnsupported(t, "tcx", "TCX ingress is unavailable on this kernel: %v", err)
	}
	if err != nil {
		t.Fatalf("attach TCX ingress to isolated loopback: %v", err)
	}
	t.Cleanup(func() { _ = attachment.Close() })

	server, err := net.ListenUDP("udp4", &net.UDPAddr{IP: net.IPv4(127, 0, 0, 1)})
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { _ = server.Close() })
	client, err := net.DialUDP("udp4", nil, server.LocalAddr().(*net.UDPAddr))
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { _ = client.Close() })
	if _, err := client.Write([]byte("tc-hook")); err != nil {
		t.Fatalf("send isolated loopback datagram: %v", err)
	}
	_ = server.SetReadDeadline(time.Now().Add(2 * time.Second))
	if _, _, err := server.ReadFromUDP(make([]byte, 32)); err != nil {
		t.Fatalf("receive isolated loopback datagram: %v", err)
	}
	var hits uint32
	if err := collection.Maps["TCHookHits"].Lookup(uint32(0), &hits); err != nil {
		t.Fatalf("read TC hook map: %v", err)
	}
	if hits != 1234 {
		t.Fatalf("TC hook map value = %d, want 1234", hits)
	}
}

func TestKernel_Hooks_XDPNetworkNamespace(t *testing.T) {
	subject(t, subjectProgramXDP)
	requireKernelTests(t)

	// The test thread stays in the disposable network namespace until exit.
	runtime.LockOSThread()
	if err := unix.Unshare(unix.CLONE_NEWNET); err != nil {
		t.Fatalf("create isolated network namespace: %v", err)
	}
	if out, err := exec.Command("ip", "link", "set", "lo", "up").CombinedOutput(); err != nil {
		t.Fatalf("bring up isolated loopback: %v\n%s", err, out)
	}
	testKernelXDPFrames(t, "lo", "lo", link.XDPGenericMode)
}

func TestKernel_Hooks_XDPDriverMode(t *testing.T) {
	subject(t, subjectProgramXDP)
	requireKernelTests(t)
	enterKernelTestNetNS(t)
	if output, err := exec.Command("ip", "link", "add", "xdp-source", "type", "veth", "peer", "name", "xdp-destination").CombinedOutput(); err != nil {
		if strings.Contains(string(output), "Operation not supported") || strings.Contains(string(output), "Unknown device type") {
			skipUnavailable(t, "guest lacks a usable veth pair: %v: %s", err, output)
		}
		t.Fatalf("create veth pair: %v: %s", err, output)
	}
	for _, device := range []string{"xdp-source", "xdp-destination"} {
		if output, err := exec.Command("ip", "link", "set", device, "up").CombinedOutput(); err != nil {
			t.Fatalf("bring up %s: %v: %s", device, err, output)
		}
	}
	testKernelXDPFrames(t, "xdp-source", "xdp-destination", link.XDPDriverMode)
}

func testKernelXDPFrames(t *testing.T, sendingDevice, receivingDevice string, mode link.XDPAttachFlags) {
	t.Helper()
	source, err := net.InterfaceByName(sendingDevice)
	if err != nil {
		t.Fatal(err)
	}
	destination, err := net.InterfaceByName(receivingDevice)
	if err != nil {
		t.Fatal(err)
	}
	frame := func(marker uint32) []byte {
		packet := make([]byte, 64)
		copy(packet[:6], destination.HardwareAddr)
		copy(packet[6:12], source.HardwareAddr)
		binary.BigEndian.PutUint16(packet[12:14], 0x88b5) // Local experimental EtherType.
		binary.LittleEndian.PutUint32(packet[14:18], marker)
		return packet
	}
	passed, dropped := frame(0x12345678), frame(0x90abcdef)
	protocol := binary.NativeEndian.Uint16(passed[12:14])
	openSocket := func() int {
		t.Helper()
		fd, err := unix.Socket(unix.AF_PACKET, unix.SOCK_RAW|unix.SOCK_CLOEXEC, 0)
		if err != nil {
			t.Fatalf("create packet socket: %v", err)
		}
		t.Cleanup(func() { _ = unix.Close(fd) })
		return fd
	}
	sender, receiver := openSocket(), openSocket()
	sendAddr := &unix.SockaddrLinklayer{Protocol: protocol, Ifindex: source.Index}
	receiveAddr := &unix.SockaddrLinklayer{Protocol: protocol, Ifindex: destination.Index}
	if err := unix.SetsockoptInt(receiver, unix.SOL_PACKET, unix.PACKET_IGNORE_OUTGOING, 1); err != nil {
		t.Fatalf("restrict packet socket to ingress: %v", err)
	}
	if err := unix.Bind(receiver, receiveAddr); err != nil {
		t.Fatalf("bind packet receiver: %v", err)
	}
	send := func(packet []byte) {
		t.Helper()
		if err := unix.Sendto(sender, packet, 0, sendAddr); err != nil {
			t.Fatalf("send Ethernet frame: %v", err)
		}
	}
	receive := func(timeout time.Duration) ([]byte, error) {
		t.Helper()
		timeval := unix.NsecToTimeval(int64(timeout))
		if err := unix.SetsockoptTimeval(receiver, unix.SOL_SOCKET, unix.SO_RCVTIMEO, &timeval); err != nil {
			t.Fatalf("set packet receive timeout: %v", err)
		}
		packet := make([]byte, 128)
		for {
			n, _, err := unix.Recvfrom(receiver, packet, 0)
			if errors.Is(err, unix.EINTR) {
				continue
			}
			if err != nil {
				return nil, err
			}
			return packet[:n], nil
		}
	}
	requireFrame := func(stage string, want []byte) {
		t.Helper()
		got, err := receive(2 * time.Second)
		if err != nil || !bytes.Equal(got, want) {
			t.Fatalf("%s: received frame %x, want %x: %v", stage, got, want, err)
		}
	}

	send(dropped)
	requireFrame("before XDP attach", dropped)
	program, err := kernelTestXDPProgram(t, "internal/testdata/xdp.go", "XDPFilterMarker")
	if err != nil {
		t.Fatal(err)
	}
	attachment, err := link.AttachXDP(link.XDPOptions{
		Program:   program,
		Interface: destination.Index,
		Flags:     mode,
	})
	if errors.Is(err, ebpf.ErrNotSupported) || errors.Is(err, unix.EOPNOTSUPP) {
		skipUnsupported(t, "xdp.link."+receivingDevice, "XDP link in mode %d on %s is unavailable: %v", mode, receivingDevice, err)
	}
	if err != nil {
		t.Fatalf("attach XDP mode %d to %s: %v", mode, receivingDevice, err)
	}
	t.Cleanup(func() { _ = attachment.Close() })

	send(dropped)
	send(passed)
	requireFrame("with XDP attached", passed)
	if packet, err := receive(200 * time.Millisecond); !errors.Is(err, unix.EAGAIN) {
		t.Fatalf("XDP drop check: received %x with %v, want receive timeout", packet, err)
	}
	if err := attachment.Close(); err != nil {
		t.Fatalf("detach XDP link: %v", err)
	}
	send(dropped)
	requireFrame("after XDP detach", dropped)
}

func xdpFilterPackets() (truncated, matching []byte) {
	truncated = networkTestRunPacket(make([]byte, 14))
	matching = make([]byte, 18)
	binary.LittleEndian.PutUint32(matching[14:], 0x12345678)
	return truncated, networkTestRunPacket(matching)
}

func TestKernel_Packets_XDPFilter(t *testing.T) {
	subject(t, subjectProgramXDP)
	requireKernelTests(t)

	program, err := kernelTestProgram(t, "internal/testdata/xdp.go", "XDPFilterMarker", ebpf.XDP, ebpf.ProgramOptions{})
	if permissionUnavailable(err) {
		t.Fatalf("kernel XDP program loading is unavailable in the enabled integration job: %v", err)
	}
	if err != nil {
		t.Fatal(err)
	}

	truncated, packet := xdpFilterPackets()
	result, output, err := kernelProgramTest(t, program, truncated)
	if err != nil {
		t.Fatalf("run truncated packet: %v", err)
	}
	if result != testXDPDrop {
		t.Fatalf("truncated packet action = %d, want drop", result)
	}
	if !bytes.Equal(output, truncated) {
		t.Fatalf("truncated packet output = %x, want unchanged %x", output, truncated)
	}

	result, output, err = kernelProgramTest(t, program, packet)
	if err != nil {
		t.Fatalf("run valid packet: %v", err)
	}
	if result != testXDPPass {
		t.Fatalf("matching packet action = %d, want pass", result)
	}
	if !bytes.Equal(output, packet) {
		t.Fatalf("matching packet output = %x, want unchanged %x", output, packet)
	}
}

func BenchmarkKernel_Packets(b *testing.B) {
	requireKernelTests(b)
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
		source: "internal/testdata/xdp.go",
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
			{name: "truncated", packet: truncated, want: testXDPDrop},
			{name: "matching", packet: matching, want: testXDPPass},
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

func TestKernel_Packets_TCPolicyAndRewrite(t *testing.T) {
	subject(t, subjectProgramTC)
	requireKernelTests(t)

	tests := []struct {
		name   string
		entry  string
		packet []byte
		want   int32
		mutate func([]byte)
	}{
		{name: "allow UDP port 80", entry: "TCPolicy", packet: tcUDPFrame([4]byte{10, 0, 0, 1}, 12345, [4]byte{10, 0, 0, 1}, 80), want: testTCOK},
		{name: "deny a different port", entry: "TCPolicy", packet: tcUDPFrame([4]byte{10, 0, 0, 1}, 12345, [4]byte{10, 0, 0, 1}, 22), want: testTCShot},
		{name: "deny truncated packet", entry: "TCPolicy", packet: make([]byte, 14), want: testTCShot},
		{name: "DNAT and redirect", entry: "TCDNAT", packet: tcUDPFrame([4]byte{10, 0, 0, 1}, 12345, [4]byte{10, 0, 0, 1}, 80), want: testTCRedirect, mutate: func(packet []byte) {
			copy(packet[30:34], []byte{10, 0, 0, 2})
			binary.BigEndian.PutUint16(packet[36:38], 8080)
			binary.BigEndian.PutUint16(packet[24:26], 0)
			binary.BigEndian.PutUint16(packet[24:26], ipv4Checksum(packet[14:34]))
		}},
		{name: "reverse NAT", entry: "TCReverseNAT", packet: tcUDPFrame([4]byte{10, 0, 0, 2}, 8080, [4]byte{10, 0, 0, 1}, 12345), want: testTCOK, mutate: func(packet []byte) {
			copy(packet[26:30], []byte{10, 0, 0, 1})
			binary.BigEndian.PutUint16(packet[34:36], 80)
			binary.BigEndian.PutUint16(packet[24:26], 0)
			binary.BigEndian.PutUint16(packet[24:26], ipv4Checksum(packet[14:34]))
		}},
		{name: "deferred packet store", entry: "TCDeferStore", packet: make([]byte, 20), want: testTCOK, mutate: func(packet []byte) {
			binary.LittleEndian.PutUint32(packet[0:4], 0x12345678)
		}},
	}
	programs := make(map[string]*ebpf.Program)
	programErrors := make(map[string]error)
	getProgram := func(entry string) (*ebpf.Program, error) {
		if program, ok := programs[entry]; ok {
			return program, programErrors[entry]
		}
		source := "internal/testdata/tc.go"
		if entry == "TCDeferStore" {
			source = "internal/testdata/unwind.go"
		}
		program, err := kernelTestProgram(t, source, entry, ebpf.SchedCLS, ebpf.ProgramOptions{})
		programs[entry], programErrors[entry] = program, err
		return program, err
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			program, err := getProgram(test.entry)
			if err != nil {
				t.Fatalf("load %s: %v", test.entry, err)
			}

			input := append([]byte(nil), test.packet...)
			wantPacket := append([]byte(nil), input...)
			if test.mutate != nil {
				test.mutate(wantPacket)
			}
			packet := networkTestRunPacket(input)
			options := &ebpf.RunOptions{Data: packet, DataOut: make([]byte, len(packet))}
			got, err := kernelProgramRun(t, program, options)
			if err != nil {
				t.Fatalf("run %s: %v", test.entry, err)
			}
			if got != uint32(test.want) {
				t.Errorf("%s action = %d, want %d", test.entry, got, test.want)
			}
			if !bytes.Equal(options.DataOut, wantPacket) {
				t.Errorf("%s packet output = %x, want %x", test.entry, options.DataOut, wantPacket)
			}
		})
	}
}

func TestKernel_Packets_SchedulerAction(t *testing.T) {
	subject(t, subjectProgramTC)
	requireKernelTests(t)
	program, err := kernelTestProgram(t, "internal/testdata/tc.go", "TCPolicy", ebpf.SchedACT, ebpf.ProgramOptions{})
	if err != nil {
		t.Fatal(err)
	}
	for _, test := range []struct {
		port uint16
		want uint32
	}{
		{80, uint32(testTCOK)},
		{22, uint32(testTCShot)},
	} {
		input := tcUDPFrame([4]byte{10, 0, 0, 1}, 2000, [4]byte{10, 0, 0, 1}, test.port)
		got, output, err := kernelProgramTest(t, program, input)
		if err != nil || got != test.want || !bytes.Equal(output, input) {
			t.Errorf("TC action for UDP port %d returned %d and %x (%v), want %d and unchanged packet", test.port, got, output, err, test.want)
		}
	}
	t.Run("action chain", func(t *testing.T) {
		object, err := kernelTestObject(t, kernelProgramArtifact{
			source: "internal/testdata/tc.go", entry: "TCDatagramAction", kind: ebpf.SchedACT,
		}, &Options{License: "GPL"})
		if err != nil {
			t.Fatal(err)
		}
		path := filepath.Join(t.TempDir(), "action.o")
		if err := os.WriteFile(path, object, 0600); err != nil {
			t.Fatal(err)
		}
		enterKernelTestNetNS(t)
		if output, err := exec.Command("tc", "qdisc", "add", "dev", "lo", "clsact").CombinedOutput(); err != nil {
			skipUnavailable(t, "guest lacks a usable clsact qdisc: %v: %s", err, output)
		}
		cmd := exec.Command("tc", "filter", "add", "dev", "lo", "ingress", "matchall", "action", "bpf", "obj", path, "sec", "action")
		if output, err := cmd.CombinedOutput(); err != nil {
			if strings.Contains(string(output), "specified filter kind") || strings.Contains(string(output), "Failed to load TC action") ||
				strings.Contains(string(output), "Specified classifier kind is unknown") {
				skipUnavailable(t, "guest lacks a usable matchall BPF action chain: %v: %s", err, output)
			}
			t.Fatalf("install BPF action chain: %v: %s", err, output)
		}
		server, err := net.ListenUDP("udp4", &net.UDPAddr{IP: net.IPv4(127, 0, 0, 1)})
		if err != nil {
			t.Fatal(err)
		}
		defer server.Close()
		client, err := net.DialUDP("udp4", nil, server.LocalAddr().(*net.UDPAddr))
		if err != nil {
			t.Fatal(err)
		}
		defer client.Close()
		for _, payload := range []string{"blocked", "allowed"} {
			if _, err := client.Write([]byte(payload)); err != nil {
				t.Fatal(err)
			}
		}
		if err := server.SetReadDeadline(time.Now().Add(2 * time.Second)); err != nil {
			t.Fatal(err)
		}
		var buffer [16]byte
		n, _, err := server.ReadFromUDP(buffer[:])
		if err != nil || string(buffer[:n]) != "allowed" {
			t.Fatalf("action delivered %q (%v), want allowed", buffer[:n], err)
		}
	})
}

func TestKernel_Packets_SocketFilter(t *testing.T) {
	subject(t, subjectProgramSocket)
	requireKernelTests(t)
	program, err := kernelTestProgram(t, "internal/testdata/tc.go", "SocketTrim", ebpf.SocketFilter, ebpf.ProgramOptions{})
	if err != nil {
		t.Fatal(err)
	}
	sockets, err := unix.Socketpair(unix.AF_UNIX, unix.SOCK_DGRAM|unix.SOCK_CLOEXEC, 0)
	if err != nil {
		t.Fatal(err)
	}
	defer unix.Close(sockets[0])
	defer unix.Close(sockets[1])
	if err := unix.SetsockoptInt(sockets[1], unix.SOL_SOCKET, unix.SO_ATTACH_BPF, program.FD()); err != nil {
		t.Fatalf("attach BPF socket filter: %v", err)
	}
	if err := unix.SetsockoptTimeval(sockets[1], unix.SOL_SOCKET, unix.SO_RCVTIMEO, &unix.Timeval{Sec: 2}); err != nil {
		t.Fatal(err)
	}
	for _, message := range []string{"abcdefgh", "0123456789ab"} {
		if _, err := unix.Write(sockets[0], []byte(message)); err != nil {
			t.Fatal(err)
		}
		var buf [16]byte
		n, err := unix.Read(sockets[1], buf[:])
		if err != nil {
			t.Fatal(err)
		}
		if got, want := string(buf[:n]), message[:len(message)/2]; got != want {
			t.Errorf("filtered datagram = %q, want %q", got, want)
		}
	}
}

func TestCompileRejectsSocketFilterByteAccess(t *testing.T) {
	_, err := testCompileObject("testdata/tc.go", "SocketFilterByte", ebpf.SocketFilter, &Options{License: "GPL"})
	if err == nil || !strings.Contains(err.Error(), "SocketFilter supports packet length checks but not packet byte access") {
		t.Fatalf("CompileObject() error = %v, want a SocketFilter packet-access diagnostic", err)
	}
}

func TestCompileSocketTrimReadsOnlyContextLength(t *testing.T) {
	program, err := testCompileFile("testdata/tc.go", "SocketTrim", ebpf.SocketFilter)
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

func TestKernel_Packets_CgroupEgress(t *testing.T) {
	subject(t, subjectProgramCgroup)
	requireKernelTests(t)
	collection, err := kernelTestCollection(t, "internal/testdata/tc.go", "CgroupPacketPolicy", ebpf.CGroupSKB,
		&Options{Section: "cgroup_skb/egress", License: "GPL"})
	if err != nil {
		t.Fatal(err)
	}
	leaf := enterKernelTestCgroup(t)
	hook, err := link.AttachCgroup(link.CgroupOptions{
		Path: leaf, Attach: ebpf.AttachCGroupInetEgress, Program: collection.Programs["CgroupPacketPolicy"],
	})
	if err != nil {
		t.Fatalf("attach cgroup egress policy: %v", err)
	}
	defer hook.Close()
	server, err := net.ListenUDP("udp4", &net.UDPAddr{IP: net.IPv4(127, 0, 0, 1)})
	if err != nil {
		t.Fatal(err)
	}
	defer server.Close()
	client, err := net.DialUDP("udp4", nil, server.LocalAddr().(*net.UDPAddr))
	if err != nil {
		t.Fatal(err)
	}
	defer client.Close()
	if _, err := client.Write([]byte("blocked")); !errors.Is(err, unix.EPERM) {
		t.Fatalf("egress write for blocked packet = %v, want EPERM", err)
	}
	if _, err := client.Write([]byte("allowed!")); err != nil {
		t.Fatalf("egress write for allowed packet: %v", err)
	}
	if err := server.SetReadDeadline(time.Now().Add(2 * time.Second)); err != nil {
		t.Fatal(err)
	}
	var buffer [64]byte
	n, _, err := server.ReadFromUDP(buffer[:])
	if err != nil || string(buffer[:n]) != "allowed!" {
		t.Fatalf("egress delivered %q (%v), want allowed!", buffer[:n], err)
	}
}

func enterKernelTestCgroup(t *testing.T) string {
	t.Helper()
	root := t.TempDir()
	if err := unix.Mount("none", root, "cgroup2", 0, ""); err != nil {
		skipUnavailable(t, "mount guest cgroup v2: %v", err)
	}
	t.Cleanup(func() {
		if err := unix.Unmount(root, 0); err != nil {
			t.Errorf("unmount guest cgroup v2: %v", err)
		}
	})
	membership, err := os.ReadFile("/proc/self/cgroup")
	if err != nil {
		t.Fatal(err)
	}
	var group string
	for _, line := range strings.Split(string(membership), "\n") {
		if path, ok := strings.CutPrefix(line, "0::"); ok {
			group = path
			break
		}
	}
	if group == "" {
		skipUnavailable(t, "guest has no cgroup v2 membership after mount (%q)", membership)
	}
	parent := filepath.Join(root, group)
	leaf, err := os.MkdirTemp(parent, "ruraq-test-")
	if err != nil {
		skipUnavailable(t, "create guest cgroup: %v", err)
	}
	t.Cleanup(func() {
		if err := os.Remove(leaf); err != nil {
			t.Errorf("remove guest cgroup: %v", err)
		}
	})
	pid := []byte(fmt.Sprint(os.Getpid()))
	if err := os.WriteFile(filepath.Join(leaf, "cgroup.procs"), pid, 0); err != nil {
		t.Fatalf("enter guest cgroup: %v", err)
	}
	t.Cleanup(func() {
		if err := os.WriteFile(filepath.Join(parent, "cgroup.procs"), pid, 0); err != nil {
			t.Errorf("restore guest cgroup membership: %v", err)
		}
	})
	return leaf
}

func TestKernel_Hooks_CgroupDevice(t *testing.T) {
	subject(t, subjectProgramCgroup)
	requireKernelTests(t)
	collection, err := kernelTestCollection(t, "internal/testdata/tc.go", "CgroupDevicePolicy", ebpf.CGroupDevice,
		&Options{License: "GPL"})
	if err != nil {
		t.Fatal(err)
	}
	for _, path := range []string{"/dev/null", "/dev/zero"} {
		file, err := os.Open(path)
		if err != nil {
			skipUnavailable(t, "guest cannot open %s before attaching a policy: %v", path, err)
		}
		file.Close()
	}
	leaf := enterKernelTestCgroup(t)
	hook, err := link.AttachCgroup(link.CgroupOptions{
		Path: leaf, Attach: ebpf.AttachCGroupDevice, Program: collection.Programs["CgroupDevicePolicy"],
	})
	if err != nil {
		t.Fatal(err)
	}
	defer hook.Close()
	allowed, err := os.Open("/dev/null")
	if err != nil {
		t.Fatalf("open permitted device: %v", err)
	}
	allowed.Close()
	blocked, err := os.Open("/dev/zero")
	if blocked != nil {
		blocked.Close()
	}
	if !errors.Is(err, unix.EPERM) {
		t.Fatalf("open denied device = %v, want EPERM", err)
	}
}

func TestKernel_Hooks_CgroupSysctl(t *testing.T) {
	subject(t, subjectProgramCgroup)
	requireKernelTests(t)
	collection, err := kernelTestCollection(t, "internal/testdata/tc.go", "CgroupSysctlPolicy", ebpf.CGroupSysctl,
		&Options{License: "GPL"})
	if err != nil {
		t.Fatal(err)
	}
	allowed, err := os.Open("/proc/sys/kernel/hostname")
	if err != nil {
		skipUnavailable(t, "open guest sysctl: %v", err)
	}
	defer allowed.Close()
	leaf := enterKernelTestCgroup(t)
	hook, err := link.AttachCgroup(link.CgroupOptions{
		Path: leaf, Attach: ebpf.AttachCGroupSysctl, Program: collection.Programs["CgroupSysctlPolicy"],
	})
	if err != nil {
		t.Fatal(err)
	}
	defer hook.Close()
	var value [1]byte
	if _, err := allowed.ReadAt(value[:], 0); err != nil {
		t.Fatalf("read sysctl at permitted offset: %v", err)
	}
	if _, err := allowed.ReadAt(value[:], 1); !errors.Is(err, unix.EPERM) {
		t.Fatalf("read sysctl at denied offset: %v, want EPERM", err)
	}
}

func TestKernel_Hooks_CgroupSocket(t *testing.T) {
	subject(t, subjectProgramCgroup)
	requireKernelTests(t)
	const entry = "CgroupSocketPolicy"
	collection, err := kernelTestCollection(t, "internal/testdata/tc.go", entry, ebpf.CGroupSock,
		&Options{License: "GPL", Section: "cgroup/sock_create"})
	if err != nil {
		t.Fatal(err)
	}
	leaf := enterKernelTestCgroup(t)
	hook, err := link.AttachCgroup(link.CgroupOptions{
		Path: leaf, Attach: ebpf.AttachCGroupInetSockCreate, Program: collection.Programs[entry],
	})
	if err != nil {
		t.Fatal(err)
	}
	defer hook.Close()
	stream, err := unix.Socket(unix.AF_INET, unix.SOCK_STREAM|unix.SOCK_CLOEXEC, 0)
	if err != nil {
		t.Fatalf("create permitted stream socket: %v", err)
	}
	defer unix.Close(stream)
	datagram, err := unix.Socket(unix.AF_INET, unix.SOCK_DGRAM|unix.SOCK_CLOEXEC, 0)
	if err == nil {
		unix.Close(datagram)
	}
	if !errors.Is(err, unix.EPERM) {
		t.Fatalf("create denied datagram socket = %v, want EPERM", err)
	}
}

func TestKernel_Hooks_CgroupConnect(t *testing.T) {
	subject(t, subjectProgramCgroup)
	requireKernelTests(t)
	const entry = "CgroupConnectPolicy"
	collection, err := kernelTestCollection(t, "internal/testdata/tc.go", entry, ebpf.CGroupSockAddr,
		&Options{License: "GPL", Section: "cgroup/connect4"})
	if err != nil {
		t.Fatal(err)
	}
	servers := make([]*net.UDPConn, 2)
	for index := range servers {
		server, err := net.ListenUDP("udp4", &net.UDPAddr{IP: net.IPv4(127, 0, 0, 1)})
		if err != nil {
			t.Fatal(err)
		}
		defer server.Close()
		servers[index] = server
	}
	port := uint32(servers[0].LocalAddr().(*net.UDPAddr).Port)
	if err := collection.Maps["DeniedPort"].Put(uint32(0), port); err != nil {
		t.Fatal(err)
	}
	leaf := enterKernelTestCgroup(t)
	hook, err := link.AttachCgroup(link.CgroupOptions{
		Path: leaf, Attach: ebpf.AttachCGroupInet4Connect, Program: collection.Programs[entry],
	})
	if err != nil {
		t.Fatal(err)
	}
	defer hook.Close()
	blocked, err := net.DialUDP("udp4", nil, servers[0].LocalAddr().(*net.UDPAddr))
	if blocked != nil {
		blocked.Close()
	}
	if !errors.Is(err, unix.EPERM) {
		t.Fatalf("connect to denied UDP port = %v, want EPERM", err)
	}
	allowed, err := net.DialUDP("udp4", nil, servers[1].LocalAddr().(*net.UDPAddr))
	if err != nil {
		t.Fatalf("connect to permitted UDP port: %v", err)
	}
	defer allowed.Close()
	const payload = "connected"
	if _, err := allowed.Write([]byte(payload)); err != nil {
		t.Fatal(err)
	}
	if err := servers[1].SetReadDeadline(time.Now().Add(2 * time.Second)); err != nil {
		t.Fatal(err)
	}
	var buffer [16]byte
	n, _, err := servers[1].ReadFromUDP(buffer[:])
	if err != nil || string(buffer[:n]) != payload {
		t.Fatalf("read on permitted UDP socket = %q (%v), want %q", buffer[:n], err, payload)
	}
}

func TestKernel_Hooks_CgroupSocketOption(t *testing.T) {
	subject(t, subjectProgramCgroup)
	requireKernelTests(t)
	const entry = "CgroupSocketOptionPolicy"
	collection, err := kernelTestCollection(t, "internal/testdata/tc.go", entry, ebpf.CGroupSockopt,
		&Options{License: "GPL", Section: "cgroup/setsockopt"})
	if err != nil {
		t.Fatal(err)
	}
	leaf := enterKernelTestCgroup(t)
	hook, err := link.AttachCgroup(link.CgroupOptions{
		Path: leaf, Attach: ebpf.AttachCGroupSetsockopt, Program: collection.Programs[entry],
	})
	if err != nil {
		t.Fatal(err)
	}
	defer hook.Close()
	socket, err := unix.Socket(unix.AF_INET, unix.SOCK_DGRAM|unix.SOCK_CLOEXEC, 0)
	if err != nil {
		t.Fatal(err)
	}
	defer unix.Close(socket)
	if err := unix.SetsockoptInt(socket, unix.SOL_SOCKET, unix.SO_REUSEADDR, 1); !errors.Is(err, unix.EPERM) {
		t.Fatalf("denied socket option = %v, want EPERM", err)
	}
	if err := unix.SetsockoptInt(socket, unix.SOL_SOCKET, unix.SO_BROADCAST, 1); err != nil {
		t.Fatalf("set allowed socket option: %v", err)
	}
	if value, err := unix.GetsockoptInt(socket, unix.SOL_SOCKET, unix.SO_BROADCAST); err != nil || value != 1 {
		t.Fatalf("allowed socket option = %d (%v), want 1", value, err)
	}
}

func TestKernel_Hooks_SockOpsTCP(t *testing.T) {
	subject(t, subjectProgramSocket)
	requireKernelTests(t)
	const entry = "ObserveTCPConnect"
	collection, err := kernelTestCollection(t, "internal/testdata/tc.go", entry, ebpf.SockOps,
		&Options{License: "GPL"})
	if err != nil {
		t.Fatal(err)
	}
	listener, err := net.ListenTCP("tcp4", &net.TCPAddr{IP: net.IPv4(127, 0, 0, 1)})
	if err != nil {
		t.Fatal(err)
	}
	defer listener.Close()
	leaf := enterKernelTestCgroup(t)
	hook, err := link.AttachCgroup(link.CgroupOptions{
		Path: leaf, Attach: ebpf.AttachCGroupSockOps, Program: collection.Programs[entry],
	})
	if err != nil {
		t.Fatal(err)
	}
	defer hook.Close()
	client, err := net.DialTimeout("tcp4", listener.Addr().String(), 2*time.Second)
	if err != nil {
		t.Fatal(err)
	}
	defer client.Close()
	if err := listener.SetDeadline(time.Now().Add(2 * time.Second)); err != nil {
		t.Fatal(err)
	}
	server, err := listener.AcceptTCP()
	if err != nil {
		t.Fatal(err)
	}
	defer server.Close()
	var port uint32
	if err := collection.Maps["EstablishedPort"].Lookup(uint32(0), &port); err != nil {
		t.Fatal(err)
	}
	if want := uint32(client.LocalAddr().(*net.TCPAddr).Port); port != want {
		t.Fatalf("sockops local port = %d, want %d", port, want)
	}
}

func enterKernelTestNetNS(t *testing.T) {
	t.Helper()
	runtime.LockOSThread()
	original, err := unix.Open("/proc/thread-self/ns/net", unix.O_RDONLY|unix.O_CLOEXEC, 0)
	if err != nil {
		runtime.UnlockOSThread()
		t.Fatal(err)
	}
	t.Cleanup(func() {
		defer unix.Close(original)
		if err := unix.Setns(original, unix.CLONE_NEWNET); err != nil {
			t.Errorf("restore network namespace: %v", err)
			return
		}
		runtime.UnlockOSThread()
	})
	if err := unix.Unshare(unix.CLONE_NEWNET); err != nil {
		t.Fatal(err)
	}
	if output, err := exec.Command("ip", "link", "set", "lo", "up").CombinedOutput(); err != nil {
		t.Fatalf("bring up loopback: %v: %s", err, output)
	}
}

func TestKernel_Hooks_NetfilterPacket(t *testing.T) {
	subject(t, subjectProgramNetfilter)
	requireKernelTests(t)
	if err := features.HaveProgramType(ebpf.Netfilter); errors.Is(err, ebpf.ErrNotSupported) {
		skipUnsupported(t, "netfilter.program_type", "kernel lacks the Netfilter BPF program type: %v", err)
	} else if err != nil {
		t.Fatalf("probe Netfilter BPF program type: %v", err)
	}
	const entry = "NetfilterPacketPolicy"
	collection, err := kernelTestCollection(t, "internal/testdata/tc.go", entry, ebpf.Netfilter,
		&Options{License: "GPL", EnableCORE: true})
	if err != nil {
		t.Fatal(err)
	}
	enterKernelTestNetNS(t)
	attachment, err := link.AttachNetfilter(link.NetfilterOptions{
		Program: collection.Programs[entry], ProtocolFamily: link.NetfilterProtoIPv4,
		Hook: link.NetfilterInetLocalOut, Priority: 10,
	})
	if errors.Is(err, unix.EOPNOTSUPP) {
		skipUnsupported(t, "netfilter.link", "kernel lacks the Netfilter link facility: %v", err)
	}
	if err != nil {
		t.Fatalf("attach Netfilter IPv4 LOCAL_OUT link: %v", err)
	}
	defer attachment.Close()

	listener, err := net.ListenUDP("udp4", &net.UDPAddr{IP: net.IPv4(127, 0, 0, 1)})
	if err != nil {
		t.Fatal(err)
	}
	defer listener.Close()
	sender, err := net.DialUDP("udp4", nil, listener.LocalAddr().(*net.UDPAddr))
	if err != nil {
		t.Fatal(err)
	}
	defer sender.Close()
	if _, err := sender.Write([]byte("blocked")); !errors.Is(err, unix.EPERM) {
		t.Fatalf("Netfilter drop from 35-byte skb = %v, want EPERM", err)
	}
	if _, err := sender.Write([]byte("permitted")); err != nil {
		t.Fatalf("send allowed UDP packet: %v", err)
	}
	if err := listener.SetReadDeadline(time.Now().Add(2 * time.Second)); err != nil {
		t.Fatal(err)
	}
	var packet [16]byte
	n, _, err := listener.ReadFromUDP(packet[:])
	if err != nil || string(packet[:n]) != "permitted" {
		t.Fatalf("receive UDP after Netfilter = %q (%v), want permitted", packet[:n], err)
	}
}

func TestKernel_Hooks_SocketLookup(t *testing.T) {
	subject(t, subjectProgramSocket)
	requireKernelTests(t)
	const entry = "DenySocketLookup"
	collection, err := kernelTestCollection(t, "internal/testdata/tc.go", entry, ebpf.SkLookup,
		&Options{License: "GPL"})
	if err != nil {
		t.Fatal(err)
	}
	enterKernelTestNetNS(t)
	ns, err := unix.Open("/proc/thread-self/ns/net", unix.O_RDONLY|unix.O_CLOEXEC, 0)
	if err != nil {
		t.Fatal(err)
	}
	defer unix.Close(ns)
	hook, err := link.AttachNetNs(ns, collection.Programs[entry])
	if err != nil {
		t.Fatal(err)
	}
	defer hook.Close()
	servers := make([]*net.UDPConn, 2)
	for index := range servers {
		server, err := net.ListenUDP("udp4", &net.UDPAddr{IP: net.IPv4(127, 0, 0, 1)})
		if err != nil {
			t.Fatal(err)
		}
		defer server.Close()
		servers[index] = server
	}
	port := uint32(servers[0].LocalAddr().(*net.UDPAddr).Port)
	if err := collection.Maps["DeniedPort"].Put(uint32(0), port); err != nil {
		t.Fatal(err)
	}
	for index, server := range servers {
		client, err := net.DialUDP("udp4", nil, server.LocalAddr().(*net.UDPAddr))
		if err != nil {
			t.Fatal(err)
		}
		defer client.Close()
		const payload = "lookup"
		if _, err := client.Write([]byte(payload)); err != nil {
			t.Fatal(err)
		}
		if err := server.SetReadDeadline(time.Now().Add(time.Second)); err != nil {
			t.Fatal(err)
		}
		var buffer [16]byte
		n, _, err := server.ReadFromUDP(buffer[:])
		if index == 0 {
			if !errors.Is(err, os.ErrDeadlineExceeded) {
				t.Fatalf("read on denied socket = %q (%v), want timeout", buffer[:n], err)
			}
		} else if err != nil || string(buffer[:n]) != payload {
			t.Fatalf("read on permitted socket = %q (%v), want %q", buffer[:n], err, payload)
		}
	}
}

func TestKernel_Hooks_ReusePort(t *testing.T) {
	subject(t, subjectProgramSocket)
	requireKernelTests(t)
	const entry = "ReusePortPolicy"
	collection, err := kernelTestCollection(t, "internal/testdata/tc.go", entry, ebpf.SkReuseport,
		&Options{License: "GPL"})
	if err != nil {
		t.Fatal(err)
	}
	listener, err := unix.Socket(unix.AF_INET, unix.SOCK_DGRAM|unix.SOCK_CLOEXEC, 0)
	if err != nil {
		t.Fatal(err)
	}
	defer unix.Close(listener)
	if err := unix.SetsockoptInt(listener, unix.SOL_SOCKET, unix.SO_REUSEPORT, 1); err != nil {
		t.Fatal(err)
	}
	if err := unix.Bind(listener, &unix.SockaddrInet4{Addr: [4]byte{127, 0, 0, 1}}); err != nil {
		t.Fatal(err)
	}
	addr, err := unix.Getsockname(listener)
	if err != nil {
		t.Fatal(err)
	}
	if err := unix.SetsockoptInt(listener, unix.SOL_SOCKET, unix.SO_ATTACH_REUSEPORT_EBPF, collection.Programs[entry].FD()); err != nil {
		t.Fatal(err)
	}
	if err := unix.SetsockoptTimeval(listener, unix.SOL_SOCKET, unix.SO_RCVTIMEO, &unix.Timeval{Sec: 2}); err != nil {
		t.Fatal(err)
	}
	sender, err := unix.Socket(unix.AF_INET, unix.SOCK_DGRAM|unix.SOCK_CLOEXEC, 0)
	if err != nil {
		t.Fatal(err)
	}
	defer unix.Close(sender)
	for _, payload := range []string{"blocked", "allowed!"} {
		if err := unix.Sendto(sender, []byte(payload), 0, addr); err != nil {
			t.Fatal(err)
		}
	}
	var buffer [16]byte
	n, err := unix.Read(listener, buffer[:])
	if err != nil {
		t.Fatal(err)
	}
	if got := string(buffer[:n]); got != "allowed!" {
		t.Errorf("reuseport delivered %q, want allowed!", got)
	}
}

func TestKernel_Hooks_SocketMapPolicies(t *testing.T) {
	subject(t, subjectProgramSocket)
	requireKernelTests(t)
	for _, direction := range []string{"receive stream", "send message"} {
		t.Run(direction, func(t *testing.T) {
			socketMap, err := ebpf.NewMap(&ebpf.MapSpec{Type: ebpf.SockMap, KeySize: 4, ValueSize: 4, MaxEntries: 1})
			if err != nil {
				t.Fatal(err)
			}
			t.Cleanup(func() { _ = socketMap.Close() })
			hooks := []struct {
				entry   string
				section string
				kind    ebpf.ProgramType
				attach  ebpf.AttachType
			}{
				{"SocketFrameLength", "sk_skb/stream_parser", ebpf.SkSKB, ebpf.AttachSkSKBStreamParser},
				{"SocketStreamVerdict", "sk_skb/stream_verdict", ebpf.SkSKB, ebpf.AttachSkSKBStreamVerdict},
			}
			if direction == "send message" {
				hooks = hooks[:1]
				hooks[0].entry, hooks[0].section, hooks[0].kind, hooks[0].attach = "SocketMessageVerdict", "sk_msg", ebpf.SkMsg, ebpf.AttachSkMsgVerdict
			}
			for _, hook := range hooks {
				collection, err := kernelTestCollection(t, "internal/testdata/tc.go", hook.entry, hook.kind,
					&Options{License: "GPL", Section: hook.section})
				if err != nil {
					t.Fatal(err)
				}
				options := link.RawAttachProgramOptions{Target: socketMap.FD(), Program: collection.Programs[hook.entry], Attach: hook.attach}
				if err := link.RawAttachProgram(options); err != nil {
					t.Fatalf("attach %s to sockmap: %v", hook.entry, err)
				}
				t.Cleanup(func() {
					if err := link.RawDetachProgram(link.RawDetachProgramOptions(options)); err != nil {
						t.Errorf("detach %s from sockmap: %v", hook.entry, err)
					}
				})
			}
			listener, err := net.ListenTCP("tcp4", &net.TCPAddr{IP: net.IPv4(127, 0, 0, 1)})
			if err != nil {
				t.Fatal(err)
			}
			defer listener.Close()
			client, err := net.DialTCP("tcp4", nil, listener.Addr().(*net.TCPAddr))
			if err != nil {
				t.Fatal(err)
			}
			defer client.Close()
			server, err := listener.AcceptTCP()
			if err != nil {
				t.Fatal(err)
			}
			defer server.Close()
			enrolled := server
			if direction == "send message" {
				enrolled = client
			}
			raw, err := enrolled.SyscallConn()
			if err != nil {
				t.Fatal(err)
			}
			var putErr error
			if err := raw.Control(func(fd uintptr) { putErr = socketMap.Put(uint32(0), uint32(fd)) }); err != nil {
				t.Fatal(err)
			}
			if putErr != nil {
				t.Fatal(putErr)
			}
			payload := "good"
			if direction == "receive stream" {
				payload = "goodgood"
			}
			if _, err := client.Write([]byte(payload)); err != nil {
				t.Fatal(err)
			}
			if err := server.SetReadDeadline(time.Now().Add(2 * time.Second)); err != nil {
				t.Fatal(err)
			}
			buffer := make([]byte, len(payload))
			if _, err := io.ReadFull(server, buffer); err != nil || string(buffer) != payload {
				t.Fatalf("sockmap delivered %q (%v), want %q", buffer, err, payload)
			}
			if direction == "send message" {
				if _, err := client.Write([]byte("blocked")); !errors.Is(err, unix.EACCES) {
					t.Fatalf("write denied message = %v, want EACCES", err)
				}
			} else {
				if _, err := client.Write([]byte("bad!")); err != nil {
					t.Fatal(err)
				}
				if n, err := server.Read(buffer); n != 0 || !errors.Is(err, os.ErrDeadlineExceeded) {
					t.Fatalf("sockmap delivered denied frame %q (%v), want read timeout", buffer[:n], err)
				}
			}
		})
	}
}

func TestKernel_Hooks_FlowDissector(t *testing.T) {
	subject(t, subjectProgramSocket)
	requireKernelTests(t)
	const entry = "SelectFlowDissector"
	collection, err := kernelTestCollection(t, "internal/testdata/tc.go", entry, ebpf.FlowDissector,
		&Options{License: "GPL"})
	if err != nil {
		t.Fatal(err)
	}
	enterKernelTestNetNS(t)
	ns, err := unix.Open("/proc/thread-self/ns/net", unix.O_RDONLY|unix.O_CLOEXEC, 0)
	if err != nil {
		t.Fatal(err)
	}
	defer unix.Close(ns)
	program := collection.Programs[entry]
	hook, err := link.AttachNetNs(ns, program)
	if err != nil {
		t.Fatal(err)
	}
	defer hook.Close()
	packet := tcUDPFrame([4]byte{10, 0, 0, 1}, 1234, [4]byte{10, 0, 0, 2}, 4321)
	accepted := &ebpf.RunOptions{Data: packet, DataOut: make([]byte, 128)}
	acceptResult, err := kernelProgramRun(t, program, accepted)
	if err != nil {
		t.Fatal(err)
	}
	keys := accepted.DataOut
	if len(keys) < 24 || binary.NativeEndian.Uint16(keys[2:4]) != 34 ||
		binary.NativeEndian.Uint16(keys[4:6]) != unix.ETH_P_IP || keys[9] != unix.IPPROTO_UDP ||
		binary.BigEndian.Uint16(keys[12:14]) != 1234 || binary.BigEndian.Uint16(keys[14:16]) != 4321 ||
		!bytes.Equal(keys[16:24], []byte{10, 0, 0, 1, 10, 0, 0, 2}) {
		t.Fatalf("IPv4 UDP flow keys = %x, want offset 34, UDP, ports 1234/4321 and both IPv4 addresses", keys)
	}
	binary.BigEndian.PutUint16(packet[12:], 0x0806)
	rejectResult, err := kernelProgramRun(t, program, &ebpf.RunOptions{Data: packet, DataOut: make([]byte, 128)})
	if err != nil {
		t.Fatal(err)
	}
	// Older kernels report a boolean parse result. Newer kernels return the
	// BPF verdict directly. The parsed flow keys are checked either way.
	if acceptResult == 1 && rejectResult == 0 {
		recordFlowDissectorEncoding(t, "boolean")
	} else if acceptResult == 0 && rejectResult == 2 {
		recordFlowDissectorEncoding(t, "bpf_verdict")
	} else {
		t.Fatalf("flow dissector results = %d/%d, want parse/reject", acceptResult, rejectResult)
	}
}

func TestCompileLIRCMode2(t *testing.T) {
	const entry = "ObserveIRPulse"
	object, err := testCompileObject("testdata/tracepoint.go", entry, ebpf.LircMode2, &Options{License: "GPL"})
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

func TestKernel_Hooks_LIRCMode2(t *testing.T) {
	subject(t, subjectProgramLIRC)
	requireKernelTests(t)
	if err := features.HaveProgramType(ebpf.LircMode2); errors.Is(err, ebpf.ErrNotSupported) {
		skipUnsupported(t, "lirc_mode2", "kernel LIRC_MODE2 feature probe: %v", err)
	} else if err != nil {
		t.Fatal(err)
	}
	const entry = "ObserveIRPulse"
	collection, err := kernelTestCollection(t, "internal/testdata/tracepoint.go", entry, ebpf.LircMode2,
		&Options{License: "GPL"})
	if err != nil {
		t.Fatal(err)
	}
	devices, err := filepath.Glob("/sys/class/rc/rc*/uevent")
	if err != nil {
		t.Fatal(err)
	}
	var loopback string
	for _, device := range devices {
		driver, err := os.ReadFile(device)
		if err != nil {
			t.Fatal(err)
		}
		if !bytes.Contains(driver, []byte("DRV_NAME=rc-loopback\n")) {
			continue
		}
		files, err := filepath.Glob(filepath.Join(filepath.Dir(device), "lirc*/uevent"))
		if err != nil {
			t.Fatal(err)
		}
		for _, file := range files {
			info, err := os.ReadFile(file)
			if err != nil {
				t.Fatal(err)
			}
			for _, line := range strings.Split(string(info), "\n") {
				if name, ok := strings.CutPrefix(line, "DEVNAME="); ok {
					loopback = filepath.Join("/dev", name)
				}
			}
		}
	}
	if loopback == "" {
		skipUnavailable(t, "guest has no rc-loopback LIRC character device")
	}
	device, err := os.OpenFile(loopback, os.O_RDWR, 0)
	if err != nil {
		t.Fatal(err)
	}
	defer device.Close()
	options := link.RawAttachProgramOptions{
		Target: int(device.Fd()), Program: collection.Programs[entry], Attach: ebpf.AttachLircMode2,
	}
	if err := link.RawAttachProgram(options); err != nil {
		t.Fatal(err)
	}
	defer func() {
		if err := link.RawDetachProgram(link.RawDetachProgramOptions(options)); err != nil {
			t.Errorf("detach LIRC program: %v", err)
		}
	}()
	const pulse = uint32(1000)
	var duration [4]byte
	binary.NativeEndian.PutUint32(duration[:], pulse)
	if _, err := device.Write(duration[:]); err != nil {
		t.Fatal(err)
	}
	timer := time.NewTimer(2 * time.Second)
	defer timer.Stop()
	ticker := time.NewTicker(10 * time.Millisecond)
	defer ticker.Stop()
	var observed uint32
	for observed != pulse {
		select {
		case <-timer.C:
			t.Fatalf("observed LIRC pulse = %d, want %d", observed, pulse)
		case <-ticker.C:
			if err := collection.Maps["IRPulseLength"].Lookup(uint32(0), &observed); err != nil {
				t.Fatal(err)
			}
		}
	}
}

func TestKernel_Hooks_ReplaceScalarFunction(t *testing.T) {
	subject(t, subjectProgramTracing)
	requireKernelTests(t)
	const symbol = "packet_verdict"
	signed := &btf.Int{Name: "int", Size: 4, Encoding: btf.Signed}
	replaced := &btf.Func{
		Name: symbol, Linkage: btf.GlobalFunc,
		Type: &btf.FuncProto{Params: []btf.FuncParam{{Name: "mode", Type: signed}}, Return: signed},
	}
	entry := &btf.Func{
		Name: "dispatcher", Linkage: btf.GlobalFunc,
		Type: &btf.FuncProto{
			Params: []btf.FuncParam{{Name: "ctx", Type: &btf.Pointer{Target: &btf.Struct{Name: "xdp_md"}}}},
			Return: signed,
		},
	}
	target, err := ebpf.NewProgram(&ebpf.ProgramSpec{
		Name: "dispatcher", Type: ebpf.XDP, License: "GPL",
		Instructions: asm.Instructions{
			btf.WithFuncMetadata(asm.Mov.Imm(asm.R1, 7).WithSymbol(entry.Name), entry),
			asm.Call.Label(symbol),
			asm.Return(),
			btf.WithFuncMetadata(asm.Mov.Imm(asm.R0, int32(testXDPDrop)).WithSymbol(symbol), replaced),
			asm.Return(),
		},
	})
	if err != nil {
		t.Fatal(err)
	}
	defer target.Close()
	handle, err := target.Handle()
	if err != nil {
		t.Fatal(err)
	}
	defer handle.Close()
	reference, err := handle.Spec(nil)
	if err != nil {
		t.Fatal(err)
	}
	const replacementEntry = "ReplacePacketVerdict"
	object, err := kernelTestObject(t, kernelProgramArtifact{
		source: "internal/testdata/tracepoint.go", entry: replacementEntry, kind: ebpf.Extension,
	}, &Options{License: "GPL", Section: "freplace/" + symbol, KernelBTF: reference})
	if err != nil {
		t.Fatal(err)
	}
	collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatal(err)
	}
	spec := collection.Programs[replacementEntry]
	if spec == nil || spec.Type != ebpf.Extension || spec.AttachTo != symbol {
		t.Fatalf("replacement metadata = %+v", spec)
	}
	spec.AttachTarget = target
	replacement, err := ebpf.NewProgram(spec)
	recordKernelVerifierOutcome(t, err)
	if err != nil {
		t.Fatal(err)
	}
	defer replacement.Close()
	packet := tcUDPFrame([4]byte{10, 0, 0, 1}, 1234, [4]byte{10, 0, 0, 2}, 4321)
	expect := func(want uint32) {
		t.Helper()
		if got, _, err := kernelProgramTest(t, target, packet); err != nil || got != want {
			t.Fatalf("dispatcher verdict = %d (%v), want %d", got, err, want)
		}
	}
	expect(testXDPDrop)
	hook, err := link.AttachFreplace(nil, "", replacement)
	if err != nil {
		t.Fatal(err)
	}
	defer hook.Close()
	expect(testXDPPass)
	if err := hook.Close(); err != nil {
		t.Fatal(err)
	}
	expect(testXDPDrop)
}

func TestKernel_Hooks_BTFTrampolines(t *testing.T) {
	subject(t, subjectProgramTracing)
	requireKernelTests(t)
	reference, err := btf.LoadKernelSpec()
	if err != nil {
		t.Fatal(err)
	}
	for _, test := range []struct {
		entry   string
		section string
		kind    uint32
		value   uint64
	}{
		{"TraceFEntry", "fentry/bpf_fentry_test2", 3, 2<<32 | 3},
		{"TraceFExit", "fexit/bpf_fentry_test2", 4, 2<<32 | 3<<16 | 5},
	} {
		t.Run(test.entry, func(t *testing.T) {
			opts := &Options{Section: test.section, License: "GPL", KernelBTF: reference}
			collection, err := kernelTestCollection(t, "internal/testdata/tracepoint.go", test.entry, ebpf.Tracing, opts)
			if err != nil {
				t.Fatal(err)
			}
			reader, err := ringbuf.NewReader(collection.Maps["HelloEvents"])
			if err != nil {
				t.Fatal(err)
			}
			defer reader.Close()
			hook, err := link.AttachTracing(link.TracingOptions{Program: collection.Programs[test.entry]})
			if err != nil {
				t.Fatal(err)
			}
			defer hook.Close()
			// Linux invokes its own fentry fixtures from bpf_prog_test_run_tracing.
			if result, err := kernelProgramRun(t, collection.Programs[test.entry], &ebpf.RunOptions{}); err != nil || result != 0 {
				t.Fatalf("trigger the attached BTF trampoline: result %d, %v", result, err)
			}
			reader.SetDeadline(time.Now().Add(2 * time.Second))
			record, err := reader.Read()
			if err != nil {
				t.Fatal(err)
			}
			if len(record.RawSample) != 16 {
				t.Fatalf("event size = %d, want 16", len(record.RawSample))
			}
			pid := binary.NativeEndian.Uint32(record.RawSample)
			kind := binary.NativeEndian.Uint32(record.RawSample[4:])
			value := binary.NativeEndian.Uint64(record.RawSample[8:])
			if pid != uint32(os.Getpid()) || kind != test.kind || value != test.value {
				t.Errorf("event = {%d %d %#x}, want {%d %d %#x}", pid, kind, value, os.Getpid(), test.kind, test.value)
			}
		})
	}
}

func TestKernel_Calls_TCTailCalls(t *testing.T) {
	subject(t, subjectCalls)
	requireKernelTests(t)

	collection, err := kernelTestCollection(t, "internal/testdata/calls.go", "TCTailCaller", ebpf.SchedCLS)
	if err != nil {
		t.Fatalf("load tail-call collection: %v", err)
	}
	callee, err := kernelTestProgram(t, "internal/testdata/calls.go", "TCTailCallee", ebpf.SchedCLS, ebpf.ProgramOptions{})
	if err != nil {
		t.Fatalf("load tail-call target: %v", err)
	}

	program := collection.Programs["TCTailCaller"]
	packet := tcUDPFrame([4]byte{10, 0, 0, 1}, 12345, [4]byte{10, 0, 0, 1}, 80)
	wantPacket := networkTestRunPacket(packet)
	result, output, err := kernelProgramTest(t, program, wantPacket)
	if err != nil {
		t.Fatalf("run with empty program array: %v", err)
	}
	if result != uint32(testTCShot) {
		t.Fatalf("empty tail-call slot returned %d, want fallback action %d", result, testTCShot)
	}
	if !bytes.Equal(output, wantPacket) {
		t.Fatalf("empty tail-call packet output = %x, want unchanged %x", output, wantPacket)
	}
	if err := collection.Maps["TCProgramArray"].Put(uint32(0), callee); err != nil {
		t.Fatalf("populate program array: %v", err)
	}
	result, output, err = kernelProgramTest(t, program, wantPacket)
	if err != nil {
		t.Fatalf("run through tail call: %v", err)
	}
	if result != uint32(testTCOK) {
		t.Fatalf("tail-call action = %d, want %d", result, testTCOK)
	}
	if !bytes.Equal(output, wantPacket) {
		t.Fatalf("tail-call packet output = %x, want unchanged %x", output, wantPacket)
	}
}

func TestKernel_Verifier_TCContextBounds(t *testing.T) {
	subject(t, subjectBounds)
	requireKernelTests(t)

	_, err := ebpf.NewProgram(&ebpf.ProgramSpec{
		Name:    "badctx",
		Type:    ebpf.SchedCLS,
		License: "GPL",
		Instructions: asm.Instructions{
			asm.LoadMem(asm.R0, asm.R1, 4096, asm.Word),
			asm.Return(),
		},
	})
	recordKernelVerifierOutcome(t, err)
	if err == nil {
		t.Fatal("kernel verifier accepted a load outside the __sk_buff context")
	}
	var verifierError *ebpf.VerifierError
	if errors.As(err, &verifierError) {
		if !strings.Contains(strings.Join(verifierError.Log, "\n"), "invalid bpf_context access") {
			t.Fatalf("program was rejected for an unexpected verifier reason: %v", err)
		}
		return
	}
	if permissionUnavailable(err) {
		t.Fatalf("cannot test verifier rejection because program loading is unavailable: %v", err)
	}
	t.Fatalf("program failed before verifier rejection could be confirmed: %v", err)
}

func tcUDPFrame(source [4]byte, sourcePort uint16, destination [4]byte, destinationPort uint16) []byte {
	packet := make([]byte, 42)
	packet[12], packet[13] = 0x08, 0x00
	packet[14] = 0x45
	binary.BigEndian.PutUint16(packet[16:18], 28)
	packet[22], packet[23] = 64, 17
	copy(packet[26:30], source[:])
	copy(packet[30:34], destination[:])
	binary.BigEndian.PutUint16(packet[34:36], sourcePort)
	binary.BigEndian.PutUint16(packet[36:38], destinationPort)
	binary.BigEndian.PutUint16(packet[38:40], 8)
	binary.BigEndian.PutUint16(packet[24:26], ipv4Checksum(packet[14:34]))
	return packet
}

func ipv4Checksum(header []byte) uint16 {
	var sum uint32
	for index := 0; index+1 < len(header); index += 2 {
		sum += uint32(binary.BigEndian.Uint16(header[index : index+2]))
	}
	for sum>>16 != 0 {
		sum = sum&0xffff + sum>>16
	}
	return ^uint16(sum)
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
			object, err := testCompileObject("testdata/lwt.go", test.entry, test.kind, opts)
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
			dir := writeTempRURAQModule(t, map[string]string{"bad.go": fmt.Sprintf("package testpkg\nimport \"ruraq.dev\"\nfunc Bad(p *ruraq.%s) int32 {pkt:=p.Bytes();if len(pkt)>0{pkt[0]=0};return 0}\n", hook)})
			if _, err := testCompileObject(filepath.Join(dir, "bad.go"), "Bad", test.kind, opts); err == nil || !strings.Contains(err.Error(), "read-only packet") {
				t.Fatalf("read-only packet write error = %v", err)
			}
		})
	}
}

func TestKernel_Packets_LightweightRoutes(t *testing.T) {
	subject(t, subjectProgramLWT)
	requireKernelTests(t)
	for _, test := range []struct {
		attachment string
		entry      string
		kind       ebpf.ProgramType
	}{
		{"in", "LWTIPv4Verdict", ebpf.LWTIn},
		{"out", "LWTIPv4Out", ebpf.LWTOut},
		{"xmit", "LWTIPv4Xmit", ebpf.LWTXmit},
		{"seg6local", "LWTIPv6SegmentVerdict", ebpf.LWTSeg6Local},
	} {
		t.Run(test.attachment, func(t *testing.T) {
			runtime.LockOSThread()
			original, err := unix.Open("/proc/thread-self/ns/net", unix.O_RDONLY|unix.O_CLOEXEC, 0)
			if err != nil {
				runtime.UnlockOSThread()
				t.Fatal(err)
			}
			defer unix.Close(original)
			defer func() {
				if err := unix.Setns(original, unix.CLONE_NEWNET); err != nil {
					t.Errorf("restore network namespace: %v", err)
					return
				}
				runtime.UnlockOSThread()
			}()
			if err := unix.Unshare(unix.CLONE_NEWNET); err != nil {
				t.Fatal(err)
			}
			ip := func(args ...string) {
				t.Helper()
				if output, err := exec.Command("ip", args...).CombinedOutput(); err != nil {
					t.Fatalf("ip %s: %v: %s", strings.Join(args, " "), err, output)
				}
			}
			ip("link", "set", "lo", "up")

			collection, err := kernelTestCollection(t, "internal/testdata/lwt.go", test.entry, test.kind)
			if err != nil {
				t.Fatalf("load %s: %v", test.kind, err)
			}
			pinDir, err := os.MkdirTemp("/sys/fs/bpf", "ruraq-lwt-")
			if err != nil {
				t.Fatal(err)
			}
			defer os.Remove(pinDir)
			pin := filepath.Join(pinDir, "program")
			if err := collection.Programs[test.entry].Pin(pin); err != nil {
				t.Fatal(err)
			}
			defer os.Remove(pin)

			var route []string
			if test.kind == ebpf.LWTIn || test.kind == ebpf.LWTOut || test.kind == ebpf.LWTXmit || test.kind == ebpf.LWTSeg6Local {
				for _, iface := range []string{"all", "lo"} {
					sysctl := "/proc/sys/net/ipv6/conf/" + iface + "/seg6_enabled"
					if err := os.WriteFile(sysctl, []byte("1\n"), 0644); err != nil {
						if errors.Is(err, os.ErrNotExist) {
							skipUnsupported(t, "seg6local End.BPF", "guest has no SRv6 sysctl: %v", err)
						}
						t.Fatal(err)
					}
				}
				ip("-6", "addr", "add", "fd00::1/128", "dev", "lo", "nodad")
				route = []string{"-6", "route", "add", "local", "fd00::2/128", "table", "local",
					"encap", "seg6local", "action", "End.BPF", "endpoint", "pinned", pin, "count", "dev", "lo"}
			} else {
				route = []string{"-4", "route", "replace", "local", "127.0.0.1/32", "table", "local",
					"proto", "static", "scope", "host", "encap", "bpf", test.attachment, "pinned", pin, "dev", "lo"}
			}
			if output, err := exec.Command("ip", route...).CombinedOutput(); err != nil {
				if strings.Contains(string(output), "lwt encapsulation type not supported") {
					skipUnsupported(t, test.kind.String(), "kernel rejected the %s route attachment: %s", test.kind, output)
				}
				t.Fatalf("attach %s to isolated route: %v: %s", test.kind, err, output)
			}
			if test.kind == ebpf.LWTIn || test.kind == ebpf.LWTOut || test.kind == ebpf.LWTXmit || test.kind == ebpf.LWTSeg6Local {
				requireLWTSegmentForwarding(t, ip)
				return
			}
			server, err := net.ListenUDP("udp4", &net.UDPAddr{IP: net.IPv4(127, 0, 0, 1)})
			if err != nil {
				t.Fatal(err)
			}
			defer server.Close()
			client, err := net.DialUDP("udp4", nil, server.LocalAddr().(*net.UDPAddr))
			if err != nil {
				t.Fatal(err)
			}
			defer client.Close()
			if _, err := client.Write([]byte("blocked")); err != nil && !errors.Is(err, unix.EPERM) {
				t.Fatalf("send rejected datagram: %v", err)
			}
			if _, err := client.Write([]byte("pass")); err != nil {
				t.Fatalf("send permitted datagram: %v", err)
			}

			if err := server.SetReadDeadline(time.Now().Add(2 * time.Second)); err != nil {
				t.Fatal(err)
			}
			var buffer [64]byte
			n, _, err := server.ReadFromUDP(buffer[:])
			if err != nil || string(buffer[:n]) != "pass" {
				t.Fatalf("%s route delivered %q (%v), want only permitted datagram", test.kind, buffer[:n], err)
			}
			// The rejected datagram must stay absent after the permitted one.
			if err := server.SetReadDeadline(time.Now().Add(50 * time.Millisecond)); err != nil {
				t.Fatal(err)
			}
			if n, _, err := server.ReadFromUDP(buffer[:]); !errors.Is(err, os.ErrDeadlineExceeded) {
				t.Fatalf("%s route delivered a second datagram %q (%v)", test.kind, buffer[:n], err)
			}
		})
	}
}

// End.BPF advances the segment and routes the packet to a non-loopback
// next hop. Observe the forwarded packet at the other end of a veth pair.
func requireLWTSegmentForwarding(t *testing.T, ip func(...string)) {
	t.Helper()
	if err := os.WriteFile("/proc/sys/net/ipv6/conf/all/forwarding", []byte("1\n"), 0644); err != nil {
		t.Fatal(err)
	}
	ip("link", "add", "lwt-out", "type", "veth", "peer", "name", "lwt-peer")
	if err := os.WriteFile("/proc/sys/net/ipv6/conf/lwt-peer/disable_ipv6", []byte("1\n"), 0644); err != nil {
		t.Fatal(err)
	}
	ip("link", "set", "lwt-peer", "address", "02:00:00:00:00:03")
	ip("link", "set", "lwt-peer", "up")
	ip("link", "set", "lwt-out", "up")
	ip("-6", "route", "add", "fd00::3/128", "dev", "lwt-out")
	ip("-6", "neigh", "add", "fd00::3", "lladdr", "02:00:00:00:00:03", "nud", "permanent", "dev", "lwt-out")

	iface, err := net.InterfaceByName("lwt-peer")
	if err != nil {
		t.Fatal(err)
	}
	protocol := binary.NativeEndian.Uint16([]byte{0x86, 0xdd})
	receiver, err := unix.Socket(unix.AF_PACKET, unix.SOCK_DGRAM|unix.SOCK_CLOEXEC, int(protocol))
	if err != nil {
		t.Fatal(err)
	}
	defer unix.Close(receiver)
	if err := unix.Bind(receiver, &unix.SockaddrLinklayer{Ifindex: iface.Index, Protocol: protocol}); err != nil {
		t.Fatal(err)
	}
	if err := unix.SetsockoptTimeval(receiver, unix.SOL_SOCKET, unix.SO_RCVTIMEO, &unix.Timeval{Sec: 2}); err != nil {
		t.Fatal(err)
	}

	sender, err := unix.Socket(unix.AF_INET6, unix.SOCK_RAW|unix.SOCK_CLOEXEC, unix.IPPROTO_RAW)
	if err != nil {
		t.Fatal(err)
	}
	defer unix.Close(sender)
	var sid [16]byte
	copy(sid[:], net.ParseIP("fd00::2").To16())
	const port = 43210
	for _, payload := range []string{"blocked", "pass"} {
		if err := unix.Sendto(sender, lwtSegmentDatagram(port, payload), 0, &unix.SockaddrInet6{Addr: sid}); err != nil {
			t.Fatalf("send SRv6 datagram %q: %v", payload, err)
		}
	}
	want := lwtSegmentDatagram(port, "pass")
	copy(want[24:40], net.ParseIP("fd00::3").To16())
	want[7]-- // Hop limit
	want[43] = 0
	read := func() ([]byte, error) {
		for {
			var buf [256]byte
			n, _, err := unix.Recvfrom(receiver, buf[:], 0)
			if err != nil {
				return nil, err
			}
			// Link-local configuration can generate neighbor discovery packets.
			if n > 40 && buf[6] == unix.IPPROTO_ROUTING {
				return buf[:n], nil
			}
		}
	}
	got, err := read()
	if err != nil || !bytes.Equal(got, want) {
		counters, _ := exec.Command("ip", "-6", "-s", "route", "show", "table", "local", "fd00::2/128").CombinedOutput()
		t.Fatalf("End.BPF route forwarded %x (%v), want %x\n%s", got, err, want, counters)
	}
	timeout := unix.NsecToTimeval((50 * time.Millisecond).Nanoseconds())
	if err := unix.SetsockoptTimeval(receiver, unix.SOL_SOCKET, unix.SO_RCVTIMEO, &timeout); err != nil {
		t.Fatal(err)
	}
	if got, err := read(); !errors.Is(err, unix.EAGAIN) {
		t.Fatalf("End.BPF route forwarded a second packet %x (%v)", got, err)
	}
}

func lwtSegmentDatagram(port int, payload string) []byte {
	const (
		ipv6Size = 40
		srhSize  = 40
		udpSize  = 8
	)
	src, sid, dst := net.ParseIP("fd00::1").To16(), net.ParseIP("fd00::2").To16(), net.ParseIP("fd00::3").To16()
	packet := make([]byte, ipv6Size+srhSize+udpSize+len(payload))
	ip := packet[:ipv6Size]
	ip[0], ip[6], ip[7] = 6<<4, unix.IPPROTO_ROUTING, 64
	binary.BigEndian.PutUint16(ip[4:6], uint16(len(packet)-ipv6Size))
	copy(ip[8:24], src)
	copy(ip[24:40], sid)

	// Segment lists run in reverse traversal order. End.BPF advances from sid to dst.
	srh := packet[ipv6Size : ipv6Size+srhSize]
	srh[0], srh[1], srh[2], srh[3], srh[4] = unix.IPPROTO_UDP, srhSize/8-1, 4, 1, 1
	copy(srh[8:24], dst)
	copy(srh[24:40], sid)
	udp := packet[ipv6Size+srhSize:]
	binary.BigEndian.PutUint16(udp[0:2], 54321)
	binary.BigEndian.PutUint16(udp[2:4], uint16(port))
	binary.BigEndian.PutUint16(udp[4:6], uint16(len(udp)))
	copy(udp[udpSize:], payload)

	// The UDP pseudo-header uses the final destination, even before routing.
	sum := uint32(len(udp) + unix.IPPROTO_UDP)
	for _, part := range [][]byte{src, dst, udp} {
		for len(part) >= 2 {
			sum += uint32(binary.BigEndian.Uint16(part))
			part = part[2:]
		}
		if len(part) != 0 {
			sum += uint32(part[0]) << 8
		}
	}
	for sum>>16 != 0 {
		sum = sum&0xffff + sum>>16
	}
	checksum := ^uint16(sum)
	if checksum == 0 {
		checksum = 0xffff
	}
	binary.BigEndian.PutUint16(udp[6:8], checksum)
	return packet
}

func writeTempRURAQModule(t *testing.T, files map[string]string) string {
	t.Helper()
	root, err := kernelRepositoryRoot()
	if err != nil {
		t.Fatal(err)
	}
	dir := t.TempDir()
	goMod := fmt.Sprintf(`module example.com/testpkg

go 1.27.0

require (
	ruraq.dev v0.0.0
	github.com/cilium/ebpf v0.22.1-0.20261008140520-cc4947e88a91
	golang.org/x/mod v0.43.0
	golang.org/x/sync v0.25.0
	golang.org/x/sys v0.50.0
	golang.org/x/tools v0.53.0
)

replace ruraq.dev => %s
`, root)
	if err := os.WriteFile(filepath.Join(dir, "go.mod"), []byte(goMod), 0o644); err != nil {
		t.Fatal(err)
	}
	goSum, err := os.ReadFile(filepath.Join(root, "go.sum"))
	if err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(dir, "go.sum"), goSum, 0o644); err != nil {
		t.Fatal(err)
	}
	for name, content := range files {
		full := filepath.Join(dir, name)
		if err := os.MkdirAll(filepath.Dir(full), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(full, []byte(content), 0o644); err != nil {
			t.Fatal(err)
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
		{"xdp.go", "XDPFilterMarker", ebpf.XDP, "", "xdp"},
		{"bpf_maps.go", "XDPFragsReaderAt", ebpf.XDP, "", "xdp.frags"},
		{"bpf_maps.go", "XDPDevMapRedirect", ebpf.XDP, "xdp/devmap", "xdp/devmap"},
		{"bpf_maps.go", "XDPCPUMapRedirect", ebpf.XDP, "xdp/cpumap", "xdp/cpumap"},
		{"tc.go", "TCDatagramAction", ebpf.SchedCLS, "", "classifier"},
		{"tc.go", "TCXIngressPolicy", ebpf.SchedCLS, "", "tcx/ingress"},
		{"tc.go", "NetkitPrimaryPolicy", ebpf.SchedCLS, "", "netkit/primary"},
		{"tc.go", "CgroupPacketPolicy", ebpf.CGroupSKB, "", "cgroup_skb/ingress"},
		{"tc.go", "CgroupConnectPolicy", ebpf.CGroupSockAddr, "cgroup/connect4", "cgroup/connect4"},
		{"tc.go", "CgroupSocketOptionPolicy", ebpf.CGroupSockopt, "cgroup/setsockopt", "cgroup/setsockopt"},
		{"tc.go", "CgroupSocketPolicy", ebpf.CGroupSock, "cgroup/sock_create", "cgroup/sock_create"},
		{"tc.go", "SocketFrameLength", ebpf.SkSKB, "", "sk_skb/stream_parser"},
		{"tc.go", "SocketStreamVerdict", ebpf.SkSKB, "", "sk_skb/stream_verdict"},
		{"tracepoint_process.go", "TaskIteratorObservation", ebpf.Tracing, "", "iter/task"},
		{"tracepoint_process.go", "TracepointSyscallNumber", ebpf.RawTracepoint, "raw_tp/sys_enter", "raw_tp/sys_enter"},
		{"tracepoint_process.go", "TracepointSyscallResult", ebpf.RawTracepoint, "raw_tp/sys_exit", "raw_tp/sys_exit"},
		{"lwt.go", "LWTIPv4Xmit", ebpf.LWTXmit, "lwt_xmit", "lwt_xmit"},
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
			_, err := testCompileObject("testdata/tc.go", test.entry, test.kind, &Options{License: "GPL", Section: test.section})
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
			code: `package testpkg
import "ruraq.dev"
//ruraq:section tcx/ingress
func BadTCX(tc *ruraq.TC) ruraq.Verdict { return ruraq.Tx }
`,
			want: "does not support ruraq.Verdict",
		},
		{
			name: "netkit rejects invalid verdict Aborted",
			code: `package testpkg
import "ruraq.dev"
//ruraq:section netkit/primary
func BadNetkit(tc *ruraq.TC) ruraq.Verdict { return ruraq.Aborted }
`,
			want: "does not support ruraq.Verdict",
		},
		{
			name: "cgroup ingress rejects raw int32",
			code: `package testpkg
import "ruraq.dev"
func BadIngress(c *ruraq.CgroupSKB) int32 { return 2 }
`,
			want: "func(*ruraq.CgroupSKB) bool or ruraq.Verdict",
		},
		{
			name: "cgroup egress rejects Next",
			code: `package testpkg
import "ruraq.dev"
//ruraq:section cgroup_skb/egress
func BadEgress(c *ruraq.CgroupSKB) ruraq.Verdict { return ruraq.Next }
`,
			want: "does not support ruraq.Verdict",
		},
		{
			name: "socket filter rejects negative return",
			code: `package testpkg
import "ruraq.dev"
func BadSockFilt(ctx *ruraq.SocketFilter) int { return -1 }
`,
			want: "must be proven non-negative",
		},
	}
	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			dir := writeTempRURAQModule(t, map[string]string{"bad.go": tc.code})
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

	dir := writeTempRURAQModule(t, map[string]string{
		"entries.go": `package testpkg

import (
	"ruraq.dev"
	"syscall"
)

//ruraq:section fentry/bpf_fentry_test2
func Enter(a int32) {}

//ruraq:section fexit/bpf_fentry_test2
func Exit(_ int32, _ uint64, res int32) { _ = res }

//ruraq:section fentry.s/bpf_fentry_test2
func SleepEnter() {}

//ruraq:section fmod_ret/bpf_fentry_test2
func ModRet(a int32, b uint64) error {
	if a != 0 {
		return syscall.EPERM
	}
	return nil
}

//ruraq:section lsm/mmap_addr
func Guard(addr uint64, prev int32) error {
	if prev != 0 {
		return syscall.Errno(-prev)
	}
	if addr < 4096 {
		return syscall.EPERM
	}
	return nil
}

//ruraq:section lsm_cgroup/mmap_addr
func CgroupGuard(addr uint64) int32 {
	if addr < 4096 {
		return int32(ruraq.Drop)
	}
	return int32(ruraq.Pass)
}

//ruraq:section tp_btf/sched_switch
func OnSwitch(preempt int32) { _ = preempt }

//ruraq:section tracepoint/syscalls/sys_enter_openat
func StaticTP(ctx *ruraq.Tracepoint) {}

//ruraq:section tracepoint
func DynamicTP(ctx *ruraq.Tracepoint) {}
`,
	})

	// ListPackages must succeed without kernel BTF and report unresolved ABIStatus for BTF entries.
	listed, err := newCompiler().ListPackages(dir, []string{"."}, nil)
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

	objs, err := CompilePackageELFs(dir, []string{"."}, "", &Options{License: "GPL", EnableBTF: true, KernelBTF: refBTF})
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
			dir := writeTempRURAQModule(t, map[string]string{"bad.go": tc.code})
			_, err := newCompiler().ListPackages(dir, []string{"."}, nil)
			if err == nil || !strings.Contains(err.Error(), tc.want) {
				t.Fatalf("ListPackages = %v, want substring %q", err, tc.want)
			}
		})
	}
}

func TestKernel_Hooks_ExplicitContractsAndDirectives(t *testing.T) {
	subject(t, subjectProgramTracing)
	requireKernelTests(t)
	kernelBTF, err := btf.LoadKernelSpec()
	if err != nil {
		t.Fatalf("load running kernel BTF: %v", err)
	}
	dir := writeTempRURAQModule(t, map[string]string{
		"explicit.go": `package testpkg

import "ruraq.dev"

var Observed [4]int32

func ExplicitTCX(ctx *ruraq.TC) ruraq.Verdict {
	if len(ctx.Bytes()) >= 14 {
		return ruraq.Pass
	}
	return ruraq.Drop
}

func ExplicitCgroupIngress(ctx *ruraq.CgroupSKB) bool {
	if len(ctx.Bytes()) > 0 {
		return true
	}
	return false
}

//ruraq:section cgroup_skb/egress
func ExplicitCgroupEgress(c *ruraq.CgroupSKB) ruraq.Verdict {
	if len(c.Bytes()) > 0 {
		c.ReportCongestion()
		return ruraq.Pass
	}
	return ruraq.Drop
}

func ExplicitSocketFilter(ctx *ruraq.SocketFilter) int {
	if len(ctx.Bytes()) >= 14 {
		return 64
	}
	return 0
}

//ruraq:section fentry/bpf_fentry_test2
func VoidPrefixFentry(a int32) {
	Observed[0] = a
}

//ruraq:section fexit/bpf_fentry_test2
func VoidFexit(_ int32, _ uint64, result int32) {
	Observed[1] = result
}
`,
	})
	objs, err := CompilePackageELFs(dir, []string{"."}, "", &Options{License: "GPL", EnableBTF: true, EnableCORE: true, KernelBTF: kernelBTF})
	if err != nil {
		t.Fatalf("CompilePackageELFs: %v", err)
	}
	spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(objs[0].Object))
	if err != nil {
		t.Fatalf("LoadCollectionSpecFromReader: %v", err)
	}
	coll, err := ebpf.NewCollection(spec)
	if err != nil {
		t.Fatalf("NewCollection: %v", err)
	}
	defer coll.Close()

	packet := networkTestRunPacket(make([]byte, 64))
	if ret, _, err := kernelProgramTest(t, coll.Programs["ExplicitTCX"], packet); err != nil || int32(ret) != 0 {
		t.Fatalf("ExplicitTCX = (%d, %v), want (0, nil)", int32(ret), err)
	}
	if ret, _, err := kernelProgramTest(t, coll.Programs["ExplicitCgroupIngress"], packet); err != nil || ret != 1 {
		t.Fatalf("ExplicitCgroupIngress = (%d, %v), want (1, nil)", ret, err)
	}
	if ret, _, err := kernelProgramTest(t, coll.Programs["ExplicitCgroupEgress"], packet); err != nil || ret != 3 {
		t.Fatalf("ExplicitCgroupEgress = (%d, %v), want (3, nil)", ret, err)
	}
	if ret, _, err := kernelProgramTest(t, coll.Programs["ExplicitSocketFilter"], packet); err != nil || ret != 64 {
		t.Fatalf("ExplicitSocketFilter = (%d, %v), want (64, nil)", ret, err)
	}

	// Attach VoidPrefixFentry and VoidFexit to bpf_fentry_test2 and trigger via BPF_PROG_TEST_RUN.
	fentryLink, err := link.AttachTracing(link.TracingOptions{Program: coll.Programs["VoidPrefixFentry"]})
	if err != nil {
		t.Fatalf("AttachTracing(VoidPrefixFentry): %v", err)
	}
	defer fentryLink.Close()
	fexitLink, err := link.AttachTracing(link.TracingOptions{Program: coll.Programs["VoidFexit"]})
	if err != nil {
		t.Fatalf("AttachTracing(VoidFexit): %v", err)
	}
	defer fexitLink.Close()

	if _, err := coll.Programs["VoidPrefixFentry"].Run(&ebpf.RunOptions{}); err != nil {
		t.Fatalf("Run(VoidPrefixFentry): %v", err)
	}
	var gotArg, gotRes int32
	if err := coll.Maps["Observed"].Lookup(uint32(0), &gotArg); err != nil {
		t.Fatalf("Lookup(0): %v", err)
	}
	if err := coll.Maps["Observed"].Lookup(uint32(1), &gotRes); err != nil {
		t.Fatalf("Lookup(1): %v", err)
	}
	// bpf_fentry_test2(2, 3) returns 2 + 3 = 5 in Linux net/bpf/test_run.c.
	if gotArg != 2 || gotRes != 5 {
		t.Fatalf("Observed = (arg0=%d, res=%d), want (2, 5)", gotArg, gotRes)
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
				_, err = testCompileFile("testdata/bpf_maps.go", tc.entry, tc.kind)
			} else {
				source := readCompilerSourceCase(t, tc.sourceCase)
				dir := writeTempRURAQModule(t, map[string]string{"bad.go": source})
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
			_, err := testCompileFile("testdata/bpf_maps.go", tc.entry, ebpf.XDP)
			if err != nil && (tc.want == "" || !strings.Contains(err.Error(), tc.want)) || err == nil && tc.want != "" {
				t.Fatalf("got %v want %q", err, tc.want)
			}
		})
	}
	if _, err := testCompileFile("testdata/xdp.go", "PacketSliceReturnRejected", ebpf.XDP); err == nil ||
		!strings.Contains(err.Error(), "packet-backed slices cannot escape") || !strings.Contains(err.Error(), "xdp.go:") {
		t.Fatalf("returned packet view error = %v, want an explicit packet escape rejection", err)
	}
}

func TestXDPFragmentReader(t *testing.T) {
	obj, err := testCompileObject("testdata/bpf_maps.go", "XDPFragsReaderAt", ebpf.XDP, &Options{Section: "xdp.frags", License: "GPL"})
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

func TestPacketReadOnly(t *testing.T) {
	for _, tc := range []struct {
		entry, section string
		kind           ebpf.ProgramType
	}{
		{"ReadOnlySocketFilter", "socket", ebpf.SocketFilter},
		{"ReadOnlyCgroupSKBIngress", "cgroup_skb/ingress", ebpf.CGroupSKB},
		{"ReadOnlyFlowDissector", "flow_dissector", ebpf.FlowDissector},
		{"ReadOnlyNetfilter", "netfilter", ebpf.Netfilter},
	} {
		t.Run(tc.entry, func(t *testing.T) {
			_, err := testCompileObject("testdata/bpf_maps.go", tc.entry, tc.kind, &Options{License: "GPL", Section: tc.section, EnableCORE: true})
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

func TestTaskIdentityAndAddrPortDeadLoad(t *testing.T) {
	if _, err := testCompileObject("testdata/tracepoint.go", "TaskIdentityTracepoint", ebpf.TracePoint, &Options{License: "GPL"}); err != nil {
		t.Fatalf("TaskIdentityTracepoint compile error: %v", err)
	}
	if _, err := testCompileObject("testdata/tracepoint.go", "TaskIdentityXDPRejected", ebpf.XDP, &Options{License: "GPL"}); err == nil || !strings.Contains(err.Error(), "task context") {
		t.Fatalf("TaskIdentityXDPRejected error = %v, want task-context rejection", err)
	}

	apObj, err := testCompileObject("testdata/tc.go", "Connect6PortOnly", ebpf.CGroupSockAddr, &Options{License: "GPL", Section: "cgroup/connect6"})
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
	if _, err := testCompileObject("testdata/tc.go", "VerdictXDPNextRejected", ebpf.XDP, &Options{License: "GPL"}); err == nil {
		t.Fatal("VerdictXDPNextRejected unexpectedly compiled")
	}
	if _, err := testCompileObject("testdata/tc.go", "VerdictNetfilterTxRejected", ebpf.Netfilter, &Options{License: "GPL"}); err == nil {
		t.Fatal("VerdictNetfilterTxRejected unexpectedly compiled")
	}
	if _, err := testCompileObject("testdata/tc.go", "VerdictTCNextRejected", ebpf.SchedCLS, &Options{License: "GPL"}); err == nil {
		t.Fatal("VerdictTCNextRejected unexpectedly compiled")
	}
	if _, err := testCompileObject("testdata/tc.go", "CgroupEgressCongestion", ebpf.CGroupSKB, &Options{License: "GPL", Section: "cgroup_skb/egress"}); err != nil {
		t.Fatalf("CgroupEgressCongestion failed: %v", err)
	}
	if _, err := testCompileObject("testdata/tc.go", "CgroupIngressCongestionRejected", ebpf.CGroupSKB, &Options{License: "GPL", Section: "cgroup_skb/ingress"}); err == nil {
		t.Fatal("CgroupIngressCongestionRejected unexpectedly compiled")
	}
	if _, err := testCompileObject("testdata/tc.go", "CgroupBindBypass", ebpf.CGroupSockAddr, &Options{License: "GPL", Section: "cgroup/bind4"}); err != nil {
		t.Fatalf("CgroupBindBypass failed: %v", err)
	}
	if _, err := testCompileObject("testdata/tc.go", "CgroupConnectBypassRejected", ebpf.CGroupSockAddr, &Options{License: "GPL", Section: "cgroup/connect4"}); err == nil {
		t.Fatal("CgroupConnectBypassRejected unexpectedly compiled")
	}
}

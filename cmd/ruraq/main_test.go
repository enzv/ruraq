// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

import (
	"bytes"
	"crypto/sha256"
	"debug/elf"
	"encoding/json"
	"fmt"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/btf"
	"golang.org/x/tools/txtar"

	compiler "ruraq.dev/internal"
)

func TestRunBuildWritesCiliumObject(t *testing.T) {
	output := filepath.Join(t.TempDir(), "hello.o")
	var stdout, stderr bytes.Buffer
	err := run([]string{"build", "-elf-only", "-entry=TracepointRingbufEvent", "-o=" + output, "../../internal/testdata/tracepoint.go"}, &stdout, &stderr)
	if err != nil {
		t.Fatalf("run: %v\nstderr: %s", err, stderr.String())
	}
	if stdout.Len() != 0 {
		t.Fatalf("successful command wrote to stdout: %q", stdout.String())
	}
	assertProgramObject(t, output, "TracepointRingbufEvent", ebpf.TracePoint, "tracepoint", "GPL")
}

func TestRunVerifyValidatesArgumentsAndSingleEntryInference(t *testing.T) {
	var stdout, stderr bytes.Buffer
	if err := run([]string{"verify"}, &stdout, &stderr); err == nil || !strings.Contains(err.Error(), "usage: ruraq verify") {
		t.Fatalf("run(verify) error = %v, want usage error", err)
	}
	missing := filepath.Join(t.TempDir(), "missing.o")
	if err := run([]string{"verify", "-entry", "Entry", missing}, &stdout, &stderr); err == nil || !strings.Contains(err.Error(), "read") {
		t.Fatalf("run(verify missing object) error = %v, want object read error", err)
	}

	// Build a multi-entry ELF and confirm verify without -entry lists available names.
	dir := buildModule(t, map[string]string{
		"filter.go": `package app
import "ruraq.dev"
func Ingress(_ *ruraq.XDP) ruraq.Verdict { return ruraq.Drop }
func Egress(_ *ruraq.XDP) ruraq.Verdict  { return ruraq.Pass }
`,
	})
	obj := filepath.Join(dir, "multi.o")
	if err := runInDir(dir, []string{"build", "-elf-only", "-o", obj, "."}, &stdout, &stderr); err != nil {
		t.Fatalf("build multi-entry object: %v\n%s", err, stderr.String())
	}
	err := runInDir(dir, []string{"verify", obj}, &stdout, &stderr)
	if err == nil || !strings.Contains(err.Error(), "multiple entries") || !strings.Contains(err.Error(), "Egress") || !strings.Contains(err.Error(), "Ingress") {
		t.Fatalf("run(verify multi-entry) error = %v, want multiple entries list", err)
	}
}

func TestBuildInspectVerifyAndExplain(t *testing.T) {
	objectPath := filepath.Join(t.TempDir(), "filter.o")
	var stdout, stderr bytes.Buffer
	buildArgs := []string{
		"build", "-elf-only", "-entry=XDPFilterMarker", "-o=" + objectPath,
		"../../internal/testdata/xdp.go",
	}
	if err := run(buildArgs, &stdout, &stderr); err != nil {
		t.Fatalf("build object: %v\nstderr: %s", err, stderr.String())
	}
	object, err := os.ReadFile(objectPath)
	if err != nil {
		t.Fatal(err)
	}
	outputs, err := os.ReadDir(filepath.Dir(objectPath))
	if err != nil {
		t.Fatal(err)
	}
	if len(outputs) != 1 || outputs[0].Name() != filepath.Base(objectPath) {
		t.Fatalf("build outputs = %v, want only %s", outputs, filepath.Base(objectPath))
	}
	_, extInfo, err := btf.LoadSpecAndExtInfosFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("read emitted BTF metadata: %v", err)
	}
	functions, lines, _ := extInfo.Section("xdp")
	if len(functions) == 0 || len(lines) == 0 {
		t.Fatalf("BTF function records = %d and line records = %d, want both", len(functions), len(lines))
	}

	// Default inspect prints a concise human summary.
	stdout.Reset()
	if err := run([]string{"inspect", objectPath}, &stdout, &stderr); err != nil {
		t.Fatalf("inspect human: %v", err)
	}
	for _, want := range []string{"Object", "SHA256", "BTF", "Programs", "XDPFilterMarker"} {
		if !strings.Contains(stdout.String(), want) {
			t.Errorf("human inspect output missing %q:\n%s", want, stdout.String())
		}
	}

	// Explicit -json preserves the machine-readable schema.
	stdout.Reset()
	if err := run([]string{"inspect", "-json", objectPath}, &stdout, &stderr); err != nil {
		t.Fatalf("inspect -json: %v", err)
	}
	var inspection compiler.ELFInspection
	if err := json.Unmarshal(stdout.Bytes(), &inspection); err != nil {
		t.Fatalf("decode inspect output: %v", err)
	}
	if len(inspection.Programs) != 1 || inspection.Programs[0].Name != "XDPFilterMarker" || inspection.BTFSHA256 == "" {
		t.Fatalf("inspect output = %#v", inspection)
	}
	if want := fmt.Sprintf("%x", sha256.Sum256(object)); inspection.ELFSHA256 != want {
		t.Errorf("inspect ELF SHA-256 = %s, want %s", inspection.ELFSHA256, want)
	}
	var fields struct {
		Programs []map[string]json.RawMessage `json:"programs"`
	}
	if err := json.Unmarshal(stdout.Bytes(), &fields); err != nil {
		t.Fatal(err)
	}
	for _, name := range []string{"instructionSlots", "registerMoves", "framePointerLoads", "framePointerStores"} {
		value, exists := fields.Programs[0][name]
		if !exists || string(value) == "null" {
			t.Errorf("inspect program lacks numeric field %q", name)
		}
	}
	direct, err := compiler.InspectELF(object)
	if err != nil {
		t.Fatal(err)
	}
	got, want := inspection.Programs[0], direct.Programs[0]
	if got.Instructions != want.Instructions || got.InstructionSlots != want.InstructionSlots ||
		got.RegisterMoves != want.RegisterMoves || got.FramePointerLoads != want.FramePointerLoads ||
		got.FramePointerStores != want.FramePointerStores {
		t.Errorf("inspect program = %+v, want metrics from ELF inspection %+v", got, want)
	}

	// Offline verify against a synthetic reference BTF file.
	btfBuilder, err := btf.NewBuilder([]btf.Type{&btf.Int{Name: "int", Size: 4, Encoding: btf.Signed}}, nil)
	if err != nil {
		t.Fatal(err)
	}
	rawBTF, err := btfBuilder.Marshal(nil, nil)
	if err != nil {
		t.Fatal(err)
	}
	btfPath := filepath.Join(t.TempDir(), "vmlinux.btf")
	if err := os.WriteFile(btfPath, rawBTF, 0o600); err != nil {
		t.Fatal(err)
	}
	stdout.Reset()
	stderr.Reset()
	if err := run([]string{"verify", "-kernel-btf", btfPath, objectPath}, &stdout, &stderr); err != nil {
		t.Fatalf("verify -kernel-btf: %v\nstderr: %s", err, stderr.String())
	}
	for _, want := range []string{"XDPFilterMarker", "btf", "offline BTF and kfunc check succeeded"} {
		if !strings.Contains(stdout.String(), want) {
			t.Errorf("verify output missing %q:\n%s", want, stdout.String())
		}
	}
}

func TestRunBuildWithTracepointAttachDirective(t *testing.T) {
	const section = "tracepoint/sched/sched_process_exec"
	dir := buildModule(t, map[string]string{
		"tp.go": `package app
import "ruraq.dev"
//ruraq:section tracepoint/sched/sched_process_exec
func TraceExec(ctx *ruraq.Tracepoint) {}
`,
	})
	output := filepath.Join(t.TempDir(), "tracepoint.o")
	var stdout, stderr bytes.Buffer
	err := runInDir(dir, []string{"build", "-elf-only", "-o=" + output, "."}, &stdout, &stderr)
	if err != nil {
		t.Fatalf("run: %v\nstderr: %s", err, stderr.String())
	}
	assertProgramObject(t, output, "TraceExec", ebpf.TracePoint, section, "GPL")
}

func TestRunBuildInfersProgramTypes(t *testing.T) {
	tests := []struct {
		name    string
		sources []string
		entry   string
		kind    ebpf.ProgramType
		section string
	}{
		{name: "xdp", sources: []string{"../../internal/testdata/xdp.go"}, entry: "XDPFilterMarker", kind: ebpf.XDP, section: "xdp"},
		{
			name:    "tc",
			sources: []string{"../../internal/testdata/calls.go", "../../internal/testdata/structs.go"},
			entry:   "TCTailCaller",
			kind:    ebpf.SchedCLS,
			section: "classifier",
		},
		{name: "syscall", sources: []string{"../../internal/testdata/objects.go"}, entry: "ArenaAllocateRelease", kind: ebpf.Syscall, section: "syscall"},
		{
			name:    "raw tracepoint",
			sources: []string{"../../internal/testdata/tracepoint_process.go"},
			entry:   "TracepointSyscallNumber",
			kind:    ebpf.RawTracepoint,
			section: "raw_tp/sys_enter",
		},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			output := filepath.Join(t.TempDir(), test.name+".o")
			var stdout, stderr bytes.Buffer
			args := append([]string{"build", "-elf-only", "-entry=" + test.entry, "-o=" + output}, test.sources...)
			if err := run(args, &stdout, &stderr); err != nil {
				t.Fatalf("run: %v\nstderr: %s", err, stderr.String())
			}
			assertProgramObject(t, output, test.entry, test.kind, test.section, "GPL")
		})
	}
}

func TestParseCLIProgramTypeIncludesSleepableSyscall(t *testing.T) {
	kind, err := compiler.ParseProgramType("syscall")
	if err != nil {
		t.Fatalf("compiler.ParseProgramType(syscall): %v", err)
	}
	if kind != ebpf.Syscall {
		t.Fatalf("compiler.ParseProgramType(syscall) = %v, want %v", kind, ebpf.Syscall)
	}
}

func TestRunBuildWithCOREMetadataByDefault(t *testing.T) {
	output := filepath.Join(t.TempDir(), "core.o")
	var stdout, stderr bytes.Buffer
	if err := run([]string{"build", "-elf-only", "-entry=CoreTaskPortability", "-o=" + output, "../../internal/testdata/core_task_portability.go"}, &stdout, &stderr); err != nil {
		t.Fatalf("run: %v\nstderr: %s", err, stderr.String())
	}
	object, err := os.ReadFile(output)
	if err != nil {
		t.Fatal(err)
	}
	types, extInfos, err := btf.LoadSpecAndExtInfosFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("read emitted BTF metadata: %v", err)
	}
	_, _, fields := extInfos.Section("tracepoint")
	_, _, registers := extInfos.Section(".text")
	if len(fields) != 2 || len(registers) != 1 {
		t.Fatalf("CO-RE relocations: entry=%d subprogram=%d, want 2 and 1", len(fields), len(registers))
	}
	for _, name := range []string{"task_struct", "pt_regs"} {
		var root *btf.Struct
		if err := types.TypeByName(name, &root); err != nil {
			t.Errorf("read local BTF root %s: %v", name, err)
		}
	}
}

func TestRunBuildUsesPackageAndIgnoresUserspaceMain(t *testing.T) {
	directory := buildModule(t, map[string]string{
		"main.go": `package main
func main() {}
func Helper(v uint32) uint32 { return v + 1 }
`,
		"filter.go": `package main
import "ruraq.dev"
func Filter(_ *ruraq.XDP) ruraq.Verdict { return ruraq.Pass }
`,
	})
	var stdout, stderr bytes.Buffer
	if err := runInDir(directory, []string{"build", "-elf-only"}, &stdout, &stderr); err != nil {
		t.Fatalf("run: %v\nstderr: %s", err, stderr.String())
	}
	assertProgramObject(t, filepath.Join(directory, "buildapp.o"), "Filter", ebpf.XDP, "xdp", "GPL")
}

func TestRunBuildOmitsMajorVersionFromDefaultName(t *testing.T) {
	directory := buildModuleWithPath(t, "example.com/buildapp/v2", map[string]string{
		"filter.go": `package app
import "ruraq.dev"
func Filter(_ *ruraq.XDP) ruraq.Verdict { return ruraq.Pass }
`,
	})
	var stdout, stderr bytes.Buffer
	if err := runInDir(directory, []string{"build", "-elf-only"}, &stdout, &stderr); err != nil {
		t.Fatalf("run: %v\nstderr: %s", err, stderr.String())
	}
	assertProgramObject(t, filepath.Join(directory, "buildapp.o"), "Filter", ebpf.XDP, "xdp", "GPL")
}

func TestRunBuildCompilesAllPackageEntriesIntoSeparatePrograms(t *testing.T) {
	directory := buildModule(t, map[string]string{
		"filter.go": `package app
import "ruraq.dev"
func Firewall(_ *ruraq.XDP) ruraq.Verdict { return ruraq.Drop }
func Monitor(_ *ruraq.XDP) ruraq.Verdict { return ruraq.Pass }
func Helper(_ *ruraq.XDP) ruraq.Verdict { return ruraq.Tx }
`,
	})
	var stdout, stderr bytes.Buffer
	if err := runInDir(directory, []string{"build", "-elf-only"}, &stdout, &stderr); err != nil {
		t.Fatalf("build all entries: %v\nstderr: %s", err, stderr.String())
	}
	object := filepath.Join(directory, "buildapp.o")
	collection, err := ebpf.LoadCollectionSpec(object)
	if err != nil {
		t.Fatalf("read multi-program package object: %v", err)
	}
	for _, name := range []string{"Firewall", "Monitor", "Helper"} {
		if collection.Programs[name] == nil {
			t.Errorf("multi-program object has no independent %q program", name)
		}
	}
	if len(collection.Programs) != 3 {
		t.Fatalf("program count = %d, want three separate programs", len(collection.Programs))
	}

	output := filepath.Join(directory, "monitor.o")
	if err := runInDir(directory, []string{"build", "-entry=Monitor", "-o=" + output}, &stdout, &stderr); err != nil {
		t.Fatalf("selected build: %v\nstderr: %s", err, stderr.String())
	}
	assertProgramObject(t, output, "Monitor", ebpf.XDP, "xdp", "GPL")
}

func TestRunBuildCompilesOnlyNamedGoFiles(t *testing.T) {
	directory := buildModule(t, map[string]string{
		"entry.go": `package app
import "ruraq.dev"
func Filter(_ *ruraq.XDP) ruraq.Verdict { if helper() == 2 { return ruraq.Pass }; return ruraq.Drop }
`,
		"helper.go": `package app
func helper() uint32 { return 2 }
`,
		"broken.go": `package app
func broken() { doesNotExist() }
`,
	})
	var stdout, stderr bytes.Buffer
	if err := runInDir(directory, []string{"build", "-elf-only", "entry.go", "helper.go"}, &stdout, &stderr); err != nil {
		t.Fatalf("build named source file: %v\nstderr: %s", err, stderr.String())
	}
	assertProgramObject(t, filepath.Join(directory, "entry.o"), "Filter", ebpf.XDP, "xdp", "GPL")
}

func TestRunBuildRejectsTestSourceFile(t *testing.T) {
	directory := buildModule(t, map[string]string{
		"filter_test.go": `package app
func TestHelper() {}
`,
	})
	var stdout, stderr bytes.Buffer
	err := runInDir(directory, []string{"build", "-elf-only", "filter_test.go"}, &stdout, &stderr)
	if err == nil || !strings.Contains(err.Error(), "test source file") {
		t.Fatalf("run() error = %v, want test-file rejection", err)
	}
}

func TestRunBuildWritesMultiprogramObjectToOutputDirectory(t *testing.T) {
	directory := buildModule(t, map[string]string{
		"filter.go": `package app
import "ruraq.dev"
func Firewall(_ *ruraq.XDP) ruraq.Verdict { return ruraq.Drop }
func Monitor(_ *ruraq.XDP) ruraq.Verdict { return ruraq.Pass }
`,
	})
	var stdout, stderr bytes.Buffer
	outputDir := filepath.Join(directory, "objects") + string(filepath.Separator)
	if err := runInDir(directory, []string{"build", "-elf-only", "-o", outputDir, "."}, &stdout, &stderr); err != nil {
		t.Fatalf("build output directory: %v\nstderr: %s", err, stderr.String())
	}
	collection, err := ebpf.LoadCollectionSpec(filepath.Join(directory, "objects", "buildapp.o"))
	if err != nil {
		t.Fatalf("read package object: %v", err)
	}
	if len(collection.Programs) != 2 {
		t.Fatalf("program count = %d, want two independent programs", len(collection.Programs))
	}
}

func TestRunBuildELFOnlyMultiPackageRequiresOutputDir(t *testing.T) {
	directory := buildModule(t, map[string]string{
		"filter.go": `package app
import "ruraq.dev"
func Filter(_ *ruraq.XDP) ruraq.Verdict { return ruraq.Pass }
`,
	})
	var stdout, stderr bytes.Buffer
	err := runInDir(directory, []string{"build", "-elf-only", "./..."}, &stdout, &stderr)
	if err == nil || !strings.Contains(err.Error(), "require an explicit output directory") {
		t.Fatalf("run(-elf-only ./...) error = %v, want explicit output directory error", err)
	}
}

func TestRunBuildPackagePatternWritesObjectsAndSkipsPackagesWithoutEntries(t *testing.T) {
	directory := buildModule(t, map[string]string{
		"one/filter.go": `package one
import "ruraq.dev"
func Filter(_ *ruraq.XDP) ruraq.Verdict { return ruraq.Drop }
`,
		"two/filter.go": `package two
import "ruraq.dev"
func Filter(_ *ruraq.XDP) ruraq.Verdict { return ruraq.Pass }
`,
		"empty/doc.go": `package empty
`,
	})
	outputDirectory := filepath.Join(directory, "dist") + string(filepath.Separator)
	var stdout, stderr bytes.Buffer
	if err := runInDir(directory, []string{"build", "-elf-only", "-entry=Filter", "-o", outputDirectory, "./..."}, &stdout, &stderr); err != nil {
		t.Fatalf("run: %v\nstderr: %s", err, stderr.String())
	}
	assertProgramObject(t, filepath.Join(directory, "dist", "one.o"), "Filter", ebpf.XDP, "xdp", "GPL")
	assertProgramObject(t, filepath.Join(directory, "dist", "two.o"), "Filter", ebpf.XDP, "xdp", "GPL")
	if _, err := os.Stat(filepath.Join(directory, "dist", "empty.o")); !os.IsNotExist(err) {
		t.Fatalf("package without entries produced an object: stat error = %v", err)
	}
}

func TestRunBuildLoadsExternalModuleImports(t *testing.T) {
	directory := buildModule(t, map[string]string{
		"filter.go": `package app
import (
	"ruraq.dev"
	"example.org/rules/policy"
)
func Filter(_ *ruraq.XDP) ruraq.Verdict { if policy.Decision() == 2 { return ruraq.Pass }; return ruraq.Drop }
`,
		"rules/go.mod": `module example.org/rules

go 1.27.0
`,
		"rules/policy/policy.go": `package policy
import "example.org/rules/value"
func Decision() uint32 { return value.Allow }
`,
		"rules/value/value.go": `package value
const Allow uint32 = 2
`,
	})
	appModule := filepath.Join(directory, "go.mod")
	contents, err := os.ReadFile(appModule)
	if err != nil {
		t.Fatal(err)
	}
	contents = append(contents, []byte("\nrequire example.org/rules v0.0.0\nreplace example.org/rules => ./rules\n")...)
	if err := os.WriteFile(appModule, contents, 0o600); err != nil {
		t.Fatal(err)
	}
	output := filepath.Join(directory, "filter.o")
	var stdout, stderr bytes.Buffer
	if err := runInDir(directory, []string{"build", "-entry=Filter", "-o", output, "."}, &stdout, &stderr); err != nil {
		t.Fatalf("run: %v\nstderr: %s", err, stderr.String())
	}
	assertProgramObject(t, output, "Filter", ebpf.XDP, "xdp", "GPL")
}

func TestRunBuildMatchesBuildTags(t *testing.T) {
	directory := buildModule(t, map[string]string{
		"filter.go": `//go:build ruraq_selected
package app
import "ruraq.dev"
func Tagged(_ *ruraq.XDP) ruraq.Verdict { return ruraq.Pass }
`,
	})
	output := filepath.Join(directory, "tagged.o")
	var stdout, stderr bytes.Buffer
	if err := runInDir(directory, []string{"build", "-tags=ruraq_selected", "-entry=Tagged", "-o=" + output, "."}, &stdout, &stderr); err != nil {
		t.Fatalf("run: %v\nstderr: %s", err, stderr.String())
	}
	assertProgramObject(t, output, "Tagged", ebpf.XDP, "xdp", "GPL")
	withoutTag := filepath.Join(directory, "untagged.o")
	err := runInDir(directory, []string{"build", "-entry=Tagged", "-o=" + withoutTag, "."}, &stdout, &stderr)
	if err == nil {
		t.Fatal("build selected a source file excluded by the default build context")
	}
	if _, err := os.Stat(withoutTag); !os.IsNotExist(err) {
		t.Fatalf("excluded source produced an object: stat error = %v", err)
	}
}

func TestRunBuildUsesImportedTypeIdentity(t *testing.T) {
	directory := buildModule(t, map[string]string{
		"filter.go": `package app
type XDP struct{}
func Fake(_ *XDP) uint32 { return 2 }
`,
	})
	var stdout, stderr bytes.Buffer
	err := runInDir(directory, []string{"build", "-entry=Fake", "."}, &stdout, &stderr)
	if err == nil || !strings.Contains(err.Error(), "unsupported context type") {
		t.Fatalf("run() error = %v, want rejection of a same-named local type", err)
	}
}

func TestRunBuildReportsInvalidEntrySignatureAtSource(t *testing.T) {
	directory := buildModuleWithPath(t, "example.org/buildapp", map[string]string{
		"filter.go": `package app
import "ruraq.dev"
func Invalid(_ *ruraq.XDP) error { return nil }
`,
	})
	const want = "# example.org/buildapp\n./filter.go:3:6: XDP entry must be func(*ruraq.XDP) ruraq.Verdict"
	for _, tc := range []struct {
		pattern string
		elfOnly bool
	}{
		{pattern: ".", elfOnly: false},
		{pattern: "filter.go", elfOnly: true},
	} {
		t.Run(tc.pattern, func(t *testing.T) {
			var stdout, stderr bytes.Buffer
			args := []string{"build", "-entry=Invalid"}
			if tc.elfOnly {
				args = append(args, "-elf-only")
			}
			args = append(args, tc.pattern)
			err := runInDir(directory, args, &stdout, &stderr)
			if err == nil || err.Error() != want {
				t.Fatalf("run() error = %q, want %q", err, want)
			}
			if stdout.Len() != 0 || stderr.Len() != 0 {
				t.Fatalf("run() wrote stdout %q and stderr %q before returning the build error", &stdout, &stderr)
			}
		})
	}
}

func TestRunBuildGroupsGoTypeErrorsByPackage(t *testing.T) {
	directory := buildModuleWithPath(t, "example.org/buildapp", map[string]string{
		"filter.go": `package app
var _ = missingOne
var _ = missingTwo
`,
	})
	var stdout, stderr bytes.Buffer
	err := runInDir(directory, []string{"build", "."}, &stdout, &stderr)
	const want = "# example.org/buildapp\n./filter.go:2:9: undefined: missingOne\n./filter.go:3:9: undefined: missingTwo"
	if err == nil || err.Error() != want {
		t.Fatalf("run() error = %q, want %q", err, want)
	}
	if stdout.Len() != 0 || stderr.Len() != 0 {
		t.Fatalf("run() wrote stdout %q and stderr %q before returning the build error", &stdout, &stderr)
	}
}

func TestRunBuildLocatesFailureInReachableHelper(t *testing.T) {
	directory := buildModuleWithPath(t, "example.org/buildapp", map[string]string{
		"entry.go": `package app
import "ruraq.dev"
func Entry(_ *ruraq.Tracepoint) { rejected() }
`,
		"helper.go": `package app
func rejected() int32 {
	queue := make(chan int32)
	return <-queue
}
`,
	})
	var stdout, stderr bytes.Buffer
	err := runInDir(directory, []string{"build", "-entry=Entry", "."}, &stdout, &stderr)
	if err == nil {
		t.Fatal("run() accepted unsupported channel allocation in a reachable helper")
	}
	lines := strings.Split(err.Error(), "\n")
	if len(lines) < 3 || lines[0] != "# example.org/buildapp" || !strings.HasPrefix(lines[1], "./helper.go:3:") || !strings.Contains(lines[1], "make chan") {
		t.Fatalf("run() error = %q, want diagnostic pointing to the channel allocation in helper.go", err)
	}
	if !strings.HasPrefix(lines[2], "\tcall chain ") || !strings.Contains(lines[2], ".Entry -> ") || !strings.HasSuffix(lines[2], ".rejected") {
		t.Fatalf("run() error = %q, want indented call chain from Entry to rejected", err)
	}
	if stdout.Len() != 0 || stderr.Len() != 0 {
		t.Fatalf("run() wrote stdout %q and stderr %q before returning the build error", &stdout, &stderr)
	}
}

func TestRunBuildRejectsOutputNameCollisions(t *testing.T) {
	directory := buildModule(t, map[string]string{
		"one/tool/filter.go": `package tool
import "ruraq.dev"
func Filter(_ *ruraq.XDP) ruraq.Verdict { return ruraq.Drop }
`,
		"two/tool/filter.go": `package tool
import "ruraq.dev"
func Filter(_ *ruraq.XDP) ruraq.Verdict { return ruraq.Pass }
`,
	})
	outputDir := filepath.Join(directory, "objects") + string(filepath.Separator)
	var stdout, stderr bytes.Buffer
	err := runInDir(directory, []string{"build", "-elf-only", "-entry=Filter", "-o=" + outputDir, "./one/tool", "./two/tool"}, &stdout, &stderr)
	if err == nil || !strings.Contains(err.Error(), "both map to output") {
		t.Fatalf("run() error = %v, want output collision", err)
	}
	if _, err := os.Stat(filepath.Join(directory, "objects")); !os.IsNotExist(err) {
		t.Fatalf("collision created output directory: stat error = %v", err)
	}
}

func TestRunBuildFailurePreservesExistingOutput(t *testing.T) {
	directory := buildModule(t, map[string]string{
		"filter.go": `package app
import "ruraq.dev"
func Filter(_ *ruraq.XDP) ruraq.Verdict { return ruraq.Pass }
`,
	})
	output := filepath.Join(directory, "existing.o")
	const previous = "existing artifact"
	if err := os.WriteFile(output, []byte(previous), 0o600); err != nil {
		t.Fatal(err)
	}
	var stdout, stderr bytes.Buffer
	err := runInDir(directory, []string{"build", "-entry=Missing", "-o=" + output, "."}, &stdout, &stderr)
	if err == nil {
		t.Fatal("run succeeded with a missing entry")
	}
	contents, err := os.ReadFile(output)
	if err != nil {
		t.Fatal(err)
	}
	if string(contents) != previous {
		t.Fatalf("output after failure = %q, want %q", contents, previous)
	}
}

func TestWriteFileAtomicFailureCleansTemporaryFile(t *testing.T) {
	directory := t.TempDir()
	destination := filepath.Join(directory, "destination")
	if err := os.Mkdir(destination, 0o700); err != nil {
		t.Fatal(err)
	}
	if err := writeFileAtomic(destination, []byte("object")); err == nil {
		t.Fatal("writeFileAtomic succeeded when replacing a directory")
	}
	entries, err := os.ReadDir(directory)
	if err != nil {
		t.Fatal(err)
	}
	if len(entries) != 1 || entries[0].Name() != "destination" || !entries[0].IsDir() {
		t.Fatalf("directory entries after failed write = %v, want only destination directory", entries)
	}
}

func TestRunRejectsUnsupportedOptions(t *testing.T) {
	tests := []struct {
		name string
		args []string
		want string
	}{
		{name: "unknown command", args: []string{"compile"}, want: `unknown command "compile"`},
		{name: "check with elf-only", args: []string{"build", "-check", "-elf-only"}, want: "-check cannot be combined with -elf-only"},
		{name: "multi-package with -o", args: []string{"build", "-o", "out.o", "./..."}, want: "-o cannot be used with multi-package"},
		{name: "unknown flag", args: []string{"build", "-type=xdp"}, want: "flag provided but not defined"},
		{name: "empty tag", args: []string{"build", "-tags=linux,,amd64"}, want: "non-empty tags"},
		{name: "mixed file and package pattern", args: []string{"build", "filter.go", "."}, want: "cannot be mixed"},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			var stdout, stderr bytes.Buffer
			err := run(test.args, &stdout, &stderr)
			if err == nil || !strings.Contains(err.Error(), test.want) {
				t.Fatalf("run() error = %v, want substring %q", err, test.want)
			}
		})
	}
}

func TestRunHelp(t *testing.T) {
	var stdout, stderr bytes.Buffer
	if err := run([]string{"help"}, &stdout, &stderr); err != nil {
		t.Fatal(err)
	}
	for _, want := range []string{"Usage: ruraq <command>", "build", "list", "inspect", "verify"} {
		if !strings.Contains(stdout.String(), want) {
			t.Errorf("help missing %q:\n%s", want, stdout.String())
		}
	}

	stdout.Reset()
	stderr.Reset()
	if err := run([]string{"help", "build"}, &stdout, &stderr); err != nil {
		t.Fatal(err)
	}
	for _, option := range []string{"-o", "-entry", "-split", "-elf-only", "-check", "-tags", "-license", "-kernel-btf", "-v"} {
		if !strings.Contains(stdout.String(), option) {
			t.Errorf("help build does not describe %s:\n%s", option, stdout.String())
		}
	}

	stderr.Reset()
	if err := run([]string{"list", "-h"}, &stdout, &stderr); err != nil {
		t.Fatal(err)
	}
	if !strings.Contains(stderr.String(), "Usage: ruraq list [-json] [-tags list]") || !strings.Contains(stderr.String(), "-tags") {
		t.Fatalf("list help does not describe -json and -tags: %s", stderr.String())
	}

	stdout.Reset()
	if err := run([]string{"help", "inspect"}, &stdout, &stderr); err != nil {
		t.Fatal(err)
	}
	if !strings.Contains(stdout.String(), "Usage: ruraq inspect [-json] object.o") {
		t.Fatalf("help inspect = %s", stdout.String())
	}

	stdout.Reset()
	if err := run([]string{"help", "verify"}, &stdout, &stderr); err != nil {
		t.Fatal(err)
	}
	if !strings.Contains(stdout.String(), "Usage: ruraq verify [-entry name] [-kernel-btf path] object.o") {
		t.Fatalf("help verify = %s", stdout.String())
	}
}

func TestRunListHumanOutputShowsEntryFunctions(t *testing.T) {
	var stdout, stderr bytes.Buffer
	if err := run([]string{"list", "../../internal/testdata"}, &stdout, &stderr); err != nil {
		t.Fatalf("run: %v\nstderr: %s", err, stderr.String())
	}
	if !strings.Contains(stdout.String(), "ruraq.dev/internal/testdata.XDPFilterMarker xdp\n") {
		t.Fatalf("human package list does not show XDP entry:\n%s", stdout.String())
	}
	if !strings.Contains(stdout.String(), "ruraq.dev/internal/testdata.TracepointRingbufEvent tracepoint\n") {
		t.Fatalf("human package list does not show tracepoint entry:\n%s", stdout.String())
	}
}

func TestRunListDefaultsToCurrentPackage(t *testing.T) {
	var stdout, stderr bytes.Buffer
	if err := run([]string{"list", "-json"}, &stdout, &stderr); err != nil {
		t.Fatalf("run: %v\nstderr: %s", err, stderr.String())
	}
	var record compiler.PackageInfo
	if err := json.NewDecoder(&stdout).Decode(&record); err != nil {
		t.Fatalf("decode default package record: %v", err)
	}
	if record.ImportPath != "ruraq.dev/cmd/ruraq" || record.Programs == nil {
		t.Fatalf("default package record = %#v", record)
	}
}

func TestRunListJSONStreamsGoPackageRecords(t *testing.T) {
	var stdout, stderr bytes.Buffer
	if err := run([]string{"list", "-json", ".", "../../internal/testdata"}, &stdout, &stderr); err != nil {
		t.Fatalf("run: %v\nstderr: %s", err, stderr.String())
	}
	decoder := json.NewDecoder(&stdout)
	var records []compiler.PackageInfo
	for {
		var record compiler.PackageInfo
		err := decoder.Decode(&record)
		if err == io.EOF {
			break
		}
		if err != nil {
			t.Fatalf("decode package JSON stream: %v\n%s", err, stdout.String())
		}
		records = append(records, record)
	}
	if len(records) != 2 {
		t.Fatalf("decoded %d package records, want 2: %#v", len(records), records)
	}
	if records[0].ImportPath != "ruraq.dev/cmd/ruraq" || records[1].ImportPath != "ruraq.dev/internal/testdata" {
		t.Fatalf("package record order/import paths = %q, %q", records[0].ImportPath, records[1].ImportPath)
	}
	if records[0].Programs == nil || len(records[0].Programs) != 0 {
		t.Fatalf("package without entries has Programs = %#v, want empty array", records[0].Programs)
	}
	fixture := records[1]
	if fixture.Dir == "" || fixture.Name != "fixtures" || fixture.Module == nil || fixture.Module.Path != "ruraq.dev" || !fixture.Module.Main || fixture.Module.GoVersion == "" {
		t.Fatalf("package metadata = %#v", fixture)
	}
	if !containsString(fixture.GoFiles, "xdp.go") || !containsString(fixture.Imports, "ruraq.dev") {
		t.Fatalf("GoFiles or Imports omit expected package metadata: %#v", fixture)
	}
	var filter *compiler.PackageProgram
	var bodyNotValidated bool
	for index := range fixture.Programs {
		if fixture.Programs[index].Name == "XDPFilterMarker" {
			filter = &fixture.Programs[index]
		}
		if fixture.Programs[index].Name == "UnsupportedPointerResults" {
			bodyNotValidated = true
		}
	}
	if filter == nil || filter.Type != "xdp" || filter.File != "xdp.go" || filter.Line <= 0 || filter.Signature != "func(*ruraq.XDP) ruraq.Verdict" {
		t.Fatalf("XDPFilterMarker metadata = %#v", filter)
	}
	if !bodyNotValidated {
		t.Fatal("signature list omitted UnsupportedPointerResults; listing must not claim to validate program bodies")
	}
	for _, field := range []string{"Valid", "License", "Section", "Stack", "Instructions", "Verifier", "CO-RE", "Object"} {
		if strings.Contains(stdout.String(), "\""+field+"\"") {
			t.Errorf("package list exposed build-only field %q:\n%s", field, stdout.String())
		}
	}
}

func TestListPackagesReportsFilesSelectedByBuildContext(t *testing.T) {
	directory := buildModule(t, map[string]string{
		"filter.go": `package app
import "ruraq.dev"
func Filter(_ *ruraq.XDP) ruraq.Verdict { return ruraq.Pass }
`,
		"tagged.go": `//go:build ruraq_selected
package app
import "ruraq.dev"
func Tagged(_ *ruraq.XDP) ruraq.Verdict { return ruraq.Drop }
`,
	})
	packages, err := newCompiler().ListPackages(directory, []string{"."}, nil)
	if err != nil {
		t.Fatal(err)
	}
	if len(packages) != 1 {
		t.Fatalf("listed %d packages, want 1", len(packages))
	}
	if len(packages[0].GoFiles) != 1 || packages[0].GoFiles[0] != "filter.go" {
		t.Fatalf("GoFiles = %v, want only the active filter.go", packages[0].GoFiles)
	}
	if len(packages[0].Programs) != 1 || packages[0].Programs[0].Name != "Filter" {
		t.Fatalf("Programs = %#v, want only active Filter entry", packages[0].Programs)
	}
}

func containsString(values []string, want string) bool {
	for _, value := range values {
		if value == want {
			return true
		}
	}
	return false
}

func assertProgramObject(t *testing.T, path, name string, kind ebpf.ProgramType, section, license string) {
	t.Helper()
	object, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("load emitted object with Cilium: %v", err)
	}
	program := collection.Programs[name]
	if program == nil || program.Type != kind || program.SectionName != section || program.License != license {
		t.Fatalf("recovered program = %#v, want type %s, section %q, license %q", program, kind, section, license)
	}
}

func buildModule(t *testing.T, files map[string]string) string {
	t.Helper()
	return buildModuleWithPath(t, "example.com/buildapp", files)
}

func buildModuleWithPath(t *testing.T, modulePath string, files map[string]string) string {
	t.Helper()
	directory := t.TempDir()
	root, err := filepath.Abs(filepath.Join("..", ".."))
	if err != nil {
		t.Fatal(err)
	}
	module := fmt.Sprintf(`module %s

go 1.27.0

require (
	ruraq.dev v0.0.0
	github.com/cilium/ebpf v0.22.1-0.20261223201447-2192186692d5
	golang.org/x/mod v0.43.0
	golang.org/x/sync v0.25.0
	golang.org/x/sys v0.50.0
	golang.org/x/tools v0.53.0
)

replace ruraq.dev => %s
`, modulePath, filepath.ToSlash(root))
	if err := os.WriteFile(filepath.Join(directory, "go.mod"), []byte(module), 0o600); err != nil {
		t.Fatal(err)
	}
	goSum, err := os.ReadFile(filepath.Join(root, "go.sum"))
	if err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(directory, "go.sum"), goSum, 0o600); err != nil {
		t.Fatal(err)
	}
	for name, source := range files {
		file := filepath.Join(directory, name)
		if err := os.MkdirAll(filepath.Dir(file), 0o700); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(file, []byte(source), 0o600); err != nil {
			t.Fatal(err)
		}
	}
	return directory
}

func TestSingleFileBootstrapEndToEnd(t *testing.T) {
	readmeQuickstart := "package main\n\n/" + "/go:generate go tool ruraq build\n" + `
import (
	"context"
	"log/slog"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/link"
	"golang.org/x/sys/unix"
	"ruraq.dev"
)

func Trace(s *ruraq.SockOps) bool {
	if s.Operation() == unix.BPF_SOCK_OPS_PASSIVE_ESTABLISHED_CB {
		slog.Info("tcp established", "port", s.LocalPort())
	}
	return true
}

func main() {
	var objs BPFObjects
	if err := LoadBPFObjects(&objs, nil); err != nil {
		panic(err)
	}
	defer objs.Close()

	hook, err := link.AttachCgroup(link.CgroupOptions{
		Path:    "/sys/fs/cgroup",
		Attach:  ebpf.AttachCGroupSockOps,
		Program: objs.Trace,
	})
	if err != nil {
		panic(err)
	}
	defer hook.Close()

	handler := slog.Default().Handler()
	if err := objs.Logs.Copy(context.Background(), handler); err != nil {
		panic(err)
	}
}
`

	t.Run("ruraq_list_build_and_go_build", func(t *testing.T) {
		dir := buildModule(t, map[string]string{"main.go": readmeQuickstart})
		var stdout, stderr bytes.Buffer
		if err := runInDir(dir, []string{"list", "."}, &stdout, &stderr); err != nil {
			t.Fatalf("ruraq list failed on single-file bootstrap: %v\nstderr: %s", err, stderr.String())
		}
		if !strings.Contains(stdout.String(), "Trace") {
			t.Fatalf("ruraq list stdout = %q, want Trace", stdout.String())
		}

		stdout.Reset()
		stderr.Reset()
		if err := runInDir(dir, []string{"build"}, &stdout, &stderr); err != nil {
			t.Fatalf("ruraq build failed on single-file bootstrap: %v\nstderr: %s", err, stderr.String())
		}
		for _, wantFile := range []string{"zbpf.go"} {
			if _, err := os.Stat(filepath.Join(dir, wantFile)); err != nil {
				t.Fatalf("expected generated file %s: %v", wantFile, err)
			}
		}
		matches, err := filepath.Glob(filepath.Join(dir, "*.bpf.o"))
		if err != nil || len(matches) == 0 {
			t.Fatalf("expected generated *.bpf.o in %s, got %v (err=%v)", dir, matches, err)
		}

		cmd := exec.Command("go", "build", "-o", filepath.Join(dir, "ports"), ".")
		cmd.Dir = dir
		if out, err := cmd.CombinedOutput(); err != nil {
			t.Fatalf("go build after ruraq build failed: %v\n%s", err, out)
		}
	})

	t.Run("go_generate_and_go_build", func(t *testing.T) {
		dir := buildModule(t, map[string]string{"main.go": readmeQuickstart})
		goModPath := filepath.Join(dir, "go.mod")
		rawMod, err := os.ReadFile(goModPath)
		if err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(goModPath, append(rawMod, []byte("\ntool ruraq.dev/cmd/ruraq\n")...), 0o600); err != nil {
			t.Fatal(err)
		}

		genCmd := exec.Command("go", "generate", ".")
		genCmd.Dir = dir
		if out, err := genCmd.CombinedOutput(); err != nil {
			t.Fatalf("go generate failed on single-file bootstrap: %v\n%s", err, out)
		}

		buildCmd := exec.Command("go", "build", "-o", filepath.Join(dir, "ports"), ".")
		buildCmd.Dir = dir
		if out, err := buildCmd.CombinedOutput(); err != nil {
			t.Fatalf("go build after go generate failed: %v\n%s", err, out)
		}
	})

	t.Run("unused_import_tolerated_with_userspace_bootstrap_error", func(t *testing.T) {
		src := `package main

import (
	"fmt"
	"ruraq.dev"
)

func Filter(_ *ruraq.XDP) ruraq.Verdict {
	return ruraq.Pass
}

func main() {
	var objs BPFObjects
	_ = objs
}
`
		dir := buildModule(t, map[string]string{"main.go": src})
		var stdout, stderr bytes.Buffer
		if err := runInDir(dir, []string{"build"}, &stdout, &stderr); err != nil {
			t.Fatalf("ruraq build should tolerate unused import alongside userspace bootstrap error: %v\nstderr: %s", err, stderr.String())
		}
	})
}

func TestSingleFileBootstrapRejectsInvalidCases(t *testing.T) {
	cases := []struct {
		name string
		src  string
		want string
	}{
		{
			name: "type_error_in_bpf_entry",
			src: `package main

import "ruraq.dev"

func Filter(_ *ruraq.XDP) ruraq.Verdict {
	_ = undefinedInEntry
	return ruraq.Pass
}

func main() {
	var objs BPFObjects
	_ = objs
}
`,
			want: "undefinedInEntry",
		},
		{
			name: "type_error_in_bpf_helper",
			src: `package main

import "ruraq.dev"

func helper() uint32 {
	return undefinedInHelper
}

func Filter(_ *ruraq.XDP) ruraq.Verdict {
	if helper() == 0 {
		return ruraq.Drop
	}
	return ruraq.Pass
}

func main() {
	var objs BPFObjects
	_ = objs
}
`,
			want: "undefinedInHelper",
		},
		{
			name: "type_error_in_bpf_package_var",
			src: `package main

import "ruraq.dev"

var Counts = make(map[uint32]UndefinedValueType, 16)

func Filter(_ *ruraq.XDP) ruraq.Verdict {
	_ = Counts[0]
	return ruraq.Pass
}

func main() {
	var objs BPFObjects
	_ = objs
}
`,
			want: "UndefinedValueType",
		},
		{
			name: "parse_error_in_main",
			src: `package main

import "ruraq.dev"

func Filter(_ *ruraq.XDP) ruraq.Verdict {
	return ruraq.Pass
}

func main() {
	if {
	}
}
`,
			want: "parse source file",
		},
		{
			name: "typo_in_hook_signature_zero_entries",
			src: `package main

import "ruraq.dev"

func Trace(_ *ruraq.SockOpps) bool {
	return true
}

func main() {
	var objs BPFObjects
	_ = objs
}
`,
			want: "SockOpps",
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			dir := buildModule(t, map[string]string{"main.go": tc.src})
			var stdout, stderr bytes.Buffer
			err := runInDir(dir, []string{"build"}, &stdout, &stderr)
			if err == nil {
				t.Fatalf("ruraq build succeeded unexpectedly; want error containing %q", tc.want)
			}
			combined := err.Error() + "\n" + stderr.String()
			if !strings.Contains(combined, tc.want) {
				t.Fatalf("ruraq build error = %q, want substring %q", combined, tc.want)
			}
		})
	}
}

func TestRunBuildExportOnlyLibrary(t *testing.T) {
	ar, err := txtar.ParseFile(filepath.Join("testdata", "export_library.txtar"))
	if err != nil {
		t.Fatalf("parse testdata/export_library.txtar: %v", err)
	}
	files := make(map[string]string, len(ar.Files))
	for _, f := range ar.Files {
		files[f.Name] = string(f.Data)
	}
	dir := buildModule(t, files)
	pkgDir := filepath.Join(dir, "netlib")

	t.Run("generated_mode_rejected", func(t *testing.T) {
		var stdout, stderr bytes.Buffer
		err := runInDir(pkgDir, []string{"build"}, &stdout, &stderr)
		if err == nil {
			t.Fatal("ruraq build without -elf-only unexpectedly succeeded on entryless //ruraq:export package")
		}
		if !strings.Contains(err.Error(), "//ruraq:export") || !strings.Contains(err.Error(), "-elf-only") {
			t.Fatalf("ruraq build error = %q, want mention of //ruraq:export and -elf-only", err)
		}
	})

	t.Run("elf_only_combined", func(t *testing.T) {
		var stdout, stderr bytes.Buffer
		if err := runInDir(pkgDir, []string{"build", "-elf-only"}, &stdout, &stderr); err != nil {
			t.Fatalf("ruraq build -elf-only: %v\nstderr: %s", err, stderr.String())
		}
		outPath := filepath.Join(pkgDir, "netlib.o")
		raw, err := os.ReadFile(outPath)
		if err != nil {
			t.Fatalf("read %s: %v", outPath, err)
		}
		ef, err := elf.NewFile(bytes.NewReader(raw))
		if err != nil {
			t.Fatalf("elf.NewFile: %v", err)
		}
		defer ef.Close()
		if ef.Section(".text") == nil {
			t.Fatalf("missing .text section in %s", outPath)
		}
		shInfo := ef.Section(".symtab").Info
		syms, err := ef.Symbols()
		if err != nil {
			t.Fatalf("ef.Symbols: %v", err)
		}
		var gotScore, gotReset, gotHelper bool
		for i, sym := range syms {
			idx := uint32(i + 1)
			bind := elf.ST_BIND(sym.Info)
			typ := elf.ST_TYPE(sym.Info)
			switch sym.Name {
			case "score_flow":
				if bind == elf.STB_GLOBAL && typ == elf.STT_FUNC && sym.Size > 0 && idx >= shInfo {
					gotScore = true
				}
			case "ResetKey":
				if bind == elf.STB_GLOBAL && typ == elf.STT_FUNC && sym.Size > 0 && idx >= shInfo {
					gotReset = true
				}
			default:
				if bind == elf.STB_LOCAL && typ == elf.STT_FUNC && sym.Size > 0 && idx < shInfo && strings.Contains(sym.Name, "foldWeight") {
					gotHelper = true
				}
			}
		}
		if !gotScore || !gotReset || !gotHelper {
			t.Fatalf("symtab check failed: score_flow=%v ResetKey=%v localHelper=%v", gotScore, gotReset, gotHelper)
		}
		btfSpec, err := btf.LoadSpecFromReader(bytes.NewReader(raw))
		if err != nil {
			t.Fatalf("btf.LoadSpecFromReader: %v", err)
		}
		for _, name := range []string{"score_flow", "ResetKey"} {
			var fn *btf.Func
			if err := btfSpec.TypeByName(name, &fn); err != nil || fn.Linkage != btf.GlobalFunc {
				t.Fatalf("BTF %s = (%+v, %v), want GlobalFunc", name, fn, err)
			}
		}
		coll, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(raw))
		if err != nil {
			t.Fatalf("LoadCollectionSpecFromReader: %v", err)
		}
		if len(coll.Programs) != 0 {
			t.Fatalf("expected 0 hook programs, got %d", len(coll.Programs))
		}
		if m := coll.Maps["counters"]; m == nil || m.Pinning != ebpf.PinByName {
			t.Fatalf("counters map = %+v, want PinByName", m)
		}
		if coll.Maps[".rodata"] == nil {
			t.Fatalf("expected .rodata map in combined library object")
		}
	})

	t.Run("elf_only_split", func(t *testing.T) {
		splitDir := filepath.Join(t.TempDir(), "split")
		var stdout, stderr bytes.Buffer
		if err := runInDir(pkgDir, []string{"build", "-elf-only", "-split", "-o", splitDir + "/"}, &stdout, &stderr); err != nil {
			t.Fatalf("ruraq build -elf-only -split: %v\nstderr: %s", err, stderr.String())
		}
		for _, tc := range []struct {
			file   string
			symbol string
		}{
			{"score_flow.o", "score_flow"},
			{"resetkey.o", "ResetKey"},
		} {
			raw, err := os.ReadFile(filepath.Join(splitDir, tc.file))
			if err != nil {
				t.Fatalf("read %s: %v", tc.file, err)
			}
			btfSpec, err := btf.LoadSpecFromReader(bytes.NewReader(raw))
			if err != nil {
				t.Fatalf("BTF %s: %v", tc.file, err)
			}
			var fn *btf.Func
			if err := btfSpec.TypeByName(tc.symbol, &fn); err != nil || fn.Linkage != btf.GlobalFunc {
				t.Fatalf("%s BTF %s = (%+v, %v), want GlobalFunc", tc.file, tc.symbol, fn, err)
			}
		}
	})
}

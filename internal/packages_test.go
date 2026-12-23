// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package internal

import (
	"bytes"
	"encoding/binary"
	"errors"
	"fmt"
	"go/types"
	"os"
	"path/filepath"
	"reflect"
	"sort"
	"strconv"
	"strings"
	"testing"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/asm"
	"golang.org/x/tools/txtar"
)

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
				name:            name,
				kind:            ebpf.Array,
				keySize:         4,
				valueSize:       16,
				maxEntries:      1,
				channelIdentity: identity,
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
	program, err := compiler.CompileFile("testdata/recursion.go", "FactorialConstants", ebpf.XDP)
	if err != nil || program == nil {
		t.Fatalf("CompileFile(FactorialConstants) = (%v, %v), want a compiled program", program, err)
	}
	retained := false
	for _, loaded := range compiler.packages {
		retained = retained || loaded.ssaPackages != nil
	}
	if !retained {
		t.Fatal("compiler discarded cached SSA before an explicit release")
	}
	compiler.ReleaseSSA()
	for key, loaded := range compiler.packages {
		if loaded.ssaPackages != nil || loaded.ssaByTypes != nil || loaded.ssaBuilt {
			t.Errorf("compiler package cache %q retained frontend SSA after compile", key.dir)
		}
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
				name:                   name,
				kind:                   ebpf.Hash,
				keySize:                4,
				valueSize:              4,
				maxEntries:             maxChannelDiagnostics,
				channelDiagnosticSites: sites,
			},
		}
	}

	t.Run("same site merges across entries", func(t *testing.T) {
		firstSpecs, firstResources := newDefinition(map[uint32]string{7: "example.com/app.a:queue.go:10"})
		secondSpecs, secondResources := newDefinition(map[uint32]string{7: "example.com/app.a:queue.go:10", 8: "example.com/app.b:queue.go:20"})
		if err := mergeCompileMaps(firstSpecs, firstResources, secondSpecs, secondResources); err != nil {
			t.Fatalf("merge diagnostic map: %v", err)
		}
		if got := len(firstResources[channelDiagnosticsMap].channelDiagnosticSites); got != 2 {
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
	moduleRoot := materializeModule(t, "module_import_local")
	entryPath := filepath.Join(moduleRoot, "app", "kernel", "entry.go")
	source, err := os.ReadFile(entryPath)
	if err != nil {
		t.Fatal(err)
	}
	source = append(source, []byte(`
var Shared = make(map[uint32]uint32, 8)

func FirstMapEntry(ctx *ruraq.Tracepoint) {
	Shared[1] = 11
}

func SecondEntry(ctx *ruraq.Tracepoint) {
	Shared[2] = 22
}
`)...)
	if err := os.WriteFile(entryPath, source, 0o600); err != nil {
		t.Fatal(err)
	}

	objects, err := CompilePackageELFs(filepath.Dir(entryPath), nil, "", &Options{License: "GPL"})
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

func recordKernelPackageELF(t *testing.T, fixtureName string, object PackageObject) {
	t.Helper()
	entries := packageObjectEntries(object)
	if len(entries) == 0 {
		entries = []string{fixtureName}
	}
	recordKernelObject(t, object.Object, entries...)
	recordKernelObjectRoute(t, "object")
	recordKernelObjectSource(t, "module:"+object.PackagePath)
	recordKernelObjectFixture(t, "internal/testdata/"+fixtureName+".txt")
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
	loaded, err := loadCompilePackages(absPath, nil, "ruraq.dev")
	if err != nil {
		t.Fatal(err)
	}
	sources := newSourcePackageMap(loaded)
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
			if _, ok := source.fileGoVersion(syntax); !ok {
				t.Errorf("%s package has no FileVersions entry for %s", name, source.Fset.Position(syntax.Pos()).Filename)
			}
		}
	}
	if app.moduleGoVersion != "1.27.0" || app.Module.GoVersion != "1.27.0" {
		t.Errorf("app module Go version metadata = %q (module %q), want 1.27.0", app.moduleGoVersion, app.Module.GoVersion)
	}
	if rules.moduleGoVersion != "1.23.0" || rules.Module.GoVersion != "1.23.0" {
		t.Errorf("rules module Go version metadata = %q (module %q), want 1.23.0", rules.moduleGoVersion, rules.Module.GoVersion)
	}
	if app.moduleGoVersion == rules.moduleGoVersion {
		t.Fatal("app and rules module Go versions were collapsed into one value")
	}
	for _, test := range []struct {
		name    string
		source  *sourcePackage
		version string
	}{{"app", app, "go1.27.0"}, {"rules", rules, "go1.23.0"}} {
		for _, syntax := range test.source.Syntax {
			got, ok := test.source.fileGoVersion(syntax)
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
	loaded, err := loadCompilePackages(absPath, nil, "ruraq.dev")
	if err != nil {
		t.Fatal(err)
	}
	sources := newSourcePackageMap(loaded)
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
	if resource.valueSize != int(expectedSize) {
		t.Fatalf("ring buffer event size = %d, want loaded package size %d", resource.valueSize, expectedSize)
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

func TestKernel_Packages_ImportedModule(t *testing.T) {
	subject(t, subjectPackages)
	t.Parallel()
	requireKernelTests(t)

	moduleRoot := materializeModule(t, "module_import_external")
	packageDir := filepath.Join(moduleRoot, "app", "kernel")
	const entry = "ImportedObservableEntry"
	options := &Options{License: "GPL"}
	objects, err := CompilePackageELFs(packageDir, nil, entry, options)
	if err != nil {
		recordCompileOutcome(t, compileOutcomeError)
		t.Fatalf("compile imported-module package ELF: %v", err)
	}
	recordCompileOutcome(t, compileOutcomeAccepted)
	if len(objects) != 1 {
		t.Fatalf("imported-module package ELF count = %d, want one", len(objects))
	}
	object := objects[0].Object
	recordKernelPackageELF(t, "module_import_external", objects[0])
	spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("parse imported-module package ELF: %v", err)
	}
	recordCollection(t, spec)
	collection, err := ebpf.NewCollection(spec)
	recordKernelVerifierOutcome(t, err)
	if permissionUnavailable(err) {
		t.Fatalf("kernel XDP program loading is unavailable in the enabled integration job: %v", err)
	}
	if err != nil {
		t.Fatalf("load imported-module package ELF: %v", err)
	}
	t.Cleanup(collection.Close)
	program := collection.Programs[entry]
	if program == nil {
		t.Fatalf("imported-module package ELF has no program %q", entry)
	}

	for _, test := range []struct {
		value uint32
		want  uint32
	}{
		{value: 39, want: 0},
		{value: 40, want: 1},
		{value: 120, want: 1},
		{value: 200, want: 1},
		{value: 201, want: 0},
	} {
		t.Run(strconv.FormatUint(uint64(test.value), 10), func(t *testing.T) {
			packet := xdpPacketWords(0, test.value)
			output := make([]byte, len(packet))
			action, err := kernelProgramRun(t, program, &ebpf.RunOptions{Data: packet, DataOut: output})
			if err != nil {
				t.Fatalf("run imported-module program: %v", err)
			}
			if action != testXDPPass {
				t.Fatalf("XDP action = %d, want pass (%d)", action, testXDPPass)
			}
			got := binary.NativeEndian.Uint32(output)
			if got != test.want {
				t.Fatalf("imported predicate result = %d for input %d, want %d", got, test.value, test.want)
			}
		})
	}
}

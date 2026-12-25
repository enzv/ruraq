// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package loader

import (
	"encoding/binary"
	"go/ast"
	"go/importer"
	"go/parser"
	"go/token"
	"go/types"
	"os"
	"path/filepath"
	"reflect"
	"slices"
	"sort"
	"strings"
	"sync"
	"testing"

	"golang.org/x/tools/go/packages"
	"golang.org/x/tools/go/ssa"
	"golang.org/x/tools/txtar"

	"ruraq.dev/internal/mir"
)

func TestSplitEmbedPath(t *testing.T) {
	tests := []struct {
		name      string
		wantDir   string
		wantElem  string
		wantIsDir bool
	}{
		{name: "file.txt", wantDir: ".", wantElem: "file.txt", wantIsDir: false},
		{name: "dir/", wantDir: ".", wantElem: "dir", wantIsDir: true},
		{name: "a/b.txt", wantDir: "a", wantElem: "b.txt", wantIsDir: false},
		{name: "a/b/", wantDir: "a", wantElem: "b", wantIsDir: true},
		{name: "a/b/c.txt", wantDir: "a/b", wantElem: "c.txt", wantIsDir: false},
	}
	for _, tc := range tests {
		dir, elem, isDir := SplitEmbedPath(tc.name)
		if dir != tc.wantDir || elem != tc.wantElem || isDir != tc.wantIsDir {
			t.Errorf("SplitEmbedPath(%q) = (%q, %q, %v), want (%q, %q, %v)",
				tc.name, dir, elem, isDir, tc.wantDir, tc.wantElem, tc.wantIsDir)
		}
	}
}

func TestEmbedFileLess(t *testing.T) {
	entries := []string{
		"dir/b.txt",
		"z.txt",
		"dir/sub/x.txt",
		"dir/",
		"a.txt",
		"dir/a.txt",
		"dir/sub/",
	}
	sort.Slice(entries, func(i, j int) bool {
		return EmbedFileLess(entries[i], entries[j])
	})
	want := []string{
		"a.txt",
		"dir/",
		"z.txt",
		"dir/a.txt",
		"dir/b.txt",
		"dir/sub/",
		"dir/sub/x.txt",
	}
	if !slices.Equal(entries, want) {
		t.Fatalf("EmbedFileLess sort = %v, want %v", entries, want)
	}
}

func TestValidateEmbedPattern(t *testing.T) {
	valid := []string{
		"file.txt",
		"dir/file.txt",
		"dir/*",
		"all:dir",
		"all:dir/*.txt",
	}
	for _, pat := range valid {
		if err := ValidateEmbedPattern(pat); err != nil {
			t.Errorf("ValidateEmbedPattern(%q) unexpected error: %v", pat, err)
		}
	}

	invalid := []string{
		"",
		"all:",
		".",
		"..",
		"/leading.txt",
		"trailing/",
		"a/../b.txt",
		"a/./b.txt",
		"a//b.txt",
		`a\b.txt`,
		".git/config",
		"vendor/pkg.go",
		"[unclosed",
	}
	for _, pat := range invalid {
		if err := ValidateEmbedPattern(pat); err == nil {
			t.Errorf("ValidateEmbedPattern(%q) = nil, want error", pat)
		}
	}
}

func TestNormalizeBuildTags(t *testing.T) {
	if got := NormalizeBuildTags(nil); got != nil {
		t.Fatalf("NormalizeBuildTags(nil) = %v, want nil", got)
	}
	if got := NormalizeBuildTags([]string{"", "  "}); got != nil {
		t.Fatalf("NormalizeBuildTags(empty) = %v, want nil", got)
	}

	input := []string{"zeta", "alpha", "zeta", " beta ", "alpha"}
	orig := slices.Clone(input)
	got := NormalizeBuildTags(input)
	want := []string{"alpha", "beta", "zeta"}
	if !slices.Equal(got, want) {
		t.Fatalf("NormalizeBuildTags(%v) = %v, want %v", orig, got, want)
	}
	if !slices.Equal(input, orig) {
		t.Fatalf("NormalizeBuildTags mutated input: got %v, want %v", input, orig)
	}
}

func TestPackageConfig(t *testing.T) {
	overlay := map[string][]byte{"/tmp/a.go": []byte("package p\n")}
	cfg := PackageConfig("/tmp/work", []string{"b", "a", "b"}, overlay)

	if cfg.Mode != LoadMode {
		t.Errorf("cfg.Mode = %v, want %v", cfg.Mode, LoadMode)
	}
	if cfg.Dir != "/tmp/work" {
		t.Errorf("cfg.Dir = %q, want %q", cfg.Dir, "/tmp/work")
	}
	if cfg.Tests {
		t.Errorf("cfg.Tests = true, want false")
	}
	if !reflect.DeepEqual(cfg.BuildFlags, []string{"-tags=a,b"}) {
		t.Errorf("cfg.BuildFlags = %v, want [-tags=a,b]", cfg.BuildFlags)
	}
	if !reflect.DeepEqual(cfg.Overlay, overlay) {
		t.Errorf("cfg.Overlay mismatch")
	}
	if cfg.ParseFile == nil {
		t.Errorf("cfg.ParseFile = nil, want non-nil")
	}

	noTags := PackageConfig("/tmp/work", nil, nil)
	if len(noTags.BuildFlags) != 0 {
		t.Errorf("noTags.BuildFlags = %v, want empty", noTags.BuildFlags)
	}
}

func TestParsePackageEmbeds(t *testing.T) {
	dir := t.TempDir()
	if err := os.WriteFile(filepath.Join(dir, "hello.txt"), []byte("hello"), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.MkdirAll(filepath.Join(dir, "assets", "sub"), 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(dir, "assets", "a.txt"), []byte("a"), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(dir, "assets", "sub", "b.txt"), []byte("b"), 0o644); err != nil {
		t.Fatal(err)
	}

	src := `package p

import "embed"

//go:embed hello.txt
var greeting string

//go:embed hello.txt
var raw []byte

//go:embed assets
var tree embed.FS
`
	srcPath := filepath.Join(dir, "p.go")
	if err := os.WriteFile(srcPath, []byte(src), 0o644); err != nil {
		t.Fatal(err)
	}

	fset := token.NewFileSet()
	file, err := parser.ParseFile(fset, srcPath, src, parser.ParseComments)
	if err != nil {
		t.Fatal(err)
	}
	info := &types.Info{
		Defs: make(map[*ast.Ident]types.Object),
	}
	conf := types.Config{Importer: importer.Default()}
	pkg, err := conf.Check("p", fset, []*ast.File{file}, info)
	if err != nil {
		t.Fatal(err)
	}

	plans, err := ParsePackageEmbeds([]*ast.File{file}, fset, info)
	if err != nil {
		t.Fatalf("ParsePackageEmbeds error: %v", err)
	}
	if len(plans) != 3 {
		t.Fatalf("len(plans) = %d, want 3", len(plans))
	}

	greetingVar := pkg.Scope().Lookup("greeting").(*types.Var)
	if got := plans[greetingVar]; got.Kind != EmbedString || len(got.Entries) != 1 || string(got.Entries[0].Data) != "hello" {
		t.Errorf("greeting plan = %+v", got)
	}

	rawVar := pkg.Scope().Lookup("raw").(*types.Var)
	if got := plans[rawVar]; got.Kind != EmbedBytes || len(got.Entries) != 1 || string(got.Entries[0].Data) != "hello" {
		t.Errorf("raw plan = %+v", got)
	}

	treeVar := pkg.Scope().Lookup("tree").(*types.Var)
	treePlan := plans[treeVar]
	if treePlan.Kind != EmbedFS {
		t.Fatalf("tree plan kind = %v, want EmbedFS", treePlan.Kind)
	}
	var names []string
	for _, e := range treePlan.Entries {
		names = append(names, e.Name)
	}
	wantNames := []string{"assets/", "assets/a.txt", "assets/sub/", "assets/sub/b.txt"}
	if !slices.Equal(names, wantNames) {
		t.Errorf("tree entries = %v, want %v", names, wantNames)
	}
}

func TestParseRawDirectivesExport(t *testing.T) {
	parse := func(t *testing.T, src string) (*types.Package, RawDirectives, error) {
		t.Helper()
		fset := token.NewFileSet()
		file, err := parser.ParseFile(fset, "p.go", src, parser.ParseComments)
		if err != nil {
			t.Fatalf("ParseFile: %v", err)
		}
		info := &types.Info{
			Defs: make(map[*ast.Ident]types.Object),
		}
		conf := types.Config{Importer: importer.Default()}
		pkg, err := conf.Check("p", fset, []*ast.File{file}, info)
		if err != nil {
			t.Fatalf("Check: %v", err)
		}
		raw, err := ParseRawDirectives([]*ast.File{file}, fset, info, pkg, "ruraq.dev")
		return pkg, raw, err
	}

	pkg, raw, err := parse(t, `package p

//ruraq:export
func EvaluatePayload(x int32) int32 { return x }

//ruraq:export custom_name
func Other(x int32) int32 { return x }
`)
	if err != nil {
		t.Fatalf("ParseRawDirectives valid exports: %v", err)
	}
	evalFn := pkg.Scope().Lookup("EvaluatePayload").(*types.Func)
	if got := raw.Exports[evalFn].Symbol; got != "EvaluatePayload" {
		t.Errorf("bare export symbol = %q, want %q", got, "EvaluatePayload")
	}
	otherFn := pkg.Scope().Lookup("Other").(*types.Func)
	if got := raw.Exports[otherFn].Symbol; got != "custom_name" {
		t.Errorf("override export symbol = %q, want %q", got, "custom_name")
	}

	rejections := []struct {
		name string
		src  string
		want string
	}{
		{
			name: "too_many_args",
			src:  "package p\n//ruraq:export a b\nfunc Foo(x int32) int32 { return x }\n",
			want: "ruraq:export accepts at most one symbol name",
		},
		{
			name: "invalid_identifier",
			src:  "package p\n//ruraq:export 123bad\nfunc Foo(x int32) int32 { return x }\n",
			want: "not a valid BPF symbol identifier",
		},
		{
			name: "duplicate_resolved_symbol",
			src:  "package p\n//ruraq:export\nfunc Foo(x int32) int32 { return x }\n//ruraq:export Foo\nfunc Bar(x int32) int32 { return x }\n",
			want: `duplicate exported BPF symbol "Foo"`,
		},
	}
	for _, tc := range rejections {
		t.Run(tc.name, func(t *testing.T) {
			_, _, err := parse(t, tc.src)
			if err == nil || !strings.Contains(err.Error(), tc.want) {
				t.Fatalf("ParseRawDirectives error = %v, want substring %q", err, tc.want)
			}
		})
	}
}

func TestTestdataTxtarArchivesParse(t *testing.T) {
	matches, err := filepath.Glob(filepath.Join("testdata", "*.txtar"))
	if err != nil {
		t.Fatal(err)
	}
	sort.Strings(matches)
	if len(matches) != 10 {
		t.Fatalf("found %d testdata/*.txtar archives, want 10: %v", len(matches), matches)
	}
	for _, archivePath := range matches {
		ar, err := txtar.ParseFile(archivePath)
		if err != nil {
			t.Errorf("txtar.ParseFile(%q) failed: %v", archivePath, err)
			continue
		}
		if len(ar.Files) == 0 {
			t.Errorf("txtar archive %q contains no files", archivePath)
		}
	}
}

func writeTestFiles(t *testing.T, root string, files map[string]string) {
	t.Helper()
	for rel, content := range files {
		full := filepath.Join(root, filepath.FromSlash(rel))
		if err := os.MkdirAll(filepath.Dir(full), 0o755); err != nil {
			t.Fatalf("mkdir %s: %v", full, err)
		}
		if err := os.WriteFile(full, []byte(content), 0o644); err != nil {
			t.Fatalf("write %s: %v", full, err)
		}
	}
}

func typecheckSyntheticPkg(t *testing.T, fset *token.FileSet, pkgPath string, files []string, imports map[string]*types.Package) *packages.Package {
	t.Helper()
	sizes := types.SizesFor("gc", "amd64")
	pkg := &packages.Package{
		PkgPath:         pkgPath,
		Dir:             filepath.Dir(files[0]),
		CompiledGoFiles: files,
		Fset:            fset,
		TypesSizes:      sizes,
		Imports:         make(map[string]*packages.Package, len(imports)),
	}
	for p, tp := range imports {
		pkg.Imports[p] = &packages.Package{PkgPath: p, Types: tp}
	}
	if err := typecheckLoadedRoot(pkg, nil); err != nil {
		t.Fatalf("typecheck %s: %v", pkgPath, err)
	}
	if pkg.IllTyped || pkg.Types == nil {
		t.Fatalf("typecheck %s ill-typed: %v", pkgPath, pkg.Errors)
	}
	pkg.Name = pkg.Types.Name()
	return pkg
}

func TestHydratePuregoAndGenericFallback(t *testing.T) {
	gorootSrc := filepath.Join(t.TempDir(), "src")
	writeTestFiles(t, gorootSrc, map[string]string{
		"fakecrypto/pure/types.go": `package pure
type State struct {
	A uint32
	B uint64
}
`,
		"fakecrypto/pure/pure_amd64.go": `//go:build amd64 && !purego

package pure

func Mix(x uint32) uint32
`,
		"fakecrypto/pure/pure_amd64.s": `//go:build amd64 && !purego

TEXT ·Mix(SB),$0
	RET
`,
		"fakecrypto/pure/pure_noasm.go": `//go:build purego || !amd64

package pure

func Mix(x uint32) uint32 {
	return x ^ 0x55
}
`,
		"fakecrypto/dep/dep.go": `package dep

func Combine(x uint32) uint32 {
	return x + 7
}
`,
		"fakecrypto/gen/types.go": `package gen

type Digest struct {
	Sum uint32
}
`,
		"fakecrypto/gen/gen_arch.go": `//go:build amd64 || arm64

package gen

func Hash(x uint32) uint32
`,
		"fakecrypto/gen/gen_arch.s": `//go:build amd64 || arm64

TEXT ·Hash(SB),$0
	RET
`,
		"fakecrypto/gen/gen_generic.go": `//go:build !amd64 && !arm64

package gen

import "fakecrypto/dep"

func Hash(x uint32) uint32 {
	return dep.Combine(x)
}
`,
		"fakecrypto/badlayout/bad_amd64.go": `//go:build amd64 && !purego

package badlayout

type Header struct {
	A uint32
	B uint64
}

func Marker() int { return 1 }
`,
		"fakecrypto/badlayout/bad_purego.go": `//go:build purego || !amd64

package badlayout

type Header struct {
	A uint64
	B uint32
}

func Marker() int { return 2 }
`,
	})

	fset := token.NewFileSet()
	pureOrig := typecheckSyntheticPkg(t, fset, "fakecrypto/pure", []string{
		filepath.Join(gorootSrc, "fakecrypto/pure/types.go"),
		filepath.Join(gorootSrc, "fakecrypto/pure/pure_amd64.go"),
	}, nil)
	genOrig := typecheckSyntheticPkg(t, fset, "fakecrypto/gen", []string{
		filepath.Join(gorootSrc, "fakecrypto/gen/types.go"),
		filepath.Join(gorootSrc, "fakecrypto/gen/gen_arch.go"),
	}, nil)
	badOrig := typecheckSyntheticPkg(t, fset, "fakecrypto/badlayout", []string{
		filepath.Join(gorootSrc, "fakecrypto/badlayout/bad_amd64.go"),
	}, nil)

	h := NewHydrationState([]*packages.Package{pureOrig, genOrig, badOrig}, fset)
	h.gorootSrc = gorootSrc
	h.targetArch = "amd64"

	t.Run("purego_attempt1", func(t *testing.T) {
		srcPkg, ssaPkg, err := h.hydratePackage("fakecrypto/pure")
		if err != nil || ssaPkg == nil {
			t.Fatalf("hydratePackage(fakecrypto/pure) failed: %v", err)
		}
		fn := ssaPkg.Func("Mix")
		if fn == nil || len(fn.Blocks) == 0 {
			t.Fatalf("Mix should have hydrated Go body via purego, got %v", fn)
		}
		foundNoAsm := false
		for _, f := range srcPkg.CompiledGoFiles {
			if filepath.Base(f) == "pure_noasm.go" {
				foundNoAsm = true
			}
		}
		if !foundNoAsm {
			t.Fatalf("expected pure_noasm.go in selected files, got %v", srcPkg.CompiledGoFiles)
		}
	})

	t.Run("generic_attempt2_with_ondemand_stdlib_import", func(t *testing.T) {
		if h.typePkgs["fakecrypto/dep"] != nil {
			t.Fatalf("fakecrypto/dep should not be preloaded before hydrating fakecrypto/gen")
		}
		srcPkg, ssaPkg, err := h.hydratePackage("fakecrypto/gen")
		if err != nil || ssaPkg == nil {
			t.Fatalf("hydratePackage(fakecrypto/gen) failed: %v", err)
		}
		fn := ssaPkg.Func("Hash")
		if fn == nil || len(fn.Blocks) == 0 {
			t.Fatalf("Hash should have hydrated Go body via GOARCH=generic fallback, got %v", fn)
		}
		foundGeneric := false
		for _, f := range srcPkg.CompiledGoFiles {
			if filepath.Base(f) == "gen_generic.go" {
				foundGeneric = true
			}
		}
		if !foundGeneric {
			t.Fatalf("expected gen_generic.go in selected files, got %v", srcPkg.CompiledGoFiles)
		}
		if h.typePkgs["fakecrypto/dep"] == nil {
			t.Fatalf("expected on-demand stdlib import fakecrypto/dep to be registered in typePkgs")
		}
		_, depSSA, err := h.hydratePackage("fakecrypto/dep")
		if err != nil || depSSA == nil {
			t.Fatalf("hydratePackage(fakecrypto/dep) failed: %v", err)
		}
		if combine := depSSA.Func("Combine"); combine == nil || len(combine.Blocks) == 0 {
			t.Fatalf("dep.Combine should have a hydrated Go body, got %v", combine)
		}
	})

	t.Run("layout_gate_rejects_struct_divergence", func(t *testing.T) {
		badPurego := typecheckSyntheticPkg(t, fset, "fakecrypto/badlayout", []string{
			filepath.Join(gorootSrc, "fakecrypto/badlayout/bad_purego.go"),
		}, nil)
		if err := verifyHydratedLayout(badOrig.Types, badPurego.Types, types.SizesFor("gc", "amd64")); err == nil {
			t.Fatalf("verifyHydratedLayout unexpectedly accepted divergent struct layout")
		}
		srcPkg, ssaPkg, err := h.hydratePackage("fakecrypto/badlayout")
		if err != nil || ssaPkg == nil {
			t.Fatalf("hydratePackage(fakecrypto/badlayout) fallback failed: %v", err)
		}
		for _, f := range srcPkg.CompiledGoFiles {
			if filepath.Base(f) == "bad_purego.go" {
				t.Fatalf("bad_purego.go should have been rejected by verifyHydratedLayout; got %v", srcPkg.CompiledGoFiles)
			}
		}
		hdr := ssaPkg.Pkg.Scope().Lookup("Header").Type().Underlying().(*types.Struct)
		if hdr.Field(0).Type() != types.Typ[types.Uint32] {
			t.Fatalf("Header.A = %s, want uint32 (original layout preserved)", hdr.Field(0).Type())
		}
	})
}

func TestHydrateTargetAxiomPrunesDeadAsm(t *testing.T) {
	dir := t.TempDir()
	writeTestFiles(t, dir, map[string]string{
		"cpu/cpu.go": `package cpu

var X86 struct {
	HasAVX512 bool
}
`,
		"simd/simd.go": `package simd

import "internal/cpu"

func deadAsm(x uint32) uint32

func helperHasSIMD() bool {
	return cpu.X86.HasAVX512
}

func DirectBranch(x uint32) uint32 {
	if cpu.X86.HasAVX512 {
		return deadAsm(x)
	}
	return x + 1
}

func IndirectBranch(x uint32) uint32 {
	if helperHasSIMD() {
		return deadAsm(x)
	}
	return x + 2
}
`,
	})

	fset := token.NewFileSet()
	cpuPkg := typecheckSyntheticPkg(t, fset, "internal/cpu", []string{filepath.Join(dir, "cpu/cpu.go")}, nil)
	simdPkg := typecheckSyntheticPkg(t, fset, "example.com/simd", []string{filepath.Join(dir, "simd/simd.go")}, map[string]*types.Package{
		"internal/cpu": cpuPkg.Types,
	})

	prog := ssa.NewProgram(fset, ssa.InstantiateGenerics)
	prog.CreatePackage(cpuPkg.Types, nil, nil, true)
	simdSSA := prog.CreatePackage(simdPkg.Types, simdPkg.Syntax, simdPkg.TypesInfo, true)
	simdSSA.Build()

	sources := SourcePackageMap{
		simdPkg.Types: {Package: simdPkg, Root: true, FileVersions: simdPkg.TypesInfo.FileVersions},
	}
	noopBuild := func(*ssa.Function) error { return nil }

	for _, entryName := range []string{"DirectBranch", "IndirectBranch"} {
		t.Run(entryName, func(t *testing.T) {
			entryFn := simdSSA.Func(entryName)
			if entryFn == nil {
				t.Fatalf("missing SSA function %s", entryName)
			}
			planning := &FrontendPlanningState{
				foldedConds:    make(map[*ssa.If]bool),
				packageSources: sources,
			}
			reachable, _, err := ReachableFunctionsWithPlanning(entryFn, "ruraq.dev", sources, planning, noopBuild, nil, ReachableHooks{})
			if err != nil {
				t.Fatalf("ReachableFunctionsWithPlanning(%s) failed: %v", entryName, err)
			}
			for _, fn := range reachable {
				if fn.Name() == "deadAsm" {
					t.Fatalf("deadAsm should have been pruned from reachable set for %s", entryName)
				}
			}
			if len(planning.foldedConds) == 0 {
				t.Fatalf("expected at least one folded *ssa.If condition for %s", entryName)
			}
			for _, folded := range planning.foldedConds {
				if folded {
					t.Fatalf("expected folded condition to be false for %s", entryName)
				}
			}
			module, _, err := BuildModuleIRFrontendWithPlanning(reachable, sources, "example.com/simd", planning, BuildHooks{})
			if err != nil {
				t.Fatalf("BuildModuleIRFrontendWithPlanning(%s) failed: %v", entryName, err)
			}
			if err := mir.VerifyModule(module); err != nil {
				t.Fatalf("VerifyModule(%s) failed: %v", entryName, err)
			}
			if err := module.Verify(); err != nil {
				t.Fatalf("module.Verify(%s) failed: %v", entryName, err)
			}
			var jumpCount, ifCount, deadCalls int
			for _, blk := range module.Entry.Blocks {
				for _, inst := range blk.Instructions {
					switch inst.Operation {
					case mir.OpJump:
						jumpCount++
					case mir.OpIf:
						ifCount++
					case mir.OpCall:
						if inst.Call != nil && ((inst.Call.StaticCallee != nil && inst.Call.StaticCallee.Name == "deadAsm") ||
							(inst.Call.StaticExt != nil && inst.Call.StaticExt.Name == "deadAsm")) {
							deadCalls++
						}
					}
				}
			}
			if ifCount != 0 {
				t.Errorf("%s: expected 0 mir.OpIf instructions after SCCP folding, got %d", entryName, ifCount)
			}
			if jumpCount == 0 {
				t.Errorf("%s: expected mir.OpJump from folded branch, got 0", entryName)
			}
			if deadCalls != 0 {
				t.Errorf("%s: expected 0 calls to deadAsm in MIR, got %d", entryName, deadCalls)
			}
		})
	}
}

func TestHydrateIntraStdlibLinkname(t *testing.T) {
	gorootSrc := filepath.Join(t.TempDir(), "src")
	writeTestFiles(t, gorootSrc, map[string]string{
		"fakestd/impl/impl.go": `package impl

func pureHelper(x uint32) uint32 {
	return x * 3
}
`,
		"runtime/rt.go": `package runtime

func nanotime() int64 {
	return 42
}
`,
		"syscall/sys.go": `package syscall

func getpid() int {
	return 99
}
`,
		"fakestd/caller/caller.go": `package caller

import _ "unsafe"

//go:linkname linkedPure fakestd/impl.pureHelper
func linkedPure(x uint32) uint32

//go:linkname linkedRuntime runtime.nanotime
func linkedRuntime() int64

//go:linkname linkedSyscall syscall.getpid
func linkedSyscall() int
`,
	})

	fset := token.NewFileSet()
	callerOrig := typecheckSyntheticPkg(t, fset, "fakestd/caller", []string{
		filepath.Join(gorootSrc, "fakestd/caller/caller.go"),
	}, map[string]*types.Package{
		"unsafe": types.Unsafe,
	})

	h := NewHydrationState([]*packages.Package{callerOrig}, fset)
	h.gorootSrc = gorootSrc
	h.targetArch = "amd64"

	_, callerSSA, err := h.hydratePackage("fakestd/caller")
	if err != nil || callerSSA == nil {
		t.Fatalf("hydratePackage(fakestd/caller) failed: %v", err)
	}

	resolvedPure := h.resolveFunction(callerSSA, callerSSA.Func("linkedPure"))
	if resolvedPure == nil || len(resolvedPure.Blocks) == 0 {
		t.Fatalf("expected linkedPure to resolve to pure stdlib helper body, got %v", resolvedPure)
	}
	if SSAFunctionPackagePath(resolvedPure) != "fakestd/impl" || resolvedPure.Name() != "pureHelper" {
		t.Fatalf("linkedPure resolved to %s.%s, want fakestd/impl.pureHelper", SSAFunctionPackagePath(resolvedPure), resolvedPure.Name())
	}

	resolvedRT := h.resolveFunction(callerSSA, callerSSA.Func("linkedRuntime"))
	if resolvedRT != nil && len(resolvedRT.Blocks) > 0 {
		t.Fatalf("denylisted runtime linkname was unexpectedly followed to %s.%s", SSAFunctionPackagePath(resolvedRT), resolvedRT.Name())
	}

	resolvedSys := h.resolveFunction(callerSSA, callerSSA.Func("linkedSyscall"))
	if resolvedSys != nil && len(resolvedSys.Blocks) > 0 {
		t.Fatalf("denylisted syscall linkname was unexpectedly followed to %s.%s", SSAFunctionPackagePath(resolvedSys), resolvedSys.Name())
	}
}

func TestHydrateUnexportedAndFuncArgGenerics(t *testing.T) {
	dir := t.TempDir()
	genFile := filepath.Join(dir, "genpkg.go")
	writeTestFiles(t, dir, map[string]string{
		"genpkg.go": `package genpkg

type pairItem struct {
	Key uint32
}

func sortPair[E any](a, b E, cmp func(x, y E) int) E {
	if cmp(a, b) <= 0 {
		return a
	}
	return b
}

func Apply[T any, F func(a, b T) int](a, b T, f F) int {
	return f(a, b)
}

func cmpItem(a, b pairItem) int {
	if a.Key < b.Key {
		return -1
	}
	if a.Key > b.Key {
		return 1
	}
	return 0
}

func cmpU32(a, b uint32) int {
	if a < b {
		return -1
	}
	if a > b {
		return 1
	}
	return 0
}

func EntryUnexported(a, b uint32) uint32 {
	res := sortPair(pairItem{Key: a}, pairItem{Key: b}, cmpItem)
	return res.Key
}

func EntryFuncArg(a, b uint32) int {
	return Apply[uint32, func(a, b uint32) int](a, b, cmpU32)
}
`,
	})

	fset := token.NewFileSet()
	origPkg := typecheckSyntheticPkg(t, fset, "example.com/genpkg", []string{genFile}, nil)

	// Build a separate SSA program to obtain instantiated generic call targets
	// (simulating targets discovered from an external caller / export-data SSA).
	refProg := ssa.NewProgram(fset, ssa.InstantiateGenerics)
	refSSA := refProg.CreatePackage(origPkg.Types, origPkg.Syntax, origPkg.TypesInfo, true)
	refSSA.Build()

	findGenericCallTarget := func(callerName, originName string) *ssa.Function {
		t.Helper()
		caller := refSSA.Func(callerName)
		if caller == nil {
			t.Fatalf("missing caller %s", callerName)
		}
		for _, blk := range caller.Blocks {
			for _, inst := range blk.Instrs {
				call, ok := inst.(*ssa.Call)
				if !ok {
					continue
				}
				if callee := call.Call.StaticCallee(); callee != nil && callee.Origin() != nil && callee.Origin().Name() == originName {
					return callee
				}
			}
		}
		t.Fatalf("could not find generic call to %s in %s", originName, callerName)
		return nil
	}

	sortPairTarget := findGenericCallTarget("EntryUnexported", "sortPair")
	applyTarget := findGenericCallTarget("EntryFuncArg", "Apply")

	h := NewHydrationState([]*packages.Package{origPkg}, fset)
	_, hydratedSSA, err := h.hydratePackage("example.com/genpkg")
	if err != nil || hydratedSSA == nil {
		t.Fatalf("hydratePackage(example.com/genpkg) failed: %v", err)
	}

	resolvedSort := h.resolveFunction(hydratedSSA, sortPairTarget)
	if resolvedSort == nil || len(resolvedSort.Blocks) == 0 {
		t.Fatalf("unexported generic sortPair[pairItem] failed to instantiate, got %v", resolvedSort)
	}
	if !identicalParamAndResultTypes(resolvedSort.Signature, sortPairTarget.Signature) {
		t.Fatalf("sortPair signature mismatch: got %s, want %s", resolvedSort.Signature, sortPairTarget.Signature)
	}
	if SourcePackageForFunction(resolvedSort, h.extraSources) == nil {
		t.Fatalf("expected cloned SourcePackage to be registered in extraSources for unexported instantiation")
	}

	resolvedApply := h.resolveFunction(hydratedSSA, applyTarget)
	if resolvedApply == nil || len(resolvedApply.Blocks) == 0 {
		t.Fatalf("generic Apply[uint32, func(a, b uint32) int] failed to instantiate, got %v", resolvedApply)
	}
	if !identicalParamAndResultTypes(resolvedApply.Signature, applyTarget.Signature) {
		t.Fatalf("Apply signature mismatch: got %s, want %s", resolvedApply.Signature, applyTarget.Signature)
	}
}

func TestStaticInitBackwardSliceAndOnceValue(t *testing.T) {
	t.Run("backward_slice_prunes_dead_impure", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFiles(t, dir, map[string]string{
			"dep/dep.go": `package dep

func impure() uint32

var Table [16]uint32
var dead uint32

func init() {
	for i := range Table {
		Table[i] = uint32(i*3 + 1)
	}
	dead = impure()
}
`,
			"root/root.go": `package root

import "example.com/dep"

func Entry(idx uint32) uint32 {
	if idx >= 16 {
		return 0
	}
	return dep.Table[idx]
}
`,
		})
		fset := token.NewFileSet()
		depPkg := typecheckSyntheticPkg(t, fset, "example.com/dep", []string{filepath.Join(dir, "dep/dep.go")}, nil)
		rootPkg := typecheckSyntheticPkg(t, fset, "example.com/root", []string{filepath.Join(dir, "root/root.go")}, map[string]*types.Package{
			"example.com/dep": depPkg.Types,
		})
		prog := ssa.NewProgram(fset, ssa.InstantiateGenerics)
		prog.CreatePackage(depPkg.Types, depPkg.Syntax, depPkg.TypesInfo, true)
		rootSSA := prog.CreatePackage(rootPkg.Types, rootPkg.Syntax, rootPkg.TypesInfo, true)
		rootSSA.Build()

		sources := SourcePackageMap{
			depPkg.Types:  {Package: depPkg, FileVersions: depPkg.TypesInfo.FileVersions},
			rootPkg.Types: {Package: rootPkg, Root: true, FileVersions: rootPkg.TypesInfo.FileVersions},
		}
		module, err := BuildModuleIR([]*ssa.Function{rootSSA.Func("Entry")}, sources, "ruraq.dev", BuildHooks{})
		if err != nil {
			t.Fatalf("BuildModuleIR failed: %v", err)
		}
		layout, err := PlanGlobalDataFromModuleIR(sources, module, nil, "ruraq.dev", GlobalPlanHooks{})
		if err != nil {
			t.Fatalf("PlanGlobalDataFromModuleIR failed (dead impure stmt should be sliced away): %v", err)
		}
		tableVar := depPkg.Types.Scope().Lookup("Table").(*types.Var)
		tableGlobal := layout.GlobalForObject(tableVar)
		addr, ok := layout.Address(tableGlobal)
		if !ok {
			t.Fatalf("expected Table global address in layout")
		}
		var rodata []byte
		for _, sec := range layout.Sections {
			if sec.Name == ".rodata" {
				rodata = sec.Data
				break
			}
		}
		if int(addr.Offset)+16*4 > len(rodata) {
			t.Fatalf("Table out of bounds in .rodata (offset=%d, len=%d)", addr.Offset, len(rodata))
		}
		for i := range 16 {
			got := binary.LittleEndian.Uint32(rodata[int(addr.Offset)+i*4:])
			want := uint32(i*3 + 1)
			if got != want {
				t.Fatalf("Table[%d] = %d, want %d", i, got, want)
			}
		}
	})

	t.Run("fail_closed_on_aliasing", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFiles(t, dir, map[string]string{
			"depalias/depalias.go": `package depalias

func impurePtr(p *[16]uint32)

var Table [16]uint32

func init() {
	for i := range Table {
		Table[i] = uint32(i + 1)
	}
	impurePtr(&Table)
}
`,
			"root/root.go": `package root

import "example.com/depalias"

func Entry(idx uint32) uint32 {
	if idx >= 16 {
		return 0
	}
	return depalias.Table[idx]
}
`,
		})
		fset := token.NewFileSet()
		depPkg := typecheckSyntheticPkg(t, fset, "example.com/depalias", []string{filepath.Join(dir, "depalias/depalias.go")}, nil)
		rootPkg := typecheckSyntheticPkg(t, fset, "example.com/root", []string{filepath.Join(dir, "root/root.go")}, map[string]*types.Package{
			"example.com/depalias": depPkg.Types,
		})
		prog := ssa.NewProgram(fset, ssa.InstantiateGenerics)
		prog.CreatePackage(depPkg.Types, depPkg.Syntax, depPkg.TypesInfo, true)
		rootSSA := prog.CreatePackage(rootPkg.Types, rootPkg.Syntax, rootPkg.TypesInfo, true)
		rootSSA.Build()

		sources := SourcePackageMap{
			depPkg.Types:  {Package: depPkg, FileVersions: depPkg.TypesInfo.FileVersions},
			rootPkg.Types: {Package: rootPkg, Root: true, FileVersions: rootPkg.TypesInfo.FileVersions},
		}
		module, err := BuildModuleIR([]*ssa.Function{rootSSA.Func("Entry")}, sources, "ruraq.dev", BuildHooks{})
		if err != nil {
			t.Fatalf("BuildModuleIR failed: %v", err)
		}
		if _, err := PlanGlobalDataFromModuleIR(sources, module, nil, "ruraq.dev", GlobalPlanHooks{}); err == nil {
			t.Fatalf("expected fail-closed error when impurePtr aliases live Table in init()")
		}
	})

	t.Run("sync_once_value_table", func(t *testing.T) {
		dir := t.TempDir()
		writeTestFiles(t, dir, map[string]string{
			"oncedep/oncedep.go": `package oncedep

import "sync"

var GetTable = sync.OnceValue(func() [16]uint32 {
	var t [16]uint32
	for i := range t {
		t[i] = uint32(i*5 + 2)
	}
	return t
})
`,
			"root/root.go": `package root

import "example.com/oncedep"

func Entry(idx uint32) uint32 {
	if idx >= 16 {
		return 0
	}
	t := oncedep.GetTable()
	return t[idx]
}
`,
		})
		syncPkg, err := importer.Default().Import("sync")
		if err != nil {
			t.Fatalf("import sync: %v", err)
		}
		fset := token.NewFileSet()
		depPkg := typecheckSyntheticPkg(t, fset, "example.com/oncedep", []string{filepath.Join(dir, "oncedep/oncedep.go")}, map[string]*types.Package{
			"sync": syncPkg,
		})
		rootPkg := typecheckSyntheticPkg(t, fset, "example.com/root", []string{filepath.Join(dir, "root/root.go")}, map[string]*types.Package{
			"example.com/oncedep": depPkg.Types,
		})
		prog := ssa.NewProgram(fset, ssa.InstantiateGenerics)
		prog.CreatePackage(syncPkg, nil, nil, true)
		prog.CreatePackage(depPkg.Types, depPkg.Syntax, depPkg.TypesInfo, true)
		rootSSA := prog.CreatePackage(rootPkg.Types, rootPkg.Syntax, rootPkg.TypesInfo, true)
		rootSSA.Build()

		sources := SourcePackageMap{
			depPkg.Types:  {Package: depPkg, FileVersions: depPkg.TypesInfo.FileVersions},
			rootPkg.Types: {Package: rootPkg, Root: true, FileVersions: rootPkg.TypesInfo.FileVersions},
		}
		module, err := BuildModuleIR([]*ssa.Function{rootSSA.Func("Entry")}, sources, "ruraq.dev", BuildHooks{})
		if err != nil {
			t.Fatalf("BuildModuleIR failed: %v", err)
		}
		layout, err := PlanGlobalDataFromModuleIR(sources, module, nil, "ruraq.dev", GlobalPlanHooks{})
		if err != nil {
			t.Fatalf("PlanGlobalDataFromModuleIR(sync.OnceValue) failed: %v", err)
		}
		getTableVar := depPkg.Types.Scope().Lookup("GetTable").(*types.Var)
		getTableGlobal := layout.GlobalForObject(getTableVar)
		info, ok := layout.FoldedOnceValuesIR[getTableGlobal]
		if !ok || len(info.Results) != 1 || info.Results[0].Kind != mir.FoldedOnceValueMem {
			t.Fatalf("expected FoldedOnceValuesIR mem result for GetTable, got ok=%v info=%+v", ok, info)
		}
		var rodata []byte
		for _, sec := range layout.Sections {
			if sec.Name == ".rodata" {
				rodata = sec.Data
				break
			}
		}
		off := int(info.Results[0].Mem.Offset)
		if off+16*4 > len(rodata) {
			t.Fatalf("OnceValue table out of bounds in .rodata (offset=%d, len=%d)", off, len(rodata))
		}
		for i := range 16 {
			got := binary.LittleEndian.Uint32(rodata[off+i*4:])
			want := uint32(i*5 + 2)
			if got != want {
				t.Fatalf("OnceValue table[%d] = %d, want %d", i, got, want)
			}
		}
	})
}

func TestExportedRootRodataVarsNotFolded(t *testing.T) {
	ar, err := txtar.ParseFile(filepath.Join("testdata", "rodata_exported_vars.txtar"))
	if err != nil {
		t.Fatalf("parse testdata/rodata_exported_vars.txtar: %v", err)
	}
	files := make(map[string]string, len(ar.Files))
	for _, f := range ar.Files {
		files[f.Name] = string(f.Data)
	}
	dir := t.TempDir()
	writeTestFiles(t, dir, files)

	fset := token.NewFileSet()
	depPkg := typecheckSyntheticPkg(t, fset, "example.com/dep", []string{filepath.Join(dir, "dep/dep.go")}, nil)
	appPkg := typecheckSyntheticPkg(t, fset, "example.com/app", []string{filepath.Join(dir, "app/app.go")}, map[string]*types.Package{
		"example.com/dep": depPkg.Types,
	})

	prog := ssa.NewProgram(fset, ssa.InstantiateGenerics)
	prog.CreatePackage(depPkg.Types, depPkg.Syntax, depPkg.TypesInfo, true)
	appSSA := prog.CreatePackage(appPkg.Types, appPkg.Syntax, appPkg.TypesInfo, true)
	appSSA.Build()

	sources := SourcePackageMap{
		depPkg.Types: {Package: depPkg, FileVersions: depPkg.TypesInfo.FileVersions},
		appPkg.Types: {Package: appPkg, Root: true, FileVersions: appPkg.TypesInfo.FileVersions},
	}
	noopBuild := func(*ssa.Function) error { return nil }

	countIfs := func(mod *mir.Module) int {
		n := 0
		for _, blk := range mod.Entry.Blocks {
			for _, inst := range blk.Instructions {
				if inst.Operation == mir.OpIf {
					n++
				}
			}
		}
		return n
	}

	t.Run("exported_root_scalar_stays_rodata_and_unfolded", func(t *testing.T) {
		planning := &FrontendPlanningState{
			foldedConds:    make(map[*ssa.If]bool),
			packageSources: sources,
		}
		reachable, _, err := ReachableFunctionsWithPlanning(appSSA.Func("CheckExportedScalar"), "ruraq.dev", sources, planning, noopBuild, nil, ReachableHooks{})
		if err != nil {
			t.Fatalf("ReachableFunctionsWithPlanning: %v", err)
		}
		if len(planning.foldedConds) != 0 {
			t.Fatalf("expected exported root var MaxBurst not to fold branches, got %d foldedConds", len(planning.foldedConds))
		}
		mod, _, err := BuildModuleIRFrontendWithPlanning(reachable, sources, "ruraq.dev", planning, BuildHooks{})
		if err != nil {
			t.Fatalf("BuildModuleIRFrontendWithPlanning: %v", err)
		}
		if got := countIfs(mod); got != 1 {
			t.Fatalf("expected 1 mir.OpIf for CheckExportedScalar, got %d", got)
		}
		layout, err := PlanGlobalDataFromModuleIR(sources, mod, nil, "ruraq.dev", GlobalPlanHooks{})
		if err != nil {
			t.Fatalf("PlanGlobalDataFromModuleIR: %v", err)
		}
		v := appPkg.Types.Scope().Lookup("MaxBurst").(*types.Var)
		g := layout.GlobalForObject(v)
		addr, ok := layout.Address(g)
		if !ok || addr.Section != ".rodata" || addr.Size != 4 {
			t.Fatalf("MaxBurst addr = (%+v, %v), want .rodata size 4", addr, ok)
		}
		foundVar := false
		for _, sec := range layout.Sections {
			if sec.Name != ".rodata" {
				continue
			}
			if got := binary.LittleEndian.Uint32(sec.Data[addr.Offset:]); got != 32 {
				t.Fatalf("MaxBurst .rodata initial value = %d, want 32", got)
			}
			for _, dv := range sec.Variables {
				if dv.Name == "MaxBurst" && dv.Offset == uint32(addr.Offset) && dv.Size == 4 {
					foundVar = true
				}
			}
		}
		if !foundVar {
			t.Fatalf("expected .rodata DataVariable for MaxBurst")
		}
	})

	t.Run("exported_root_bool_stays_rodata_and_unfolded", func(t *testing.T) {
		planning := &FrontendPlanningState{
			foldedConds:    make(map[*ssa.If]bool),
			packageSources: sources,
		}
		reachable, _, err := ReachableFunctionsWithPlanning(appSSA.Func("CheckExportedBool"), "ruraq.dev", sources, planning, noopBuild, nil, ReachableHooks{})
		if err != nil {
			t.Fatalf("ReachableFunctionsWithPlanning: %v", err)
		}
		if len(planning.foldedConds) != 0 {
			t.Fatalf("expected exported root var EnableDebug not to fold branches, got %d foldedConds", len(planning.foldedConds))
		}
		mod, _, err := BuildModuleIRFrontendWithPlanning(reachable, sources, "ruraq.dev", planning, BuildHooks{})
		if err != nil {
			t.Fatalf("BuildModuleIRFrontendWithPlanning: %v", err)
		}
		if got := countIfs(mod); got != 1 {
			t.Fatalf("expected 1 mir.OpIf for CheckExportedBool, got %d", got)
		}
		layout, err := PlanGlobalDataFromModuleIR(sources, mod, nil, "ruraq.dev", GlobalPlanHooks{})
		if err != nil {
			t.Fatalf("PlanGlobalDataFromModuleIR: %v", err)
		}
		v := appPkg.Types.Scope().Lookup("EnableDebug").(*types.Var)
		g := layout.GlobalForObject(v)
		addr, ok := layout.Address(g)
		if !ok || addr.Section != ".rodata" || addr.Size != 1 {
			t.Fatalf("EnableDebug addr = (%+v, %v), want .rodata size 1", addr, ok)
		}
	})

	t.Run("exported_root_composite_stays_rodata_and_unfolded", func(t *testing.T) {
		planning := &FrontendPlanningState{
			foldedConds:    make(map[*ssa.If]bool),
			packageSources: sources,
		}
		reachable, _, err := ReachableFunctionsWithPlanning(appSSA.Func("CheckExportedComposite"), "ruraq.dev", sources, planning, noopBuild, nil, ReachableHooks{})
		if err != nil {
			t.Fatalf("ReachableFunctionsWithPlanning: %v", err)
		}
		if len(planning.foldedConds) != 0 {
			t.Fatalf("expected exported root composite vars not to fold branches, got %d foldedConds", len(planning.foldedConds))
		}
		mod, _, err := BuildModuleIRFrontendWithPlanning(reachable, sources, "ruraq.dev", planning, BuildHooks{})
		if err != nil {
			t.Fatalf("BuildModuleIRFrontendWithPlanning: %v", err)
		}
		if got := countIfs(mod); got < 4 {
			t.Fatalf("expected at least 4 mir.OpIf for CheckExportedComposite, got %d", got)
		}
		layout, err := PlanGlobalDataFromModuleIR(sources, mod, nil, "ruraq.dev", GlobalPlanHooks{})
		if err != nil {
			t.Fatalf("PlanGlobalDataFromModuleIR: %v", err)
		}
		for _, want := range []struct {
			name string
			size int64
		}{
			{"AllowedPorts", 8},
			{"Cfg", 8},
		} {
			v := appPkg.Types.Scope().Lookup(want.name).(*types.Var)
			g := layout.GlobalForObject(v)
			addr, ok := layout.Address(g)
			if !ok || addr.Section != ".rodata" || addr.Size != want.size {
				t.Errorf("%s addr = (%+v, %v), want .rodata size %d", want.name, addr, ok, want.size)
			}
		}
	})

	for _, entryName := range []string{"CheckUnexportedScalar", "CheckConst", "CheckImportedExported"} {
		t.Run(entryName+"_still_folds", func(t *testing.T) {
			planning := &FrontendPlanningState{
				foldedConds:    make(map[*ssa.If]bool),
				packageSources: sources,
			}
			reachable, _, err := ReachableFunctionsWithPlanning(appSSA.Func(entryName), "ruraq.dev", sources, planning, noopBuild, nil, ReachableHooks{})
			if err != nil {
				t.Fatalf("ReachableFunctionsWithPlanning(%s): %v", entryName, err)
			}
			mod, _, err := BuildModuleIRFrontendWithPlanning(reachable, sources, "ruraq.dev", planning, BuildHooks{})
			if err != nil {
				t.Fatalf("BuildModuleIRFrontendWithPlanning(%s): %v", entryName, err)
			}
			if got := countIfs(mod); got != 0 {
				t.Fatalf("%s: expected 0 mir.OpIf after constant folding, got %d", entryName, got)
			}
		})
	}
}

func TestLoadDependencyExportTypesIdentity(t *testing.T) {
	ar, err := txtar.ParseFile(filepath.Join("testdata", "export_data_identity.txtar"))
	if err != nil {
		t.Fatalf("parse testdata/export_data_identity.txtar: %v", err)
	}
	files := make(map[string]string, len(ar.Files))
	for _, f := range ar.Files {
		files[f.Name] = string(f.Data)
	}
	dir := t.TempDir()
	writeTestFiles(t, dir, files)

	roots, err := LoadGoPackages(filepath.Join(dir, "app"), []string{"."}, nil, nil, "ruraq.dev")
	if err != nil {
		t.Fatalf("LoadGoPackages failed: %v", err)
	}
	if err := CollectPackageErrors(roots); err != nil {
		t.Fatalf("CollectPackageErrors failed: %v", err)
	}
	if len(roots) != 1 {
		t.Fatalf("len(roots) = %d, want 1", len(roots))
	}

	packages.Visit(roots, nil, func(pkg *packages.Package) {
		if pkg == nil {
			return
		}
		if pkg.Types == nil || !pkg.Types.Complete() {
			t.Errorf("package %q has incomplete types: Types=%v", pkg.PkgPath, pkg.Types)
		}
	})

	rootPkg := roots[0]
	extdepPkg := FindPackageByPath(roots, "example.org/extdep")
	helperPkg := FindPackageByPath(roots, "example.org/idapp/helper")
	binaryPkg := FindPackageByPath(roots, "encoding/binary")
	bytesPkg := FindPackageByPath(roots, "bytes")
	if extdepPkg == nil || helperPkg == nil || binaryPkg == nil || bytesPkg == nil {
		t.Fatalf("missing expected packages: extdep=%v helper=%v binary=%v bytes=%v", extdepPkg, helperPkg, binaryPkg, bytesPkg)
	}

	findImportedTypesPkg := func(owner *types.Package, importPath string) *types.Package {
		t.Helper()
		for _, imp := range owner.Imports() {
			if imp.Path() == importPath {
				return imp
			}
		}
		t.Fatalf("package %q does not import %q", owner.Path(), importPath)
		return nil
	}

	rootIO := findImportedTypesPkg(rootPkg.Types, "io")
	extdepIO := findImportedTypesPkg(extdepPkg.Types, "io")
	helperIO := findImportedTypesPkg(helperPkg.Types, "io")
	binaryIO := findImportedTypesPkg(binaryPkg.Types, "io")
	bytesIO := findImportedTypesPkg(bytesPkg.Types, "io")
	for name, got := range map[string]*types.Package{
		"extdep":          extdepIO,
		"helper":          helperIO,
		"encoding/binary": binaryIO,
		"bytes":           bytesIO,
	} {
		if got != rootIO {
			t.Errorf("io *types.Package pointer mismatch between root (%p) and %s (%p)", rootIO, name, got)
		}
	}

	rootBinary := findImportedTypesPkg(rootPkg.Types, "encoding/binary")
	extdepBinary := findImportedTypesPkg(extdepPkg.Types, "encoding/binary")
	helperBinary := findImportedTypesPkg(helperPkg.Types, "encoding/binary")
	if extdepBinary != rootBinary || helperBinary != rootBinary {
		t.Errorf("encoding/binary *types.Package pointer mismatch: root=%p extdep=%p helper=%p", rootBinary, extdepBinary, helperBinary)
	}

	extWriteU32 := extdepPkg.Types.Scope().Lookup("WriteU32").(*types.Func).Signature()
	helperWriteLE := helperPkg.Types.Scope().Lookup("WriteLE").(*types.Func).Signature()
	if !types.Identical(extWriteU32.Params().At(0).Type(), helperWriteLE.Params().At(0).Type()) {
		t.Errorf("io.Writer parameter types not identical across local replace and sibling package")
	}
}

func TestLoadGoPackagesMultiRootPrunesNonBPF(t *testing.T) {
	dir := t.TempDir()
	writeTestFiles(t, dir, map[string]string{
		"go.mod": `module example.com/prune

go 1.24
`,
		"dep/dep.go": `package dep

func Shared(x uint32) uint32 { return x + 1 }
`,
		"nonbpfdep/nonbpfdep.go": `package nonbpfdep

func UnusedHelper(x uint32) uint32 { return x + 2 }
`,
		"plain/plain.go": `package plain

import "example.com/prune/nonbpfdep"

const fakeDirective = "//ruraq:export not-a-comment"

func Userspace(x uint32) uint32 { return nonbpfdep.UnusedHelper(x) }
`,
		"exportlib/exportlib.go": `package exportlib

import "example.com/prune/dep"

//ruraq:export
func Compute(x uint32) uint32 { return dep.Shared(x) }
`,
	})

	roots, err := LoadGoPackages(dir, []string{"./..."}, nil, nil, "ruraq.dev")
	if err != nil {
		t.Fatalf("LoadGoPackages(./...) failed: %v", err)
	}
	if err := CollectPackageErrors(roots); err != nil {
		t.Fatalf("CollectPackageErrors failed: %v", err)
	}

	byPath := make(map[string]*packages.Package, len(roots))
	for _, root := range roots {
		byPath[root.PkgPath] = root
	}

	exportPkg := byPath["example.com/prune/exportlib"]
	depPkg := byPath["example.com/prune/dep"]
	plainPkg := byPath["example.com/prune/plain"]
	nonBPFDepPkg := byPath["example.com/prune/nonbpfdep"]
	if exportPkg == nil || depPkg == nil || plainPkg == nil || nonBPFDepPkg == nil {
		t.Fatalf("missing expected roots: %v", byPath)
	}

	// Directive-only BPF root and its local dependency must be fully typechecked.
	if len(exportPkg.Syntax) == 0 || exportPkg.Types == nil || exportPkg.Types.Scope().Lookup("Compute") == nil {
		t.Fatalf("exportlib should be fully typechecked: syntax=%d types=%v", len(exportPkg.Syntax), exportPkg.Types)
	}
	if len(depPkg.Syntax) == 0 || depPkg.Types == nil || depPkg.Types.Scope().Lookup("Shared") == nil {
		t.Fatalf("dep (imported by exportlib) should be fully typechecked: syntax=%d types=%v", len(depPkg.Syntax), depPkg.Types)
	}

	// Non-BPF roots (including one containing "//ruraq:" only inside a string
	// literal) must be stubbed without parsing or typechecking.
	for name, pkg := range map[string]*packages.Package{
		"plain":     plainPkg,
		"nonbpfdep": nonBPFDepPkg,
	} {
		if len(pkg.Syntax) != 0 {
			t.Errorf("%s should have pruned syntax, got %d files", name, len(pkg.Syntax))
		}
		if pkg.Types == nil || !pkg.Types.Complete() {
			t.Errorf("%s should have a complete stub *types.Package, got %v", name, pkg.Types)
		}
		if pkg.TypesInfo == nil || pkg.Fset == nil {
			t.Errorf("%s should have non-nil TypesInfo and Fset for CompilePackages/ListPackages", name)
		}
	}
}

func TestResolveToolchainEnv(t *testing.T) {
	t.Run("explicit_goroot_version_file", func(t *testing.T) {
		fakeRoot := t.TempDir()
		if err := os.WriteFile(filepath.Join(fakeRoot, "VERSION"), []byte("go1.99.3\ntime 2026-01-01T00:00:00Z\n"), 0o644); err != nil {
			t.Fatal(err)
		}
		t.Setenv("GOROOT", fakeRoot)
		t.Setenv("PATH", "")

		got, err := ResolveToolchainEnv(fakeRoot)
		if err != nil {
			t.Fatalf("ResolveToolchainEnv failed: %v", err)
		}
		if got.GOROOT != filepath.Clean(fakeRoot) {
			t.Errorf("GOROOT = %q, want %q", got.GOROOT, filepath.Clean(fakeRoot))
		}
		if got.GoVersion != "go1.99.3" {
			t.Errorf("GoVersion = %q, want %q", got.GoVersion, "go1.99.3")
		}
		// Second call hits the memoized entry.
		got2, err := ResolveToolchainEnv(fakeRoot)
		if err != nil {
			t.Fatalf("second ResolveToolchainEnv failed: %v", err)
		}
		if got2 != got {
			t.Errorf("memoized result = %+v, want %+v", got2, got)
		}
	})

	t.Run("path_symlink_without_exec", func(t *testing.T) {
		base := t.TempDir()
		fakeRoot := filepath.Join(base, "toolchain")
		if err := os.MkdirAll(filepath.Join(fakeRoot, "bin"), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.MkdirAll(filepath.Join(fakeRoot, "src", "runtime"), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(fakeRoot, "VERSION"), []byte("go1.88.1\ntime 2026-06-01T00:00:00Z\n"), 0o644); err != nil {
			t.Fatal(err)
		}
		// Write a non-executable-format placeholder with +x mode to prove
		// ResolveToolchainEnv inspects the filesystem without executing go.
		realGo := filepath.Join(fakeRoot, "bin", "go")
		if err := os.WriteFile(realGo, []byte("not-a-real-binary"), 0o755); err != nil {
			t.Fatal(err)
		}
		pathBinDir := filepath.Join(base, "usr-bin")
		if err := os.MkdirAll(pathBinDir, 0o755); err != nil {
			t.Fatal(err)
		}
		linkGo := filepath.Join(pathBinDir, "go")
		if err := os.Symlink(realGo, linkGo); err != nil {
			t.Fatal(err)
		}

		t.Setenv("GOROOT", "")
		t.Setenv("PATH", pathBinDir)

		got, err := ResolveToolchainEnv(base)
		if err != nil {
			t.Fatalf("ResolveToolchainEnv via PATH symlink failed: %v", err)
		}
		wantRoot, err := filepath.EvalSymlinks(fakeRoot)
		if err != nil {
			wantRoot = fakeRoot
		}
		if got.GOROOT != filepath.Clean(wantRoot) {
			t.Errorf("GOROOT = %q, want %q", got.GOROOT, filepath.Clean(wantRoot))
		}
		if got.GoVersion != "go1.88.1" {
			t.Errorf("GoVersion = %q, want %q", got.GoVersion, "go1.88.1")
		}
	})

	t.Run("missing_version_falls_back_to_runtime", func(t *testing.T) {
		fakeRoot := t.TempDir()
		t.Setenv("GOROOT", fakeRoot)
		t.Setenv("PATH", "")

		got, err := ResolveToolchainEnv(fakeRoot)
		if err != nil {
			t.Fatalf("ResolveToolchainEnv without VERSION failed: %v", err)
		}
		if got.GOROOT != filepath.Clean(fakeRoot) {
			t.Errorf("GOROOT = %q, want %q", got.GOROOT, filepath.Clean(fakeRoot))
		}
		if got.GoVersion == "" {
			t.Errorf("GoVersion is empty, want runtime fallback")
		}
	})
}

func TestDiscoverAndLoadClosurePackages(t *testing.T) {
	dir := t.TempDir()
	writeTestFiles(t, dir, map[string]string{
		"go.mod": `module example.com/twostage

go 1.24
`,
		"dep/dep.go": `package dep

import "encoding/binary"

func ReadU32(b []byte) uint32 {
	if len(b) < 4 {
		return 0
	}
	return binary.LittleEndian.Uint32(b)
}
`,
		"pkga/pkga.go": `package pkga

import "example.com/twostage/dep"

//ruraq:export
func EvalA(b []byte) uint32 { return dep.ReadU32(b) + 1 }
`,
		"pkga/zbpf.go": `package pkga

import "fmt"

func GeneratedStub() string { return fmt.Sprint("generated") }
`,
		"pkgb/pkgb.go": `package pkgb

import "example.com/twostage/dep"

//ruraq:export
func EvalB(b []byte) uint32 { return dep.ReadU32(b) + 2 }
`,
	})

	zbpfPath := filepath.Join(dir, "pkga", "zbpf.go")
	overlay := map[string][]byte{
		zbpfPath: []byte("package pkga\n"),
	}

	cache := NewPackageCache("ruraq.dev")

	// Phase 1: lightweight discovery without NeedDeps or NeedExportFile.
	discovered, err := cache.DiscoverPackages(dir, []string{"./..."}, nil, overlay)
	if err != nil {
		t.Fatalf("DiscoverPackages failed: %v", err)
	}
	if got := cache.PackageLoadCount(); got != 1 {
		t.Fatalf("PackageLoadCount after DiscoverPackages = %d, want 1", got)
	}
	discByPath := make(map[string]*DiscoveredPackage, len(discovered))
	for _, dp := range discovered {
		discByPath[dp.ImportPath] = dp
		if dp.ExportFile != "" {
			t.Errorf("DiscoverPackages(%s) populated ExportFile %q, want empty", dp.ImportPath, dp.ExportFile)
		}
		if dp.HasErrors {
			t.Errorf("DiscoverPackages(%s) unexpected error: %s", dp.ImportPath, dp.ErrorMsg)
		}
		if dp.Standard {
			t.Errorf("DiscoverPackages(%s) Standard = true, want false", dp.ImportPath)
		}
		if dp.Module == nil || !dp.Module.Main {
			t.Errorf("DiscoverPackages(%s) Module = %+v, want Main=true", dp.ImportPath, dp.Module)
		}
	}
	pkgADisc := discByPath["example.com/twostage/pkga"]
	if pkgADisc == nil {
		t.Fatalf("missing pkga in DiscoverPackages output: %v", discByPath)
	}
	if slices.Contains(pkgADisc.Imports, "fmt") {
		t.Errorf("zbpf.go overlay failed to hide fmt import from pkga: imports=%v", pkgADisc.Imports)
	}
	if !slices.Contains(pkgADisc.Imports, "example.com/twostage/dep") {
		t.Errorf("pkga missing expected dep import: imports=%v", pkgADisc.Imports)
	}

	// Phase 2: closure load with NeedDeps + NeedExportFile, without typechecking.
	closure, err := cache.LoadClosurePackages(dir, []string{"./pkga", "./pkgb"}, nil, overlay)
	if err != nil {
		t.Fatalf("LoadClosurePackages failed: %v", err)
	}
	if got := cache.PackageLoadCount(); got != 2 {
		t.Fatalf("PackageLoadCount after LoadClosurePackages = %d, want 2", got)
	}
	if len(closure.Roots()) != 2 {
		t.Fatalf("len(closure.Roots()) = %d, want 2", len(closure.Roots()))
	}
	binPkg := closure.PackageByPath("encoding/binary")
	if binPkg == nil {
		t.Fatalf("closure missing transitive stdlib dependency encoding/binary")
	}
	if !binPkg.Standard || !binPkg.DepOnly {
		t.Errorf("encoding/binary Standard=%v DepOnly=%v, want true/true", binPkg.Standard, binPkg.DepOnly)
	}
	if binPkg.ExportFile == "" {
		t.Errorf("encoding/binary ExportFile is empty in closure load")
	}
	aClosure, ok := closure.ClosureFor("example.com/twostage/pkga")
	if !ok {
		t.Fatalf("ClosureFor(pkga) returned false")
	}
	var sawRootA, sawDep, sawBin bool
	for _, p := range aClosure {
		switch p.ImportPath {
		case "example.com/twostage/pkga":
			sawRootA = !p.DepOnly
		case "example.com/twostage/dep":
			sawDep = p.DepOnly
		case "encoding/binary":
			sawBin = p.DepOnly
		}
	}
	if !sawRootA || !sawDep || !sawBin {
		t.Errorf("ClosureFor(pkga) missing expected entries: rootA=%v dep=%v binary=%v", sawRootA, sawDep, sawBin)
	}
	for _, raw := range closure.rawRoots {
		if raw.Types != nil || len(raw.Syntax) != 0 {
			t.Errorf("raw closure root %s should not be typechecked before MaterializeClosureSubset", raw.PkgPath)
		}
	}

	// Materialize only pkga; pkgb remains un-typechecked and 0 extra loads happen.
	pkgADir := filepath.Join(dir, "pkga")
	compiledA, err := cache.MaterializeClosureSubset(closure, map[string]bool{pkgADir: true}, nil)
	if err != nil {
		t.Fatalf("MaterializeClosureSubset(pkga) failed: %v", err)
	}
	if got := cache.PackageLoadCount(); got != 2 {
		t.Fatalf("PackageLoadCount after MaterializeClosureSubset = %d, want 2 (0 extra loads)", got)
	}
	if len(compiledA) != 1 || compiledA[0].Root.PkgPath != "example.com/twostage/pkga" {
		t.Fatalf("MaterializeClosureSubset(pkga) = %+v, want single pkga", compiledA)
	}
	if compiledA[0].Root.Types == nil || compiledA[0].Root.Types.Scope().Lookup("EvalA") == nil {
		t.Fatalf("pkga was not typechecked cleanly")
	}
	if compiledA[0].Root.Types.Scope().Lookup("GeneratedStub") != nil {
		t.Fatalf("zbpf.go overlay was not preserved during MaterializeClosureSubset")
	}

	// Verify pkgb has not been typechecked yet.
	for _, raw := range closure.rawRoots {
		if raw.PkgPath == "example.com/twostage/pkgb" && raw.Types != nil {
			t.Fatalf("pkgb should not be typechecked when only pkga was materialized")
		}
	}

	// Materialize pkgb in a second subset call and verify shared dep identity + 0 extra loads.
	compiledB, err := cache.MaterializeClosureSubset(closure, map[string]bool{"example.com/twostage/pkgb": true}, nil)
	if err != nil {
		t.Fatalf("MaterializeClosureSubset(pkgb) failed: %v", err)
	}
	if got := cache.PackageLoadCount(); got != 2 {
		t.Fatalf("PackageLoadCount after second MaterializeClosureSubset = %d, want 2", got)
	}
	if len(compiledB) != 1 || compiledB[0].Root.Types == nil || compiledB[0].Root.Types.Scope().Lookup("EvalB") == nil {
		t.Fatalf("pkgb was not typechecked cleanly")
	}
	depFromA := compiledA[0].Root.Imports["example.com/twostage/dep"].Types
	depFromB := compiledB[0].Root.Imports["example.com/twostage/dep"].Types
	if depFromA == nil || depFromA != depFromB {
		t.Fatalf("shared dep *types.Package diverged across subset materializations: %p vs %p", depFromA, depFromB)
	}
}

func TestStdlibSourceCacheConcurrentHydration(t *testing.T) {
	gorootSrc := filepath.Join(t.TempDir(), "src")
	writeTestFiles(t, gorootSrc, map[string]string{
		"fakecrypto/pure/types.go": `package pure

type State struct {
	A uint32
	B uint64
}
`,
		"fakecrypto/pure/pure_amd64.go": `//go:build amd64 && !purego

package pure

func Mix(x uint32) uint32
`,
		"fakecrypto/pure/pure_amd64.s": `//go:build amd64 && !purego

TEXT ·Mix(SB),$0
	RET
`,
		"fakecrypto/pure/pure_noasm.go": `//go:build purego || !amd64

package pure

func Mix(x uint32) uint32 {
	return x ^ 0x55
}
`,
	})

	parentCache := NewPackageCache("ruraq.dev")
	const workers = 8
	var wg sync.WaitGroup
	errs := make([]error, workers)
	for i := range workers {
		wg.Add(1)
		go func(idx int) {
			defer wg.Done()
			for range 2 {
				// Each worker parses into its own FileSet while sharing the parent's
				// stdlib source cache through a child view. Two rounds guarantee both
				// concurrent cold fill and deterministic warm hits under -race.
				fset := token.NewFileSet()
				orig := typecheckSyntheticPkg(t, fset, "fakecrypto/pure", []string{
					filepath.Join(gorootSrc, "fakecrypto/pure/types.go"),
					filepath.Join(gorootSrc, "fakecrypto/pure/pure_amd64.go"),
				}, nil)
				childCache := parentCache.NewChildView()
				h := NewHydrationState([]*packages.Package{orig}, fset)
				h.gorootSrc = gorootSrc
				h.targetArch = "amd64"
				h.sourceCache = childCache.sourceCache()

				_, ssaPkg, err := h.hydratePackage("fakecrypto/pure")
				if err != nil {
					errs[idx] = err
					return
				}
				if ssaPkg == nil {
					errs[idx] = os.ErrNotExist
					return
				}
				fn := ssaPkg.Func("Mix")
				if fn == nil || len(fn.Blocks) == 0 {
					errs[idx] = os.ErrInvalid
					return
				}
			}
		}(i)
	}
	wg.Wait()
	for i, err := range errs {
		if err != nil {
			t.Fatalf("worker %d failed: %v", i, err)
		}
	}
	sc := parentCache.sourceCache()
	if got := sc.dirHits.Load(); got == 0 {
		t.Errorf("stdlib source cache dirHits = 0, want > 0 across %d workers", workers)
	}
	if got := sc.fileHits.Load(); got == 0 {
		t.Errorf("stdlib source cache fileHits = 0, want > 0 across %d workers", workers)
	}
}

func TestConcurrentMaterializeClosureAndBuildSSA(t *testing.T) {
	dir := t.TempDir()
	writeTestFiles(t, dir, map[string]string{
		"go.mod": `module example.com/parssa

go 1.24
`,
		"shared/shared.go": `package shared

import "encoding/binary"

func Sum(b []byte) uint32 {
	if len(b) < 4 {
		return 0
	}
	return binary.LittleEndian.Uint32(b)
}
`,
		"p1/p1.go": `package p1
import "example.com/parssa/shared"
//ruraq:export
func F1(b []byte) uint32 { return shared.Sum(b) + 1 }
`,
		"p2/p2.go": `package p2
import "example.com/parssa/shared"
//ruraq:export
func F2(b []byte) uint32 { return shared.Sum(b) + 2 }
`,
		"p3/p3.go": `package p3
import "example.com/parssa/shared"
//ruraq:export
func F3(b []byte) uint32 { return shared.Sum(b) + 3 }
`,
		"p4/p4.go": `package p4
import "example.com/parssa/shared"
//ruraq:export
func F4(b []byte) uint32 { return shared.Sum(b) + 4 }
`,
	})

	cache := NewPackageCache("ruraq.dev")
	closure, err := cache.LoadClosurePackages(dir, []string{"./p1", "./p2", "./p3", "./p4"}, nil, nil)
	if err != nil {
		t.Fatalf("LoadClosurePackages failed: %v", err)
	}
	compiled, err := cache.MaterializeClosureSubset(closure, nil, nil)
	if err != nil {
		t.Fatalf("MaterializeClosureSubset failed: %v", err)
	}
	if len(compiled) != 4 {
		t.Fatalf("len(compiled) = %d, want 4", len(compiled))
	}
	if got := cache.PackageLoadCount(); got != 1 {
		t.Fatalf("PackageLoadCount = %d, want 1", got)
	}

	var wg sync.WaitGroup
	errs := make([]error, len(compiled))
	for i, pkg := range compiled {
		wg.Add(1)
		go func(idx int, p *CompiledPkg) {
			defer wg.Done()
			defer p.ReleaseSSA()
			ssaPkg, err := p.BuildSSA()
			if err != nil {
				errs[idx] = err
				return
			}
			for _, member := range ssaPkg.Members {
				if fn, ok := member.(*ssa.Function); ok {
					if err := p.EnsureFunctionBuilt(fn); err != nil {
						errs[idx] = err
						return
					}
				}
			}
		}(i, pkg)
	}
	wg.Wait()
	for i, err := range errs {
		if err != nil {
			t.Fatalf("package %d BuildSSA failed: %v", i, err)
		}
	}
	if cache.HasRetainedSSA() {
		t.Errorf("cache still retains SSA after all workers released")
	}
}

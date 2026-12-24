// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package loader

import (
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
	"testing"

	"golang.org/x/tools/txtar"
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
	if len(matches) != 8 {
		t.Fatalf("found %d testdata/*.txtar archives, want 8: %v", len(matches), matches)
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

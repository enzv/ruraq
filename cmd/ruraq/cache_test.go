// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

import (
	"archive/tar"
	"bytes"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"go/ast"
	"go/format"
	"go/parser"
	"go/token"
	"go/types"
	"io"
	"io/fs"
	"os"
	"os/exec"
	"path"
	"path/filepath"
	"slices"
	"sort"
	"strconv"
	"strings"
	"sync"
	"syscall"
	"testing"
	"time"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/btf"
	"golang.org/x/tools/go/gcexportdata" //nolint:depguard // round-trip test verifies unitchecker vetx encoding
	"golang.org/x/tools/txtar"

	compiler "ruraq.dev/internal"
)

func TestMain(m *testing.M) {
	if filepath.Base(os.Args[0]) == "ruraq" {
		main()
		os.Exit(0)
	}
	if len(os.Args) > 1 && os.Args[1] == "-sweet-toolexec" {
		os.Exit(runSweetToolexec(os.Args[2:]))
	}
	os.Exit(m.Run())
}

func loadBuildCacheFixtures(tb testing.TB) map[string]string {
	tb.Helper()
	ar, err := txtar.ParseFile(filepath.Join("testdata", "build_cache.txtar"))
	if err != nil {
		tb.Fatalf("parse testdata/build_cache.txtar: %v", err)
	}
	files := make(map[string]string, len(ar.Files))
	for _, f := range ar.Files {
		files[f.Name] = string(f.Data)
	}
	return files
}

func listCacheTars(t *testing.T, cacheDir string) []string {
	t.Helper()
	entries, err := os.ReadDir(cacheDir)
	if err != nil {
		t.Fatalf("read cache dir %s: %v", cacheDir, err)
	}
	var tars []string
	for _, e := range entries {
		if strings.HasSuffix(e.Name(), ".tar") {
			tars = append(tars, filepath.Join(cacheDir, e.Name()))
		}
	}
	return tars
}

func tarEntryNames(t *testing.T, tarPath string) []string {
	t.Helper()
	f, err := os.Open(tarPath)
	if err != nil {
		t.Fatalf("open %s: %v", tarPath, err)
	}
	defer func() { _ = f.Close() }()
	tr := tar.NewReader(f)
	var names []string
	for {
		hdr, err := tr.Next()
		if err == io.EOF {
			break
		}
		if err != nil {
			t.Fatalf("read tar %s: %v", tarPath, err)
		}
		names = append(names, hdr.Name)
	}
	slices.Sort(names)
	return names
}

func writeSyntheticBTF(t *testing.T, path, typeName string) {
	t.Helper()
	builder, err := btf.NewBuilder([]btf.Type{
		&btf.Int{Name: typeName, Size: 4, Encoding: btf.Signed},
	}, nil)
	if err != nil {
		t.Fatal(err)
	}
	raw, err := builder.Marshal(nil, nil)
	if err != nil {
		t.Fatal(err)
	}
	if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(path, raw, 0o600); err != nil {
		t.Fatal(err)
	}
}

func TestBuildCacheHitAndTarLayout(t *testing.T) {
	cacheDir := t.TempDir()
	t.Setenv("RURAQ_CACHE", cacheDir)
	fx := loadBuildCacheFixtures(t)

	dir := buildModule(t, map[string]string{
		"filter.go": fx["basic/filter.go"],
	})

	var stdout, stderr bytes.Buffer
	before := buildCompileCount.Load()
	if err := runInDir(dir, []string{"build", "-v", "."}, &stdout, &stderr); err != nil {
		t.Fatalf("first build: %v\nstderr: %s", err, stderr.String())
	}
	if got := buildCompileCount.Load() - before; got != 1 {
		t.Fatalf("first build compile count delta = %d, want 1", got)
	}
	if strings.Contains(stderr.String(), "(cached)") {
		t.Fatalf("first build unexpectedly reported cached:\n%s", stderr.String())
	}

	tars := listCacheTars(t, cacheDir)
	if len(tars) != 1 {
		t.Fatalf("cache tar count = %d (%v), want 1", len(tars), tars)
	}
	baseName := filepath.Base(tars[0])
	if len(strings.TrimSuffix(baseName, ".tar")) != 64 {
		t.Fatalf("cache tar filename = %q, want <64-hex-sha256>.tar", baseName)
	}
	gotNames := tarEntryNames(t, tars[0])
	wantNames := []string{"buildapp.bpf.o", "zbpf.go"}
	if !slices.Equal(gotNames, wantNames) {
		t.Fatalf("tar entries = %v, want %v", gotNames, wantNames)
	}

	elfFirst, err := os.ReadFile(filepath.Join(dir, "buildapp.bpf.o"))
	if err != nil {
		t.Fatal(err)
	}
	goFirst, err := os.ReadFile(filepath.Join(dir, "zbpf.go"))
	if err != nil {
		t.Fatal(err)
	}

	// Second identical run hits the cache without recompiling.
	stdout.Reset()
	stderr.Reset()
	before = buildCompileCount.Load()
	if err := runInDir(dir, []string{"build", "-v", "."}, &stdout, &stderr); err != nil {
		t.Fatalf("second build: %v\nstderr: %s", err, stderr.String())
	}
	if got := buildCompileCount.Load() - before; got != 0 {
		t.Fatalf("second build compile count delta = %d, want 0", got)
	}
	if !strings.Contains(stderr.String(), "(cached)") {
		t.Fatalf("second build -v output missing (cached):\n%s", stderr.String())
	}

	elfSecond, err := os.ReadFile(filepath.Join(dir, "buildapp.bpf.o"))
	if err != nil {
		t.Fatal(err)
	}
	goSecond, err := os.ReadFile(filepath.Join(dir, "zbpf.go"))
	if err != nil {
		t.Fatal(err)
	}
	if !bytes.Equal(elfFirst, elfSecond) || !bytes.Equal(goFirst, goSecond) {
		t.Fatal("cached build produced different artifacts")
	}

	// Verify -elf-only caches base ELF filename and hits across -o file and -o dir/.
	out1 := filepath.Join(t.TempDir(), "one.o")
	stdout.Reset()
	stderr.Reset()
	before = buildCompileCount.Load()
	if err := runInDir(dir, []string{"build", "-elf-only", "-v", "-o", out1, "."}, &stdout, &stderr); err != nil {
		t.Fatalf("elf-only first build: %v\nstderr: %s", err, stderr.String())
	}
	if got := buildCompileCount.Load() - before; got != 1 {
		t.Fatalf("elf-only first build compile count delta = %d, want 1", got)
	}

	out2 := filepath.Join(t.TempDir(), "two.o")
	stdout.Reset()
	stderr.Reset()
	before = buildCompileCount.Load()
	if err := runInDir(dir, []string{"build", "-elf-only", "-v", "-o", out2, "."}, &stdout, &stderr); err != nil {
		t.Fatalf("elf-only cached -o file: %v\nstderr: %s", err, stderr.String())
	}
	if got := buildCompileCount.Load() - before; got != 0 {
		t.Fatalf("elf-only cached -o file compile count delta = %d, want 0", got)
	}
	if !strings.Contains(stderr.String(), "(cached)") {
		t.Fatalf("elf-only cached -o file missing (cached):\n%s", stderr.String())
	}
	b1, err := os.ReadFile(out1)
	if err != nil {
		t.Fatal(err)
	}
	b2, err := os.ReadFile(out2)
	if err != nil {
		t.Fatal(err)
	}
	if !bytes.Equal(b1, b2) {
		t.Fatal("elf-only cached -o file bytes differ")
	}

	outDir := filepath.Join(t.TempDir(), "out") + string(filepath.Separator)
	stdout.Reset()
	stderr.Reset()
	before = buildCompileCount.Load()
	if err := runInDir(dir, []string{"build", "-elf-only", "-v", "-o", outDir, "."}, &stdout, &stderr); err != nil {
		t.Fatalf("elf-only cached -o dir: %v\nstderr: %s", err, stderr.String())
	}
	if got := buildCompileCount.Load() - before; got != 0 {
		t.Fatalf("elf-only cached -o dir compile count delta = %d, want 0", got)
	}
	b3, err := os.ReadFile(filepath.Join(outDir, "buildapp.o"))
	if err != nil {
		t.Fatal(err)
	}
	if !bytes.Equal(b1, b3) {
		t.Fatal("elf-only cached -o dir bytes differ")
	}

	// Verify packages whose main.go references generated BPFObjects hit the cache
	// across the first (pre-zbpf.go) and second (post-zbpf.go) builds.
	bootDir := buildModule(t, map[string]string{
		"main.go": fx["bootstrap/main.go"],
	})
	stdout.Reset()
	stderr.Reset()
	before = buildCompileCount.Load()
	if err := runInDir(bootDir, []string{"build", "-v", "."}, &stdout, &stderr); err != nil {
		t.Fatalf("bootstrap first build: %v\nstderr: %s", err, stderr.String())
	}
	if got := buildCompileCount.Load() - before; got != 1 {
		t.Fatalf("bootstrap first build compile delta = %d, want 1", got)
	}
	stdout.Reset()
	stderr.Reset()
	before = buildCompileCount.Load()
	if err := runInDir(bootDir, []string{"build", "-v", "."}, &stdout, &stderr); err != nil {
		t.Fatalf("bootstrap second build: %v\nstderr: %s", err, stderr.String())
	}
	if got := buildCompileCount.Load() - before; got != 0 {
		t.Fatalf("bootstrap second build compile delta = %d, want 0", got)
	}
	if !strings.Contains(stderr.String(), "(cached)") {
		t.Fatalf("bootstrap second build missing (cached):\n%s", stderr.String())
	}
}

func TestBuildCacheInvalidationOnSourceAndLocalDepEdit(t *testing.T) {
	cacheDir := t.TempDir()
	t.Setenv("RURAQ_CACHE", cacheDir)
	fx := loadBuildCacheFixtures(t)

	dir := buildModule(t, map[string]string{
		"filter.go":              fx["deps/filter.go"],
		"helper/helper.go":       fx["deps/helper/helper.go"],
		"rules/go.mod":           fx["deps/rules/go.mod"],
		"rules/policy/policy.go": fx["deps/rules/policy/policy.go"],
	})
	goModPath := filepath.Join(dir, "go.mod")
	rawMod, err := os.ReadFile(goModPath)
	if err != nil {
		t.Fatal(err)
	}
	rawMod = append(rawMod, []byte("\nrequire example.org/rules v0.0.0\nreplace example.org/rules => ./rules\n")...)
	if err := os.WriteFile(goModPath, rawMod, 0o600); err != nil {
		t.Fatal(err)
	}

	buildAndDelta := func(label string) int64 {
		t.Helper()
		var stdout, stderr bytes.Buffer
		before := buildCompileCount.Load()
		if err := runInDir(dir, []string{"build", "."}, &stdout, &stderr); err != nil {
			t.Fatalf("%s: %v\nstderr: %s", label, err, stderr.String())
		}
		return buildCompileCount.Load() - before
	}

	if d := buildAndDelta("initial"); d != 1 {
		t.Fatalf("initial build compile delta = %d, want 1", d)
	}
	if d := buildAndDelta("repeat"); d != 0 {
		t.Fatalf("repeat build compile delta = %d, want 0", d)
	}

	// Edit main package source.
	if err := os.WriteFile(filepath.Join(dir, "filter.go"), []byte(fx["deps/filter_v2.go"]), 0o600); err != nil {
		t.Fatal(err)
	}
	if d := buildAndDelta("after package edit"); d != 1 {
		t.Fatalf("after package edit compile delta = %d, want 1", d)
	}
	if d := buildAndDelta("repeat after package edit"); d != 0 {
		t.Fatalf("repeat after package edit compile delta = %d, want 0", d)
	}

	// Edit local subpackage dependency.
	if err := os.WriteFile(filepath.Join(dir, "helper", "helper.go"), []byte(fx["deps/helper/helper_v2.go"]), 0o600); err != nil {
		t.Fatal(err)
	}
	if d := buildAndDelta("after local subpkg edit"); d != 1 {
		t.Fatalf("after local subpkg edit compile delta = %d, want 1", d)
	}

	// Edit replaced external module dependency.
	if err := os.WriteFile(filepath.Join(dir, "rules", "policy", "policy.go"), []byte(fx["deps/rules/policy/policy_v2.go"]), 0o600); err != nil {
		t.Fatal(err)
	}
	if d := buildAndDelta("after replaced dep edit"); d != 1 {
		t.Fatalf("after replaced dep edit compile delta = %d, want 1", d)
	}
}

func TestBuildCacheFlagSensitivity(t *testing.T) {
	cacheDir := t.TempDir()
	t.Setenv("RURAQ_CACHE", cacheDir)
	fx := loadBuildCacheFixtures(t)

	dir := buildModule(t, map[string]string{
		"filter.go": fx["flags/filter.go"],
		"tagged.go": fx["flags/tagged.go"],
	})

	btf1 := filepath.Join(t.TempDir(), "vmlinux1.btf")
	btf2 := filepath.Join(t.TempDir(), "vmlinux2.btf")
	btfDir := filepath.Join(t.TempDir(), "btfdir")
	writeSyntheticBTF(t, btf1, "int")
	writeSyntheticBTF(t, btf2, "long")
	writeSyntheticBTF(t, filepath.Join(btfDir, "vmlinux.btf"), "short")

	runStep := func(name string, wantDelta int64, args ...string) string {
		t.Helper()
		var stdout, stderr bytes.Buffer
		before := buildCompileCount.Load()
		if err := runInDir(dir, append([]string{"build"}, args...), &stdout, &stderr); err != nil {
			t.Fatalf("%s (%v): %v\nstderr: %s", name, args, err, stderr.String())
		}
		if got := buildCompileCount.Load() - before; got != wantDelta {
			t.Fatalf("%s (%v): compile delta = %d, want %d\nstderr: %s", name, args, got, wantDelta, stderr.String())
		}
		return stderr.String()
	}

	// Baseline build.
	runStep("baseline", 1, ".")

	// Non-key flags (-v, -check, -o) must NOT invalidate the cache.
	if out := runStep("verbose", 0, "-v", "."); !strings.Contains(out, "(cached)") {
		t.Fatalf("verbose hit missing (cached):\n%s", out)
	}
	if out := runStep("check", 0, "-check", "-v", "."); !strings.Contains(out, "(cached)") {
		t.Fatalf("check hit missing (cached):\n%s", out)
	}
	if out := runStep("custom -o", 0, "-o", "custom.bpf.o", "-v", "."); !strings.Contains(out, "(cached)") {
		t.Fatalf("custom -o hit missing (cached):\n%s", out)
	}
	zbpfCustom, err := os.ReadFile(filepath.Join(dir, "zbpf.go"))
	if err != nil {
		t.Fatal(err)
	}
	if !strings.Contains(string(zbpfCustom), "//go:embed custom.bpf.o") {
		t.Fatalf("zbpf.go after cached -o custom.bpf.o missing expected embed:\n%s", zbpfCustom)
	}
	runStep("back to default output", 0, ".")

	// Output-affecting flags MUST invalidate the cache.
	runStep("license", 1, "-license=Dual BSD/GPL", ".")
	runStep("license repeat", 0, "-license=Dual BSD/GPL", ".")

	runStep("entry", 1, "-entry=Ingress", ".")
	runStep("entry repeat", 0, "-entry=Ingress", ".")

	runStep("split", 1, "-split", ".")
	runStep("split repeat", 0, "-split", ".")

	runStep("elf-only", 1, "-elf-only", "-o", filepath.Join(t.TempDir(), "a.o"), ".")
	runStep("elf-only different -o", 0, "-elf-only", "-o", filepath.Join(t.TempDir(), "b.o"), ".")

	runStep("tags", 1, "-tags=extra_tag", ".")
	runStep("tags normalized", 1, "-tags=extra_tag,other_tag", ".")
	runStep("tags normalized hit", 0, "-tags=other_tag,extra_tag", ".")

	runStep("kernel-btf file 1", 1, "-kernel-btf", btf1, ".")
	runStep("kernel-btf file 1 hit", 0, "-kernel-btf", btf1, ".")
	runStep("kernel-btf file 2", 1, "-kernel-btf", btf2, ".")
	runStep("kernel-btf dir", 1, "-kernel-btf", btfDir, ".")
	runStep("kernel-btf dir hit", 0, "-kernel-btf", btfDir, ".")
}

func TestBuildCacheBypassForceAndOff(t *testing.T) {
	// Verify resolveCacheDir respects RURAQ_CACHE=off, explicit path, and XDG default.
	t.Run("resolveCacheDir", func(t *testing.T) {
		t.Setenv("RURAQ_CACHE", "off")
		if got := resolveCacheDir(); got != "" {
			t.Fatalf("resolveCacheDir(off) = %q, want empty", got)
		}
		custom := filepath.Join(t.TempDir(), "custom-cache")
		t.Setenv("RURAQ_CACHE", custom)
		if got := resolveCacheDir(); got != custom {
			t.Fatalf("resolveCacheDir(custom) = %q, want %q", got, custom)
		}
		xdg := t.TempDir()
		t.Setenv("RURAQ_CACHE", "")
		t.Setenv("XDG_CACHE_HOME", xdg)
		wantDefault := filepath.Join(xdg, "ruraq")
		if got := resolveCacheDir(); got != wantDefault {
			t.Fatalf("resolveCacheDir(default) = %q, want %q", got, wantDefault)
		}
	})

	cacheDir := t.TempDir()
	t.Setenv("RURAQ_CACHE", cacheDir)
	fx := loadBuildCacheFixtures(t)

	dir := buildModule(t, map[string]string{
		"filter.go": fx["basic/filter.go"],
	})

	var stdout, stderr bytes.Buffer
	before := buildCompileCount.Load()
	if err := runInDir(dir, []string{"build", "."}, &stdout, &stderr); err != nil {
		t.Fatalf("initial build: %v", err)
	}
	if got := buildCompileCount.Load() - before; got != 1 {
		t.Fatalf("initial compile delta = %d, want 1", got)
	}

	// -a bypasses reading from cache, compiles, and refreshes cache entry.
	stderr.Reset()
	before = buildCompileCount.Load()
	if err := runInDir(dir, []string{"build", "-a", "-v", "."}, &stdout, &stderr); err != nil {
		t.Fatalf("-a build: %v", err)
	}
	if got := buildCompileCount.Load() - before; got != 1 {
		t.Fatalf("-a compile delta = %d, want 1", got)
	}
	if strings.Contains(stderr.String(), "(cached)") {
		t.Fatalf("-a unexpectedly reported cached:\n%s", stderr.String())
	}

	// Subsequent normal build hits the refreshed cache.
	stderr.Reset()
	before = buildCompileCount.Load()
	if err := runInDir(dir, []string{"build", "-v", "."}, &stdout, &stderr); err != nil {
		t.Fatalf("post -a build: %v", err)
	}
	if got := buildCompileCount.Load() - before; got != 0 {
		t.Fatalf("post -a compile delta = %d, want 0", got)
	}
	if !strings.Contains(stderr.String(), "(cached)") {
		t.Fatalf("post -a build missing (cached):\n%s", stderr.String())
	}

	// RURAQ_CACHE=off disables caching completely.
	t.Setenv("RURAQ_CACHE", "off")
	stderr.Reset()
	before = buildCompileCount.Load()
	if err := runInDir(dir, []string{"build", "-v", "."}, &stdout, &stderr); err != nil {
		t.Fatalf("RURAQ_CACHE=off build: %v", err)
	}
	if got := buildCompileCount.Load() - before; got != 1 {
		t.Fatalf("RURAQ_CACHE=off compile delta = %d, want 1", got)
	}
	if strings.Contains(stderr.String(), "(cached)") {
		t.Fatalf("RURAQ_CACHE=off unexpectedly reported cached:\n%s", stderr.String())
	}
}

func TestBuildCacheCorruptTarDegradesAndRepairs(t *testing.T) {
	cacheDir := t.TempDir()
	t.Setenv("RURAQ_CACHE", cacheDir)
	fx := loadBuildCacheFixtures(t)

	dir := buildModule(t, map[string]string{
		"filter.go": fx["basic/filter.go"],
	})

	var stdout, stderr bytes.Buffer
	if err := runInDir(dir, []string{"build", "."}, &stdout, &stderr); err != nil {
		t.Fatalf("seed build: %v", err)
	}
	tars := listCacheTars(t, cacheDir)
	if len(tars) != 1 {
		t.Fatalf("expected 1 tar, got %v", tars)
	}
	tarPath := tars[0]
	validRaw, err := os.ReadFile(tarPath)
	if err != nil {
		t.Fatal(err)
	}

	cases := []struct {
		name string
		data []byte
	}{
		{name: "empty", data: nil},
		{name: "garbage", data: []byte("not a valid tar archive at all")},
		{name: "truncated", data: validRaw[:len(validRaw)/3]},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			if err := os.WriteFile(tarPath, tc.data, 0o600); err != nil {
				t.Fatal(err)
			}
			stdout.Reset()
			stderr.Reset()
			before := buildCompileCount.Load()
			if err := runInDir(dir, []string{"build", "-v", "."}, &stdout, &stderr); err != nil {
				t.Fatalf("build with %s tar failed: %v\nstderr: %s", tc.name, err, stderr.String())
			}
			if got := buildCompileCount.Load() - before; got != 1 {
				t.Fatalf("build with %s tar compile delta = %d, want 1", tc.name, got)
			}
			if strings.Contains(stderr.String(), "(cached)") {
				t.Fatalf("build with %s tar unexpectedly reported cached:\n%s", tc.name, stderr.String())
			}

			// Next run must hit the repaired cache entry.
			stdout.Reset()
			stderr.Reset()
			before = buildCompileCount.Load()
			if err := runInDir(dir, []string{"build", "-v", "."}, &stdout, &stderr); err != nil {
				t.Fatalf("repaired hit build: %v", err)
			}
			if got := buildCompileCount.Load() - before; got != 0 {
				t.Fatalf("repaired hit compile delta = %d, want 0", got)
			}
			if !strings.Contains(stderr.String(), "(cached)") {
				t.Fatalf("repaired hit missing (cached):\n%s", stderr.String())
			}
		})
	}
}

func TestBuildCacheCheckHitAndConcurrentRace(t *testing.T) {
	cacheDir := t.TempDir()
	t.Setenv("RURAQ_CACHE", cacheDir)
	fx := loadBuildCacheFixtures(t)

	dir := buildModule(t, map[string]string{
		"filter.go": fx["basic/filter.go"],
	})

	// Seed build and verify -check succeeds on cache hit.
	var stdout, stderr bytes.Buffer
	if err := runInDir(dir, []string{"build", "."}, &stdout, &stderr); err != nil {
		t.Fatalf("seed build: %v", err)
	}
	stdout.Reset()
	stderr.Reset()
	before := buildCompileCount.Load()
	if err := runInDir(dir, []string{"build", "-check", "-v", "."}, &stdout, &stderr); err != nil {
		t.Fatalf("-check hit failed: %v\nstderr: %s", err, stderr.String())
	}
	if got := buildCompileCount.Load() - before; got != 0 {
		t.Fatalf("-check hit compile delta = %d, want 0", got)
	}
	if !strings.Contains(stderr.String(), "checked") || !strings.Contains(stderr.String(), "(cached)") {
		t.Fatalf("-check -v output missing checked/(cached):\n%s", stderr.String())
	}

	// Mutate ELF on disk -> -check fails on cache hit without recompiling.
	elfPath := filepath.Join(dir, "buildapp.bpf.o")
	origELF, err := os.ReadFile(elfPath)
	if err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(elfPath, append(append([]byte(nil), origELF...), 0x00), 0o600); err != nil {
		t.Fatal(err)
	}
	before = buildCompileCount.Load()
	err = runInDir(dir, []string{"build", "-check", "."}, &stdout, &stderr)
	if err == nil || !strings.Contains(err.Error(), "out of date") {
		t.Fatalf("-check with drifted ELF err = %v, want out of date", err)
	}
	if got := buildCompileCount.Load() - before; got != 0 {
		t.Fatalf("-check drifted ELF compile delta = %d, want 0", got)
	}

	// Restore ELF, mutate zbpf.go -> -check fails on cache hit.
	if err := os.WriteFile(elfPath, origELF, 0o600); err != nil {
		t.Fatal(err)
	}
	goPath := filepath.Join(dir, "zbpf.go")
	origGo, err := os.ReadFile(goPath)
	if err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(goPath, append(append([]byte(nil), origGo...), []byte("\n// drifted\n")...), 0o600); err != nil {
		t.Fatal(err)
	}
	before = buildCompileCount.Load()
	err = runInDir(dir, []string{"build", "-check", "."}, &stdout, &stderr)
	if err == nil || !strings.Contains(err.Error(), "out of date") {
		t.Fatalf("-check with drifted zbpf.go err = %v, want out of date", err)
	}
	if got := buildCompileCount.Load() - before; got != 0 {
		t.Fatalf("-check drifted zbpf.go compile delta = %d, want 0", got)
	}

	// Concurrent builds against the same cold cache dir under -race.
	raceCacheDir := t.TempDir()
	t.Setenv("RURAQ_CACHE", raceCacheDir)
	outDir := t.TempDir()

	const workers = 6
	runConcurrent := func() [][]byte {
		t.Helper()
		var wg sync.WaitGroup
		errs := make([]error, workers)
		results := make([][]byte, workers)
		for i := range workers {
			wg.Add(1)
			go func(idx int) {
				defer wg.Done()
				var out, errBuf bytes.Buffer
				dst := filepath.Join(outDir, fmt.Sprintf("worker-%d.o", idx))
				if err := runInDir(dir, []string{"build", "-elf-only", "-o", dst, "."}, &out, &errBuf); err != nil {
					errs[idx] = fmt.Errorf("worker %d: %w (%s)", idx, err, errBuf.String())
					return
				}
				data, err := os.ReadFile(dst)
				if err != nil {
					errs[idx] = err
					return
				}
				if _, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(data)); err != nil {
					errs[idx] = fmt.Errorf("worker %d invalid ELF: %w", idx, err)
					return
				}
				results[idx] = data
			}(i)
		}
		wg.Wait()
		for _, err := range errs {
			if err != nil {
				t.Fatal(err)
			}
		}
		for i := 1; i < len(results); i++ {
			if !bytes.Equal(results[0], results[i]) {
				t.Fatalf("worker %d output differs from worker 0", i)
			}
		}
		return results
	}

	cold := runConcurrent()
	// Ensure no temporary files were left behind in the cache dir.
	entries, err := os.ReadDir(raceCacheDir)
	if err != nil {
		t.Fatal(err)
	}
	for _, e := range entries {
		if strings.HasPrefix(e.Name(), ".tmp-") {
			t.Fatalf("leftover temp file in cache dir: %s", e.Name())
		}
	}

	// Second concurrent wave hits the warm cache with zero recompilations.
	before = buildCompileCount.Load()
	warm := runConcurrent()
	if got := buildCompileCount.Load() - before; got != 0 {
		t.Fatalf("warm concurrent wave compile delta = %d, want 0", got)
	}
	if !bytes.Equal(cold[0], warm[0]) {
		t.Fatal("warm concurrent output differs from cold output")
	}
}

type sweetTarget struct {
	name          string
	short         bool
	repoURL       string
	tag           string
	commit        string
	seedBaseDir   string
	bridgePkg     string
	useGoWork     bool
	buildPatterns []string
	vetPatterns   []string
}

var sweetTargets = []sweetTarget{
	{
		name:          "ruraq-self",
		short:         true,
		buildPatterns: []string{"./..."},
		vetPatterns:   []string{"./..."},
	},
	{
		name:          "cilium",
		short:         false,
		repoURL:       "https://github.com/cilium/cilium",
		tag:           "v1.20.6",
		commit:        "377d3a6afa357478bf7cabc31ffd86cbc68dab3b",
		seedBaseDir:   "pkg/datapath",
		bridgePkg:     "datapath",
		useGoWork:     false,
		buildPatterns: []string{"./..."},
		vetPatterns:   []string{"./daemon/cmd/...", "./pkg/datapath/..."},
	},
	{
		name:          "kubernetes",
		short:         false,
		repoURL:       "https://github.com/kubernetes/kubernetes",
		tag:           "v1.36.2",
		commit:        "24e2b02af5543d7910c2bb074c7264df5a8f0467",
		seedBaseDir:   "pkg/proxy",
		bridgePkg:     "proxy",
		useGoWork:     true,
		buildPatterns: []string{"./..."},
		vetPatterns:   []string{"./cmd/kube-proxy/...", "./pkg/proxy/..."},
	},
}

var sweetSeedExamples = []string{"balance", "redirect", "enforce", "trace"}

func runSweetToolexec(args []string) int {
	if len(args) < 2 {
		_, _ = fmt.Fprintf(os.Stderr, "sweet-toolexec: expected <diagDir> <toolPath> [args...]\n")
		return 2
	}
	diagDir := args[0]
	toolPath := args[1]
	toolArgs := append([]string(nil), args[2:]...)
	bin := filepath.Base(toolPath)

	if slices.Contains(toolArgs, "-V=full") || slices.Contains(toolArgs, "-flags") {
		cmd := exec.Command(toolPath, toolArgs...)
		cmd.Stdin = os.Stdin
		cmd.Stdout = os.Stdout
		cmd.Stderr = os.Stderr
		return exitCodeFromErr(cmd.Run())
	}

	var (
		cpuTmp   string
		memTmp   string
		traceTmp string
		isRuraq  = bin == "ruraq" && len(toolArgs) > 0 && strings.HasSuffix(toolArgs[len(toolArgs)-1], ".cfg")
	)

	var prefixArgs []string
	if isRuraq {
		if sweetFileExists(filepath.Join(diagDir, "enable.cpu")) {
			if p, err := createSweetTempPath(diagDir, "ruraq-cpu-*.pprof"); err == nil {
				cpuTmp = p
				prefixArgs = append(prefixArgs, "-cpuprofile="+p)
			}
		}
		if sweetFileExists(filepath.Join(diagDir, "enable.mem")) {
			if p, err := createSweetTempPath(diagDir, "ruraq-mem-*.pprof"); err == nil {
				memTmp = p
				prefixArgs = append(prefixArgs, "-memprofile="+p)
			}
		}
		if sweetFileExists(filepath.Join(diagDir, "enable.trace")) {
			if p, err := createSweetTempPath(diagDir, "ruraq-trace-*.out"); err == nil {
				traceTmp = p
				prefixArgs = append(prefixArgs, "-traceprofile="+p)
			}
		}
	}

	finalArgs := slices.Concat(prefixArgs, toolArgs)
	cmd := exec.Command(toolPath, finalArgs...)
	cmd.Stdin = os.Stdin
	cmd.Stdout = os.Stdout

	var stderrBuf bytes.Buffer
	if isRuraq {
		cmd.Env = withGODEBUG(os.Environ(), "gctrace=1")
		cmd.Stderr = &stderrBuf
	} else {
		cmd.Stderr = os.Stderr
	}

	start := time.Now()
	runErr := cmd.Run()
	wallNs := time.Since(start).Nanoseconds()

	var (
		userNs    int64
		sysNs     int64
		maxRSSKiB int64
		gcCycles  int64
	)
	if cmd.ProcessState != nil {
		userNs = cmd.ProcessState.UserTime().Nanoseconds()
		sysNs = cmd.ProcessState.SystemTime().Nanoseconds()
		if ru, ok := cmd.ProcessState.SysUsage().(*syscall.Rusage); ok && ru != nil {
			maxRSSKiB = ru.Maxrss
		}
	}

	if isRuraq {
		rawStderr := stderrBuf.String()
		gcCycles, _ = parseGCTrace(rawStderr)
		for _, line := range strings.SplitAfter(rawStderr, "\n") {
			if line == "" || isGCTraceNoise(line) {
				continue
			}
			_, _ = io.WriteString(os.Stderr, line)
		}
		commitSweetFragment(cpuTmp, ".pprof", ".committed.pprof")
		commitSweetFragment(memTmp, ".pprof", ".committed.pprof")
		commitSweetFragment(traceTmp, ".out", ".committed.out")
	}

	record := fmt.Sprintf("%s %d %d %d %d %d\n", bin, wallNs, userNs, sysNs, maxRSSKiB, gcCycles)
	if f, err := os.OpenFile(filepath.Join(diagDir, "stats"), os.O_CREATE|os.O_APPEND|os.O_WRONLY, 0o600); err == nil {
		_, _ = f.Write([]byte(record))
		_ = f.Close()
	}

	return exitCodeFromErr(runErr)
}

func exitCodeFromErr(err error) int {
	if err == nil {
		return 0
	}
	var exitErr *exec.ExitError
	if errors.As(err, &exitErr) {
		return exitErr.ExitCode()
	}
	return 1
}

func sweetFileExists(path string) bool {
	_, err := os.Stat(path)
	return err == nil
}

func createSweetTempPath(dir, pattern string) (string, error) {
	f, err := os.CreateTemp(dir, pattern)
	if err != nil {
		return "", err
	}
	name := f.Name()
	if err := f.Close(); err != nil {
		_ = os.Remove(name)
		return "", err
	}
	return name, nil
}

func commitSweetFragment(tmpPath, oldSuffix, newSuffix string) {
	if tmpPath == "" {
		return
	}
	info, err := os.Stat(tmpPath)
	if err != nil || info.Size() == 0 {
		_ = os.Remove(tmpPath)
		return
	}
	dst := strings.TrimSuffix(tmpPath, oldSuffix) + newSuffix
	if err := os.Rename(tmpPath, dst); err != nil {
		_ = os.Remove(tmpPath)
	}
}

func writeSweetKernelBTF(tb testing.TB, path string) {
	tb.Helper()

	u8 := &btf.Int{Name: "u8", Size: 1, Encoding: btf.Unsigned}
	u16 := &btf.Int{Name: "u16", Size: 2, Encoding: btf.Unsigned}
	u32 := &btf.Int{Name: "u32", Size: 4, Encoding: btf.Unsigned}
	u64 := &btf.Int{Name: "u64", Size: 8, Encoding: btf.Unsigned}
	i32 := &btf.Int{Name: "int", Size: 4, Encoding: btf.Signed}
	i64 := &btf.Int{Name: "s64", Size: 8, Encoding: btf.Signed}
	boolT := &btf.Int{Name: "bool", Size: 1, Encoding: btf.Bool}
	voidT := &btf.Void{}

	perfEventData := &btf.Struct{
		Name: "bpf_perf_event_data",
		Size: 216,
		Members: []btf.Member{
			{Name: "sample_period", Type: u64, Offset: 168 * 8},
		},
	}
	ptRegs := &btf.Struct{
		Name: "pt_regs",
		Size: 168,
		Members: []btf.Member{
			{Name: "bp", Type: u64, Offset: 32 * 8},
			{Name: "r9", Type: u64, Offset: 64 * 8},
			{Name: "r8", Type: u64, Offset: 72 * 8},
			{Name: "ax", Type: u64, Offset: 80 * 8},
			{Name: "cx", Type: u64, Offset: 88 * 8},
			{Name: "dx", Type: u64, Offset: 96 * 8},
			{Name: "si", Type: u64, Offset: 104 * 8},
			{Name: "di", Type: u64, Offset: 112 * 8},
			{Name: "orig_ax", Type: u64, Offset: 120 * 8},
			{Name: "ip", Type: u64, Offset: 128 * 8},
			{Name: "sp", Type: u64, Offset: 152 * 8},
		},
	}
	userPtRegs := &btf.Typedef{
		Name: "bpf_user_pt_regs_t",
		Type: ptRegs,
	}
	skBuffStruct := &btf.Struct{
		Name: "sk_buff",
		Size: 24,
		Members: []btf.Member{
			{Name: "len", Type: u32, Offset: 0},
			{Name: "data_len", Type: u32, Offset: 4 * 8},
			{Name: "data", Type: &btf.Pointer{Target: u8}, Offset: 8 * 8},
		},
	}
	nfCtxStruct := &btf.Struct{
		Name: "bpf_nf_ctx",
		Size: 8,
		Members: []btf.Member{
			{Name: "skb", Type: &btf.Pointer{Target: skBuffStruct}, Offset: 0},
		},
	}

	qstrStruct := &btf.Struct{
		Name: "qstr",
		Size: 16,
		Members: []btf.Member{
			{Name: "len", Type: u32, Offset: 4 * 8},
			{Name: "name", Type: &btf.Pointer{Target: u8}, Offset: 8 * 8},
		},
	}
	inodeStruct := &btf.Struct{
		Name: "inode",
		Size: 128,
		Members: []btf.Member{
			{Name: "i_mode", Type: u16, Offset: 0},
			{Name: "i_size", Type: i64, Offset: 80 * 8},
		},
	}
	dentryStruct := &btf.Struct{
		Name: "dentry",
		Size: 128,
		Members: []btf.Member{
			{Name: "d_name", Type: qstrStruct, Offset: 32 * 8},
			{Name: "d_inode", Type: &btf.Pointer{Target: inodeStruct}, Offset: 48 * 8},
		},
	}
	pathStruct := &btf.Struct{
		Name: "path",
		Size: 16,
		Members: []btf.Member{
			{Name: "dentry", Type: &btf.Pointer{Target: dentryStruct}, Offset: 8 * 8},
		},
	}
	fileStruct := &btf.Struct{
		Name: "file",
		Size: 128,
		Members: []btf.Member{
			{Name: "f_mode", Type: u32, Offset: 4 * 8},
			{Name: "f_inode", Type: &btf.Pointer{Target: inodeStruct}, Offset: 32 * 8},
			{Name: "f_flags", Type: u32, Offset: 64 * 8},
		},
	}
	bprmStruct := &btf.Struct{
		Name: "linux_binprm",
		Size: 128,
		Members: []btf.Member{
			{Name: "file", Type: &btf.Pointer{Target: fileStruct}, Offset: 88 * 8},
		},
	}
	taskStruct := &btf.Struct{
		Name: "task_struct",
		Size: 256,
		Members: []btf.Member{
			{Name: "pid", Type: i32, Offset: 0},
			{Name: "tgid", Type: i32, Offset: 4 * 8},
			{Name: "comm", Type: &btf.Array{Index: u32, Type: u8, Nelems: 16}, Offset: 16 * 8},
			{Name: "nvcsw", Type: u64, Offset: 32 * 8},
			{Name: "nivcsw", Type: u64, Offset: 40 * 8},
		},
	}
	scxExitInfo := &btf.Struct{
		Name: "scx_exit_info",
		Size: 64,
		Members: []btf.Member{
			{Name: "exit_code", Type: i64, Offset: 0},
		},
	}
	dynptrStruct := &btf.Struct{
		Name: "bpf_dynptr",
		Size: 16,
		Members: []btf.Member{
			{Name: "__opaque", Type: &btf.Array{Index: u32, Type: u64, Nelems: 2}, Offset: 0},
		},
	}
	iterTaskStruct := &btf.Struct{
		Name: "bpf_iter__task",
		Size: 16,
		Members: []btf.Member{
			{Name: "meta", Type: &btf.Pointer{Target: voidT}, Offset: 0},
			{Name: "task", Type: &btf.Pointer{Target: taskStruct}, Offset: 8 * 8},
		},
	}
	wqStruct := &btf.Struct{
		Name: "bpf_wq",
		Size: 16,
		Members: []btf.Member{
			{Name: "__opaque", Type: &btf.Array{Index: i32, Type: u64, Nelems: 2}, Offset: 0},
		},
	}
	voidPtr := &btf.Pointer{Target: voidT}
	wqCallbackProto := &btf.FuncProto{
		Return: i32,
		Params: []btf.FuncParam{
			{Name: "map", Type: voidPtr},
			{Name: "key", Type: &btf.Pointer{Target: i32}},
			{Name: "value", Type: voidPtr},
		},
	}

	wqInit := &btf.Func{
		Name: "bpf_wq_init",
		Tags: []string{"bpf_kfunc"},
		Type: &btf.FuncProto{
			Return: i32,
			Params: []btf.FuncParam{
				{Name: "wq", Type: &btf.Pointer{Target: wqStruct}},
				{Name: "p__const_map", Type: voidPtr},
				{Name: "flags", Type: u32},
			},
		},
	}
	wqSetCallback := &btf.Func{
		Name: "bpf_wq_set_callback",
		Tags: []string{"bpf_kfunc"},
		Type: &btf.FuncProto{
			Return: i32,
			Params: []btf.FuncParam{
				{Name: "wq", Type: &btf.Pointer{Target: wqStruct}},
				{Name: "callback_fn", Type: &btf.Pointer{Target: wqCallbackProto}},
				{Name: "flags", Type: u32},
			},
		},
	}
	wqStart := &btf.Func{
		Name: "bpf_wq_start",
		Tags: []string{"bpf_kfunc"},
		Type: &btf.FuncProto{
			Return: i32,
			Params: []btf.FuncParam{
				{Name: "wq", Type: &btf.Pointer{Target: wqStruct}},
				{Name: "flags", Type: u32},
			},
		},
	}

	dynptrFromFile := &btf.Func{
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
	dynptrFileDiscard := &btf.Func{
		Name: "bpf_dynptr_file_discard",
		Tags: []string{"bpf_kfunc"},
		Type: &btf.FuncProto{
			Return: i32,
			Params: []btf.FuncParam{
				{Name: "dynptr", Type: &btf.Pointer{Target: dynptrStruct}},
			},
		},
	}
	taskAcquire := &btf.Func{
		Name: "bpf_task_acquire",
		Tags: []string{"bpf_kfunc"},
		Type: &btf.FuncProto{
			Return: &btf.Pointer{Target: taskStruct},
			Params: []btf.FuncParam{
				{Name: "p", Type: &btf.Pointer{Target: taskStruct}},
			},
		},
	}
	taskRelease := &btf.Func{
		Name: "bpf_task_release",
		Tags: []string{"bpf_kfunc"},
		Type: &btf.FuncProto{
			Return: voidT,
			Params: []btf.FuncParam{
				{Name: "p", Type: &btf.Pointer{Target: taskStruct}},
			},
		},
	}

	vfsOpen := &btf.Func{
		Name: "vfs_open",
		Type: &btf.FuncProto{
			Return: i32,
			Params: []btf.FuncParam{
				{Name: "path", Type: &btf.Pointer{Target: pathStruct}},
				{Name: "file", Type: &btf.Pointer{Target: fileStruct}},
			},
		},
	}
	doSysOpenat2 := &btf.Func{
		Name: "do_sys_openat2",
		Type: &btf.FuncProto{
			Return: i64,
			Params: []btf.FuncParam{
				{Name: "dfd", Type: i32},
				{Name: "filename", Type: &btf.Pointer{Target: u8}},
				{Name: "how", Type: &btf.Pointer{Target: voidT}},
			},
		},
	}
	lsmBprmCheck := &btf.Func{
		Name: "bpf_lsm_bprm_check_security",
		Type: &btf.FuncProto{
			Return: i32,
			Params: []btf.FuncParam{
				{Name: "bprm", Type: &btf.Pointer{Target: bprmStruct}},
			},
		},
	}
	lsmMmapAddr := &btf.Func{
		Name: "bpf_lsm_mmap_addr",
		Type: &btf.FuncProto{
			Return: i32,
			Params: []btf.FuncParam{
				{Name: "addr", Type: u64},
			},
		},
	}
	secSocketCreate := &btf.Func{
		Name: "security_socket_create",
		Type: &btf.FuncProto{
			Return: i32,
			Params: []btf.FuncParam{
				{Name: "family", Type: i32},
				{Name: "type", Type: i32},
				{Name: "protocol", Type: i32},
				{Name: "kern", Type: i32},
			},
		},
	}
	evalPayload := &btf.Func{
		Name:    "EvaluatePayload",
		Linkage: btf.GlobalFunc,
		Type: &btf.FuncProto{
			Return: i32,
			Params: []btf.FuncParam{
				{Name: "protoAndFlags", Type: u32},
				{Name: "dstPort", Type: u32},
				{Name: "sig", Type: u32},
			},
		},
	}

	schedExtOps := &btf.Struct{
		Name: "sched_ext_ops",
		Size: 64,
		Members: []btf.Member{
			{
				Name:   "init",
				Offset: 0,
				Type:   &btf.Pointer{Target: &btf.FuncProto{Return: i32}},
			},
			{
				Name:   "enable",
				Offset: 8 * 8,
				Type: &btf.Pointer{Target: &btf.FuncProto{
					Return: voidT,
					Params: []btf.FuncParam{
						{Name: "p", Type: &btf.Pointer{Target: taskStruct}},
					},
				}},
			},
			{
				Name:   "running",
				Offset: 16 * 8,
				Type: &btf.Pointer{Target: &btf.FuncProto{
					Return: voidT,
					Params: []btf.FuncParam{
						{Name: "p", Type: &btf.Pointer{Target: taskStruct}},
					},
				}},
			},
			{
				Name:   "stopping",
				Offset: 24 * 8,
				Type: &btf.Pointer{Target: &btf.FuncProto{
					Return: voidT,
					Params: []btf.FuncParam{
						{Name: "p", Type: &btf.Pointer{Target: taskStruct}},
						{Name: "runnable", Type: boolT},
					},
				}},
			},
			{
				Name:   "exit",
				Offset: 32 * 8,
				Type: &btf.Pointer{Target: &btf.FuncProto{
					Return: voidT,
					Params: []btf.FuncParam{
						{Name: "ei", Type: &btf.Pointer{Target: scxExitInfo}},
					},
				}},
			},
		},
	}

	allTypes := []btf.Type{
		perfEventData,
		userPtRegs,
		skBuffStruct,
		nfCtxStruct,
		qstrStruct,
		inodeStruct,
		dentryStruct,
		pathStruct,
		fileStruct,
		bprmStruct,
		taskStruct,
		scxExitInfo,
		dynptrStruct,
		iterTaskStruct,
		wqStruct,
		wqInit,
		wqSetCallback,
		wqStart,
		dynptrFromFile,
		dynptrFileDiscard,
		taskAcquire,
		taskRelease,
		vfsOpen,
		doSysOpenat2,
		lsmBprmCheck,
		lsmMmapAddr,
		secSocketCreate,
		evalPayload,
		schedExtOps,
	}

	builder, err := btf.NewBuilder(allTypes, nil)
	if err != nil {
		tb.Fatalf("btf.NewBuilder: %v", err)
	}
	raw, err := builder.Marshal(nil, nil)
	if err != nil {
		tb.Fatalf("btf.Builder.Marshal: %v", err)
	}
	if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
		tb.Fatalf("mkdir %s: %v", filepath.Dir(path), err)
	}
	if err := os.WriteFile(path, raw, 0o600); err != nil {
		tb.Fatalf("write %s: %v", path, err)
	}
}

func findSweetRepoRoot(tb testing.TB) string {
	tb.Helper()
	root, err := filepath.Abs(filepath.Join("..", ".."))
	if err != nil {
		tb.Fatalf("resolve repo root: %v", err)
	}
	if _, err := os.Stat(filepath.Join(root, "go.mod")); err != nil {
		tb.Fatalf("repo root %s missing go.mod: %v", root, err)
	}
	return root
}

func resolveSweetCacheDir(tb testing.TB) string {
	tb.Helper()
	if dir := strings.TrimSpace(os.Getenv("RURAQ_SWEET_CACHE")); dir != "" {
		return dir
	}
	if base, err := os.UserCacheDir(); err == nil && base != "" {
		return filepath.Join(base, "ruraq-sweet")
	}
	home, err := os.UserHomeDir()
	if err != nil || home == "" {
		tb.Fatalf("resolve sweet cache dir: %v", err)
	}
	return filepath.Join(home, ".cache", "ruraq-sweet")
}

func linkSweetRuraqBinary(tb testing.TB, selfTestBin, outPath string) {
	tb.Helper()
	if err := os.Symlink(selfTestBin, outPath); err == nil {
		return
	}
	if err := os.Link(selfTestBin, outPath); err == nil {
		return
	}
	if err := copySweetFile(selfTestBin, outPath, 0o755); err != nil {
		tb.Fatalf("link ruraq self-exec binary %s: %v", outPath, err)
	}
}

func copySweetSelfRepo(tb testing.TB, repoRoot, dstDir string) {
	tb.Helper()
	if err := os.MkdirAll(dstDir, 0o755); err != nil {
		tb.Fatalf("mkdir %s: %v", dstDir, err)
	}

	cmd := exec.Command("git", "-C", repoRoot, "ls-files", "-z")
	out, err := cmd.Output()
	if err == nil && len(out) > 0 {
		for _, entry := range bytes.Split(out, []byte{0}) {
			if len(entry) == 0 {
				continue
			}
			rel := string(entry)
			src := filepath.Join(repoRoot, filepath.FromSlash(rel))
			info, statErr := os.Lstat(src)
			if statErr != nil || info.IsDir() {
				continue
			}
			dst := filepath.Join(dstDir, filepath.FromSlash(rel))
			if err := copySweetEntry(src, dst, info); err != nil {
				tb.Fatalf("copy tracked file %s: %v", rel, err)
			}
		}
		return
	}

	excludedDirs := map[string]bool{
		".git":       true,
		".build":     true,
		".artifacts": true,
		"_artifacts": true,
		"dist":       true,
		"public":     true,
	}
	err = filepath.WalkDir(repoRoot, func(src string, d fs.DirEntry, walkErr error) error {
		if walkErr != nil {
			return walkErr
		}
		rel, relErr := filepath.Rel(repoRoot, src)
		if relErr != nil {
			return relErr
		}
		if rel == "." {
			return nil
		}
		slashRel := filepath.ToSlash(rel)
		if d.IsDir() {
			if excludedDirs[d.Name()] || slashRel == "www/public" {
				return filepath.SkipDir
			}
			return nil
		}
		if strings.HasPrefix(slashRel, "examples/") && (d.Name() == generatedGoFileName || strings.HasSuffix(d.Name(), ".bpf.o")) {
			return nil
		}
		info, infoErr := d.Info()
		if infoErr != nil {
			return infoErr
		}
		return copySweetEntry(src, filepath.Join(dstDir, rel), info)
	})
	if err != nil {
		tb.Fatalf("walk repo %s: %v", repoRoot, err)
	}
}

func copySweetEntry(src, dst string, info os.FileInfo) error {
	if err := os.MkdirAll(filepath.Dir(dst), 0o755); err != nil {
		return err
	}
	if info.Mode()&os.ModeSymlink != 0 {
		target, err := os.Readlink(src)
		if err != nil {
			return err
		}
		return os.Symlink(target, dst)
	}
	return copySweetFile(src, dst, info.Mode().Perm())
}

func copySweetFile(src, dst string, perm os.FileMode) error {
	if err := os.MkdirAll(filepath.Dir(dst), 0o755); err != nil {
		return err
	}
	in, err := os.Open(src)
	if err != nil {
		return err
	}
	defer func() { _ = in.Close() }()

	out, err := os.OpenFile(dst, os.O_CREATE|os.O_TRUNC|os.O_WRONLY, perm)
	if err != nil {
		return err
	}
	if _, err := io.Copy(out, in); err != nil {
		_ = out.Close()
		return err
	}
	return out.Close()
}

func copyTreeHardlink(tb testing.TB, srcDir, dstDir string) {
	tb.Helper()
	err := filepath.WalkDir(srcDir, func(src string, d fs.DirEntry, walkErr error) error {
		if walkErr != nil {
			return walkErr
		}
		rel, relErr := filepath.Rel(srcDir, src)
		if relErr != nil {
			return relErr
		}
		if rel == "." {
			return os.MkdirAll(dstDir, 0o755)
		}
		name := d.Name()
		if d.IsDir() {
			if name == ".git" {
				return filepath.SkipDir
			}
			return os.MkdirAll(filepath.Join(dstDir, rel), 0o755)
		}
		if name == ".sweet-ready" {
			return nil
		}
		dst := filepath.Join(dstDir, rel)
		info, infoErr := d.Info()
		if infoErr != nil {
			return infoErr
		}
		if info.Mode()&os.ModeSymlink != 0 {
			target, err := os.Readlink(src)
			if err != nil {
				return err
			}
			return os.Symlink(target, dst)
		}
		if err := os.Link(src, dst); err != nil {
			return copySweetFile(src, dst, info.Mode().Perm())
		}
		return nil
	})
	if err != nil {
		tb.Fatalf("copyTreeHardlink %s -> %s: %v", srcDir, dstDir, err)
	}
}

func hashSweetRuraqSources(tb testing.TB, repoRoot string) string {
	tb.Helper()
	h := sha256.New()
	var paths []string
	for _, base := range []string{"go.mod", "go.sum"} {
		p := filepath.Join(repoRoot, base)
		if sweetFileExists(p) {
			paths = append(paths, p)
		}
	}
	rootGo, err := filepath.Glob(filepath.Join(repoRoot, "*.go"))
	if err != nil {
		tb.Fatalf("glob root go files: %v", err)
	}
	paths = append(paths, rootGo...)
	for _, verb := range sweetSeedExamples {
		paths = append(paths, filepath.Join(repoRoot, "examples", verb, verb+".go"))
	}
	sort.Strings(paths)
	for _, p := range paths {
		rel, _ := filepath.Rel(repoRoot, p)
		sum, err := hashFileSHA256(p)
		if err != nil {
			tb.Fatalf("hash %s: %v", p, err)
		}
		_, _ = io.WriteString(h, filepath.ToSlash(rel))
		_, _ = h.Write([]byte{0})
		_, _ = io.WriteString(h, sum)
		_, _ = h.Write([]byte{0})
	}
	return hex.EncodeToString(h.Sum(nil))
}

func readGoModulePath(tb testing.TB, goModPath string) string {
	tb.Helper()
	raw, err := os.ReadFile(goModPath)
	if err != nil {
		tb.Fatalf("read %s: %v", goModPath, err)
	}
	for _, line := range strings.Split(string(raw), "\n") {
		line = strings.TrimSpace(line)
		if rest, ok := strings.CutPrefix(line, "module "); ok {
			fields := strings.Fields(rest)
			if len(fields) > 0 {
				return strings.Trim(fields[0], `"`)
			}
		}
	}
	tb.Fatalf("no module directive found in %s", goModPath)
	return ""
}

func rewriteExamplePackage(tb testing.TB, srcPath, pkgName string) []byte {
	tb.Helper()
	fset := token.NewFileSet()
	file, err := parser.ParseFile(fset, srcPath, nil, parser.ParseComments)
	if err != nil {
		tb.Fatalf("parse %s: %v", srcPath, err)
	}
	file.Name.Name = pkgName

	filtered := file.Comments[:0]
	for _, group := range file.Comments {
		kept := group.List[:0]
		for _, comment := range group.List {
			if strings.HasPrefix(strings.TrimSpace(comment.Text), "//go:generate") {
				continue
			}
			kept = append(kept, comment)
		}
		if len(kept) > 0 {
			group.List = kept
			filtered = append(filtered, group)
		}
	}
	file.Comments = filtered

	var buf bytes.Buffer
	if err := format.Node(&buf, fset, file); err != nil {
		tb.Fatalf("format %s: %v", srcPath, err)
	}
	return buf.Bytes()
}

func prepareExternalSweetSource(tb testing.TB, repoRoot string, target sweetTarget) string {
	tb.Helper()
	cacheDir := resolveSweetCacheDir(tb)
	srcDir := filepath.Join(cacheDir, "src", target.name+"-"+target.tag)
	if err := os.MkdirAll(filepath.Dir(srcDir), 0o755); err != nil {
		tb.Fatalf("mkdir %s: %v", filepath.Dir(srcDir), err)
	}

	if !sweetFileExists(filepath.Join(srcDir, ".git")) {
		tmpDir := srcDir + ".tmp"
		_ = os.RemoveAll(tmpDir)
		cmd := exec.Command("git", "clone", "--depth=1", "--branch", target.tag, target.repoURL, tmpDir)
		if out, err := cmd.CombinedOutput(); err != nil {
			_ = os.RemoveAll(tmpDir)
			tb.Fatalf("git clone %s (%s): %v\n%s", target.repoURL, target.tag, err, out)
		}
		headCmd := exec.Command("git", "-C", tmpDir, "rev-parse", "HEAD")
		headOut, err := headCmd.Output()
		if err != nil {
			_ = os.RemoveAll(tmpDir)
			tb.Fatalf("git rev-parse HEAD in %s: %v", tmpDir, err)
		}
		if got := strings.TrimSpace(string(headOut)); got != target.commit {
			_ = os.RemoveAll(tmpDir)
			tb.Fatalf("%s@%s HEAD = %q, want %q", target.name, target.tag, got, target.commit)
		}
		if err := os.Rename(tmpDir, srcDir); err != nil {
			_ = os.RemoveAll(tmpDir)
			tb.Fatalf("rename %s -> %s: %v", tmpDir, srcDir, err)
		}
	} else {
		headCmd := exec.Command("git", "-C", srcDir, "rev-parse", "HEAD")
		headOut, err := headCmd.Output()
		if err != nil {
			tb.Fatalf("git rev-parse HEAD in %s: %v", srcDir, err)
		}
		if got := strings.TrimSpace(string(headOut)); got != target.commit {
			tb.Fatalf("cached %s@%s HEAD = %q, want %q", target.name, target.tag, got, target.commit)
		}
	}

	readyPath := filepath.Join(srcDir, ".sweet-ready")
	benchRoot := filepath.Join(srcDir, filepath.FromSlash(target.seedBaseDir), "ruraqbench")
	_ = os.RemoveAll(filepath.Join(benchRoot, "retired"))
	wantHash := hashSweetRuraqSources(tb, repoRoot)
	if gotBytes, err := os.ReadFile(readyPath); err == nil && strings.TrimSpace(string(gotBytes)) == wantHash {
		return srcDir
	}

	for _, verb := range sweetSeedExamples {
		srcFile := filepath.Join(repoRoot, "examples", verb, verb+".go")
		rewritten := rewriteExamplePackage(tb, srcFile, verb)
		dstFile := filepath.Join(benchRoot, verb, verb+".go")
		if err := os.MkdirAll(filepath.Dir(dstFile), 0o755); err != nil {
			tb.Fatalf("mkdir %s: %v", filepath.Dir(dstFile), err)
		}
		if err := os.WriteFile(dstFile, rewritten, 0o600); err != nil {
			tb.Fatalf("write %s: %v", dstFile, err)
		}
	}

	modPath := readGoModulePath(tb, filepath.Join(srcDir, "go.mod"))
	sortedVerbs := append([]string(nil), sweetSeedExamples...)
	sort.Strings(sortedVerbs)
	specs := make([]ast.Spec, 0, len(sortedVerbs)+1)
	specs = append(specs, &ast.ImportSpec{
		Name: ast.NewIdent("_"),
		Path: &ast.BasicLit{Kind: token.STRING, Value: strconv.Quote("github.com/cilium/ebpf/ringbuf")},
	})
	for _, verb := range sortedVerbs {
		impPath := path.Join(modPath, target.seedBaseDir, "ruraqbench", verb)
		specs = append(specs, &ast.ImportSpec{
			Name: ast.NewIdent("_"),
			Path: &ast.BasicLit{Kind: token.STRING, Value: strconv.Quote(impPath)},
		})
	}
	bridgeFile := &ast.File{
		Name: ast.NewIdent(target.bridgePkg),
		Decls: []ast.Decl{
			&ast.GenDecl{Tok: token.IMPORT, Lparen: 1, Specs: specs},
		},
	}
	var bridge bytes.Buffer
	if err := format.Node(&bridge, token.NewFileSet(), bridgeFile); err != nil {
		tb.Fatalf("format ruraq_bridge.go: %v", err)
	}
	bridgePath := filepath.Join(srcDir, filepath.FromSlash(target.seedBaseDir), "ruraq_bridge.go")
	if err := os.WriteFile(bridgePath, bridge.Bytes(), 0o600); err != nil {
		tb.Fatalf("write %s: %v", bridgePath, err)
	}

	runGoSetup := func(args ...string) {
		cmd := exec.Command("go", args...)
		cmd.Dir = srcDir
		if !target.useGoWork {
			cmd.Env = withEnvOverride(os.Environ(), "GOWORK", "off")
		}
		if out, err := cmd.CombinedOutput(); err != nil {
			tb.Fatalf("go %v in %s: %v\n%s", args, srcDir, err, out)
		}
	}

	runGoSetup("mod", "edit", "-require=ruraq.dev@v0.0.0", "-replace=ruraq.dev="+repoRoot)
	if target.useGoWork {
		runGoSetup("work", "edit", "-use="+repoRoot)
		runGoSetup("work", "sync")
		runGoSetup("work", "vendor")
	} else {
		runGoSetup("mod", "tidy")
		runGoSetup("mod", "vendor")
	}

	if err := os.WriteFile(readyPath, []byte(wantHash+"\n"), 0o600); err != nil {
		tb.Fatalf("write %s: %v", readyPath, err)
	}
	return srcDir
}

func prepareSweetWorkspace(tb testing.TB, repoRoot string, target sweetTarget, cachedSrc, dstDir string) {
	tb.Helper()
	if target.short {
		copySweetSelfRepo(tb, repoRoot, dstDir)
		return
	}
	copyTreeHardlink(tb, cachedSrc, dstDir)
}

func sweetTargetEnv(target sweetTarget, gocache, ruraqCache string, enableGCTrace bool) []string {
	env := os.Environ()
	if !target.useGoWork {
		env = withEnvOverride(env, "GOWORK", "off")
	} else {
		env = withoutEnv(env, "GOWORK")
	}
	if gocache != "" {
		env = withEnvOverride(env, "GOCACHE", gocache)
	}
	if ruraqCache != "" {
		env = withEnvOverride(env, "RURAQ_CACHE", ruraqCache)
	}
	if enableGCTrace {
		env = withGODEBUG(env, "gctrace=1")
	}
	return env
}

func withEnvOverride(base []string, key, val string) []string {
	prefix := key + "="
	out := make([]string, 0, len(base)+1)
	replaced := false
	for _, entry := range base {
		if strings.HasPrefix(entry, prefix) {
			if !replaced {
				out = append(out, prefix+val)
				replaced = true
			}
			continue
		}
		out = append(out, entry)
	}
	if !replaced {
		out = append(out, prefix+val)
	}
	return out
}

func withoutEnv(base []string, key string) []string {
	prefix := key + "="
	out := make([]string, 0, len(base))
	for _, entry := range base {
		if strings.HasPrefix(entry, prefix) {
			continue
		}
		out = append(out, entry)
	}
	return out
}

func withGODEBUG(base []string, item string) []string {
	const prefix = "GODEBUG="
	out := make([]string, 0, len(base)+1)
	found := false
	for _, entry := range base {
		if val, ok := strings.CutPrefix(entry, prefix); ok {
			if !found {
				found = true
				switch {
				case val == "":
					out = append(out, prefix+item)
				case strings.Contains(val, item):
					out = append(out, entry)
				default:
					out = append(out, prefix+val+","+item)
				}
			}
			continue
		}
		out = append(out, entry)
	}
	if !found {
		out = append(out, prefix+item)
	}
	return out
}

func quoteToolexecField(s string) string {
	if strings.ContainsAny(s, " \t\n'\"\\") {
		return strconv.Quote(s)
	}
	return s
}

func prewarmSweetGoCache(tb testing.TB, workDir string, target sweetTarget, gocache string) {
	tb.Helper()
	cmd := exec.Command("go", "build", "runtime", "std")
	cmd.Dir = workDir
	cmd.Env = sweetTargetEnv(target, gocache, "", false)
	if out, err := cmd.CombinedOutput(); err != nil {
		tb.Fatalf("pre-warm stdlib GOCACHE in %s: %v\n%s", workDir, err, out)
	}
}

type sweetCmdSpec struct {
	dir        string
	name       string
	args       []string
	env        []string
	perfOutput string
}

type sweetCmdResult struct {
	wallNs     int64
	userNs     int64
	sysNs      int64
	peakRSSKiB int64
	avgRSSKiB  float64
	gcCycles   int64
	gcCPUNs    float64
}

func runSweetCommand(tb testing.TB, spec sweetCmdSpec) sweetCmdResult {
	tb.Helper()
	execName := spec.name
	execArgs := spec.args
	if spec.perfOutput != "" {
		execName = "perf"
		execArgs = slices.Concat([]string{"record", "-o", spec.perfOutput, "-g", "--", spec.name}, spec.args)
	}

	cmd := exec.Command(execName, execArgs...)
	cmd.Dir = spec.dir
	if len(spec.env) > 0 {
		cmd.Env = spec.env
	}
	var stdoutBuf, stderrBuf bytes.Buffer
	cmd.Stdout = &stdoutBuf
	cmd.Stderr = &stderrBuf

	start := time.Now()
	if err := cmd.Start(); err != nil {
		tb.Fatalf("start %s %v: %v", execName, execArgs, err)
	}

	rootPID := cmd.Process.Pid
	done := make(chan struct{})
	var (
		peakSampleKiB int64
		sumSampleKiB  int64
		sampleCount   int64
		wg            sync.WaitGroup
	)
	wg.Add(1)
	go func() {
		defer wg.Done()
		record := func() {
			if rss := sampleProcessTreeRSSKiB(rootPID); rss > 0 {
				if rss > peakSampleKiB {
					peakSampleKiB = rss
				}
				sumSampleKiB += rss
				sampleCount++
			}
		}
		record()
		ticker := time.NewTicker(10 * time.Millisecond)
		defer ticker.Stop()
		for {
			select {
			case <-done:
				return
			case <-ticker.C:
				record()
			}
		}
	}()

	waitErr := cmd.Wait()
	wallNs := time.Since(start).Nanoseconds()
	close(done)
	wg.Wait()

	if waitErr != nil {
		tb.Fatalf("%s %v failed: %v\nstdout:\n%s\nstderr:\n%s",
			execName, execArgs, waitErr, stdoutBuf.String(), stderrBuf.String())
	}

	var userNs, sysNs, maxRSSKiB int64
	if cmd.ProcessState != nil {
		userNs = cmd.ProcessState.UserTime().Nanoseconds()
		sysNs = cmd.ProcessState.SystemTime().Nanoseconds()
		if ru, ok := cmd.ProcessState.SysUsage().(*syscall.Rusage); ok && ru != nil {
			maxRSSKiB = ru.Maxrss
		}
	}
	peakRSSKiB := max(peakSampleKiB, maxRSSKiB)
	var avgRSSKiB float64
	if sampleCount > 0 {
		avgRSSKiB = float64(sumSampleKiB) / float64(sampleCount)
	} else {
		avgRSSKiB = float64(peakRSSKiB)
	}
	gcCycles, gcCPUNs := parseGCTrace(stderrBuf.String())

	return sweetCmdResult{
		wallNs:     wallNs,
		userNs:     userNs,
		sysNs:      sysNs,
		peakRSSKiB: peakRSSKiB,
		avgRSSKiB:  avgRSSKiB,
		gcCycles:   gcCycles,
		gcCPUNs:    gcCPUNs,
	}
}

func sampleProcessTreeRSSKiB(rootPID int) int64 {
	entries, err := os.ReadDir("/proc")
	if err != nil {
		return 0
	}
	children := make(map[int][]int, len(entries))
	exists := make(map[int]bool, len(entries))
	for _, entry := range entries {
		if !entry.IsDir() {
			continue
		}
		pid, err := strconv.Atoi(entry.Name())
		if err != nil {
			continue
		}
		raw, err := os.ReadFile(filepath.Join("/proc", entry.Name(), "stat"))
		if err != nil {
			continue
		}
		statStr := string(raw)
		rparen := strings.LastIndexByte(statStr, ')')
		if rparen < 0 || rparen+2 >= len(statStr) {
			continue
		}
		fields := strings.Fields(statStr[rparen+2:])
		if len(fields) < 2 {
			continue
		}
		ppid, err := strconv.Atoi(fields[1])
		if err != nil {
			continue
		}
		exists[pid] = true
		children[ppid] = append(children[ppid], pid)
	}
	if !exists[rootPID] {
		return 0
	}

	var totalKiB int64
	queue := []int{rootPID}
	seen := map[int]bool{rootPID: true}
	for len(queue) > 0 {
		pid := queue[0]
		queue = queue[1:]
		totalKiB += readProcVMRSSKiB(pid)
		for _, child := range children[pid] {
			if !seen[child] {
				seen[child] = true
				queue = append(queue, child)
			}
		}
	}
	return totalKiB
}

func readProcVMRSSKiB(pid int) int64 {
	raw, err := os.ReadFile(filepath.Join("/proc", strconv.Itoa(pid), "status"))
	if err != nil {
		return 0
	}
	for _, line := range strings.Split(string(raw), "\n") {
		if rest, ok := strings.CutPrefix(line, "VmRSS:"); ok {
			fields := strings.Fields(rest)
			if len(fields) == 0 {
				return 0
			}
			v, err := strconv.ParseInt(fields[0], 10, 64)
			if err != nil {
				return 0
			}
			return v
		}
	}
	return 0
}

func parseGCTrace(stderr string) (cycles int64, cpuNs float64) {
	for _, line := range strings.Split(stderr, "\n") {
		ns, ok := parseGCTraceLine(line)
		if ok {
			cycles++
			cpuNs += ns
		}
	}
	return cycles, cpuNs
}

func parseGCTraceLine(line string) (cpuNs float64, ok bool) {
	line = strings.TrimSpace(line)
	if !strings.HasPrefix(line, "gc ") {
		return 0, false
	}
	_, afterClock, found := strings.Cut(line, " ms clock, ")
	if !found {
		return 0, false
	}
	cpuPart, _, found := strings.Cut(afterClock, " ms cpu")
	if !found {
		return 0, false
	}
	var totalMs float64
	for _, field := range strings.FieldsFunc(cpuPart, func(r rune) bool {
		return r == '+' || r == '/' || r == ' ' || r == '\t'
	}) {
		v, err := strconv.ParseFloat(field, 64)
		if err != nil {
			continue
		}
		totalMs += v
	}
	return totalMs * 1e6, true
}

func isGCTraceNoise(line string) bool {
	trimmed := strings.TrimSpace(line)
	if _, ok := parseGCTraceLine(trimmed); ok {
		return true
	}
	if trimmed == "GC forced" {
		return true
	}
	return strings.HasPrefix(trimmed, "scvg") && strings.Contains(trimmed, "inuse")
}

type sweetVetStats struct {
	ruraqUserNs   int64
	compileUserNs int64
	ruraqProcs    int64
	ruraqGCCycles int64
	maxRSSKiB     int64
}

func parseSweetVetStats(statsPath string) (sweetVetStats, error) {
	raw, err := os.ReadFile(statsPath)
	if err != nil {
		return sweetVetStats{}, err
	}
	var agg sweetVetStats
	for _, line := range strings.Split(string(raw), "\n") {
		fields := strings.Fields(line)
		if len(fields) != 6 {
			continue
		}
		bin := fields[0]
		userNs, err1 := strconv.ParseInt(fields[2], 10, 64)
		rssKiB, err2 := strconv.ParseInt(fields[4], 10, 64)
		gcCycles, err3 := strconv.ParseInt(fields[5], 10, 64)
		if err1 != nil || err2 != nil || err3 != nil {
			continue
		}
		if rssKiB > agg.maxRSSKiB {
			agg.maxRSSKiB = rssKiB
		}
		switch bin {
		case "ruraq":
			agg.ruraqUserNs += userNs
			agg.ruraqProcs++
			agg.ruraqGCCycles += gcCycles
		case "compile":
			agg.compileUserNs += userNs
		}
	}
	return agg, nil
}

type sweetMetricAgg struct {
	userNs       int64
	sysNs        int64
	peakRSSKiB   int64
	avgRSSSumKiB float64
	gcCycles     int64
	gcCPUNs      float64
}

func (a *sweetMetricAgg) add(r sweetCmdResult) {
	a.userNs += r.userNs
	a.sysNs += r.sysNs
	if r.peakRSSKiB > a.peakRSSKiB {
		a.peakRSSKiB = r.peakRSSKiB
	}
	a.avgRSSSumKiB += r.avgRSSKiB
	a.gcCycles += r.gcCycles
	a.gcCPUNs += r.gcCPUNs
}

func reportSweetMetrics(b *testing.B, agg sweetMetricAgg, n int) {
	b.Helper()
	if n <= 0 {
		return
	}
	nf := float64(n)
	b.ReportMetric(float64(agg.userNs)/nf/1e9, "user-sec/op")
	b.ReportMetric(float64(agg.sysNs)/nf/1e9, "sys-sec/op")
	b.ReportMetric(float64(agg.peakRSSKiB)/1024.0, "peak-rss-MiB")
	b.ReportMetric((agg.avgRSSSumKiB/nf)/1024.0, "avg-rss-MiB")
	b.ReportMetric(float64(agg.gcCycles)/nf, "gc-cycles/op")
	var gcCPUPct float64
	if totalCPU := float64(agg.userNs + agg.sysNs); totalCPU > 0 {
		gcCPUPct = (agg.gcCPUNs / totalCPU) * 100.0
	}
	b.ReportMetric(gcCPUPct, "gc-cpu-pct")
}

type sweetDiagCapture struct {
	cpuTmp   string
	memTmp   string
	traceTmp string
}

func prepareSweetDirectDiag(tb testing.TB, diagDir string, enabled bool) ([]string, sweetDiagCapture) {
	tb.Helper()
	if !enabled {
		return nil, sweetDiagCapture{}
	}
	cpuTmp, err := createSweetTempPath(diagDir, "ruraq-cpu-*.pprof")
	if err != nil {
		tb.Fatalf("create cpu profile temp: %v", err)
	}
	memTmp, err := createSweetTempPath(diagDir, "ruraq-mem-*.pprof")
	if err != nil {
		tb.Fatalf("create mem profile temp: %v", err)
	}
	traceTmp, err := createSweetTempPath(diagDir, "ruraq-trace-*.out")
	if err != nil {
		tb.Fatalf("create trace profile temp: %v", err)
	}
	flags := []string{
		"-cpuprofile=" + cpuTmp,
		"-memprofile=" + memTmp,
		"-traceprofile=" + traceTmp,
	}
	return flags, sweetDiagCapture{cpuTmp: cpuTmp, memTmp: memTmp, traceTmp: traceTmp}
}

func (c sweetDiagCapture) commit() {
	commitSweetFragment(c.cpuTmp, ".pprof", ".committed.pprof")
	commitSweetFragment(c.memTmp, ".pprof", ".committed.pprof")
	commitSweetFragment(c.traceTmp, ".out", ".committed.out")
}

func writeSweetToolexecMarkers(tb testing.TB, diagDir string) {
	tb.Helper()
	for _, name := range []string{"enable.cpu", "enable.mem", "enable.trace"} {
		if err := os.WriteFile(filepath.Join(diagDir, name), nil, 0o600); err != nil {
			tb.Fatalf("write marker %s: %v", name, err)
		}
	}
}

func mergeSweetProfiles(tb testing.TB, diagDirs []string, profileDir string) {
	tb.Helper()
	if profileDir == "" {
		return
	}
	if err := os.MkdirAll(profileDir, 0o755); err != nil {
		tb.Fatalf("mkdir profile dir %s: %v", profileDir, err)
	}

	var (
		cpuFrags   []string
		memFrags   []string
		traceFrags []string
	)
	for _, dir := range diagDirs {
		entries, err := os.ReadDir(dir)
		if err != nil {
			continue
		}
		for _, entry := range entries {
			if entry.IsDir() {
				continue
			}
			name := entry.Name()
			full := filepath.Join(dir, name)
			info, err := entry.Info()
			if err != nil || info.Size() == 0 {
				continue
			}
			switch {
			case strings.HasPrefix(name, "ruraq-cpu-") && strings.HasSuffix(name, ".committed.pprof"):
				cpuFrags = append(cpuFrags, full)
			case strings.HasPrefix(name, "ruraq-mem-") && strings.HasSuffix(name, ".committed.pprof"):
				memFrags = append(memFrags, full)
			case strings.HasPrefix(name, "ruraq-trace-") && strings.HasSuffix(name, ".committed.out"):
				traceFrags = append(traceFrags, full)
			}
		}
	}

	sort.Strings(cpuFrags)
	sort.Strings(memFrags)
	sort.Strings(traceFrags)

	mergePprofFragments(tb, cpuFrags, filepath.Join(profileDir, "cpu.pprof"))
	mergePprofFragments(tb, memFrags, filepath.Join(profileDir, "mem.pprof"))

	if len(traceFrags) > 0 {
		var (
			bestPath string
			bestSize int64 = -1
		)
		for _, p := range traceFrags {
			if info, err := os.Stat(p); err == nil && info.Size() > bestSize {
				bestSize = info.Size()
				bestPath = p
			}
		}
		if bestPath != "" {
			dst := filepath.Join(profileDir, "trace.out")
			tmp := dst + ".tmp"
			if err := copySweetFile(bestPath, tmp, 0o600); err != nil {
				tb.Fatalf("copy trace fragment: %v", err)
			}
			if err := os.Rename(tmp, dst); err != nil {
				_ = os.Remove(tmp)
				tb.Fatalf("commit trace.out: %v", err)
			}
		}
	}
}

func mergePprofFragments(tb testing.TB, frags []string, outPath string) {
	tb.Helper()
	if len(frags) == 0 {
		return
	}
	if len(frags) == 1 {
		tmp := outPath + ".tmp"
		if err := copySweetFile(frags[0], tmp, 0o600); err != nil {
			tb.Fatalf("copy single pprof fragment to %s: %v", outPath, err)
		}
		if err := os.Rename(tmp, outPath); err != nil {
			_ = os.Remove(tmp)
			tb.Fatalf("commit %s: %v", outPath, err)
		}
		return
	}

	const maxBatch = 128
	tmpDir, err := os.MkdirTemp("", "ruraq-sweet-pprof-*")
	if err != nil {
		tb.Fatalf("create pprof merge temp dir: %v", err)
	}
	defer func() { _ = os.RemoveAll(tmpDir) }()

	current := append([]string(nil), frags...)
	round := 0
	for len(current) > 1 {
		var next []string
		for start := 0; start < len(current); start += maxBatch {
			end := min(start+maxBatch, len(current))
			batch := current[start:end]
			if len(batch) == 1 && len(next) > 0 {
				next = append(next, batch[0])
				continue
			}
			var batchOut string
			if len(current) <= maxBatch {
				batchOut = outPath + ".tmp"
			} else {
				batchOut = filepath.Join(tmpDir, fmt.Sprintf("round-%d-batch-%d.pprof", round, start))
			}
			args := slices.Concat([]string{"tool", "pprof", "-proto", "-output=" + batchOut}, batch)
			cmd := exec.Command("go", args...)
			if out, err := cmd.CombinedOutput(); err != nil {
				tb.Fatalf("go tool pprof -proto (%d fragments): %v\n%s", len(batch), err, out)
			}
			next = append(next, batchOut)
		}
		current = next
		round++
	}
	if err := os.Rename(current[0], outPath); err != nil {
		_ = os.Remove(current[0])
		tb.Fatalf("commit merged profile %s: %v", outPath, err)
	}
}

func BenchmarkSweet(b *testing.B) {
	repoRoot := findSweetRepoRoot(b)
	selfTestBin, err := os.Executable()
	if err != nil {
		b.Fatalf("os.Executable: %v", err)
	}
	binDir := b.TempDir()
	ruraqBin := filepath.Join(binDir, "ruraq")
	linkSweetRuraqBinary(b, selfTestBin, ruraqBin)

	btfPath := filepath.Join(binDir, "vmlinux.btf")
	writeSweetKernelBTF(b, btfPath)

	profileDir := strings.TrimSpace(os.Getenv("RURAQ_SWEET_PROFILE_DIR"))
	perfEnabled := os.Getenv("RURAQ_SWEET_PERF") == "1"
	sweetFull := os.Getenv("RURAQ_SWEET") == "1"
	vetPatternOverride := strings.Fields(os.Getenv("RURAQ_SWEET_VET_PATTERN"))

	var perfOutput string
	if perfEnabled {
		perfDir := profileDir
		if perfDir == "" {
			perfDir = repoRoot
		}
		perfOutput = filepath.Join(perfDir, "perf.data")
	}

	diagRoot := b.TempDir()
	var (
		diagMu   sync.Mutex
		diagDirs []string
	)
	addDiagDir := func(dir string) {
		diagMu.Lock()
		diagDirs = append(diagDirs, dir)
		diagMu.Unlock()
	}
	b.Cleanup(func() {
		if profileDir == "" {
			return
		}
		diagMu.Lock()
		dirs := append([]string(nil), diagDirs...)
		diagMu.Unlock()
		mergeSweetProfiles(b, dirs, profileDir)
	})

	for _, target := range sweetTargets {
		if !target.short && !sweetFull {
			continue
		}
		var cachedSrc string
		if !target.short {
			cachedSrc = prepareExternalSweetSource(b, repoRoot, target)
		}
		vetPatterns := target.vetPatterns
		if !target.short && len(vetPatternOverride) > 0 {
			vetPatterns = vetPatternOverride
		}

		b.Run(target.name, func(b *testing.B) {
			b.Run("BuildCold", func(b *testing.B) {
				subDiagDir, err := os.MkdirTemp(diagRoot, target.name+"-cold-*")
				if err != nil {
					b.Fatalf("mkdir diag dir: %v", err)
				}
				addDiagDir(subDiagDir)

				var agg sweetMetricAgg
				b.ResetTimer()
				for i := 0; i < b.N; i++ {
					b.StopTimer()
					iterDir, err := os.MkdirTemp("", "ruraq-sweet-cold-*")
					if err != nil {
						b.Fatalf("mkdir iter dir: %v", err)
					}
					workDir := filepath.Join(iterDir, "work")
					gocache := filepath.Join(iterDir, "gocache")
					ruraqCache := filepath.Join(iterDir, "ruraqcache")
					prepareSweetWorkspace(b, repoRoot, target, cachedSrc, workDir)
					prewarmSweetGoCache(b, workDir, target, gocache)

					diagFlags, diagCap := prepareSweetDirectDiag(b, subDiagDir, profileDir != "")
					args := slices.Concat(diagFlags, []string{"build", "-kernel-btf", btfPath}, target.buildPatterns)
					env := sweetTargetEnv(target, gocache, ruraqCache, true)

					b.StartTimer()
					res := runSweetCommand(b, sweetCmdSpec{
						dir:        workDir,
						name:       ruraqBin,
						args:       args,
						env:        env,
						perfOutput: perfOutput,
					})
					b.StopTimer()

					diagCap.commit()
					agg.add(res)
					_ = os.RemoveAll(iterDir)
				}
				reportSweetMetrics(b, agg, b.N)
			})

			b.Run("BuildWarmCheck", func(b *testing.B) {
				subDiagDir, err := os.MkdirTemp(diagRoot, target.name+"-warm-*")
				if err != nil {
					b.Fatalf("mkdir diag dir: %v", err)
				}
				addDiagDir(subDiagDir)

				workBase := b.TempDir()
				workDir := filepath.Join(workBase, "work")
				gocache := filepath.Join(workBase, "gocache")
				ruraqCache := filepath.Join(workBase, "ruraqcache")
				prepareSweetWorkspace(b, repoRoot, target, cachedSrc, workDir)

				warmupArgs := slices.Concat([]string{"build", "-kernel-btf", btfPath}, target.buildPatterns)
				warmupEnv := sweetTargetEnv(target, gocache, ruraqCache, false)
				for range 2 {
					runSweetCommand(b, sweetCmdSpec{
						dir:  workDir,
						name: ruraqBin,
						args: warmupArgs,
						env:  warmupEnv,
					})
				}

				var agg sweetMetricAgg
				b.ResetTimer()
				for i := 0; i < b.N; i++ {
					b.StopTimer()
					diagFlags, diagCap := prepareSweetDirectDiag(b, subDiagDir, profileDir != "")
					args := slices.Concat(diagFlags, []string{"build", "-check", "-kernel-btf", btfPath}, target.buildPatterns)
					env := sweetTargetEnv(target, gocache, ruraqCache, true)

					b.StartTimer()
					res := runSweetCommand(b, sweetCmdSpec{
						dir:        workDir,
						name:       ruraqBin,
						args:       args,
						env:        env,
						perfOutput: perfOutput,
					})
					b.StopTimer()

					diagCap.commit()
					agg.add(res)
				}
				reportSweetMetrics(b, agg, b.N)
			})

			b.Run("Vet", func(b *testing.B) {
				workBase := b.TempDir()
				workDir := filepath.Join(workBase, "work")
				warmupGoCache := filepath.Join(workBase, "warmup-gocache")
				warmupRuraqCache := filepath.Join(workBase, "warmup-ruraqcache")
				prepareSweetWorkspace(b, repoRoot, target, cachedSrc, workDir)

				warmupArgs := slices.Concat([]string{"build", "-kernel-btf", btfPath}, target.buildPatterns)
				warmupEnv := sweetTargetEnv(target, warmupGoCache, warmupRuraqCache, false)
				for range 2 {
					runSweetCommand(b, sweetCmdSpec{
						dir:  workDir,
						name: ruraqBin,
						args: warmupArgs,
						env:  warmupEnv,
					})
				}

				var (
					agg    sweetMetricAgg
					vetAgg sweetVetStats
				)
				b.ResetTimer()
				for i := 0; i < b.N; i++ {
					b.StopTimer()
					iterGoCache, err := os.MkdirTemp("", "ruraq-sweet-vetcache-*")
					if err != nil {
						b.Fatalf("mkdir vet gocache: %v", err)
					}
					prewarmSweetGoCache(b, workDir, target, iterGoCache)

					iterDiagDir, err := os.MkdirTemp(diagRoot, target.name+"-vet-*")
					if err != nil {
						b.Fatalf("mkdir vet diag dir: %v", err)
					}
					addDiagDir(iterDiagDir)
					if profileDir != "" {
						writeSweetToolexecMarkers(b, iterDiagDir)
					}

					toolexecArg := fmt.Sprintf("%s -sweet-toolexec %s",
						quoteToolexecField(selfTestBin),
						quoteToolexecField(iterDiagDir),
					)
					vetArgs := slices.Concat([]string{
						"vet",
						"-toolexec", toolexecArg,
						"-vettool=" + ruraqBin,
					}, vetPatterns)
					env := sweetTargetEnv(target, iterGoCache, "", false)

					b.StartTimer()
					res := runSweetCommand(b, sweetCmdSpec{
						dir:        workDir,
						name:       "go",
						args:       vetArgs,
						env:        env,
						perfOutput: perfOutput,
					})
					b.StopTimer()

					if stats, err := parseSweetVetStats(filepath.Join(iterDiagDir, "stats")); err == nil {
						vetAgg.ruraqUserNs += stats.ruraqUserNs
						vetAgg.compileUserNs += stats.compileUserNs
						vetAgg.ruraqProcs += stats.ruraqProcs
						res.gcCycles += stats.ruraqGCCycles
						if stats.maxRSSKiB > res.peakRSSKiB {
							res.peakRSSKiB = stats.maxRSSKiB
						}
					}
					agg.add(res)
					_ = os.RemoveAll(iterGoCache)
				}
				reportSweetMetrics(b, agg, b.N)
				nf := float64(b.N)
				b.ReportMetric(float64(vetAgg.ruraqUserNs)/nf/1e9, "ruraq-user-sec/op")
				b.ReportMetric(float64(vetAgg.compileUserNs)/nf/1e9, "compile-user-sec/op")
				b.ReportMetric(float64(vetAgg.ruraqProcs)/nf, "ruraq-procs/op")
			})
		})
	}
}

func TestSweetSelfHarness(t *testing.T) {
	repoRoot := findSweetRepoRoot(t)
	selfTestBin, err := os.Executable()
	if err != nil {
		t.Fatalf("os.Executable: %v", err)
	}
	binDir := t.TempDir()
	ruraqBin := filepath.Join(binDir, "ruraq")
	linkSweetRuraqBinary(t, selfTestBin, ruraqBin)

	btfPath := filepath.Join(binDir, "vmlinux.btf")
	writeSweetKernelBTF(t, btfPath)

	target := sweetTargets[0]
	workDir := filepath.Join(t.TempDir(), "work")
	copySweetSelfRepo(t, repoRoot, workDir)

	profileDir := t.TempDir()
	diagRoot := t.TempDir()
	coldDiagDir := filepath.Join(diagRoot, "cold")
	warmDiagDir := filepath.Join(diagRoot, "warm")
	vetDiagDir := filepath.Join(diagRoot, "vet")
	for _, d := range []string{coldDiagDir, warmDiagDir, vetDiagDir} {
		if err := os.MkdirAll(d, 0o755); err != nil {
			t.Fatalf("mkdir %s: %v", d, err)
		}
	}

	const pkgPattern = "./examples/measure"
	ruraqCache := filepath.Join(t.TempDir(), "ruraqcache")

	// BuildCold with diagnostics enabled.
	coldFlags, coldCap := prepareSweetDirectDiag(t, coldDiagDir, true)
	coldArgs := slices.Concat(coldFlags, []string{"build", "-kernel-btf", btfPath, pkgPattern})
	coldRes := runSweetCommand(t, sweetCmdSpec{
		dir:  workDir,
		name: ruraqBin,
		args: coldArgs,
		env:  sweetTargetEnv(target, "", ruraqCache, true),
	})
	coldCap.commit()
	if coldRes.peakRSSKiB <= 0 {
		t.Fatalf("BuildCold peakRSSKiB = %d, want > 0", coldRes.peakRSSKiB)
	}

	// Second build to ensure generated files are converged before -check.
	runSweetCommand(t, sweetCmdSpec{
		dir:  workDir,
		name: ruraqBin,
		args: []string{"build", "-kernel-btf", btfPath, pkgPattern},
		env:  sweetTargetEnv(target, "", ruraqCache, false),
	})

	// BuildWarmCheck with diagnostics enabled.
	warmFlags, warmCap := prepareSweetDirectDiag(t, warmDiagDir, true)
	warmArgs := slices.Concat(warmFlags, []string{"build", "-check", "-kernel-btf", btfPath, pkgPattern})
	runSweetCommand(t, sweetCmdSpec{
		dir:  workDir,
		name: ruraqBin,
		args: warmArgs,
		env:  sweetTargetEnv(target, "", ruraqCache, true),
	})
	warmCap.commit()

	// Vet with -sweet-toolexec and diagnostics enabled.
	writeSweetToolexecMarkers(t, vetDiagDir)
	toolexecArg := fmt.Sprintf("%s -sweet-toolexec %s",
		quoteToolexecField(selfTestBin),
		quoteToolexecField(vetDiagDir),
	)
	runSweetCommand(t, sweetCmdSpec{
		dir:  workDir,
		name: "go",
		args: []string{"vet", "-toolexec", toolexecArg, "-vettool=" + ruraqBin, pkgPattern},
		env:  sweetTargetEnv(target, "", "", false),
	})

	statsPath := filepath.Join(vetDiagDir, "stats")
	vetStats, err := parseSweetVetStats(statsPath)
	if err != nil {
		t.Fatalf("parse vet stats %s: %v", statsPath, err)
	}
	if vetStats.ruraqProcs < 1 {
		t.Fatalf("vet stats ruraqProcs = %d, want >= 1", vetStats.ruraqProcs)
	}

	mergeSweetProfiles(t, []string{coldDiagDir, warmDiagDir, vetDiagDir}, profileDir)

	for _, name := range []string{"cpu.pprof", "mem.pprof", "trace.out"} {
		p := filepath.Join(profileDir, name)
		info, err := os.Stat(p)
		if err != nil {
			t.Fatalf("expected merged profile %s: %v", name, err)
		}
		if info.Size() == 0 {
			t.Fatalf("merged profile %s is empty", name)
		}
	}
}

func TestBuildCacheInvalidationOnToolchainChange(t *testing.T) {
	cacheDir := t.TempDir()
	t.Setenv("RURAQ_CACHE", cacheDir)
	fx := loadBuildCacheFixtures(t)

	dir := buildModule(t, map[string]string{
		"filter.go": fx["basic/filter.go"],
	})

	realEnv, err := queryGoToolchainEnv(dir)
	if err != nil {
		t.Fatalf("query real go toolchain env: %v", err)
	}

	fakeVersion := "go1.27.0-fake1"
	origQuery := queryGoToolchainEnvFunc
	queryGoToolchainEnvFunc = func(string) (goToolchainEnv, error) {
		return goToolchainEnv{GoVersion: fakeVersion, GOROOT: realEnv.GOROOT}, nil
	}
	t.Cleanup(func() { queryGoToolchainEnvFunc = origQuery })

	buildAndDelta := func(label string) (int64, string) {
		t.Helper()
		var stdout, stderr bytes.Buffer
		before := buildCompileCount.Load()
		if err := runInDir(dir, []string{"build", "-v", "."}, &stdout, &stderr); err != nil {
			t.Fatalf("%s: %v\nstderr: %s", label, err, stderr.String())
		}
		return buildCompileCount.Load() - before, stderr.String()
	}

	// Initial build populates cache.
	if d, out := buildAndDelta("initial"); d != 1 || strings.Contains(out, "(cached)") {
		t.Fatalf("initial build compile delta = %d, want 1\nstderr: %s", d, out)
	}
	// Second build with same fake GOVERSION hits cache.
	if d, out := buildAndDelta("same toolchain"); d != 0 || !strings.Contains(out, "(cached)") {
		t.Fatalf("same toolchain compile delta = %d, want 0 (cached)\nstderr: %s", d, out)
	}

	// Changing fake GOVERSION invalidates the cache.
	fakeVersion = "go1.27.0-fake2"
	if d, out := buildAndDelta("changed toolchain"); d != 1 || strings.Contains(out, "(cached)") {
		t.Fatalf("changed toolchain compile delta = %d, want 1\nstderr: %s", d, out)
	}
	// Repeating with the new fake GOVERSION hits cache again.
	if d, out := buildAndDelta("repeat changed toolchain"); d != 0 || !strings.Contains(out, "(cached)") {
		t.Fatalf("repeat changed toolchain compile delta = %d, want 0 (cached)\nstderr: %s", d, out)
	}
}

func TestFileHasRuraqDirective(t *testing.T) {
	dir := t.TempDir()
	cases := []struct {
		name string
		src  string
		want bool
	}{
		{
			name: "plain_go",
			src:  "package p\nfunc F() int { return 1 }\n",
			want: false,
		},
		{
			name: "string_literal_only",
			src:  "package p\nconst s = \"//ruraq:export foo\"\nconst r = `//ruraq:attach xdp`\n",
			want: false,
		},
		{
			name: "block_comment_only",
			src:  "package p\n/* //ruraq:export foo */\nfunc F() {}\n",
			want: false,
		},
		{
			name: "other_tool_directive",
			src:  "package p\n//go:noinline\nfunc F() {}\n",
			want: false,
		},
		{
			name: "ruraq_export_directive",
			src:  "package p\n//ruraq:export foo\nfunc F() uint32 { return 1 }\n",
			want: true,
		},
		{
			name: "ruraq_attach_directive",
			src:  "package p\n//ruraq:attach tracepoint/syscalls/sys_enter_openat\nfunc F() {}\n",
			want: true,
		},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			p := filepath.Join(dir, tc.name+".go")
			if err := os.WriteFile(p, []byte(tc.src), 0o600); err != nil {
				t.Fatal(err)
			}
			got, err := fileHasRuraqDirective(p)
			if err != nil {
				t.Fatalf("fileHasRuraqDirective(%s): %v", tc.name, err)
			}
			if got != tc.want {
				t.Fatalf("fileHasRuraqDirective(%s) = %v, want %v", tc.name, got, tc.want)
			}
		})
	}
}

func TestBuildCacheMultiPackageAndDiscovery(t *testing.T) {
	t.Run("recursive_and_subpkg_share_tar_cache", func(t *testing.T) {
		cacheDir := t.TempDir()
		t.Setenv("RURAQ_CACHE", cacheDir)

		dir := buildModule(t, map[string]string{
			"alpha/filter.go": `package alpha
import "ruraq.dev"
func Ingress(_ *ruraq.XDP) ruraq.Verdict { return ruraq.Pass }
`,
			"beta/filter.go": `package beta
import "ruraq.dev"
func Egress(_ *ruraq.XDP) ruraq.Verdict { return ruraq.Drop }
`,
			"plain/plain.go": `package plain
func Add(a, b int) int { return a + b }
`,
		})

		runBuild := func(label string, args ...string) (int64, string) {
			t.Helper()
			var stdout, stderr bytes.Buffer
			before := buildCompileCount.Load()
			if err := runInDir(dir, append([]string{"build"}, args...), &stdout, &stderr); err != nil {
				t.Fatalf("%s (%v): %v\nstderr: %s", label, args, err, stderr.String())
			}
			return buildCompileCount.Load() - before, stderr.String()
		}

		// Cold recursive build compiles once and stores one tar per BPF package.
		if d, out := runBuild("cold ./...", "-v", "./..."); d != 1 || strings.Contains(out, "(cached)") {
			t.Fatalf("cold ./... compile delta = %d, want 1\nstderr: %s", d, out)
		}
		if tars := listCacheTars(t, cacheDir); len(tars) != 2 {
			t.Fatalf("cache tar count = %d (%v), want 2", len(tars), tars)
		}

		// Single-package build immediately hits the cache populated by ./...
		if d, out := runBuild("warm ./alpha", "-v", "./alpha"); d != 0 || !strings.Contains(out, "(cached)") {
			t.Fatalf("warm ./alpha compile delta = %d, want 0 (cached)\nstderr: %s", d, out)
		}

		// Warm recursive -check produces zero compilations.
		if d, out := runBuild("warm -check ./...", "-check", "-v", "./..."); d != 0 || !strings.Contains(out, "(cached)") {
			t.Fatalf("warm -check ./... compile delta = %d, want 0 (cached)\nstderr: %s", d, out)
		}

		// Reverse order: seed single subpkg in a fresh cache, then run ./...
		// and verify only the uncached sibling compiles while alpha hits cache.
		reverseCache := t.TempDir()
		t.Setenv("RURAQ_CACHE", reverseCache)
		if d, _ := runBuild("seed ./alpha", "./alpha"); d != 1 {
			t.Fatalf("seed ./alpha compile delta = %d, want 1", d)
		}
		if d, out := runBuild("mixed ./...", "-v", "./..."); d != 1 || !strings.Contains(out, "alpha") || !strings.Contains(out, "(cached)") {
			t.Fatalf("mixed ./... compile delta = %d, want 1 with cached alpha\nstderr: %s", d, out)
		}
		// Second ./... hits both packages with 0 compilations.
		if d, out := runBuild("second ./...", "-v", "./..."); d != 0 || !strings.Contains(out, "(cached)") {
			t.Fatalf("second ./... compile delta = %d, want 0 (cached)\nstderr: %s", d, out)
		}

		// -elf-only multi-package and single-package also share per-package tars.
		elfDir := filepath.Join(t.TempDir(), "objs") + string(filepath.Separator)
		if d, _ := runBuild("cold elf-only ./...", "-elf-only", "-o", elfDir, "./..."); d != 1 {
			t.Fatalf("cold elf-only ./... compile delta = %d, want 1", d)
		}
		if d, out := runBuild("warm elf-only ./beta", "-elf-only", "-v", "-o", filepath.Join(t.TempDir(), "beta.o"), "./beta"); d != 0 || !strings.Contains(out, "(cached)") {
			t.Fatalf("warm elf-only ./beta compile delta = %d, want 0 (cached)\nstderr: %s", d, out)
		}
		if d, out := runBuild("warm elf-only ./...", "-elf-only", "-v", "-o", elfDir, "./..."); d != 0 || !strings.Contains(out, "(cached)") {
			t.Fatalf("warm elf-only ./... compile delta = %d, want 0 (cached)\nstderr: %s", d, out)
		}
	})

	t.Run("warm_check_detects_empty_owned_without_compiling", func(t *testing.T) {
		cacheDir := t.TempDir()
		t.Setenv("RURAQ_CACHE", cacheDir)

		dir := buildModule(t, map[string]string{
			"keep/filter.go": `package keep
import "ruraq.dev"
func Ingress(_ *ruraq.XDP) ruraq.Verdict { return ruraq.Pass }
`,
			"retire/filter.go": `package retire
import "ruraq.dev"
func Temp(_ *ruraq.XDP) ruraq.Verdict { return ruraq.Drop }
`,
		})

		var stdout, stderr bytes.Buffer
		if err := runInDir(dir, []string{"build", "./..."}, &stdout, &stderr); err != nil {
			t.Fatalf("initial build ./...: %v\nstderr: %s", err, stderr.String())
		}

		// Remove the last BPF hook (and ruraq.dev import) from retire while leaving zbpf.go.
		if err := os.WriteFile(filepath.Join(dir, "retire", "filter.go"), []byte("package retire\n\nfunc Helper() int { return 1 }\n"), 0o600); err != nil {
			t.Fatal(err)
		}

		stdout.Reset()
		stderr.Reset()
		before := buildCompileCount.Load()
		err := runInDir(dir, []string{"build", "-check", "./..."}, &stdout, &stderr)
		if err == nil || !strings.Contains(err.Error(), "stale zbpf.go") {
			t.Fatalf("build -check ./... err = %v, want stale zbpf.go error", err)
		}
		if got := buildCompileCount.Load() - before; got != 0 {
			t.Fatalf("build -check ./... with warm keep + retired package compile delta = %d, want 0", got)
		}
	})

	t.Run("non_bpf_tree_skips_compilation", func(t *testing.T) {
		cacheDir := t.TempDir()
		t.Setenv("RURAQ_CACHE", cacheDir)

		dir := buildModule(t, map[string]string{
			"a/a.go": "package a\nfunc A() int { return 1 }\n",
			"b/b.go": "package b\nfunc B() int { return 2 }\n",
		})

		var stdout, stderr bytes.Buffer
		before := buildCompileCount.Load()
		if err := runInDir(dir, []string{"build", "./..."}, &stdout, &stderr); err != nil {
			t.Fatalf("build ./... on non-BPF tree: %v", err)
		}
		if got := buildCompileCount.Load() - before; got != 0 {
			t.Fatalf("non-BPF generated build ./... compile delta = %d, want 0", got)
		}

		before = buildCompileCount.Load()
		err := runInDir(dir, []string{"build", "-elf-only", "-o", filepath.Join(t.TempDir(), "out") + string(filepath.Separator), "./..."}, &stdout, &stderr)
		if err == nil || !strings.Contains(err.Error(), "no supported eBPF entry found") {
			t.Fatalf("non-BPF -elf-only build ./... err = %v, want no supported eBPF entry", err)
		}
		if got := buildCompileCount.Load() - before; got != 0 {
			t.Fatalf("non-BPF -elf-only build ./... compile delta = %d, want 0", got)
		}
	})
}

func TestBuildClosureReuseLoadCount(t *testing.T) {
	dir := buildModule(t, map[string]string{
		"alpha/filter.go": `package alpha
import "ruraq.dev"
func Ingress(_ *ruraq.XDP) ruraq.Verdict { return ruraq.Pass }
`,
		"beta/filter.go": `package beta
import "ruraq.dev"
func Egress(_ *ruraq.XDP) ruraq.Verdict { return ruraq.Drop }
`,
		"plain/plain.go": `package plain
func Add(a, b int) int { return a + b }
`,
	})

	runStep := func(label string, args ...string) (compiles, loads int64, stderr string) {
		t.Helper()
		var outBuf, errBuf bytes.Buffer
		beforeCompiles := buildCompileCount.Load()
		beforeLoads := buildPackageLoadCount.Load()
		if err := runInDir(dir, append([]string{"build"}, args...), &outBuf, &errBuf); err != nil {
			t.Fatalf("%s (%v): %v\nstderr: %s", label, args, err, errBuf.String())
		}
		return buildCompileCount.Load() - beforeCompiles, buildPackageLoadCount.Load() - beforeLoads, errBuf.String()
	}

	// Single-package cold miss: 1 compile, 1 go/packages load (closure reused).
	cache1 := t.TempDir()
	t.Setenv("RURAQ_CACHE", cache1)
	if c, l, out := runStep("cold single ./alpha", "-v", "./alpha"); c != 1 || l != 1 || strings.Contains(out, "(cached)") {
		t.Fatalf("cold single ./alpha: compiles=%d loads=%d (want 1, 1)\nstderr: %s", c, l, out)
	}

	// Single-package warm hit: 0 compiles, 1 go/packages load.
	if c, l, out := runStep("warm single ./alpha", "-v", "./alpha"); c != 0 || l != 1 || !strings.Contains(out, "(cached)") {
		t.Fatalf("warm single ./alpha: compiles=%d loads=%d (want 0, 1 cached)\nstderr: %s", c, l, out)
	}

	// Recursive build on the same cache: alpha hits cache, beta misses and reuses
	// the Phase 2 closure -> 1 compile, 2 go/packages loads (Discover + Closure).
	if c, l, out := runStep("mixed ./...", "-v", "./..."); c != 1 || l != 2 || !strings.Contains(out, "(cached)") {
		t.Fatalf("mixed ./...: compiles=%d loads=%d (want 1, 2 with cached alpha)\nstderr: %s", c, l, out)
	}

	// Fresh cache: cold recursive ./... compiles both via reused Phase 2 closure
	// in exactly 2 go/packages loads, and subsequent single-package ./beta hits
	// the exact same cache key with 0 compiles and 1 load.
	cache2 := t.TempDir()
	t.Setenv("RURAQ_CACHE", cache2)
	if c, l, out := runStep("cold ./...", "-v", "./..."); c != 1 || l != 2 || strings.Contains(out, "(cached)") {
		t.Fatalf("cold ./...: compiles=%d loads=%d (want 1, 2)\nstderr: %s", c, l, out)
	}
	if c, l, out := runStep("warm ./beta after cold ./...", "-v", "./beta"); c != 0 || l != 1 || !strings.Contains(out, "(cached)") {
		t.Fatalf("warm ./beta after cold ./...: compiles=%d loads=%d (want 0, 1 cached)\nstderr: %s", c, l, out)
	}
	if c, l, out := runStep("warm -check ./...", "-check", "-v", "./..."); c != 0 || l != 2 || !strings.Contains(out, "(cached)") {
		t.Fatalf("warm -check ./...: compiles=%d loads=%d (want 0, 2 cached)\nstderr: %s", c, l, out)
	}

	// -elf-only single-package cold miss also reuses its single closure load.
	outELF := filepath.Join(t.TempDir(), "alpha.o")
	if c, l, _ := runStep("cold elf-only ./alpha", "-elf-only", "-o", outELF, "./alpha"); c != 1 || l != 1 {
		t.Fatalf("cold elf-only ./alpha: compiles=%d loads=%d (want 1, 1)", c, l)
	}
}

func TestFastNonBPFVetUnitAndMixedModuleVet(t *testing.T) {
	t.Run("bypass_ignores_func_bodies_and_writes_vetx", func(t *testing.T) {
		dir := t.TempDir()
		srcPath := filepath.Join(dir, "helper.go")
		src := `package helper

type Code uint32

func Valid() Code {
	_ = undefinedSymbolOnlyInFuncBody
	return 7
}
`
		if err := os.WriteFile(srcPath, []byte(src), 0o600); err != nil {
			t.Fatal(err)
		}
		vetxOut := filepath.Join(dir, "helper.vetx")
		stdoutFile := filepath.Join(dir, "stdout.txt")
		cfgPath := filepath.Join(dir, "unit.cfg")
		cfgJSON := fmt.Sprintf(`{
	"ID": "example.com/app/helper",
	"ImportPath": "example.com/app/helper",
	"GoVersion": "go1.27",
	"GoFiles": [%q],
	"ImportMap": {},
	"PackageVetx": {},
	"VetxOnly": true,
	"VetxOutput": %q,
	"Stdout": %q
}`, srcPath, vetxOut, stdoutFile)
		if err := os.WriteFile(cfgPath, []byte(cfgJSON), 0o600); err != nil {
			t.Fatal(err)
		}

		if !tryFastNonBPFVetUnit(cfgPath, false) {
			t.Fatal("tryFastNonBPFVetUnit returned false for non-BPF unit")
		}
		data, err := os.ReadFile(vetxOut)
		if err != nil {
			t.Fatalf("read vetx output: %v", err)
		}
		if len(data) < 12 || string(data[:4]) != vetxMagic {
			t.Fatalf("invalid vetx header: %q", data[:min(len(data), 12)])
		}
		if _, err := os.Stat(stdoutFile); err != nil {
			t.Fatalf("expected stdout file to be created: %v", err)
		}
	})

	t.Run("go_vet_mixed_module", func(t *testing.T) {
		selfTestBin, err := os.Executable()
		if err != nil {
			t.Fatalf("os.Executable: %v", err)
		}
		ruraqBin := filepath.Join(t.TempDir(), "ruraq")
		linkSweetRuraqBinary(t, selfTestBin, ruraqBin)

		dir := buildModule(t, map[string]string{
			"helper/helper.go": `package helper

type VerdictCode uint32

const Allow VerdictCode = 2

func Decide(v VerdictCode) uint32 {
	if v == Allow {
		return 1
	}
	return 0
}
`,
			"bpfpkg/filter.go": `package bpfpkg

import (
	"example.com/buildapp/helper"
	"ruraq.dev"
)

func Filter(_ *ruraq.XDP) ruraq.Verdict {
	if helper.Decide(helper.Allow) == 1 {
		return ruraq.Pass
	}
	return ruraq.Drop
}
`,
			"exportlib/lib.go": `package exportlib

//ruraq:export score_flow
func ScoreFlow(x uint32) uint32 {
	return x + 1
}
`,
			"unrelated/unrelated.go": `package unrelated

import "fmt"

func Format(n int) string {
	return fmt.Sprintf("value=%d", n)
}
`,
		})

		vetCmd := exec.Command("go", "vet", "-vettool="+ruraqBin, "./...")
		vetCmd.Dir = dir
		if out, err := vetCmd.CombinedOutput(); err != nil {
			t.Fatalf("clean mixed module go vet failed: %v\n%s", err, out)
		}

		// Verify directive-only //ruraq:export package without import "ruraq.dev"
		// still enters unitchecker.Main and reports diagnostics.
		badExport := `package exportlib

//ruraq:export score_flow
func ScoreFlow(x uint32) uint32 {
	ch := make(chan uint32)
	return <-ch + x
}
`
		if err := os.WriteFile(filepath.Join(dir, "exportlib", "lib.go"), []byte(badExport), 0o600); err != nil {
			t.Fatal(err)
		}
		badExportCmd := exec.Command("go", "vet", "-vettool="+ruraqBin, "./exportlib")
		badExportCmd.Dir = dir
		out, err := badExportCmd.CombinedOutput()
		if err == nil {
			t.Fatalf("expected go vet diagnostic on invalid //ruraq:export package, got nil\n%s", out)
		}
		if !strings.Contains(string(out), "blocking channel receive") {
			t.Fatalf("go vet output for invalid //ruraq:export = %q, want blocking channel receive diagnostic", out)
		}

		// Restore exportlib and verify BPF package importing helper still catches diagnostics.
		goodExport := `package exportlib

//ruraq:export score_flow
func ScoreFlow(x uint32) uint32 {
	return x + 1
}
`
		if err := os.WriteFile(filepath.Join(dir, "exportlib", "lib.go"), []byte(goodExport), 0o600); err != nil {
			t.Fatal(err)
		}
		badBPF := `package bpfpkg

import (
	"example.com/buildapp/helper"
	"ruraq.dev"
)

func Filter(_ *ruraq.XDP) ruraq.Verdict {
	ch := make(chan uint32)
	if helper.Decide(helper.Allow)+<-ch == 1 {
		return ruraq.Pass
	}
	return ruraq.Drop
}
`
		if err := os.WriteFile(filepath.Join(dir, "bpfpkg", "filter.go"), []byte(badBPF), 0o600); err != nil {
			t.Fatal(err)
		}
		badBPFCmd := exec.Command("go", "vet", "-vettool="+ruraqBin, "./...")
		badBPFCmd.Dir = dir
		out, err = badBPFCmd.CombinedOutput()
		if err == nil {
			t.Fatalf("expected go vet diagnostic on invalid BPF package, got nil\n%s", out)
		}
		if !strings.Contains(string(out), "blocking channel receive") {
			t.Fatalf("go vet output for invalid BPF package = %q, want blocking channel receive diagnostic", out)
		}
	})
}

func TestFastVetxCodecCompatibilityWithUnitchecker(t *testing.T) {
	selfTestBin, err := os.Executable()
	if err != nil {
		t.Fatalf("os.Executable: %v", err)
	}
	ruraqBin := filepath.Join(t.TempDir(), "ruraq")
	linkSweetRuraqBinary(t, selfTestBin, ruraqBin)

	t.Run("fast_to_unitchecker_generics_aliases_cgo", func(t *testing.T) {
		dir := t.TempDir()
		nonBPFSrc := `package nonbpf

import "C"

type VerdictAlias = uint32

const Allow VerdictAlias = 1

type Box[T comparable] struct {
	Val T
}

func (b Box[T]) Get() T {
	_ = undefinedMethodBodySymbolSkippedByFastVetx
	return b.Val
}

func Unbox[T comparable](b Box[T]) T {
	_ = undefinedSymbolSkippedByFastVetx
	return b.Val
}

type Base struct {
	ID uint32
}

type Derived struct {
	Base
	Flags uint32
}

func (d Derived) Sum() uint32 {
	_ = anotherUndefinedBodySymbol
	return d.ID + d.Flags
}
`
		nonBPFPath := filepath.Join(dir, "nonbpf.go")
		if err := os.WriteFile(nonBPFPath, []byte(nonBPFSrc), 0o600); err != nil {
			t.Fatal(err)
		}
		nonBPFVetx := filepath.Join(dir, "nonbpf.vetx")
		nonBPFCfg := &vetUnitConfig{
			ID:         "example.com/codec/nonbpf",
			ImportPath: "example.com/codec/nonbpf",
			GoVersion:  "go1.27",
			GoFiles:    []string{nonBPFPath},
			ImportMap:  map[string]string{},
			VetxOnly:   true,
			VetxOutput: nonBPFVetx,
		}
		if err := writeFastVetxOutput(nonBPFCfg); err != nil {
			t.Fatalf("writeFastVetxOutput(nonbpf): %v", err)
		}

		bpfSrc := `package bpfpkg

import "example.com/codec/nonbpf"

//ruraq:export eval_codec
func EvalCodec(x nonbpf.VerdictAlias) uint32 {
	b := nonbpf.Box[uint32]{Val: x}
	d := nonbpf.Derived{Base: nonbpf.Base{ID: nonbpf.Unbox(b) + b.Get()}, Flags: nonbpf.Allow}
	return d.Sum()
}
`
		bpfPath := filepath.Join(dir, "bpfpkg.go")
		if err := os.WriteFile(bpfPath, []byte(bpfSrc), 0o600); err != nil {
			t.Fatal(err)
		}
		bpfVetx := filepath.Join(dir, "bpfpkg.vetx")
		bpfCfgPath := filepath.Join(dir, "bpfpkg.cfg")
		bpfCfg := fmt.Sprintf(`{
	"ID": "example.com/codec/bpfpkg",
	"ImportPath": "example.com/codec/bpfpkg",
	"GoVersion": "go1.27",
	"GoFiles": [%q],
	"ImportMap": {"example.com/codec/nonbpf": "example.com/codec/nonbpf"},
	"PackageVetx": {"example.com/codec/nonbpf": %q},
	"VetxOnly": false,
	"VetxOutput": %q
}`, bpfPath, nonBPFVetx, bpfVetx)
		if err := os.WriteFile(bpfCfgPath, []byte(bpfCfg), 0o600); err != nil {
			t.Fatal(err)
		}

		cmd := exec.Command(ruraqBin, bpfCfgPath)
		if out, err := cmd.CombinedOutput(); err != nil {
			t.Fatalf("unitchecker failed importing fast vetx: %v\n%s", err, out)
		}

		// Verify unitchecker actively analyzes the BPF package after importing fast vetx.
		badBPFSrc := `package bpfpkg

import "example.com/codec/nonbpf"

//ruraq:export eval_codec
func EvalCodec(x nonbpf.VerdictAlias) uint32 {
	ch := make(chan uint32)
	return <-ch + nonbpf.Allow + x
}
`
		if err := os.WriteFile(bpfPath, []byte(badBPFSrc), 0o600); err != nil {
			t.Fatal(err)
		}
		badCmd := exec.Command(ruraqBin, bpfCfgPath)
		out, err := badCmd.CombinedOutput()
		if err == nil {
			t.Fatalf("expected unitchecker diagnostic on invalid BPF package importing fast vetx, got nil\n%s", out)
		}
		if !strings.Contains(string(out), "blocking channel receive") {
			t.Fatalf("unitchecker output = %q, want blocking channel receive", out)
		}
	})

	t.Run("unitchecker_to_fast_consumer", func(t *testing.T) {
		dir := buildModule(t, map[string]string{
			"bpfmod/prog.go": `package bpfmod

import "ruraq.dev"

type FlowKey struct {
	Src uint32
	Dst uint32
}

const DefaultVerdict = ruraq.Pass

func Ingress(_ *ruraq.XDP) ruraq.Verdict {
	return DefaultVerdict
}
`,
			"consumer/consumer.go": `package consumer

import "example.com/buildapp/bpfmod"

type Summary struct {
	Key     bpfmod.FlowKey
	Verdict uint32
}

func Make(k bpfmod.FlowKey) Summary {
	return Summary{Key: k, Verdict: uint32(bpfmod.DefaultVerdict)}
}
`,
		})

		// Vetting ./consumer runs unitchecker with VetxOnly=true on bpfmod
		// (because bpfmod imports ruraq.dev), then runs writeFastVetxOutput on
		// consumer (a non-BPF package without test files) importing bpfmod's
		// unitchecker-emitted vetx.
		vetCmd := exec.Command("go", "vet", "-vettool="+ruraqBin, "./consumer")
		vetCmd.Dir = dir
		if out, err := vetCmd.CombinedOutput(); err != nil {
			t.Fatalf("go vet ./consumer failed: %v\n%s", err, out)
		}
	})

	t.Run("test_leaf_bypass_and_sibling_xtest_safety", func(t *testing.T) {
		// External *_test and standalone internal [*.test] leaf units emit an
		// empty valid vetx without parsing GoFiles or reading PackageVetx.
		for _, tc := range []struct {
			name       string
			id         string
			importPath string
			jsonOut    bool
		}{
			{
				name:       "internal_test_leaf",
				id:         "example.com/app/leaf [example.com/app/leaf.test]",
				importPath: "example.com/app/leaf",
				jsonOut:    false,
			},
			{
				name:       "external_test_leaf_json",
				id:         "example.com/app/leaf_test [example.com/app/leaf.test]",
				importPath: "example.com/app/leaf_test",
				jsonOut:    true,
			},
		} {
			t.Run(tc.name, func(t *testing.T) {
				leafDir := t.TempDir()
				srcPath := filepath.Join(leafDir, "broken_test.go")
				// Unparseable Go syntax (without //ruraq:) plus a missing
				// PackageVetx path proves neither parser.ParseFile nor
				// PackageVetx is opened on the test-leaf fast path.
				if err := os.WriteFile(srcPath, []byte("package leaf\nfunc Broken( {\n"), 0o600); err != nil {
					t.Fatal(err)
				}
				vetxOut := filepath.Join(leafDir, "leaf.vetx")
				stdoutFile := filepath.Join(leafDir, "stdout.txt")
				cfgPath := filepath.Join(leafDir, "leaf.cfg")
				cfgJSON := fmt.Sprintf(`{
	"ID": %q,
	"Dir": %q,
	"ImportPath": %q,
	"GoVersion": "go1.27",
	"GoFiles": [%q],
	"ImportMap": {"example.com/missing": "example.com/missing"},
	"PackageVetx": {"example.com/missing": %q},
	"VetxOnly": false,
	"VetxOutput": %q,
	"Stdout": %q
}`, tc.id, leafDir, tc.importPath, srcPath, filepath.Join(leafDir, "does-not-exist.vetx"), vetxOut, stdoutFile)
				if err := os.WriteFile(cfgPath, []byte(cfgJSON), 0o600); err != nil {
					t.Fatal(err)
				}

				if !tryFastNonBPFVetUnit(cfgPath, tc.jsonOut) {
					t.Fatalf("tryFastNonBPFVetUnit(%s) = false, want true", tc.name)
				}
				typesData, err := readVetxTypes(vetxOut)
				if err != nil {
					t.Fatalf("readVetxTypes(%s): %v", tc.name, err)
				}
				prefixed := append([]byte{'i'}, typesData...)
				pkg, err := gcexportdata.Read(bytes.NewReader(prefixed), token.NewFileSet(), make(map[string]*types.Package), tc.importPath)
				if err != nil {
					t.Fatalf("gcexportdata.Read(%s): %v", tc.name, err)
				}
				if !pkg.Complete() {
					t.Fatalf("decoded leaf package %s is not marked complete", tc.name)
				}
				stdoutRaw, err := os.ReadFile(stdoutFile)
				if err != nil {
					t.Fatalf("read stdout file: %v", err)
				}
				wantStdout := ""
				if tc.jsonOut {
					wantStdout = "{}\n"
				}
				if string(stdoutRaw) != wantStdout {
					t.Fatalf("stdout = %q, want %q", stdoutRaw, wantStdout)
				}
			})
		}

		// When a non-BPF package has both internal tests and an external
		// package_test that imports both the package and ruraq.dev, the
		// internal [pkg.test] unit must still export real types so the
		// external test unit typechecks cleanly.
		dualDir := buildModule(t, map[string]string{
			"dual/lib.go": `package dual
type Token uint32
const Ready Token = 7
`,
			"dual/lib_test.go": `package dual
import "testing"
func TestInternal(t *testing.T) {
	if Ready != 7 {
		t.Fatal("unexpected")
	}
}
`,
			"dual/ext_test.go": `package dual_test
import (
	"testing"
	"example.com/buildapp/dual"
	"ruraq.dev"
)
func TestExternal(t *testing.T) {
	var _ dual.Token = dual.Ready
	var _ ruraq.Verdict = ruraq.Pass
}
`,
		})
		vetCmd := exec.Command("go", "vet", "-vettool="+ruraqBin, "./dual")
		vetCmd.Dir = dualDir
		if out, err := vetCmd.CombinedOutput(); err != nil {
			t.Fatalf("go vet ./dual with internal + BPF external tests failed: %v\n%s", err, out)
		}

		// Also verify -json succeeds through go vet on non-BPF test packages.
		jsonCmd := exec.Command("go", "vet", "-json", "-vettool="+ruraqBin, "./dual")
		jsonCmd.Dir = dualDir
		if out, err := jsonCmd.CombinedOutput(); err != nil {
			t.Fatalf("go vet -json ./dual failed: %v\n%s", err, out)
		}
	})
}

func TestListExportLibrary(t *testing.T) {
	ar, err := txtar.ParseFile(filepath.Join("testdata", "export_library.txtar"))
	if err != nil {
		t.Fatalf("parse testdata/export_library.txtar: %v", err)
	}
	files := make(map[string]string, len(ar.Files))
	for _, f := range ar.Files {
		files[f.Name] = string(f.Data)
	}
	dir := buildModule(t, files)

	var stdout, stderr bytes.Buffer
	if err := runInDir(dir, []string{"list", "./netlib"}, &stdout, &stderr); err != nil {
		t.Fatalf("ruraq list ./netlib: %v\nstderr: %s", err, stderr.String())
	}
	got := stdout.String()
	for _, want := range []string{
		"example.com/buildapp/netlib.ResetKey export\n",
		"example.com/buildapp/netlib.ScoreFlow export score_flow\n",
	} {
		if !strings.Contains(got, want) {
			t.Errorf("ruraq list ./netlib output missing %q:\n%s", want, got)
		}
	}

	stdout.Reset()
	stderr.Reset()
	if err := runInDir(dir, []string{"list", "-json", "./netlib"}, &stdout, &stderr); err != nil {
		t.Fatalf("ruraq list -json ./netlib: %v\nstderr: %s", err, stderr.String())
	}
	var pkg compiler.PackageInfo
	if err := json.NewDecoder(&stdout).Decode(&pkg); err != nil {
		t.Fatalf("decode list -json output: %v", err)
	}
	if len(pkg.Programs) != 2 {
		t.Fatalf("len(pkg.Programs) = %d, want 2: %+v", len(pkg.Programs), pkg.Programs)
	}
	if pkg.Programs[0].Name != "ResetKey" || pkg.Programs[0].Type != "export" || pkg.Programs[0].Target != "" {
		t.Errorf("pkg.Programs[0] = %+v", pkg.Programs[0])
	}
	if pkg.Programs[1].Name != "ScoreFlow" || pkg.Programs[1].Type != "export" || pkg.Programs[1].Target != "score_flow" {
		t.Errorf("pkg.Programs[1] = %+v", pkg.Programs[1])
	}
}

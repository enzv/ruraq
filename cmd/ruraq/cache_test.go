// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

import (
	"archive/tar"
	"bytes"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"sync"
	"testing"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/btf"
)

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

	dir := buildModule(t, map[string]string{
		"filter.go": `package app
import "ruraq.dev"
func Filter(_ *ruraq.XDP) ruraq.Verdict { return ruraq.Pass }
`,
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
		"main.go": `package main
import "ruraq.dev"
func Filter(_ *ruraq.XDP) ruraq.Verdict { return ruraq.Pass }
func main() {
	var objs BPFObjects
	_ = LoadBPFObjects(&objs, nil)
}
`,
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

	dir := buildModule(t, map[string]string{
		"filter.go": `package app
import (
	"ruraq.dev"
	"example.com/buildapp/helper"
	"example.org/rules/policy"
)
func Filter(_ *ruraq.XDP) ruraq.Verdict {
	if helper.Code()+policy.Decision() == 3 {
		return ruraq.Pass
	}
	return ruraq.Drop
}
`,
		"helper/helper.go": `package helper
func Code() uint32 { return 1 }
`,
		"rules/go.mod": `module example.org/rules

go 1.27.0
`,
		"rules/policy/policy.go": `package policy
func Decision() uint32 { return 2 }
`,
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
	if err := os.WriteFile(filepath.Join(dir, "filter.go"), []byte(`package app
import (
	"ruraq.dev"
	"example.com/buildapp/helper"
	"example.org/rules/policy"
)
func Filter(_ *ruraq.XDP) ruraq.Verdict {
	if helper.Code()+policy.Decision() == 4 {
		return ruraq.Pass
	}
	return ruraq.Drop
}
`), 0o600); err != nil {
		t.Fatal(err)
	}
	if d := buildAndDelta("after package edit"); d != 1 {
		t.Fatalf("after package edit compile delta = %d, want 1", d)
	}
	if d := buildAndDelta("repeat after package edit"); d != 0 {
		t.Fatalf("repeat after package edit compile delta = %d, want 0", d)
	}

	// Edit local subpackage dependency.
	if err := os.WriteFile(filepath.Join(dir, "helper", "helper.go"), []byte(`package helper
func Code() uint32 { return 2 }
`), 0o600); err != nil {
		t.Fatal(err)
	}
	if d := buildAndDelta("after local subpkg edit"); d != 1 {
		t.Fatalf("after local subpkg edit compile delta = %d, want 1", d)
	}

	// Edit replaced external module dependency.
	if err := os.WriteFile(filepath.Join(dir, "rules", "policy", "policy.go"), []byte(`package policy
func Decision() uint32 { return 5 }
`), 0o600); err != nil {
		t.Fatal(err)
	}
	if d := buildAndDelta("after replaced dep edit"); d != 1 {
		t.Fatalf("after replaced dep edit compile delta = %d, want 1", d)
	}
}

func TestBuildCacheFlagSensitivity(t *testing.T) {
	cacheDir := t.TempDir()
	t.Setenv("RURAQ_CACHE", cacheDir)

	dir := buildModule(t, map[string]string{
		"filter.go": `package app
import "ruraq.dev"
func Ingress(_ *ruraq.XDP) ruraq.Verdict { return ruraq.Drop }
func Egress(_ *ruraq.XDP) ruraq.Verdict  { return ruraq.Pass }
`,
		"tagged.go": `//go:build extra_tag
package app
import "ruraq.dev"
func Tagged(_ *ruraq.XDP) ruraq.Verdict { return ruraq.Tx }
`,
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

	dir := buildModule(t, map[string]string{
		"filter.go": `package app
import "ruraq.dev"
func Filter(_ *ruraq.XDP) ruraq.Verdict { return ruraq.Pass }
`,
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

	dir := buildModule(t, map[string]string{
		"filter.go": `package app
import "ruraq.dev"
func Filter(_ *ruraq.XDP) ruraq.Verdict { return ruraq.Pass }
`,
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

	dir := buildModule(t, map[string]string{
		"filter.go": `package app
import "ruraq.dev"
func Filter(_ *ruraq.XDP) ruraq.Verdict { return ruraq.Pass }
`,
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

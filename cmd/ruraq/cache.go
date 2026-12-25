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
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"slices"
	"sort"
	"strconv"
	"strings"
	"sync"
)

const defaultKernelBTFPath = "/sys/kernel/btf/vmlinux"

type cacheEntry struct {
	name string
	data []byte
}

type buildCacheKey struct {
	dir    string
	key    string
	target *listPackage
}

type listPackage struct {
	Dir        string      `json:"Dir"`
	ImportPath string      `json:"ImportPath"`
	Name       string      `json:"Name"`
	Standard   bool        `json:"Standard"`
	DepOnly    bool        `json:"DepOnly"`
	BuildID    string      `json:"BuildID"`
	GoFiles    []string    `json:"GoFiles"`
	EmbedFiles []string    `json:"EmbedFiles"`
	Module     *listModule `json:"Module"`
}

type listModule struct {
	Path    string      `json:"Path"`
	Main    bool        `json:"Main"`
	GoMod   string      `json:"GoMod"`
	Replace *listModule `json:"Replace"`
}

type goToolchainEnv struct {
	GoVersion string `json:"GOVERSION"`
	GOROOT    string `json:"GOROOT"`
}

var (
	selfHashOnce            sync.Once
	selfHashVal             string
	selfHashErr             error
	defaultBTFOnce          sync.Once
	defaultBTFVal           string
	queryGoToolchainEnvFunc = queryGoToolchainEnv
)

func resolveCacheDir() string {
	if v := os.Getenv("RURAQ_CACHE"); v != "" {
		if v == "off" {
			return ""
		}
		return v
	}
	base, err := os.UserCacheDir()
	if err != nil || base == "" {
		return ""
	}
	return filepath.Join(base, "ruraq")
}

func executableSHA256() (string, error) {
	selfHashOnce.Do(func() {
		exe, err := os.Executable()
		if err != nil {
			selfHashErr = err
			return
		}
		selfHashVal, selfHashErr = hashFileSHA256(exe)
	})
	return selfHashVal, selfHashErr
}

func defaultKernelBTFSHA256() string {
	defaultBTFOnce.Do(func() {
		if sum, err := hashFileSHA256(defaultKernelBTFPath); err == nil {
			defaultBTFVal = sum
		}
	})
	return defaultBTFVal
}

func hashFileSHA256(path string) (string, error) {
	f, err := os.Open(path)
	if err != nil {
		return "", err
	}
	defer func() { _ = f.Close() }()
	h := sha256.New()
	if _, err := io.Copy(h, f); err != nil {
		return "", err
	}
	return hex.EncodeToString(h.Sum(nil)), nil
}

func computeBuildCacheKey(workingDir string, opts buildOptions, buildTags []string) (buildCacheKey, bool) {
	dir := resolveCacheDir()
	if dir == "" || isMultiplePackageRequest(opts.patterns) {
		return buildCacheKey{}, false
	}
	exeHash, err := executableSHA256()
	if err != nil {
		return buildCacheKey{}, false
	}
	tcEnv, err := queryGoToolchainEnvFunc(workingDir)
	if err != nil {
		return buildCacheKey{}, false
	}

	tags := append([]string(nil), buildTags...)
	slices.Sort(tags)
	tags = slices.Compact(tags)

	pkgs, err := goListPackages(workingDir, opts.patterns, tags)
	if err != nil {
		return buildCacheKey{}, false
	}

	sort.Slice(pkgs, func(i, j int) bool {
		if pkgs[i].ImportPath != pkgs[j].ImportPath {
			return pkgs[i].ImportPath < pkgs[j].ImportPath
		}
		return pkgs[i].Dir < pkgs[j].Dir
	})

	var target *listPackage
	for i := range pkgs {
		if !pkgs[i].DepOnly {
			if target != nil {
				return buildCacheKey{}, false
			}
			target = &pkgs[i]
		}
	}
	if target == nil || target.Dir == "" || len(target.GoFiles) == 0 {
		return buildCacheKey{}, false
	}

	h := sha256.New()
	writeField := func(s string) {
		_, _ = io.WriteString(h, s)
		_, _ = h.Write([]byte{0})
	}
	writeField(exeHash)
	writeField(runtime.Version())
	writeField("goversion")
	writeField(tcEnv.GoVersion)
	writeField("goroot")
	writeField(tcEnv.GOROOT)
	writeField(opts.entry)
	writeField(opts.license)
	writeField(strings.Join(tags, ","))
	writeField(strconv.FormatBool(opts.split))
	writeField(strconv.FormatBool(opts.elfOnly))

	if err := hashBTFInput(writeField, workingDir, opts.kernelBTFPath); err != nil {
		return buildCacheKey{}, false
	}

	goMods := make(map[string]struct{})
	for _, pkg := range pkgs {
		if pkg.Module != nil && pkg.Module.GoMod != "" && (pkg.Module.Main || !pkg.DepOnly) {
			goMods[pkg.Module.GoMod] = struct{}{}
		}
	}
	sortedMods := make([]string, 0, len(goMods))
	for m := range goMods {
		sortedMods = append(sortedMods, m)
	}
	sort.Strings(sortedMods)
	for _, goMod := range sortedMods {
		sum, err := hashFileSHA256(goMod)
		if err != nil {
			return buildCacheKey{}, false
		}
		writeField("gomod")
		writeField(sum)
		goSum := filepath.Join(filepath.Dir(goMod), "go.sum")
		if sumHash, err := hashFileSHA256(goSum); err == nil {
			writeField("gosum")
			writeField(sumHash)
		} else if errors.Is(err, os.ErrNotExist) {
			writeField("gosum")
			writeField("")
		} else {
			return buildCacheKey{}, false
		}
	}

	for _, pkg := range pkgs {
		writeField("pkg")
		writeField(pkg.ImportPath)
		writeField(strconv.FormatBool(pkg.DepOnly))
		immutable := pkg.Standard || (pkg.Module != nil && !pkg.Module.Main && pkg.Module.Replace == nil)
		if immutable && pkg.BuildID != "" {
			writeField("buildid")
			writeField(pkg.BuildID)
			continue
		}
		if pkg.Dir == "" {
			return buildCacheKey{}, false
		}
		writeField("go")
		if err := hashPkgFiles(writeField, pkg.Dir, pkg.GoFiles); err != nil {
			return buildCacheKey{}, false
		}
		writeField("embed")
		if err := hashPkgFiles(writeField, pkg.Dir, pkg.EmbedFiles); err != nil {
			return buildCacheKey{}, false
		}
	}

	return buildCacheKey{
		dir:    dir,
		key:    hex.EncodeToString(h.Sum(nil)),
		target: target,
	}, true
}

func queryGoToolchainEnv(workingDir string) (goToolchainEnv, error) {
	cmd := exec.Command("go", "env", "-json", "GOVERSION", "GOROOT") //nolint:gosec // invokes active Go toolchain
	cmd.Dir = workingDir
	out, err := cmd.Output()
	if err != nil {
		return goToolchainEnv{}, err
	}
	var env goToolchainEnv
	if err := json.Unmarshal(out, &env); err != nil {
		return goToolchainEnv{}, err
	}
	env.GoVersion = strings.TrimSpace(env.GoVersion)
	env.GOROOT = strings.TrimSpace(env.GOROOT)
	if env.GoVersion == "" || env.GOROOT == "" {
		return goToolchainEnv{}, errors.New("incomplete go env output")
	}
	return env, nil
}

func goListPackages(workingDir string, patterns, tags []string) ([]listPackage, error) {
	args := []string{"list", "-e", "-json", "-export", "-deps"}
	if len(tags) > 0 {
		args = append(args, "-tags="+strings.Join(tags, ","))
	}
	if overlayPath, cleanup, err := writeHideGeneratedOverlay(workingDir, patterns); err == nil && overlayPath != "" {
		defer cleanup()
		args = append(args, "-overlay="+overlayPath)
	}
	args = append(args, patterns...)

	cmd := exec.Command("go", args...) //nolint:gosec // invokes the Go toolchain with caller package patterns
	cmd.Dir = workingDir
	out, err := cmd.Output()
	if err != nil {
		return nil, err
	}

	dec := json.NewDecoder(bytes.NewReader(out))
	var pkgs []listPackage
	for {
		var pkg listPackage
		err := dec.Decode(&pkg)
		if errors.Is(err, io.EOF) {
			break
		}
		if err != nil {
			return nil, err
		}
		pkgs = append(pkgs, pkg)
	}
	return pkgs, nil
}

// writeHideGeneratedOverlay hides existing ruraq-owned zbpf.go files from go list
// so imports introduced by zbpf.go do not change the package graph between builds.
func writeHideGeneratedOverlay(workingDir string, patterns []string) (string, func(), error) {
	if allGoFiles(patterns) {
		return "", nil, nil
	}
	dirs, err := candidateLocalPackageDirs(workingDir, patterns)
	if err != nil || len(dirs) == 0 {
		return "", nil, err
	}
	replace := make(map[string]string)
	for _, d := range dirs {
		goFile := filepath.Join(d, generatedGoFileName)
		info, statErr := os.Lstat(goFile)
		if statErr != nil || info.IsDir() || info.Mode()&os.ModeSymlink != 0 {
			continue
		}
		if _, owned, parseErr := parseOwnedGeneratedGo(goFile); parseErr == nil && owned {
			replace[goFile] = ""
		}
	}
	if len(replace) == 0 {
		return "", nil, nil
	}
	f, err := os.CreateTemp("", "ruraq-list-overlay-*.json")
	if err != nil {
		return "", nil, err
	}
	path := f.Name()
	err = json.NewEncoder(f).Encode(struct {
		Replace map[string]string `json:"Replace"`
	}{Replace: replace})
	closeErr := f.Close()
	if err != nil || closeErr != nil {
		_ = os.Remove(path)
		return "", nil, errors.Join(err, closeErr)
	}
	return path, func() { _ = os.Remove(path) }, nil
}

func hashBTFInput(writeField func(string), workingDir, rawPath string) error {
	if rawPath == "" {
		writeField("btf-default")
		writeField(defaultKernelBTFSHA256())
		return nil
	}
	p := rawPath
	if !filepath.IsAbs(p) {
		p = filepath.Join(workingDir, p)
	}
	info, err := os.Stat(p)
	if err != nil {
		return err
	}
	if !info.IsDir() {
		sum, err := hashFileSHA256(p)
		if err != nil {
			return err
		}
		writeField("btf-file")
		writeField(sum)
		return nil
	}
	entries, err := os.ReadDir(p)
	if err != nil {
		return err
	}
	writeField("btf-dir")
	for _, e := range entries {
		if e.IsDir() {
			continue
		}
		sum, err := hashFileSHA256(filepath.Join(p, e.Name()))
		if err != nil {
			return err
		}
		writeField(e.Name())
		writeField(sum)
	}
	return nil
}

func hashPkgFiles(writeField func(string), dir string, files []string) error {
	sorted := append([]string(nil), files...)
	sort.Strings(sorted)
	for _, name := range sorted {
		if isRuraqGeneratedArtifact(name) {
			continue
		}
		sum, err := hashFileSHA256(filepath.Join(dir, name))
		if err != nil {
			return err
		}
		writeField(name)
		writeField(sum)
	}
	return nil
}

func isRuraqGeneratedArtifact(name string) bool {
	return filepath.Base(name) == generatedGoFileName || strings.HasSuffix(name, ".bpf.o")
}

func readCacheTar(dir, key string) ([]cacheEntry, bool) {
	f, err := os.Open(filepath.Join(dir, key+".tar"))
	if err != nil {
		return nil, false
	}
	defer func() { _ = f.Close() }()

	tr := tar.NewReader(f)
	seen := make(map[string]bool)
	var entries []cacheEntry
	for {
		hdr, err := tr.Next()
		if errors.Is(err, io.EOF) {
			break
		}
		if err != nil {
			return nil, false
		}
		if hdr.Typeflag != tar.TypeReg && hdr.Typeflag != 0 {
			return nil, false
		}
		if hdr.Name == "" || hdr.Name == "." || hdr.Name == ".." || hdr.Name != filepath.Base(hdr.Name) || strings.ContainsAny(hdr.Name, `/\`) || seen[hdr.Name] {
			return nil, false
		}
		data, err := io.ReadAll(tr)
		if err != nil || int64(len(data)) != hdr.Size {
			return nil, false
		}
		seen[hdr.Name] = true
		entries = append(entries, cacheEntry{name: hdr.Name, data: data})
	}
	if len(entries) == 0 {
		return nil, false
	}
	return entries, true
}

func writeCacheTar(dir, key string, entries []cacheEntry) error {
	if len(entries) == 0 {
		return nil
	}
	sorted := append([]cacheEntry(nil), entries...)
	sort.Slice(sorted, func(i, j int) bool {
		return sorted[i].name < sorted[j].name
	})
	if err := os.MkdirAll(dir, 0o755); err != nil { //nolint:gosec // dir is the user-configured cache directory
		return err
	}
	f, err := os.CreateTemp(dir, ".tmp-*")
	if err != nil {
		return err
	}
	tmpPath := f.Name()
	renamed := false
	defer func() {
		if !renamed {
			_ = os.Remove(tmpPath) //nolint:gosec // tmpPath was created by os.CreateTemp in dir
		}
	}()

	tw := tar.NewWriter(f)
	for _, e := range sorted {
		hdr := &tar.Header{
			Name: e.name,
			Mode: 0o644,
			Size: int64(len(e.data)),
		}
		if err := tw.WriteHeader(hdr); err != nil {
			_ = tw.Close()
			_ = f.Close()
			return err
		}
		if _, err := tw.Write(e.data); err != nil {
			_ = tw.Close()
			_ = f.Close()
			return err
		}
	}
	if err := tw.Close(); err != nil {
		_ = f.Close()
		return err
	}
	if err := f.Close(); err != nil {
		return err
	}
	if err := os.Rename(tmpPath, filepath.Join(dir, key+".tar")); err != nil { //nolint:gosec // key is a hex SHA-256 digest
		return err
	}
	renamed = true
	return nil
}

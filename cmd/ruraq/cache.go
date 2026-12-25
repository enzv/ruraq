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
	"go/ast"
	"go/scanner"
	"go/token"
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

type buildCandidate struct {
	pkg      listPackage
	cacheKey string
}

type buildDiscovery struct {
	cacheDir        string
	candidates      []buildCandidate
	emptyOwned      []emptyOwnedPackage
	uncachedTargets []listPackage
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
	Imports    []string    `json:"Imports"`
	Deps       []string    `json:"Deps"`
	Module     *listModule `json:"Module"`
	Error      *struct {
		Err string
	} `json:"Error"`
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

// fileHasRuraqDirective reports whether path contains a lexical //ruraq:
// directive comment without constructing an AST.
func fileHasRuraqDirective(path string) (bool, error) {
	src, err := os.ReadFile(path) //nolint:gosec // path originates from go list or go vet unit config
	if err != nil {
		return false, err
	}
	if !bytes.Contains(src, []byte("//ruraq:")) {
		return false, nil
	}
	fset := token.NewFileSet()
	file := fset.AddFile(path, fset.Base(), len(src))
	var s scanner.Scanner
	s.Init(file, src, nil, scanner.ScanComments)
	for {
		pos, tok, lit := s.Scan()
		if tok == token.EOF {
			return false, nil
		}
		if tok == token.COMMENT {
			if dir, ok := ast.ParseDirective(pos, lit); ok && dir.Tool == "ruraq" {
				return true, nil
			}
		}
	}
}

func isBPFCandidate(pkg listPackage) (bool, error) {
	if slices.Contains(pkg.Imports, "ruraq.dev") {
		return true, nil
	}
	if pkg.Dir == "" {
		return false, nil
	}
	for _, name := range pkg.GoFiles {
		if name == generatedGoFileName {
			continue
		}
		hasDir, err := fileHasRuraqDirective(filepath.Join(pkg.Dir, name))
		if err != nil {
			return false, err
		}
		if hasDir {
			return true, nil
		}
	}
	return false, nil
}

type goModHash struct {
	mod string
	sum string
}

func normalizeBuildTags(buildTags []string) []string {
	tags := append([]string(nil), buildTags...)
	slices.Sort(tags)
	return slices.Compact(tags)
}

func cacheHashPrefix(workingDir string, opts buildOptions, tags []string) ([]byte, bool) {
	exeHash, err := executableSHA256()
	if err != nil {
		return nil, false
	}
	tcEnv, err := queryGoToolchainEnvFunc(workingDir)
	if err != nil {
		return nil, false
	}

	var buf bytes.Buffer
	writeField := func(s string) {
		_, _ = buf.WriteString(s)
		_ = buf.WriteByte(0)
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
		return nil, false
	}
	return buf.Bytes(), true
}

func hashPackageClosure(prefix []byte, pkgs []listPackage, goModCache map[string]goModHash) (string, *listPackage, bool) {
	sorted := append([]listPackage(nil), pkgs...)
	sort.Slice(sorted, func(i, j int) bool {
		if sorted[i].ImportPath != sorted[j].ImportPath {
			return sorted[i].ImportPath < sorted[j].ImportPath
		}
		return sorted[i].Dir < sorted[j].Dir
	})

	var target *listPackage
	for i := range sorted {
		if !sorted[i].DepOnly {
			if target != nil {
				return "", nil, false
			}
			target = &sorted[i]
		}
	}
	if target == nil || target.Dir == "" || len(target.GoFiles) == 0 {
		return "", nil, false
	}

	h := sha256.New()
	_, _ = h.Write(prefix)
	writeField := func(s string) {
		_, _ = io.WriteString(h, s)
		_, _ = h.Write([]byte{0})
	}

	goMods := make(map[string]struct{})
	for _, pkg := range sorted {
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
		mh, cached := goModCache[goMod]
		if !cached {
			sum, err := hashFileSHA256(goMod)
			if err != nil {
				return "", nil, false
			}
			mh.mod = sum
			goSum := filepath.Join(filepath.Dir(goMod), "go.sum")
			if sumHash, err := hashFileSHA256(goSum); err == nil {
				mh.sum = sumHash
			} else if !errors.Is(err, os.ErrNotExist) {
				return "", nil, false
			}
			if goModCache != nil {
				goModCache[goMod] = mh
			}
		}
		writeField("gomod")
		writeField(mh.mod)
		writeField("gosum")
		writeField(mh.sum)
	}

	for _, pkg := range sorted {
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
			return "", nil, false
		}
		writeField("go")
		if err := hashPkgFiles(writeField, pkg.Dir, pkg.GoFiles); err != nil {
			return "", nil, false
		}
		writeField("embed")
		if err := hashPkgFiles(writeField, pkg.Dir, pkg.EmbedFiles); err != nil {
			return "", nil, false
		}
	}

	return hex.EncodeToString(h.Sum(nil)), target, true
}

func computeBuildCacheKey(workingDir string, opts buildOptions, buildTags []string) (buildCacheKey, bool) {
	dir := resolveCacheDir()
	if dir == "" || isMultiplePackageRequest(opts.patterns) {
		return buildCacheKey{}, false
	}
	tags := normalizeBuildTags(buildTags)
	prefix, ok := cacheHashPrefix(workingDir, opts, tags)
	if !ok {
		return buildCacheKey{}, false
	}
	var overlayPath string
	if path, cleanup, err := writeHideGeneratedOverlay(workingDir, opts.patterns); err == nil && path != "" {
		defer cleanup()
		overlayPath = path
	}
	pkgs, err := runGoList(workingDir, true, opts.patterns, tags, overlayPath)
	if err != nil {
		return buildCacheKey{}, false
	}
	key, target, ok := hashPackageClosure(prefix, pkgs, nil)
	if !ok {
		return buildCacheKey{}, false
	}
	return buildCacheKey{
		dir:    dir,
		key:    key,
		target: target,
	}, true
}

// discoverBuildTargets performs two-phase discovery for package patterns:
// Phase 1 runs lightweight go list without -export or -deps to identify BPF
// candidates and previously managed packages, and Phase 2 computes individual
// per-candidate cache keys with a single scoped go list -export -deps call.
func discoverBuildTargets(workingDir string, opts buildOptions, buildTags []string, checkEmptyOwned bool) (buildDiscovery, bool, error) {
	if allGoFiles(opts.patterns) {
		return buildDiscovery{}, false, nil
	}
	tags := normalizeBuildTags(buildTags)
	var phase1Overlay string
	if path, cleanup, err := writeHideGeneratedOverlay(workingDir, opts.patterns); err == nil && path != "" {
		defer cleanup()
		phase1Overlay = path
	}

	roots, err := runGoList(workingDir, false, opts.patterns, tags, phase1Overlay)
	if err != nil {
		return buildDiscovery{}, false, nil
	}

	multiplePackageRequest := isMultiplePackageRequest(opts.patterns)
	disc := buildDiscovery{
		cacheDir: resolveCacheDir(),
	}
	for _, pkg := range roots {
		if pkg.Error != nil {
			disc.uncachedTargets = append(disc.uncachedTargets, pkg)
			continue
		}
		candidate, candErr := isBPFCandidate(pkg)
		if candErr != nil {
			disc.uncachedTargets = append(disc.uncachedTargets, pkg)
			continue
		}
		if candidate {
			disc.candidates = append(disc.candidates, buildCandidate{pkg: pkg})
			continue
		}
		if !multiplePackageRequest {
			disc.uncachedTargets = append(disc.uncachedTargets, pkg)
			continue
		}
		if checkEmptyOwned {
			owned, ownedErr := findEmptyOwnedPackage(pkg.ImportPath, pkg.Dir)
			if ownedErr != nil {
				return buildDiscovery{}, false, ownedErr
			}
			if owned != nil {
				disc.emptyOwned = append(disc.emptyOwned, *owned)
			}
		}
	}

	if disc.cacheDir != "" && len(disc.candidates) > 0 {
		if prefix, ok := cacheHashPrefix(workingDir, opts, tags); ok {
			candidatePaths := make([]string, 0, len(disc.candidates))
			candidateDirs := make([]string, 0, len(disc.candidates))
			for _, cand := range disc.candidates {
				if cand.pkg.ImportPath != "" {
					candidatePaths = append(candidatePaths, cand.pkg.ImportPath)
				}
				if cand.pkg.Dir != "" {
					candidateDirs = append(candidateDirs, cand.pkg.Dir)
				}
			}
			if len(candidatePaths) == len(disc.candidates) {
				var phase2Overlay string
				if path, cleanup, ovErr := writeHideGeneratedOverlayForDirs(candidateDirs); ovErr == nil && path != "" {
					defer cleanup()
					phase2Overlay = path
				}
				if closurePkgs, listErr := runGoList(workingDir, true, candidatePaths, tags, phase2Overlay); listErr == nil {
					byImportPath := make(map[string]listPackage, len(closurePkgs))
					for _, p := range closurePkgs {
						byImportPath[p.ImportPath] = p
					}
					goModCache := make(map[string]goModHash)
					for i := range disc.candidates {
						ip := disc.candidates[i].pkg.ImportPath
						root, exists := byImportPath[ip]
						if !exists {
							continue
						}
						disc.candidates[i].pkg = root
						closure := make([]listPackage, 0, 1+len(root.Deps))
						rootCopy := root
						rootCopy.DepOnly = false
						closure = append(closure, rootCopy)
						complete := true
						for _, depPath := range root.Deps {
							if depPath == ip {
								continue
							}
							dep, depOK := byImportPath[depPath]
							if !depOK {
								complete = false
								break
							}
							dep.DepOnly = true
							closure = append(closure, dep)
						}
						if complete {
							if key, _, hashed := hashPackageClosure(prefix, closure, goModCache); hashed {
								disc.candidates[i].cacheKey = key
							}
						}
					}
				}
			}
		}
	}

	return disc, true, nil
}

func packagePatternForListPackage(workingDir string, pkg listPackage) string {
	if pkg.Dir != "" {
		if rel, err := filepath.Rel(workingDir, pkg.Dir); err == nil && filepath.IsLocal(rel) {
			if rel == "." {
				return "."
			}
			return "./" + filepath.ToSlash(rel)
		}
	}
	if pkg.ImportPath != "" {
		return pkg.ImportPath
	}
	return pkg.Dir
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

func runGoList(workingDir string, exportDeps bool, patterns, tags []string, overlayPath string) ([]listPackage, error) {
	args := []string{"list", "-e", "-json"}
	if exportDeps {
		args = append(args, "-export", "-deps")
	}
	if len(tags) > 0 {
		args = append(args, "-tags="+strings.Join(tags, ","))
	}
	if overlayPath != "" {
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
	return writeHideGeneratedOverlayForDirs(dirs)
}

func writeHideGeneratedOverlayForDirs(dirs []string) (string, func(), error) {
	replace := make(map[string]string)
	for _, d := range dirs {
		if d == "" {
			continue
		}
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

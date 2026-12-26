// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

import (
	"archive/tar"
	"bytes"
	"crypto/sha256"
	"encoding/hex"
	"errors"
	"go/ast"
	"go/parser"
	"go/scanner"
	"go/token"
	"io"
	"io/fs"
	"os"
	"path/filepath"
	"runtime"
	"slices"
	"sort"
	"strconv"
	"strings"
	"sync"

	compiler "ruraq.dev/internal"
	"ruraq.dev/internal/loader"
)

const defaultKernelBTFPath = "/sys/kernel/btf/vmlinux"

type cacheEntry struct {
	name string
	data []byte
}

type buildCacheKey struct {
	dir    string
	key    string
	target *loader.DiscoveredPackage
}

type buildCandidate struct {
	pkg      *loader.DiscoveredPackage
	cacheKey string
}

type buildDiscovery struct {
	cacheDir        string
	closure         *loader.LoadedClosure
	candidates      []buildCandidate
	emptyOwned      []emptyOwnedPackage
	uncachedTargets []*loader.DiscoveredPackage
}

type goToolchainEnv = loader.ToolchainEnv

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
	src, err := os.ReadFile(path) //nolint:gosec // path originates from package discovery or go vet unit config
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

func isBPFCandidate(pkg *loader.DiscoveredPackage) (bool, error) {
	if pkg == nil {
		return false, nil
	}
	if slices.Contains(pkg.Imports, "ruraq.dev") {
		return true, nil
	}
	for _, path := range pkg.GoFiles {
		if filepath.Base(path) == generatedGoFileName {
			continue
		}
		fullPath := path
		if !filepath.IsAbs(fullPath) && pkg.Dir != "" {
			fullPath = filepath.Join(pkg.Dir, fullPath)
		}
		hasDir, err := fileHasRuraqDirective(fullPath)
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

func hashPackageClosure(prefix []byte, pkgs []*loader.DiscoveredPackage, goModCache map[string]goModHash, exportHashCache map[string]string) (string, *loader.DiscoveredPackage, bool) {
	sorted := append([]*loader.DiscoveredPackage(nil), pkgs...)
	sort.Slice(sorted, func(i, j int) bool {
		if sorted[i].ImportPath != sorted[j].ImportPath {
			return sorted[i].ImportPath < sorted[j].ImportPath
		}
		return sorted[i].Dir < sorted[j].Dir
	})

	var target *loader.DiscoveredPackage
	for _, pkg := range sorted {
		if pkg == nil {
			return "", nil, false
		}
		if !pkg.DepOnly {
			if target != nil {
				return "", nil, false
			}
			target = pkg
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
		if immutable && pkg.ExportFile != "" {
			sum, cached := exportHashCache[pkg.ExportFile]
			if !cached {
				var err error
				sum, err = hashFileSHA256(pkg.ExportFile)
				if err != nil {
					return "", nil, false
				}
				if exportHashCache != nil {
					exportHashCache[pkg.ExportFile] = sum
				}
			}
			writeField("export")
			writeField(sum)
			continue
		}
		if pkg.Standard && len(pkg.GoFiles) == 0 && len(pkg.EmbedFiles) == 0 {
			writeField("std-builtin")
			continue
		}
		if pkg.Dir == "" && len(pkg.GoFiles) == 0 {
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

func loadFileListClosure(comp *compiler.Compiler, workingDir string, opts buildOptions, buildTags []string) (buildCacheKey, *loader.LoadedClosure, bool) {
	tags := normalizeBuildTags(buildTags)
	closure, err := comp.LoadClosurePackages(workingDir, opts.patterns, tags, nil)
	if err != nil {
		return buildCacheKey{}, nil, false
	}
	roots := closure.Roots()
	if len(roots) != 1 || roots[0] == nil || roots[0].HasErrors {
		return buildCacheKey{}, nil, false
	}
	if _, ok := closureCoversPackages(closure, roots); !ok {
		return buildCacheKey{}, nil, false
	}
	dir := resolveCacheDir()
	if dir == "" {
		return buildCacheKey{}, closure, false
	}
	prefix, ok := cacheHashPrefix(workingDir, opts, tags)
	if !ok {
		return buildCacheKey{}, closure, false
	}
	closurePkgs, exists := closure.ClosureFor(roots[0].ImportPath)
	if !exists {
		return buildCacheKey{}, closure, false
	}
	key, target, ok := hashPackageClosure(prefix, closurePkgs, nil, make(map[string]string))
	if !ok {
		return buildCacheKey{}, closure, false
	}
	return buildCacheKey{
		dir:    dir,
		key:    key,
		target: target,
	}, closure, true
}

// discoverBuildTargets discovers BPF build targets and computes per-package
// cache keys using comp's unified package loader. Single-package builds issue a
// single ClosureMode load and reuse the returned LoadedClosure on cache misses.
// Multi-package builds run lightweight DiscoverMode first to filter candidates,
// then issue one ClosureMode load for the matched candidates.
func discoverBuildTargets(comp *compiler.Compiler, workingDir string, opts buildOptions, buildTags []string, checkEmptyOwned bool) (buildDiscovery, bool, error) {
	if allGoFiles(opts.patterns) {
		return buildDiscovery{}, false, nil
	}
	tags := normalizeBuildTags(buildTags)
	multiplePackageRequest := isMultiplePackageRequest(opts.patterns)
	disc := buildDiscovery{
		cacheDir: resolveCacheDir(),
	}

	if !multiplePackageRequest {
		overlay, _ := buildHideGeneratedOverlay(workingDir, opts.patterns)
		closure, err := comp.LoadClosurePackages(workingDir, opts.patterns, tags, overlay)
		if err != nil {
			return buildDiscovery{}, false, nil
		}
		roots := closure.Roots()
		if len(roots) == 0 {
			return buildDiscovery{}, false, nil
		}
		disc.closure = closure
		for _, pkg := range roots {
			if pkg == nil {
				continue
			}
			if pkg.ImportPath == "" || pkg.Dir == "" || len(pkg.GoFiles) == 0 {
				disc.uncachedTargets = append(disc.uncachedTargets, pkg)
				continue
			}
			candidate, candErr := isBPFCandidate(pkg)
			if candErr != nil || !candidate {
				disc.uncachedTargets = append(disc.uncachedTargets, pkg)
				continue
			}
			disc.candidates = append(disc.candidates, buildCandidate{pkg: pkg})
		}
		populateCandidateCacheKeys(&disc, workingDir, opts, tags)
		return disc, true, nil
	}

	phase1Overlay, _ := buildHideGeneratedOverlay(workingDir, opts.patterns)
	roots, err := comp.DiscoverPackages(workingDir, opts.patterns, tags, phase1Overlay)
	if err != nil {
		return buildDiscovery{}, false, nil
	}

	for _, pkg := range roots {
		if pkg == nil {
			continue
		}
		if pkg.HasErrors {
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

	if len(disc.candidates) > 0 {
		candidatePatterns := make([]string, 0, len(disc.candidates))
		candidateDirs := make([]string, 0, len(disc.candidates))
		for _, cand := range disc.candidates {
			if p := packagePatternForDiscovered(workingDir, cand.pkg); p != "" {
				candidatePatterns = append(candidatePatterns, p)
			}
			if cand.pkg.Dir != "" {
				candidateDirs = append(candidateDirs, cand.pkg.Dir)
			}
		}
		if len(candidatePatterns) == len(disc.candidates) {
			phase2Overlay, _ := buildHideGeneratedOverlayForDirs(candidateDirs)
			if closure, loadErr := comp.LoadClosurePackages(workingDir, candidatePatterns, tags, phase2Overlay); loadErr == nil {
				disc.closure = closure
				for i := range disc.candidates {
					if updated := closure.PackageByPath(disc.candidates[i].pkg.ImportPath); updated != nil {
						disc.candidates[i].pkg = updated
					}
				}
				populateCandidateCacheKeys(&disc, workingDir, opts, tags)
			}
		}
	}

	return disc, true, nil
}

func populateCandidateCacheKeys(disc *buildDiscovery, workingDir string, opts buildOptions, tags []string) {
	if disc.cacheDir == "" || disc.closure == nil || len(disc.candidates) == 0 {
		return
	}
	prefix, ok := cacheHashPrefix(workingDir, opts, tags)
	if !ok {
		return
	}
	goModCache := make(map[string]goModHash)
	exportHashCache := make(map[string]string)
	for i := range disc.candidates {
		ip := disc.candidates[i].pkg.ImportPath
		closurePkgs, exists := disc.closure.ClosureFor(ip)
		if !exists {
			continue
		}
		if key, _, hashed := hashPackageClosure(prefix, closurePkgs, goModCache, exportHashCache); hashed {
			disc.candidates[i].cacheKey = key
		}
	}
}

func packagePatternForDiscovered(workingDir string, pkg *loader.DiscoveredPackage) string {
	if pkg == nil {
		return ""
	}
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

func closureCoversPackages(closure *loader.LoadedClosure, pkgs []*loader.DiscoveredPackage) ([]string, bool) {
	if closure == nil || len(pkgs) == 0 {
		return nil, false
	}
	roots := closure.Roots()
	rootByPath := make(map[string]bool, len(roots))
	rootByDir := make(map[string]bool, len(roots))
	for _, r := range roots {
		if r == nil {
			continue
		}
		if r.ImportPath != "" {
			rootByPath[r.ImportPath] = true
		}
		if r.Dir != "" {
			rootByDir[r.Dir] = true
		}
	}
	dirs := make([]string, 0, len(pkgs))
	seen := make(map[string]bool, len(pkgs))
	for _, p := range pkgs {
		if p == nil || p.HasErrors {
			return nil, false
		}
		for _, depPath := range p.Deps {
			if dep := closure.PackageByPath(depPath); dep != nil && dep.HasErrors {
				return nil, false
			}
		}
		var key string
		switch {
		case p.Dir != "" && rootByDir[p.Dir]:
			key = p.Dir
		case p.ImportPath != "" && rootByPath[p.ImportPath]:
			key = p.ImportPath
		default:
			return nil, false
		}
		if !seen[key] {
			seen[key] = true
			dirs = append(dirs, key)
		}
	}
	return dirs, true
}

func queryGoToolchainEnv(workingDir string) (goToolchainEnv, error) {
	return loader.ResolveToolchainEnv(workingDir)
}

// parseOwnedGeneratedGo checks whether goFilePath is an ruraq-generated zbpf.go
// and returns the relative paths referenced by its //go:embed directives.
func parseOwnedGeneratedGo(goFilePath string) (embedPaths []string, owned bool, err error) {
	fset := token.NewFileSet()
	file, err := parser.ParseFile(fset, goFilePath, nil, parser.ParseComments)
	if err != nil {
		return nil, false, err
	}
	if !ast.IsGenerated(file) {
		return nil, false, nil
	}

	hasHeader := false
	for _, group := range file.Comments {
		if group.Pos() < file.Package {
			for _, comment := range group.List {
				if strings.TrimSpace(comment.Text) == generatedGoHeader {
					hasHeader = true
				}
			}
		}
		for _, comment := range group.List {
			if p, ok := strings.CutPrefix(strings.TrimSpace(comment.Text), "//go:embed "); ok {
				p = strings.TrimSpace(p)
				if p != "" {
					embedPaths = append(embedPaths, p)
				}
			}
		}
	}
	if !hasHeader {
		return nil, false, nil
	}
	return embedPaths, true, nil
}

// buildBootstrapOverlay strips //go:embed directives from existing ruraq-owned
// zbpf.go files so package loading succeeds even when embedded ELF artifacts
// are missing or stale.
func buildBootstrapOverlay(workingDir string, patterns []string) (map[string][]byte, error) {
	dirs, err := candidateLocalPackageDirs(workingDir, patterns)
	if err != nil {
		return nil, err
	}
	return buildBootstrapOverlayForDirs(dirs)
}

func buildBootstrapOverlayForDirs(dirs []string) (map[string][]byte, error) {
	return buildGeneratedOverlayForDirs(dirs, false)
}

// buildHideGeneratedOverlay constructs an in-memory go/packages overlay that
// replaces owned zbpf.go files with minimal package stubs (avoiding EOF parse
// errors and preventing generated imports from altering the package graph
// between builds) and stubs pure userspace main.go loaders for bootstrapping.
func buildHideGeneratedOverlay(workingDir string, patterns []string) (map[string][]byte, error) {
	if allGoFiles(patterns) {
		return nil, nil
	}
	dirs, err := candidateLocalPackageDirs(workingDir, patterns)
	if err != nil || len(dirs) == 0 {
		return nil, err
	}
	return buildHideGeneratedOverlayForDirs(dirs)
}

func buildHideGeneratedOverlayForDirs(dirs []string) (map[string][]byte, error) {
	return buildGeneratedOverlayForDirs(dirs, true)
}

func buildGeneratedOverlayForDirs(dirs []string, hide bool) (map[string][]byte, error) {
	overlay := make(map[string][]byte)
	seen := make(map[string]bool, len(dirs))
	for _, d := range dirs {
		if d == "" {
			continue
		}
		absDir, err := filepath.Abs(d)
		if err != nil {
			absDir = d
		}
		if seen[absDir] {
			continue
		}
		seen[absDir] = true

		// Stub out pure userspace main.go loaders that reference generated
		// BPFObjects/LoadBPF* (including from sibling plugin subpackages)
		// without importing ruraq.dev so `go generate` succeeds cleanly even
		// on a fresh checkout or partial regeneration.
		mainPath := filepath.Join(absDir, "main.go")
		if stub, ok := bootstrapMissingGeneratedMain(mainPath); ok {
			overlay[mainPath] = stub
		}

		goFile := filepath.Join(absDir, generatedGoFileName)
		info, statErr := os.Lstat(goFile)
		if statErr != nil || info.IsDir() || info.Mode()&os.ModeSymlink != 0 {
			continue
		}
		if _, owned, parseErr := parseOwnedGeneratedGo(goFile); parseErr != nil || !owned {
			continue
		}
		if hide {
			pkgName, nameErr := packageNameOfFile(goFile)
			if nameErr != nil || pkgName == "" {
				continue
			}
			overlay[goFile] = []byte("package " + pkgName + "\n")
			continue
		}
		stub, stubErr := bootstrapEBPFGoFile(goFile)
		if stubErr != nil {
			return nil, stubErr
		}
		if stub != nil {
			overlay[goFile] = stub
		}
	}
	if len(overlay) == 0 {
		return nil, nil
	}
	return overlay, nil
}

func candidateLocalPackageDirs(workingDir string, patterns []string) ([]string, error) {
	if len(patterns) == 0 {
		patterns = []string{"."}
	}
	seen := make(map[string]bool)
	var dirs []string
	addDir := func(d string) {
		abs, err := filepath.Abs(d)
		if err != nil {
			return
		}
		if !seen[abs] {
			seen[abs] = true
			dirs = append(dirs, abs)
		}
	}

	for _, pattern := range patterns {
		if filepath.Ext(pattern) == ".go" {
			continue
		}
		recursive := strings.HasSuffix(pattern, "/...") || pattern == "..."
		base := pattern
		if recursive {
			base = strings.TrimSuffix(base, "/...")
			if base == "..." || base == "" {
				base = "."
			}
		}
		if !filepath.IsAbs(base) && !strings.HasPrefix(base, ".") {
			if _, err := os.Stat(filepath.Join(workingDir, base)); err != nil {
				continue
			}
		}
		target := base
		if !filepath.IsAbs(target) {
			target = filepath.Join(workingDir, target)
		}
		info, err := os.Stat(target)
		if err != nil || !info.IsDir() {
			continue
		}
		if !recursive {
			addDir(target)
			continue
		}
		_ = filepath.WalkDir(target, func(p string, d fs.DirEntry, walkErr error) error {
			if walkErr != nil {
				return nil
			}
			if !d.IsDir() {
				return nil
			}
			name := d.Name()
			if p != target && (strings.HasPrefix(name, ".") || strings.HasPrefix(name, "_") || name == "testdata" || name == "vendor") {
				return filepath.SkipDir
			}
			addDir(p)
			return nil
		})
	}
	sort.Strings(dirs)
	return dirs, nil
}

// bootstrapMissingGeneratedMain returns a minimal package stub when main.go is
// a pure userspace loader referencing generated BPFObjects/LoadBPF* symbols
// before zbpf.go has been generated on a fresh checkout.
func bootstrapMissingGeneratedMain(mainPath string) ([]byte, bool) {
	raw, err := os.ReadFile(mainPath)
	if err != nil {
		return nil, false
	}
	text := string(raw)
	if strings.Contains(text, `"ruraq.dev"`) {
		return nil, false
	}
	if !strings.Contains(text, "BPFObjects") && !strings.Contains(text, "LoadBPF") {
		return nil, false
	}
	fset := token.NewFileSet()
	file, err := parser.ParseFile(fset, mainPath, raw, 0)
	if err != nil || file.Name == nil {
		return nil, false
	}
	return []byte("package " + file.Name.Name + "\n"), true
}

func packageNameOfFile(path string) (string, error) {
	fset := token.NewFileSet()
	file, err := parser.ParseFile(fset, path, nil, parser.PackageClauseOnly)
	if err != nil || file.Name == nil {
		return "", err
	}
	return file.Name.Name, nil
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
	type pkgFile struct {
		rel  string
		full string
	}
	resolved := make([]pkgFile, 0, len(files))
	for _, name := range files {
		full := name
		if !filepath.IsAbs(full) && dir != "" {
			full = filepath.Join(dir, full)
		}
		rel := name
		if dir != "" {
			if r, err := filepath.Rel(dir, full); err == nil {
				rel = r
			} else {
				rel = filepath.Base(full)
			}
		}
		rel = filepath.ToSlash(rel)
		if isRuraqGeneratedArtifact(rel) {
			continue
		}
		resolved = append(resolved, pkgFile{rel: rel, full: full})
	}
	sort.Slice(resolved, func(i, j int) bool {
		return resolved[i].rel < resolved[j].rel
	})
	for _, f := range resolved {
		sum, err := hashFileSHA256(f.full)
		if err != nil {
			return err
		}
		writeField(f.rel)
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

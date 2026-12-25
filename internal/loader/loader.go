// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

// Package loader provides Go package loading, on-demand SSA hydration, AST
// directive parsing, static global initialization, and SSA-to-MIR construction
// for the Ruraq compiler frontend.
package loader

import (
	"bytes"
	"errors"
	"fmt"
	"go/ast"
	"go/build"
	"go/importer"
	"go/parser"
	"go/scanner"
	"go/token"
	"go/types"
	"io"
	"log/slog"
	"os"
	"path/filepath"
	"runtime"
	"slices"
	"sort"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
	"time"

	"golang.org/x/tools/go/analysis"
	"golang.org/x/tools/go/packages"
	"golang.org/x/tools/go/ssa"
	"golang.org/x/tools/go/ssa/ssautil"

	"ruraq.dev/internal/diag"
	"ruraq.dev/internal/mir"
)

// LoadMode is the standard go/packages load mode requested by Ruraq.
const LoadMode = packages.NeedName |
	packages.NeedFiles |
	packages.NeedCompiledGoFiles |
	packages.NeedImports |
	packages.NeedDeps |
	packages.NeedTypes |
	packages.NeedSyntax |
	packages.NeedTypesInfo |
	packages.NeedTypesSizes |
	packages.NeedEmbedFiles |
	packages.NeedEmbedPatterns

// DiscoverMode is the lightweight go/packages load mode used for Phase 1
// candidate discovery without computing transitive dependencies or export files.
const DiscoverMode = packages.NeedName |
	packages.NeedFiles |
	packages.NeedImports |
	packages.NeedModule

// ClosureMode is the go/packages load mode used for Phase 2 closure loading,
// resolving transitive dependencies and compiler export files while deferring
// source parsing and typechecking until compilation is required.
const ClosureMode = packages.NeedName |
	packages.NeedFiles |
	packages.NeedCompiledGoFiles |
	packages.NeedEmbedFiles |
	packages.NeedEmbedPatterns |
	packages.NeedImports |
	packages.NeedDeps |
	packages.NeedExportFile |
	packages.NeedTypesSizes |
	packages.NeedModule

// ToolchainEnv holds the resolved Go toolchain version and GOROOT directory.
type ToolchainEnv struct {
	GoVersion string
	GOROOT    string
}

type toolchainEnvKey struct {
	goroot string
	path   string
}

type toolchainEnvEntry struct {
	env ToolchainEnv
	err error
}

var (
	toolchainEnvMu    sync.RWMutex
	toolchainEnvCache = make(map[toolchainEnvKey]toolchainEnvEntry)
)

// ResolveToolchainEnv resolves the active Go toolchain version and GOROOT
// without spawning a subprocess. Results are memoized per (GOROOT, PATH)
// environment tuple.
func ResolveToolchainEnv(workingDir string) (ToolchainEnv, error) {
	_ = workingDir
	key := toolchainEnvKey{
		goroot: os.Getenv("GOROOT"),
		path:   os.Getenv("PATH"),
	}
	toolchainEnvMu.RLock()
	if cached, ok := toolchainEnvCache[key]; ok {
		toolchainEnvMu.RUnlock()
		return cached.env, cached.err
	}
	toolchainEnvMu.RUnlock()

	env, err := resolveToolchainEnvUncached(key.goroot, key.path)

	toolchainEnvMu.Lock()
	toolchainEnvCache[key] = toolchainEnvEntry{env: env, err: err}
	toolchainEnvMu.Unlock()
	return env, err
}

func resolveToolchainEnvUncached(envGOROOT, envPATH string) (ToolchainEnv, error) {
	goroot := strings.TrimSpace(envGOROOT)
	if goroot != "" {
		goroot = filepath.Clean(goroot)
	}
	if goroot == "" {
		goroot = findGOROOTInPATH(envPATH)
	}
	if goroot == "" {
		if candidate := strings.TrimSpace(build.Default.GOROOT); candidate != "" {
			goroot = filepath.Clean(candidate)
		}
	}
	if goroot == "" {
		if candidate := strings.TrimSpace(runtime.GOROOT()); candidate != "" {
			goroot = filepath.Clean(candidate)
		}
	}
	if goroot == "" {
		return ToolchainEnv{}, diag.Errorf("ruraq: could not determine GOROOT")
	}
	goVersion := readGOROOTVersion(goroot)
	if goVersion == "" {
		goVersion = strings.TrimSpace(runtime.Version())
	}
	if goVersion == "" {
		return ToolchainEnv{}, diag.Errorf("ruraq: could not determine Go toolchain version for %s", goroot)
	}
	return ToolchainEnv{
		GoVersion: goVersion,
		GOROOT:    goroot,
	}, nil
}

func findGOROOTInPATH(envPATH string) string {
	binName := "go"
	if runtime.GOOS == "windows" {
		binName = "go.exe"
	}
	for _, dir := range filepath.SplitList(envPATH) {
		if dir == "" {
			continue
		}
		candidate := filepath.Join(dir, binName)
		info, err := os.Stat(candidate)
		if err != nil || info.IsDir() {
			continue
		}
		if runtime.GOOS != "windows" && info.Mode()&0o111 == 0 {
			continue
		}
		realBin, err := filepath.EvalSymlinks(candidate)
		if err != nil {
			realBin = candidate
		}
		root := filepath.Clean(filepath.Join(realBin, "..", ".."))
		if isValidGOROOT(root) {
			return root
		}
	}
	return ""
}

func isValidGOROOT(root string) bool {
	if root == "" {
		return false
	}
	if info, err := os.Stat(filepath.Join(root, "VERSION")); err == nil && !info.IsDir() {
		return true
	}
	if info, err := os.Stat(filepath.Join(root, "src", "runtime")); err == nil && info.IsDir() {
		return true
	}
	return false
}

func readGOROOTVersion(goroot string) string {
	data, err := os.ReadFile(filepath.Join(goroot, "VERSION")) //nolint:gosec // goroot is resolved from toolchain environment
	if err != nil {
		return ""
	}
	line, _, _ := strings.Cut(string(data), "\n")
	return strings.TrimSpace(line)
}

// DiscoveredModule describes a Go module returned by DiscoverPackages or
// LoadClosurePackages without exposing go/packages types.
type DiscoveredModule struct {
	Path      string
	Main      bool
	Dir       string
	GoMod     string
	GoVersion string
	Replace   *DiscoveredModule
}

// DiscoveredPackage describes a Go package returned by DiscoverPackages or
// LoadClosurePackages. GoFiles, CompiledGoFiles, and EmbedFiles contain
// absolute paths as reported by go/packages.
type DiscoveredPackage struct {
	Dir             string
	ImportPath      string
	Name            string
	Standard        bool
	DepOnly         bool
	ExportFile      string
	GoFiles         []string
	CompiledGoFiles []string
	EmbedFiles      []string
	Imports         []string
	Deps            []string
	Module          *DiscoveredModule
	HasErrors       bool
	ErrorMsg        string
}

// LoadedClosure holds the raw go/packages roots and pre-extracted metadata
// views from a single ClosureMode load before source parsing or typechecking.
// Callers inspect flat metadata views to compute build cache keys and pass only
// cache-miss roots to MaterializeClosureSubset without triggering another load.
type LoadedClosure struct {
	dir           string
	buildTags     []string
	overlay       map[string][]byte
	explicitFiles []string
	rawRoots      []*packages.Package
	roots         []*DiscoveredPackage
	byImportPath  map[string]*DiscoveredPackage
	allPackages   []*DiscoveredPackage

	mu           sync.Mutex
	typechecked  map[*packages.Package]bool
	materialized map[*packages.Package]*CompiledPkg
}

// Roots returns the flat metadata views for the matched root packages in lc.
func (lc *LoadedClosure) Roots() []*DiscoveredPackage {
	if lc == nil {
		return nil
	}
	return lc.roots
}

// PackageByPath returns the flat metadata view for importPath across all roots
// and transitive dependencies in lc, or nil if not present.
func (lc *LoadedClosure) PackageByPath(importPath string) *DiscoveredPackage {
	if lc == nil {
		return nil
	}
	return lc.byImportPath[importPath]
}

// AllPackages returns flat metadata views for every unique package (roots and
// transitive dependencies) in lc in deterministic order.
func (lc *LoadedClosure) AllPackages() []*DiscoveredPackage {
	if lc == nil {
		return nil
	}
	return lc.allPackages
}

// ClosureFor returns the transitive package closure rooted at importPath with
// the root marked DepOnly=false and all transitive dependencies marked
// DepOnly=true. It returns false if importPath or any of its dependencies is
// missing from lc.
func (lc *LoadedClosure) ClosureFor(importPath string) ([]*DiscoveredPackage, bool) {
	if lc == nil {
		return nil, false
	}
	root := lc.byImportPath[importPath]
	if root == nil {
		return nil, false
	}
	closure := make([]*DiscoveredPackage, 0, 1+len(root.Deps))
	rootCopy := *root
	rootCopy.DepOnly = false
	closure = append(closure, &rootCopy)
	for _, depPath := range root.Deps {
		if depPath == importPath {
			continue
		}
		dep := lc.byImportPath[depPath]
		if dep == nil {
			return nil, false
		}
		depCopy := *dep
		depCopy.DepOnly = true
		closure = append(closure, &depCopy)
	}
	return closure, true
}

// ExplicitFiles returns any explicit .go files requested when lc was loaded.
func (lc *LoadedClosure) ExplicitFiles() []string {
	if lc == nil {
		return nil
	}
	return slices.Clone(lc.explicitFiles)
}

// BuildTags returns the normalized build tags used to load lc.
func (lc *LoadedClosure) BuildTags() []string {
	if lc == nil {
		return nil
	}
	return slices.Clone(lc.buildTags)
}

// NormalizeBuildTags returns a deterministically sorted, deduplicated slice of
// non-empty build tags. The input slice is not modified.
func NormalizeBuildTags(tags []string) []string {
	if len(tags) == 0 {
		return nil
	}
	cleaned := make([]string, 0, len(tags))
	for _, tag := range tags {
		tag = strings.TrimSpace(tag)
		if tag == "" {
			continue
		}
		cleaned = append(cleaned, tag)
	}
	if len(cleaned) == 0 {
		return nil
	}
	sort.Strings(cleaned)
	unique := cleaned[:0]
	for _, tag := range cleaned {
		if len(unique) == 0 || unique[len(unique)-1] != tag {
			unique = append(unique, tag)
		}
	}
	return unique
}

// PackageConfig constructs the standard go/packages.Config for loading Go
// packages from dir with normalized build tags and an optional file overlay.
func PackageConfig(dir string, tags []string, overlay map[string][]byte) *packages.Config {
	cfg := &packages.Config{
		Mode:    LoadMode,
		Dir:     dir,
		Tests:   false,
		Overlay: overlay,
		ParseFile: func(fset *token.FileSet, filename string, source []byte) (*ast.File, error) {
			return parser.ParseFile(fset, filename, source, parser.AllErrors|parser.ParseComments|parser.SkipObjectResolution)
		},
	}
	if normalized := NormalizeBuildTags(tags); len(normalized) != 0 {
		cfg.BuildFlags = []string{"-tags=" + strings.Join(normalized, ",")}
	}
	return cfg
}

type stdlibDirKey struct {
	pkgDir  string
	goarch  string
	tagsKey string
}

type stdlibDirEntry struct {
	files     []string
	hasSFiles bool
	err       error
}

type stdlibFileEntry struct {
	data []byte
	err  error
}

// stdlibSourceCache is a thread-safe read-only cache of $GOROOT/src file
// selections and raw source bytes shared across compilations in a PackageCache.
// AST nodes are never cached so parallel workers parse into independent FileSets.
type stdlibSourceCache struct {
	mu       sync.RWMutex
	dirs     map[stdlibDirKey]stdlibDirEntry
	files    map[string]stdlibFileEntry
	dirHits  atomic.Int64
	fileHits atomic.Int64
}

func newStdlibSourceCache() *stdlibSourceCache {
	return &stdlibSourceCache{
		dirs:  make(map[stdlibDirKey]stdlibDirEntry),
		files: make(map[string]stdlibFileEntry),
	}
}

func (sc *stdlibSourceCache) selectFiles(key stdlibDirKey, load func() ([]string, bool, error)) ([]string, bool, error) {
	if sc == nil {
		return load()
	}
	sc.mu.RLock()
	if entry, ok := sc.dirs[key]; ok {
		sc.dirHits.Add(1)
		sc.mu.RUnlock()
		return slices.Clone(entry.files), entry.hasSFiles, entry.err
	}
	sc.mu.RUnlock()

	files, hasSFiles, err := load()
	stored := stdlibDirEntry{
		files:     slices.Clone(files),
		hasSFiles: hasSFiles,
		err:       err,
	}

	sc.mu.Lock()
	if existing, ok := sc.dirs[key]; ok {
		sc.mu.Unlock()
		return slices.Clone(existing.files), existing.hasSFiles, existing.err
	}
	sc.dirs[key] = stored
	sc.mu.Unlock()
	return slices.Clone(stored.files), stored.hasSFiles, stored.err
}

func (sc *stdlibSourceCache) readFile(filename string) ([]byte, error) {
	if sc == nil {
		return os.ReadFile(filename) //nolint:gosec // filename originates from $GOROOT/src hydration
	}
	clean := filepath.Clean(filename)
	sc.mu.RLock()
	if entry, ok := sc.files[clean]; ok {
		sc.fileHits.Add(1)
		sc.mu.RUnlock()
		return entry.data, entry.err
	}
	sc.mu.RUnlock()

	data, err := os.ReadFile(clean) //nolint:gosec // filename originates from $GOROOT/src hydration
	stored := stdlibFileEntry{data: data, err: err}

	sc.mu.Lock()
	if existing, ok := sc.files[clean]; ok {
		sc.mu.Unlock()
		return existing.data, existing.err
	}
	sc.files[clean] = stored
	sc.mu.Unlock()
	return stored.data, stored.err
}

// PackageCache owns a thread-safe cache of loaded Go packages and their lazily
// built SSA representations so concurrent compilations share frontend work.
type PackageCache struct {
	mu                sync.Mutex
	sourcePackagePath string
	packages          map[PackageKey]*CompiledPkg
	loading           map[PackageKey]*packageLoad
	packageLoads      int
	sharedLoads       *atomic.Int64
	stdlibSources     *stdlibSourceCache
}

// NewPackageCache creates a PackageCache bound to sourcePackagePath.
func NewPackageCache(sourcePackagePath string) *PackageCache {
	return &PackageCache{
		sourcePackagePath: sourcePackagePath,
		packages:          make(map[PackageKey]*CompiledPkg),
		loading:           make(map[PackageKey]*packageLoad),
		sharedLoads:       &atomic.Int64{},
		stdlibSources:     newStdlibSourceCache(),
	}
}

func (c *PackageCache) sourceCache() *stdlibSourceCache {
	if c == nil {
		return nil
	}
	c.mu.Lock()
	if c.stdlibSources == nil {
		c.stdlibSources = newStdlibSourceCache()
	}
	sc := c.stdlibSources
	c.mu.Unlock()
	return sc
}

// NewChildView returns an isolated PackageCache view that shares load counters
// and the stdlib source cache with c while keeping its own package map for
// scoped or overlaid builds.
func (c *PackageCache) NewChildView() *PackageCache {
	if c == nil {
		return NewPackageCache("ruraq.dev")
	}
	c.mu.Lock()
	if c.sharedLoads == nil {
		c.sharedLoads = &atomic.Int64{}
		c.sharedLoads.Store(int64(c.packageLoads))
	}
	if c.stdlibSources == nil {
		c.stdlibSources = newStdlibSourceCache()
	}
	loads := c.sharedLoads
	sc := c.stdlibSources
	srcPath := c.sourcePackagePath
	c.mu.Unlock()
	return &PackageCache{
		sourcePackagePath: srcPath,
		packages:          make(map[PackageKey]*CompiledPkg),
		loading:           make(map[PackageKey]*packageLoad),
		sharedLoads:       loads,
		stdlibSources:     sc,
	}
}

func (c *PackageCache) addPackageLoad() {
	if c == nil {
		return
	}
	c.mu.Lock()
	if c.sharedLoads != nil {
		c.sharedLoads.Add(1)
	} else {
		c.packageLoads++
	}
	c.mu.Unlock()
}

// PackageLoadCount returns the total number of go/packages loads performed.
func (c *PackageCache) PackageLoadCount() int {
	if c == nil {
		return 0
	}
	c.mu.Lock()
	defer c.mu.Unlock()
	if c.sharedLoads != nil {
		return int(c.sharedLoads.Load())
	}
	return c.packageLoads
}

// CachedPackageCount returns the number of cached packages.
func (c *PackageCache) CachedPackageCount() int {
	if c == nil {
		return 0
	}
	c.mu.Lock()
	defer c.mu.Unlock()
	return len(c.packages)
}

// HasRetainedSSA reports whether any cached package currently holds built SSA state.
func (c *PackageCache) HasRetainedSSA() bool {
	if c == nil {
		return false
	}
	c.mu.Lock()
	defer c.mu.Unlock()
	for _, pkg := range c.packages {
		pkg.ssaMu.Lock()
		retained := pkg.ssaPackages != nil || pkg.ssaByTypes != nil || pkg.ssaBuilt
		pkg.ssaMu.Unlock()
		if retained {
			return true
		}
	}
	return false
}

// ReleaseSSA drops cached SSA graphs owned by c.
func (c *PackageCache) ReleaseSSA() {
	if c == nil {
		return
	}
	c.mu.Lock()
	loaded := make([]*CompiledPkg, 0, len(c.packages))
	for _, pkg := range c.packages {
		loaded = append(loaded, pkg)
	}
	c.mu.Unlock()
	for _, pkg := range loaded {
		pkg.ReleaseSSA()
	}
}

// LoadPackage loads and caches the package containing absPath with buildTags.
func (c *PackageCache) LoadPackage(absPath string, buildTags []string, logger *slog.Logger) (*CompiledPkg, error) {
	started := time.Now()
	dir := filepath.Dir(absPath)
	key := PackageKeyFor(dir, buildTags)

	c.mu.Lock()
	if c.packages == nil {
		c.packages = make(map[PackageKey]*CompiledPkg)
	}
	if c.loading == nil {
		c.loading = make(map[PackageKey]*packageLoad)
	}
	if cached := c.packages[key]; cached != nil {
		c.mu.Unlock()
		pkg := ""
		if cached.Root != nil {
			pkg = cached.Root.PkgPath
		}
		logger.Debug("package loaded from cache", "pkg", pkg, "dir", dir, "cached", true, "duration", time.Since(started))
		return cached, nil
	}
	if inflight := c.loading[key]; inflight != nil {
		c.mu.Unlock()
		<-inflight.done
		if inflight.err != nil {
			return nil, inflight.err
		}
		pkg := ""
		if inflight.loaded != nil && inflight.loaded.Root != nil {
			pkg = inflight.loaded.Root.PkgPath
		}
		logger.Debug("package loaded from cache", "pkg", pkg, "dir", dir, "cached", true, "duration", time.Since(started))
		return inflight.loaded, nil
	}
	inflight := &packageLoad{done: make(chan struct{})}
	c.loading[key] = inflight
	c.mu.Unlock()

	loadedPackages, err := LoadCompilePackages(absPath, buildTags, c.sourcePackagePath)
	var loaded *CompiledPkg
	if err == nil {
		loaded = &CompiledPkg{
			Loaded:      loadedPackages,
			BuildTags:   NormalizeBuildTags(buildTags),
			sourceCache: c.sourceCache(),
		}
		if len(loadedPackages) == 1 {
			loaded.Root = loadedPackages[0]
			loaded.Sources = NewSourcePackageMap(loadedPackages)
		}
	}

	c.mu.Lock()
	if err == nil {
		if cached := c.packages[key]; cached != nil {
			loaded = cached
		} else {
			c.packages[key] = loaded
			if c.sharedLoads != nil {
				c.sharedLoads.Add(1)
			} else {
				c.packageLoads++
			}
		}
	}
	inflight.loaded = loaded
	inflight.err = err
	delete(c.loading, key)
	close(inflight.done)
	c.mu.Unlock()
	if err != nil {
		return nil, err
	}
	pkg := ""
	files := 0
	if loaded != nil && loaded.Root != nil {
		pkg = loaded.Root.PkgPath
		files = len(loaded.Root.CompiledGoFiles)
	}
	logger.Debug("package loaded", "pkg", pkg, "dir", dir, "cached", false, "files", files, "duration", time.Since(started))
	return loaded, nil
}

// LoadPackagePatterns loads all packages matched by patterns in dir with optional overlay.
func (c *PackageCache) LoadPackagePatterns(dir string, patterns, buildTags []string, overlay map[string][]byte, logger *slog.Logger) ([]*CompiledPkg, error) {
	started := time.Now()
	resolvedDir, err := filepath.Abs(dir)
	if err != nil {
		return nil, diag.Wrap("resolve package directory", err)
	}
	if len(patterns) == 0 {
		patterns = []string{"."}
	}
	if len(overlay) == 0 && len(patterns) == 1 && patterns[0] == "." {
		key := PackageKeyFor(resolvedDir, buildTags)
		c.mu.Lock()
		cached, ok := c.packages[key]
		c.mu.Unlock()
		if ok {
			logger.Debug("package pattern loaded from cache", "pkg", cached.Root.PkgPath, "dir", resolvedDir, "cached", true, "duration", time.Since(started))
			return []*CompiledPkg{cached}, nil
		}
	}
	resolvedOverlay := make(map[string][]byte, len(overlay))
	for path, content := range overlay {
		resolvedOverlay[path] = content
	}
	resolvedPatterns, fileOverlay, explicitFiles, loadDir, err := PackageInputs(resolvedDir, patterns)
	if err != nil {
		return nil, err
	}
	for path, content := range fileOverlay {
		if _, exists := resolvedOverlay[path]; !exists {
			resolvedOverlay[path] = content
		}
	}
	roots, err := LoadGoPackages(loadDir, resolvedPatterns, buildTags, resolvedOverlay, c.sourcePackagePath)
	if err != nil {
		return nil, err
	}
	if err := CollectUnconditionalPackageErrors(roots); err != nil {
		return nil, err
	}
	unique := UniqueListedPackages(roots)
	if len(unique) == 0 {
		return nil, diag.Errorf("no Go packages matched %s", strings.Join(patterns, ", "))
	}
	loaded := make([]*CompiledPkg, 0, len(unique))
	for _, pkg := range unique {
		if pkg == nil || pkg.Types == nil {
			continue
		}
		if len(explicitFiles) != 0 {
			for _, file := range explicitFiles {
				if !ContainsCompiledGoFile(pkg.CompiledGoFiles, file) {
					return nil, diag.Errorf("file %s is not included in loaded package %s", file, pkg.PkgPath)
				}
			}
		}
		compiled := &CompiledPkg{
			Loaded:      []*packages.Package{pkg},
			Root:        pkg,
			Sources:     NewSourcePackageMap([]*packages.Package{pkg}),
			BuildTags:   NormalizeBuildTags(buildTags),
			sourceCache: c.sourceCache(),
		}
		loaded = append(loaded, compiled)
		if len(resolvedOverlay) == 0 && len(explicitFiles) == 0 && len(pkg.Syntax) != 0 {
			if file := FirstCompiledFile(pkg); file != "" {
				key := PackageKeyFor(filepath.Dir(file), buildTags)
				c.mu.Lock()
				if _, exists := c.packages[key]; !exists {
					c.packages[key] = compiled
				}
				c.mu.Unlock()
			}
		}
	}
	c.addPackageLoad()
	logger.Debug("package patterns loaded", "dir", resolvedDir, "patterns", strings.Join(patterns, ","), "packages", len(loaded), "duration", time.Since(started))
	return loaded, nil
}

// DiscoverPackages runs a lightweight Phase 1 go/packages load using
// DiscoverMode (without NeedDeps or NeedExportFile) and returns flat metadata
// for every matched root package.
func DiscoverPackages(dir string, patterns, buildTags []string, overlay map[string][]byte) ([]*DiscoveredPackage, error) {
	return discoverPackagesRaw(dir, patterns, buildTags, overlay)
}

// DiscoverPackages runs a lightweight Phase 1 go/packages load using
// DiscoverMode and increments c's package load count.
func (c *PackageCache) DiscoverPackages(dir string, patterns, buildTags []string, overlay map[string][]byte) ([]*DiscoveredPackage, error) {
	pkgs, err := discoverPackagesRaw(dir, patterns, buildTags, overlay)
	if err != nil {
		return nil, err
	}
	c.addPackageLoad()
	return pkgs, nil
}

// LoadClosurePackages runs a Phase 2 go/packages load using ClosureMode
// (including NeedDeps and NeedExportFile) without parsing or typechecking
// source files, returning an opaque LoadedClosure suitable for cache key
// computation and lazy subset materialization.
func LoadClosurePackages(dir string, patterns, buildTags []string, overlay map[string][]byte) (*LoadedClosure, error) {
	return loadClosurePackagesRaw(dir, patterns, buildTags, overlay)
}

// LoadClosurePackages runs a Phase 2 go/packages load using ClosureMode and
// increments c's package load count.
func (c *PackageCache) LoadClosurePackages(dir string, patterns, buildTags []string, overlay map[string][]byte) (*LoadedClosure, error) {
	closure, err := loadClosurePackagesRaw(dir, patterns, buildTags, overlay)
	if err != nil {
		return nil, err
	}
	c.addPackageLoad()
	return closure, nil
}

// MaterializeClosureSubset typechecks and caches only the selected subset of
// roots from closure without issuing any additional go/packages load. Passing
// rootDirs == nil materializes every root in closure; keys in rootDirs may be
// package directories or import paths.
func (c *PackageCache) MaterializeClosureSubset(closure *LoadedClosure, rootDirs map[string]bool, logger *slog.Logger) ([]*CompiledPkg, error) {
	if closure == nil {
		return nil, diag.Errorf("ruraq: nil package closure")
	}
	if logger == nil {
		logger = slog.New(slog.DiscardHandler)
	}
	started := time.Now()

	closure.mu.Lock()
	defer closure.mu.Unlock()

	if rootDirs != nil && len(rootDirs) == 0 {
		return nil, nil
	}

	var selected []*packages.Package
	if rootDirs == nil {
		selected = append(selected, closure.rawRoots...)
	} else {
		canonDirs := make(map[string]bool, len(rootDirs))
		for key, want := range rootDirs {
			if !want {
				continue
			}
			canonDirs[key] = true
			if abs, err := filepath.Abs(key); err == nil {
				canonDirs[filepath.Clean(abs)] = true
				if resolved, resolveErr := filepath.EvalSymlinks(abs); resolveErr == nil {
					canonDirs[filepath.Clean(resolved)] = true
				}
			}
		}
		for _, pkg := range closure.rawRoots {
			if pkg == nil {
				continue
			}
			if matchesClosureRoot(pkg, rootDirs, canonDirs) {
				selected = append(selected, pkg)
			}
		}
	}
	selected = UniqueListedPackages(selected)
	if len(selected) == 0 {
		return nil, nil
	}
	if err := CollectUnconditionalPackageErrors(selected); err != nil {
		return nil, err
	}

	sourcePkgPath := "ruraq.dev"
	if c != nil && c.sourcePackagePath != "" {
		sourcePkgPath = c.sourcePackagePath
	}
	if err := loadDependencyExportTypes(selected, sourcePkgPath); err != nil {
		return nil, err
	}
	if closure.typechecked == nil {
		closure.typechecked = make(map[*packages.Package]bool)
	}
	if err := typecheckLoadedPackagesWithMemo(selected, closure.overlay, sourcePkgPath, closure.typechecked); err != nil {
		return nil, err
	}
	if err := CollectUnconditionalPackageErrors(selected); err != nil {
		return nil, err
	}

	if closure.materialized == nil {
		closure.materialized = make(map[*packages.Package]*CompiledPkg, len(selected))
	}
	loaded := make([]*CompiledPkg, 0, len(selected))
	for _, pkg := range selected {
		if pkg == nil || pkg.Types == nil {
			continue
		}
		if len(closure.explicitFiles) != 0 {
			for _, file := range closure.explicitFiles {
				if !ContainsCompiledGoFile(pkg.CompiledGoFiles, file) {
					return nil, diag.Errorf("file %s is not included in loaded package %s", file, pkg.PkgPath)
				}
			}
		}
		compiled := closure.materialized[pkg]
		if compiled == nil {
			compiled = &CompiledPkg{
				Loaded:      []*packages.Package{pkg},
				Root:        pkg,
				Sources:     NewSourcePackageMap([]*packages.Package{pkg}),
				BuildTags:   slices.Clone(closure.buildTags),
				sourceCache: c.sourceCache(),
			}
			closure.materialized[pkg] = compiled
		} else if compiled.sourceCache == nil {
			compiled.sourceCache = c.sourceCache()
		}
		loaded = append(loaded, compiled)
		if c != nil && len(closure.overlay) == 0 && len(closure.explicitFiles) == 0 && len(pkg.Syntax) != 0 {
			if file := FirstCompiledFile(pkg); file != "" {
				key := PackageKeyFor(filepath.Dir(file), closure.buildTags)
				c.mu.Lock()
				if c.packages == nil {
					c.packages = make(map[PackageKey]*CompiledPkg)
				}
				if _, exists := c.packages[key]; !exists {
					c.packages[key] = compiled
				}
				c.mu.Unlock()
			}
		}
	}
	logger.Debug("closure subset materialized", "dir", closure.dir, "packages", len(loaded), "duration", time.Since(started))
	return loaded, nil
}

func matchesClosureRoot(pkg *packages.Package, rootDirs, canonDirs map[string]bool) bool {
	if pkg == nil {
		return false
	}
	if rootDirs[pkg.PkgPath] || rootDirs[pkg.Dir] {
		return true
	}
	dir := pkg.Dir
	if dir == "" {
		if file := FirstCompiledFile(pkg); file != "" {
			dir = filepath.Dir(file)
		}
	}
	if dir == "" {
		return false
	}
	if canonDirs[filepath.Clean(dir)] {
		return true
	}
	if abs, err := filepath.Abs(dir); err == nil {
		if canonDirs[filepath.Clean(abs)] {
			return true
		}
		if resolved, resolveErr := filepath.EvalSymlinks(abs); resolveErr == nil && canonDirs[filepath.Clean(resolved)] {
			return true
		}
	}
	return false
}

// RootSource returns the SourcePackage for the root of loaded.
func (loaded *CompiledPkg) RootSource() *SourcePackage {
	if loaded == nil || loaded.Root == nil {
		return nil
	}
	if src := loaded.Sources[loaded.Root.Types]; src != nil {
		return src
	}
	return &SourcePackage{Package: loaded.Root, Root: true}
}

// WalkImports traverses pkg and its transitive imports, invoking fn on each
// package once. When ensureSyntax is true and pkg's path matches targetPath,
// directive source ASTs are loaded on demand.
func (source *SourcePackage) WalkImports(targetPath string, fn func(pkg *SourcePackage) error) error {
	if source == nil || source.Package == nil {
		return nil
	}
	visited := make(map[*packages.Package]bool)
	var walk func(p *packages.Package) error
	walk = func(p *packages.Package) error {
		if p == nil || visited[p] {
			return nil
		}
		visited[p] = true
		if p.Types != nil && p.Types.Path() == targetPath {
			targetPkg := p
			if len(p.Syntax) == 0 {
				pCopy := *p
				if err := LoadPackageDirectiveSource(&pCopy, nil); err != nil {
					return err
				}
				targetPkg = &pCopy
			}
			if err := fn(&SourcePackage{Package: targetPkg}); err != nil {
				return err
			}
		}
		for _, dep := range p.Imports {
			if err := walk(dep); err != nil {
				return err
			}
		}
		return nil
	}
	return walk(source.Package)
}

// CheckReachableErrors filters deferred type errors on loaded against entries
// and records any tolerated function declarations so SSA building omits them.
func (loaded *CompiledPkg) CheckReachableErrors(entries []*types.Func) error {
	if loaded == nil {
		return nil
	}
	tolerated, err := CollectReachablePackageErrors(loaded.Loaded, entries)
	if err != nil {
		return err
	}
	loaded.RecordToleratedFuncs(tolerated)
	return nil
}

// CollectPackageErrors returns all package load/type errors on loaded.
func (loaded *CompiledPkg) CollectPackageErrors() error {
	if loaded == nil {
		return nil
	}
	return CollectPackageErrors(loaded.Loaded)
}

// CollectUnconditionalPackageErrors returns non-type load/parse errors on loaded.
func (loaded *CompiledPkg) CollectUnconditionalPackageErrors() error {
	if loaded == nil {
		return nil
	}
	return CollectUnconditionalPackageErrors(loaded.Loaded)
}

// FunctionPositions returns source positions for every top-level function in source.
func (source *SourcePackage) FunctionPositions() map[*types.Func]token.Position {
	if source == nil {
		return nil
	}
	return PackageFunctionPositions(source.Package)
}

// GoFileNames returns the compiled Go file names for source.
func (source *SourcePackage) GoFileNames() []string {
	if source == nil {
		return nil
	}
	return PackageGoFiles(source.Package)
}

// ImportPaths returns sorted import paths for source.
func (source *SourcePackage) ImportPaths() []string {
	if source == nil {
		return nil
	}
	return PackageImports(source.Package)
}

// SeedPackage inserts a preloaded package into the cache under key.
func (c *PackageCache) SeedPackage(key PackageKey, pkg *CompiledPkg) {
	if c == nil || pkg == nil {
		return
	}
	c.mu.Lock()
	defer c.mu.Unlock()
	c.packages[key] = pkg
}

// CollectLoadedUnconditionalErrors returns the first unconditional load/parse
// error across all loaded packages.
func CollectLoadedUnconditionalErrors(loaded []*CompiledPkg) error {
	roots := make([]*packages.Package, 0, len(loaded))
	for _, pkg := range loaded {
		if pkg != nil && pkg.Root != nil {
			roots = append(roots, pkg.Root)
		}
	}
	return CollectUnconditionalPackageErrors(roots)
}

// ListLoadedPackages loads packages matched by patterns in dir with optional
// overlay and returns their root SourcePackages.
func ListLoadedPackages(dir string, patterns, buildTags []string, overlay map[string][]byte, sourcePackagePath string) ([]*SourcePackage, error) {
	roots, err := LoadGoPackages(dir, patterns, buildTags, overlay, sourcePackagePath)
	if err != nil {
		return nil, err
	}
	if err := CollectUnconditionalPackageErrors(roots); err != nil {
		return nil, err
	}
	unique := UniqueListedPackages(roots)
	result := make([]*SourcePackage, 0, len(unique))
	for _, pkg := range unique {
		result = append(result, &SourcePackage{Package: pkg, Root: true})
	}
	return result, nil
}

// CollectPackageErrors returns all package load/type errors on source.
func (source *SourcePackage) CollectPackageErrors() error {
	if source == nil || source.Package == nil {
		return nil
	}
	return CollectPackageErrors([]*packages.Package{source.Package})
}

// CheckReachableErrors filters deferred type errors on source against entries.
func (source *SourcePackage) CheckReachableErrors(entries []*types.Func) error {
	if source == nil || source.Package == nil {
		return nil
	}
	_, err := CollectReachablePackageErrors([]*packages.Package{source.Package}, entries)
	return err
}

// FirstFile returns the first compiled Go file path for source.
func (source *SourcePackage) FirstFile() string {
	if source == nil {
		return ""
	}
	return FirstCompiledFile(source.Package)
}

func FindPackageByPath(roots []*packages.Package, pkgPath string) *packages.Package {
	var found *packages.Package
	packages.Visit(roots, func(pkg *packages.Package) bool {
		if found != nil || pkg == nil {
			return false
		}
		if pkg.PkgPath == pkgPath {
			found = pkg
			return false
		}
		return true
	}, nil)
	return found
}

type packageLoad struct {
	done   chan struct{}
	loaded *CompiledPkg
	err    error
}

type PackageKey struct {
	dir       string
	buildTags string
}

type CompiledPkg struct {
	Loaded           []*packages.Package
	Root             *packages.Package
	Sources          SourcePackageMap
	BuildTags        []string
	sourceCache      *stdlibSourceCache
	ssaMu            sync.Mutex
	ssaPackages      []*ssa.Package
	ssaByTypes       map[*types.Package]*ssa.Package
	builtSSAPackages map[*ssa.Package]bool
	toleratedFuncs   map[*ast.FuncDecl]bool
	ssaBuilt         bool
	mutationMu       sync.Mutex
	mutationsOK      bool
	mutations        map[*types.Var]bool
	mutationErr      error
}

func (loaded *CompiledPkg) RecordToleratedFuncs(tolerated map[*ast.FuncDecl]bool) {
	if loaded == nil || len(tolerated) == 0 {
		return
	}
	loaded.ssaMu.Lock()
	defer loaded.ssaMu.Unlock()
	if loaded.toleratedFuncs == nil {
		loaded.toleratedFuncs = make(map[*ast.FuncDecl]bool, len(tolerated))
	}
	for fn := range tolerated {
		loaded.toleratedFuncs[fn] = true
	}
}

// AnalyzerFunctions builds package-local SSA on demand directly from pass.
// Building directly without buildssa avoids running CFG/SSA construction on
// non-BPF packages and avoids ctrlflow no-return truncation after intrinsic
// userspace panics.
func AnalyzerFunctions(pass *analysis.Pass) []*ssa.Function {
	if pass == nil || pass.Pkg == nil || pass.Fset == nil || pass.TypesInfo == nil {
		return nil
	}
	prog := ssa.NewProgram(pass.Fset, ssa.InstantiateGenerics)
	created := make(map[*types.Package]bool)
	var addImports func(pkgs []*types.Package)
	addImports = func(pkgs []*types.Package) {
		for _, imp := range pkgs {
			if imp == nil || imp == types.Unsafe || imp == pass.Pkg || created[imp] {
				continue
			}
			created[imp] = true
			addImports(imp.Imports())
			prog.CreatePackage(imp, nil, nil, true)
		}
	}
	addImports(pass.Pkg.Imports())

	ssaPkg := prog.CreatePackage(pass.Pkg, pass.Files, pass.TypesInfo, true)
	ssaPkg.Build()

	var functions []*ssa.Function
	seen := make(map[*ssa.Function]bool)
	var addWithAnons func(f *ssa.Function)
	addWithAnons = func(f *ssa.Function) {
		if f == nil || seen[f] {
			return
		}
		seen[f] = true
		functions = append(functions, f)
		for _, anon := range f.AnonFuncs {
			addWithAnons(anon)
		}
	}
	for _, file := range pass.Files {
		if file == nil {
			continue
		}
		for _, decl := range file.Decls {
			fd, ok := decl.(*ast.FuncDecl)
			if !ok || fd.Name == nil {
				continue
			}
			fnObj, ok := pass.TypesInfo.Defs[fd.Name].(*types.Func)
			if !ok || fnObj == nil {
				continue
			}
			addWithAnons(prog.FuncValue(fnObj))
		}
	}
	var instantiated []*ssa.Function
	for fn := range ssautil.AllFunctions(prog) {
		if fn != nil && fn.Pkg == ssaPkg && fn.Origin() != nil && !seen[fn] {
			instantiated = append(instantiated, fn)
		}
	}
	sort.Slice(instantiated, func(i, j int) bool {
		return instantiated[i].RelString(nil) < instantiated[j].RelString(nil)
	})
	for _, fn := range instantiated {
		addWithAnons(fn)
	}
	return functions
}

func PackageKeyFor(dir string, buildTags []string) PackageKey {
	tags := append([]string(nil), buildTags...)
	sort.Strings(tags)
	uniqueTags := tags[:0]
	for _, tag := range tags {
		if len(uniqueTags) == 0 || uniqueTags[len(uniqueTags)-1] != tag {
			uniqueTags = append(uniqueTags, tag)
		}
	}
	absDir, err := filepath.Abs(dir)
	if err == nil {
		dir = absDir
	}
	if resolved, resolveErr := filepath.EvalSymlinks(dir); resolveErr == nil {
		dir = resolved
	}
	return PackageKey{
		dir:       filepath.Clean(dir),
		buildTags: strings.Join(uniqueTags, "\x00"),
	}
}

func (loaded *CompiledPkg) BuildSSA() (*ssa.Package, error) {
	if loaded == nil || loaded.Root == nil {
		return nil, diag.Errorf("ruraq: source file does not identify one package")
	}
	loaded.ssaMu.Lock()
	defer loaded.ssaMu.Unlock()
	if loaded.ssaPackages == nil {
		var program *ssa.Program
		var packages []*ssa.Package
		if packagesHaveSourceDependencies(loaded.Loaded) {
			program, packages = ssaPackagesFromLoaded(loaded.Loaded, loaded.toleratedFuncs)
		} else {
			program, packages = ssaPackagesFromExportData(loaded.Loaded, loaded.toleratedFuncs)
		}
		if program == nil || len(packages) == 0 {
			return nil, diag.Errorf("ruraq: could not construct package SSA")
		}
		loaded.ssaPackages = program.AllPackages()
		loaded.ssaByTypes = make(map[*types.Package]*ssa.Package, len(loaded.ssaPackages))
		loaded.builtSSAPackages = make(map[*ssa.Package]bool)
		for _, pkg := range loaded.ssaPackages {
			if pkg != nil && pkg.Pkg != nil {
				loaded.ssaByTypes[pkg.Pkg] = pkg
			}
		}
	}
	root := loaded.ssaByTypes[loaded.Root.Types]
	if root == nil {
		return nil, diag.Errorf("ruraq: could not construct SSA for package %s", loaded.Root.PkgPath)
	}
	return root, nil
}

// ssaPackagesFromLoaded constructs an SSA program over roots and their
// transitive dependencies without mutating any shared *packages.Package fields
// so concurrent compilations sharing a loaded package graph remain race-free.
func ssaPackagesFromLoaded(roots []*packages.Package, tolerated map[*ast.FuncDecl]bool) (*ssa.Program, []*ssa.Package) {
	if len(roots) == 0 || roots[0] == nil || roots[0].Fset == nil {
		return nil, nil
	}
	prog := ssa.NewProgram(roots[0].Fset, ssa.InstantiateGenerics)
	rootSet := make(map[*packages.Package]bool, len(roots))
	for _, p := range roots {
		if p != nil {
			rootSet[p] = true
		}
	}
	ssamap := make(map[*packages.Package]*ssa.Package)
	packages.Visit(roots, nil, func(p *packages.Package) {
		if p == nil || p.Types == nil {
			return
		}
		if p.IllTyped && (len(tolerated) == 0 || len(p.Syntax) == 0) {
			return
		}
		var files []*ast.File
		var info *types.Info
		if rootSet[p] || p.PkgPath != "ruraq.dev" {
			files = ssaSyntaxWithoutToleratedBodies(p.Syntax, tolerated)
			info = p.TypesInfo
		}
		ssamap[p] = prog.CreatePackage(p.Types, files, info, true)
	})
	ssapkgs := make([]*ssa.Package, 0, len(roots))
	for _, p := range roots {
		ssapkgs = append(ssapkgs, ssamap[p])
	}
	return prog, ssapkgs
}

func ssaSyntaxWithoutToleratedBodies(files []*ast.File, tolerated map[*ast.FuncDecl]bool) []*ast.File {
	if len(tolerated) == 0 || len(files) == 0 {
		return files
	}
	clonedFiles := make([]*ast.File, len(files))
	for i, file := range files {
		if file == nil {
			continue
		}
		changed := false
		for _, decl := range file.Decls {
			if fn, ok := decl.(*ast.FuncDecl); ok && tolerated[fn] && fn.Body != nil {
				changed = true
				break
			}
		}
		if !changed {
			clonedFiles[i] = file
			continue
		}
		fileCopy := *file
		declsCopy := make([]ast.Decl, len(file.Decls))
		for j, decl := range file.Decls {
			if fn, ok := decl.(*ast.FuncDecl); ok && tolerated[fn] && fn.Body != nil {
				fnCopy := *fn
				fnCopy.Body = nil
				declsCopy[j] = &fnCopy
				continue
			}
			declsCopy[j] = decl
		}
		fileCopy.Decls = declsCopy
		clonedFiles[i] = &fileCopy
	}
	return clonedFiles
}

func ssaPackagesFromExportData(roots []*packages.Package, tolerated map[*ast.FuncDecl]bool) (*ssa.Program, []*ssa.Package) {
	if len(roots) == 0 || roots[0] == nil || roots[0].Fset == nil {
		return nil, nil
	}
	program := ssa.NewProgram(roots[0].Fset, ssa.InstantiateGenerics)
	rootTypes := make(map[*types.Package]bool, len(roots))
	for _, root := range roots {
		if root != nil && root.Types != nil {
			rootTypes[root.Types] = true
		}
	}
	visited := make(map[*types.Package]bool)
	var addDependency func(*types.Package)
	addDependency = func(pkg *types.Package) {
		if pkg == nil || visited[pkg] || rootTypes[pkg] {
			return
		}
		visited[pkg] = true
		for _, imported := range pkg.Imports() {
			addDependency(imported)
		}
		if program.Package(pkg) == nil {
			program.CreatePackage(pkg, nil, nil, true)
		}
	}
	for _, root := range roots {
		if root == nil || root.Types == nil || root.Fset == nil {
			continue
		}
		for _, imported := range root.Types.Imports() {
			addDependency(imported)
		}
	}
	result := make([]*ssa.Package, 0, len(roots))
	for _, root := range roots {
		if root == nil || root.Types == nil {
			result = append(result, nil)
			continue
		}
		if program.Package(root.Types) == nil {
			syntax := ssaSyntaxWithoutToleratedBodies(root.Syntax, tolerated)
			result = append(result, program.CreatePackage(root.Types, syntax, root.TypesInfo, true))
		} else {
			result = append(result, program.Package(root.Types))
		}
	}
	return program, result
}

func (loaded *CompiledPkg) SSAPackage(pkg *types.Package) *ssa.Package {
	if loaded == nil || pkg == nil {
		return nil
	}
	loaded.ssaMu.Lock()
	defer loaded.ssaMu.Unlock()
	return loaded.ssaByTypes[pkg]
}

func (loaded *CompiledPkg) SSAPackageMap() map[*types.Package]*ssa.Package {
	loaded.ssaMu.Lock()
	defer loaded.ssaMu.Unlock()
	result := make(map[*types.Package]*ssa.Package, len(loaded.ssaByTypes))
	for pkg, ssaPackage := range loaded.ssaByTypes {
		result[pkg] = ssaPackage
	}
	return result
}

func packagesHaveSourceDependencies(roots []*packages.Package) bool {
	rootSet := make(map[*packages.Package]bool, len(roots))
	for _, root := range roots {
		if root != nil {
			rootSet[root] = true
		}
	}
	found := false
	packages.Visit(roots, nil, func(pkg *packages.Package) {
		if !rootSet[pkg] && pkg != nil && pkg.Types != nil && pkg.PkgPath != "ruraq.dev" && len(pkg.Syntax) != 0 {
			found = true
		}
	})
	return found
}

func (loaded *CompiledPkg) EnsureFunctionBuilt(function *ssa.Function) error {
	if loaded == nil || function == nil {
		return diag.Errorf("ruraq: cannot build a nil SSA function")
	}
	loaded.ssaMu.Lock()
	defer loaded.ssaMu.Unlock()
	if loaded.ssaPackages == nil {
		return diag.Errorf("ruraq: SSA package was released before function build")
	}
	owner := function.Pkg
	if owner == nil {
		if origin := function.Origin(); origin != nil {
			owner = origin.Pkg
		}
	}
	if owner == nil {
		if object, ok := function.Object().(*types.Func); ok && object.Pkg() != nil {
			owner = loaded.ssaByTypes[object.Pkg()]
		}
	}
	if owner == nil {
		return diag.Errorf("ruraq: SSA function %q has no owning package", function.Name())
	}
	if !loaded.builtSSAPackages[owner] {
		// x/tools/go/ssa exposes Package.Build, not Function.Build. Build each
		// source package once and keep the graph for subsequent package entries.
		owner.Build()
		loaded.builtSSAPackages[owner] = true
		if loaded.Root != nil && owner.Pkg == loaded.Root.Types {
			loaded.ssaBuilt = true
		}
	}
	return nil
}

func (loaded *CompiledPkg) ReleaseSSA() {
	if loaded == nil {
		return
	}
	loaded.ssaMu.Lock()
	defer loaded.ssaMu.Unlock()
	loaded.ssaPackages = nil
	loaded.ssaByTypes = nil
	loaded.builtSSAPackages = nil
	loaded.ssaBuilt = false
}

// SourcePackage keeps package identity and version metadata together. File
// versions are keyed by the exact syntax nodes returned by go/packages, while
// the module Go directive remains separate package metadata. In particular,
// neither value is inferred from an SSA function, which may not have source.
type SourcePackage struct {
	*packages.Package
	ModuleGoVersion string
	FileVersions    map[*ast.File]string
	Root            bool
	mirPkg          *mir.SourcePackage
}

// NewSyntheticSourcePackage constructs a SourcePackage backed by an in-memory
// go/packages view from MIR source metadata so callers outside internal/loader
// never need to import golang.org/x/tools/go/packages.
func NewSyntheticSourcePackage(pkg *mir.SourcePackage) *SourcePackage {
	if pkg == nil {
		return nil
	}
	return &SourcePackage{
		Package: &packages.Package{
			PkgPath:    pkg.PkgPath,
			Name:       pkg.Name,
			Dir:        pkg.Dir,
			GoFiles:    pkg.GoFiles,
			Fset:       pkg.Fset,
			Syntax:     pkg.Syntax,
			Types:      pkg.Types,
			TypesInfo:  pkg.TypesInfo,
			TypesSizes: pkg.TypesSizes,
		},
		ModuleGoVersion: pkg.ModuleGoVersion,
		FileVersions:    pkg.FileVersions,
		Root:            pkg.Root,
	}
}

func (source *SourcePackage) MIRSource() *mir.SourcePackage {
	if source == nil {
		return nil
	}
	if source.mirPkg != nil {
		return source.mirPkg
	}
	sp := &mir.SourcePackage{
		Dir:             source.Dir,
		ModuleGoVersion: source.ModuleGoVersion,
		FileVersions:    source.FileVersions,
		Root:            source.Root,
	}
	if source.Package != nil {
		sp.PkgPath = source.PkgPath
		sp.Name = source.Name
		if source.Module != nil {
			sp.ModulePath = source.Module.Path
			sp.ModuleDir = source.Module.Dir
		}
		if len(source.CompiledGoFiles) != 0 {
			sp.GoFiles = source.CompiledGoFiles
		} else {
			sp.GoFiles = source.GoFiles
		}
		sp.Fset = source.Fset
		sp.Syntax = source.Syntax
		sp.Types = source.Types
		sp.TypesInfo = source.TypesInfo
		sp.TypesSizes = source.TypesSizes
	}
	source.mirPkg = sp
	return sp
}

type SourcePackageMap map[*types.Package]*SourcePackage

func NewSourcePackageMap(roots []*packages.Package) SourcePackageMap {
	sources := make(SourcePackageMap)
	rootPackages := make(map[*types.Package]struct{}, len(roots))
	for _, pkg := range roots {
		if pkg != nil && pkg.Types != nil {
			rootPackages[pkg.Types] = struct{}{}
		}
	}
	packages.Visit(roots, nil, func(pkg *packages.Package) {
		if pkg.Types == nil {
			return
		}
		moduleGoVersion := ""
		if pkg.Module != nil {
			moduleGoVersion = pkg.Module.GoVersion
		}
		var fileVersions map[*ast.File]string
		if pkg.TypesInfo != nil {
			fileVersions = pkg.TypesInfo.FileVersions
		}
		_, root := rootPackages[pkg.Types]
		sources[pkg.Types] = &SourcePackage{
			Package:         pkg,
			ModuleGoVersion: moduleGoVersion,
			FileVersions:    fileVersions,
			Root:            root,
		}
	})
	return sources
}

func (source *SourcePackage) FileGoVersion(file *ast.File) (string, bool) {
	if source == nil {
		return "", false
	}
	version, ok := source.FileVersions[file]
	return version, ok
}

func CompilationSourceFilesIR(functions []*mir.Func, sourceRoot string) []string {
	root, err := filepath.Abs(sourceRoot)
	if err != nil {
		return nil
	}
	files := make(map[string]struct{})
	add := func(path string) {
		absolute, err := filepath.Abs(path)
		if err != nil {
			return
		}
		relative, err := filepath.Rel(root, absolute)
		if err == nil && filepath.IsLocal(relative) {
			files[absolute] = struct{}{}
		}
	}
	for _, function := range functions {
		if function == nil {
			continue
		}
		source := function.Source
		if source == nil {
			continue
		}
		for _, path := range source.GoFiles {
			add(path)
		}
	}
	add(filepath.Join(root, "go.mod"))
	add(filepath.Join(root, "go.sum"))
	result := make([]string, 0, len(files))
	for path := range files {
		if _, err := os.Stat(path); err == nil {
			result = append(result, path)
		}
	}
	sort.Strings(result)
	return result
}

func loadRawPackages(dir string, mode packages.LoadMode, patterns, buildTags []string, overlay map[string][]byte) ([]*packages.Package, error) {
	absDir, err := filepath.Abs(dir)
	if err != nil {
		return nil, diag.Wrap("resolve package directory", err)
	}
	if len(patterns) == 0 {
		patterns = []string{"."}
	}
	config := &packages.Config{
		Mode:    mode,
		Dir:     absDir,
		Tests:   false,
		Overlay: overlay,
		ParseFile: func(fset *token.FileSet, filename string, source []byte) (*ast.File, error) {
			return parser.ParseFile(fset, filename, source, parser.AllErrors|parser.ParseComments|parser.SkipObjectResolution)
		},
	}
	if normalized := NormalizeBuildTags(buildTags); len(normalized) != 0 {
		config.BuildFlags = []string{"-tags=" + strings.Join(normalized, ",")}
	}
	return packages.Load(config, patterns...)
}

func resolvePatternsWithOverlay(dir string, patterns []string, overlay map[string][]byte) (loadDir string, resolvedPatterns []string, resolvedOverlay map[string][]byte, explicitFiles []string, err error) {
	if dir == "" {
		dir = "."
	}
	absDir, err := filepath.Abs(dir)
	if err != nil {
		return "", nil, nil, nil, diag.Wrap("resolve package directory", err)
	}
	if len(patterns) == 0 {
		patterns = []string{"."}
	}
	resolvedOverlay = make(map[string][]byte, len(overlay))
	for path, content := range overlay {
		resolvedOverlay[path] = content
	}
	var fileOverlay map[string][]byte
	resolvedPatterns, fileOverlay, explicitFiles, loadDir, err = PackageInputs(absDir, patterns)
	if err != nil {
		return "", nil, nil, nil, err
	}
	for path, content := range fileOverlay {
		if _, exists := resolvedOverlay[path]; !exists {
			resolvedOverlay[path] = content
		}
	}
	return loadDir, resolvedPatterns, resolvedOverlay, explicitFiles, nil
}

func discoverPackagesRaw(dir string, patterns, buildTags []string, overlay map[string][]byte) ([]*DiscoveredPackage, error) {
	loadDir, resolvedPatterns, resolvedOverlay, _, err := resolvePatternsWithOverlay(dir, patterns, overlay)
	if err != nil {
		return nil, err
	}
	rawRoots, err := loadRawPackages(loadDir, DiscoverMode, resolvedPatterns, buildTags, resolvedOverlay)
	if err != nil {
		return nil, err
	}
	roots := UniqueListedPackages(append([]*packages.Package(nil), rawRoots...))
	gorootSrc := resolveGOROOTSrcForDiscovery(loadDir, roots)
	result := make([]*DiscoveredPackage, 0, len(roots))
	for _, pkg := range roots {
		if pkg == nil {
			continue
		}
		result = append(result, discoveredPackageFromRaw(pkg, false, gorootSrc, nil))
	}
	return result, nil
}

func loadClosurePackagesRaw(dir string, patterns, buildTags []string, overlay map[string][]byte) (*LoadedClosure, error) {
	loadDir, resolvedPatterns, resolvedOverlay, explicitFiles, err := resolvePatternsWithOverlay(dir, patterns, overlay)
	if err != nil {
		return nil, err
	}
	rawRoots, err := loadRawPackages(loadDir, ClosureMode, resolvedPatterns, buildTags, resolvedOverlay)
	if err != nil {
		return nil, err
	}
	roots := UniqueListedPackages(append([]*packages.Package(nil), rawRoots...))
	gorootSrc := resolveGOROOTSrcForDiscovery(loadDir, roots)

	rootSet := make(map[*packages.Package]bool, len(roots))
	for _, root := range roots {
		if root != nil {
			rootSet[root] = true
		}
	}

	depsMemo := make(map[*packages.Package][]string)
	computeDeps := func(start *packages.Package) []string {
		if cached, ok := depsMemo[start]; ok {
			return cached
		}
		seen := make(map[*packages.Package]bool)
		paths := make(map[string]struct{})
		var walk func(*packages.Package)
		walk = func(p *packages.Package) {
			if p == nil || seen[p] {
				return
			}
			seen[p] = true
			for _, imp := range p.Imports {
				if imp == nil {
					continue
				}
				if imp.PkgPath != "" && imp.PkgPath != start.PkgPath {
					paths[imp.PkgPath] = struct{}{}
				}
				walk(imp)
			}
		}
		walk(start)
		deps := make([]string, 0, len(paths))
		for p := range paths {
			deps = append(deps, p)
		}
		sort.Strings(deps)
		depsMemo[start] = deps
		return deps
	}

	byPtr := make(map[*packages.Package]*DiscoveredPackage)
	byImportPath := make(map[string]*DiscoveredPackage)
	var allPackages []*DiscoveredPackage

	packages.Visit(roots, func(pkg *packages.Package) bool {
		if pkg == nil {
			return false
		}
		if _, exists := byPtr[pkg]; exists {
			return false
		}
		dp := discoveredPackageFromRaw(pkg, !rootSet[pkg], gorootSrc, computeDeps(pkg))
		byPtr[pkg] = dp
		if dp.ImportPath != "" {
			if prev, exists := byImportPath[dp.ImportPath]; !exists || (prev.DepOnly && !dp.DepOnly) {
				byImportPath[dp.ImportPath] = dp
			}
		}
		allPackages = append(allPackages, dp)
		return true
	}, nil)

	sort.Slice(allPackages, func(i, j int) bool {
		if allPackages[i].ImportPath != allPackages[j].ImportPath {
			return allPackages[i].ImportPath < allPackages[j].ImportPath
		}
		return allPackages[i].Dir < allPackages[j].Dir
	})

	rootsView := make([]*DiscoveredPackage, 0, len(roots))
	for _, root := range roots {
		if dp := byPtr[root]; dp != nil {
			rootsView = append(rootsView, dp)
		}
	}

	return &LoadedClosure{
		dir:           loadDir,
		buildTags:     NormalizeBuildTags(buildTags),
		overlay:       resolvedOverlay,
		explicitFiles: explicitFiles,
		rawRoots:      roots,
		roots:         rootsView,
		byImportPath:  byImportPath,
		allPackages:   allPackages,
	}, nil
}

func resolveGOROOTSrcForDiscovery(dir string, roots []*packages.Package) string {
	if src := deriveGorootSrc(roots); src != "" {
		return src
	}
	if env, err := ResolveToolchainEnv(dir); err == nil && env.GOROOT != "" {
		return filepath.Join(env.GOROOT, "src")
	}
	return ""
}

func discoveredModuleFromRaw(mod *packages.Module) *DiscoveredModule {
	if mod == nil {
		return nil
	}
	return &DiscoveredModule{
		Path:      mod.Path,
		Main:      mod.Main,
		Dir:       mod.Dir,
		GoMod:     mod.GoMod,
		GoVersion: mod.GoVersion,
		Replace:   discoveredModuleFromRaw(mod.Replace),
	}
}

func discoveredPackageFromRaw(pkg *packages.Package, depOnly bool, gorootSrc string, deps []string) *DiscoveredPackage {
	dir := pkg.Dir
	if dir == "" {
		if file := FirstCompiledFile(pkg); file != "" {
			dir = filepath.Dir(file)
		}
	}
	var errMsg string
	if len(pkg.Errors) > 0 {
		msgs := make([]string, len(pkg.Errors))
		for i, e := range pkg.Errors {
			msgs[i] = e.Error()
		}
		errMsg = strings.Join(msgs, "; ")
	}
	return &DiscoveredPackage{
		Dir:             dir,
		ImportPath:      pkg.PkgPath,
		Name:            pkg.Name,
		Standard:        isStandardPackage(pkg, dir, gorootSrc),
		DepOnly:         depOnly,
		ExportFile:      pkg.ExportFile,
		GoFiles:         slices.Clone(pkg.GoFiles),
		CompiledGoFiles: slices.Clone(pkg.CompiledGoFiles),
		EmbedFiles:      slices.Clone(pkg.EmbedFiles),
		Imports:         PackageImports(pkg),
		Deps:            slices.Clone(deps),
		Module:          discoveredModuleFromRaw(pkg.Module),
		HasErrors:       len(pkg.Errors) > 0,
		ErrorMsg:        errMsg,
	}
}

func isStandardPackage(pkg *packages.Package, dir, gorootSrc string) bool {
	if pkg == nil || pkg.Module != nil {
		return false
	}
	if pkg.PkgPath == "unsafe" {
		return true
	}
	if gorootSrc != "" && dir != "" {
		return isUnderDir(dir, gorootSrc)
	}
	if pkg.PkgPath == "" {
		return false
	}
	first, _, _ := strings.Cut(pkg.PkgPath, "/")
	return !strings.Contains(first, ".")
}

func LoadCompilePackages(absPath string, buildTags []string, ruraqPackagePath string) ([]*packages.Package, error) {
	return LoadGoPackages(filepath.Dir(absPath), []string{"."}, buildTags, nil, ruraqPackagePath)
}

func LoadGoPackages(dir string, patterns, buildTags []string, overlay map[string][]byte, ruraqPackagePath string) ([]*packages.Package, error) {
	roots, err := loadRawPackages(dir, ClosureMode, patterns, buildTags, overlay)
	if err != nil {
		return nil, err
	}
	if err := loadDependencyExportTypes(roots, ruraqPackagePath); err != nil {
		return nil, err
	}
	if err := typecheckLoadedPackages(roots, overlay, ruraqPackagePath); err != nil {
		return nil, err
	}
	return roots, nil
}

// loadDependencyExportTypes hydrates imported package APIs from the export
// files already discovered by go/packages. Root and local source packages are
// checked exactly once by typecheckLoadedRoot below.
func loadDependencyExportTypes(roots []*packages.Package, ruraqPackagePath string) error {
	rootSet := make(map[*packages.Package]bool, len(roots))
	mainModules := make(map[string]bool)
	for _, root := range roots {
		if root != nil {
			rootSet[root] = true
			if root.Module != nil && root.Module.Main {
				mainModules[root.Module.Path] = true
			}
		}
	}
	isLocalSource := func(pkg *packages.Package) bool {
		if pkg == nil {
			return false
		}
		modulePath := ""
		if pkg.Module != nil {
			modulePath = pkg.Module.Path
		}
		localReplacement := pkg.Module != nil && pkg.Module.Replace != nil && pkg.Module.Replace.Dir != ""
		return (mainModules[modulePath] || localReplacement) &&
			pkg.PkgPath != ruraqPackagePath && pkg.PkgPath != "ruraq.dev" && len(pkg.CompiledGoFiles) != 0
	}
	exportByPath := make(map[string]string)
	packages.Visit(roots, func(pkg *packages.Package) bool {
		if pkg == nil {
			return false
		}
		if !rootSet[pkg] && !isLocalSource(pkg) && pkg.PkgPath != "" && pkg.ExportFile != "" {
			if _, exists := exportByPath[pkg.PkgPath]; !exists {
				exportByPath[pkg.PkgPath] = pkg.ExportFile
			}
		}
		return true
	}, nil)

	exportFset := token.NewFileSet()
	var activePkg *packages.Package
	lookup := func(path string) (io.ReadCloser, error) {
		if activePkg != nil && activePkg.PkgPath == path && activePkg.ExportFile != "" {
			return os.Open(activePkg.ExportFile)
		}
		if exp := exportByPath[path]; exp != "" {
			return os.Open(exp)
		}
		return nil, diag.Errorf("ruraq: dependency %q has no compiler export data", path)
	}
	gcImp := importer.ForCompiler(exportFset, "gc", lookup)

	state := make(map[*packages.Package]uint8)
	var visit func(*packages.Package) error
	visit = func(pkg *packages.Package) error {
		if pkg == nil || state[pkg] == 2 {
			return nil
		}
		if state[pkg] == 1 {
			return diag.Errorf("ruraq: import cycle while reading export data for %q", pkg.PkgPath)
		}
		state[pkg] = 1
		paths := make([]string, 0, len(pkg.Imports))
		for importPath := range pkg.Imports {
			paths = append(paths, importPath)
		}
		sort.Strings(paths)
		for _, importPath := range paths {
			if err := visit(pkg.Imports[importPath]); err != nil {
				return err
			}
		}
		if rootSet[pkg] || isLocalSource(pkg) {
			state[pkg] = 2
			return nil
		}
		if pkg.PkgPath == "unsafe" {
			pkg.Types = types.Unsafe
			state[pkg] = 2
			return nil
		}
		if pkg.Types != nil && pkg.Types.Complete() {
			state[pkg] = 2
			return nil
		}
		if pkg.ExportFile == "" {
			return diag.Errorf("ruraq: dependency %q has no compiler export data", pkg.PkgPath)
		}
		activePkg = pkg
		typesPackage, err := gcImp.Import(pkg.PkgPath)
		activePkg = nil
		if err != nil {
			return diag.Wrap(fmt.Sprintf("ruraq: decode export data for %q", pkg.PkgPath), err)
		}
		pkg.Types = typesPackage
		if pkg.PkgPath == ruraqPackagePath || pkg.PkgPath == "ruraq.dev" {
			installRURAQIntrinsicExportTypes(typesPackage)
		}
		state[pkg] = 2
		return nil
	}
	for _, root := range roots {
		if err := visit(root); err != nil {
			return err
		}
	}
	return nil
}

// installRURAQIntrinsicExportTypes restores the private concrete ReaderAt
// implementations omitted from export data. Their source bodies are compiler
// intrinsics; only the concrete named types and method sets are needed for
// static interface specialization.
func installRURAQIntrinsicExportTypes(pkg *types.Package) {
	if pkg == nil || pkg.Scope() == nil {
		return
	}
	installNamedMarkerType(pkg, "kernelSocket", types.NewStruct(nil, nil))
	installNamedMarkerType(pkg, "ksockCreateOpts", types.NewStruct(nil, nil))
	installNamedMarkerType(pkg, "ksockAddr", types.NewStruct(nil, nil))
	installNamedMarkerType(pkg, "fileDynptr", types.NewStruct(nil, nil))
	if pkg.Scope().Lookup("kernelFile") == nil {
		installReaderAtIntrinsicType(pkg, "kernelFile", nil)
	}
}

func installNamedMarkerType(pkg *types.Package, name string, underlying types.Type) {
	if pkg == nil || pkg.Scope().Lookup(name) != nil {
		return
	}
	object := types.NewTypeName(token.NoPos, pkg, name, nil)
	pkg.Scope().Insert(object)
	types.NewNamed(object, underlying, nil)
}

func installReaderAtIntrinsicType(pkg *types.Package, name string, fields []*types.Var) {
	object := types.NewTypeName(token.NoPos, pkg, name, nil)
	named := types.NewNamed(object, types.NewStruct(fields, nil), nil)
	pkg.Scope().Insert(object)
	receiver := types.NewVar(token.NoPos, pkg, "r", types.NewPointer(named))
	parameters := types.NewTuple(
		types.NewVar(token.NoPos, pkg, "p", types.NewSlice(types.Typ[types.Byte])),
		types.NewVar(token.NoPos, pkg, "off", types.Typ[types.Int64]),
	)
	results := types.NewTuple(
		types.NewVar(token.NoPos, pkg, "n", types.Typ[types.Int]),
		types.NewVar(token.NoPos, pkg, "err", types.Universe.Lookup("error").Type()),
	)
	signature := types.NewSignatureType(receiver, nil, nil, parameters, results, false)
	named.AddMethod(types.NewFunc(token.NoPos, pkg, "ReadAt", signature))
}

func rootHasRuraqDirective(root *packages.Package, overlay map[string][]byte) bool {
	for _, filename := range root.CompiledGoFiles {
		source, ok := packageOverlayFile(overlay, filename)
		if !ok {
			var err error
			source, err = os.ReadFile(filename) //nolint:gosec // filename comes from go/packages CompiledGoFiles
			if err != nil {
				// Conservatively retain the package so typecheckLoadedRoot reports the exact read error.
				return true
			}
		}
		if !bytes.Contains(source, []byte("//ruraq:")) {
			continue
		}
		fset := token.NewFileSet()
		file := fset.AddFile(filename, fset.Base(), len(source))
		var s scanner.Scanner
		s.Init(file, source, nil, scanner.ScanComments)
		for {
			pos, tok, lit := s.Scan()
			if tok == token.EOF {
				break
			}
			if tok == token.COMMENT {
				if dir, ok := ast.ParseDirective(pos, lit); ok && dir.Tool == "ruraq" {
					return true
				}
			}
		}
	}
	return false
}

func isBPFCandidateRoot(root *packages.Package, overlay map[string][]byte, ruraqPackagePath string) bool {
	if root == nil {
		return false
	}
	if root.PkgPath == ruraqPackagePath || root.PkgPath == "ruraq.dev" || len(root.Errors) > 0 {
		return true
	}
	if root.Imports[ruraqPackagePath] != nil || root.Imports["ruraq.dev"] != nil {
		return true
	}
	for _, imp := range root.Imports {
		if imp != nil && (imp.PkgPath == ruraqPackagePath || imp.PkgPath == "ruraq.dev") {
			return true
		}
	}
	return rootHasRuraqDirective(root, overlay)
}

func neededPackagesForTypecheck(roots []*packages.Package, overlay map[string][]byte, ruraqPackagePath string) map[*packages.Package]bool {
	needed := make(map[*packages.Package]bool)
	var mark func(*packages.Package)
	mark = func(pkg *packages.Package) {
		if pkg == nil || needed[pkg] {
			return
		}
		needed[pkg] = true
		for _, dep := range pkg.Imports {
			mark(dep)
		}
	}
	for _, root := range roots {
		if isBPFCandidateRoot(root, overlay, ruraqPackagePath) {
			mark(root)
		}
	}
	return needed
}

func typecheckLoadedPackages(roots []*packages.Package, overlay map[string][]byte, ruraqPackagePath string) error {
	return typecheckLoadedPackagesWithMemo(roots, overlay, ruraqPackagePath, nil)
}

func typecheckLoadedPackagesWithMemo(roots []*packages.Package, overlay map[string][]byte, ruraqPackagePath string, checked map[*packages.Package]bool) error {
	rootSet := make(map[*packages.Package]bool, len(roots))
	mainModules := make(map[string]bool)
	for _, root := range roots {
		if root == nil {
			continue
		}
		rootSet[root] = true
		if root.Module != nil && root.Module.Main {
			mainModules[root.Module.Path] = true
		}
	}
	// In multi-root batch loads (for example, ./...), skip parsing and
	// typechecking roots that neither import ruraq nor contain //ruraq:
	// directives, along with local dependencies reachable only from them.
	// Single-root loads are always explicitly requested and typechecked in full.
	var needed map[*packages.Package]bool
	if len(roots) > 1 {
		needed = neededPackagesForTypecheck(roots, overlay, ruraqPackagePath)
	}
	visited := make(map[*packages.Package]bool)
	var visit func(*packages.Package) error
	visit = func(pkg *packages.Package) error {
		if pkg == nil || visited[pkg] {
			return nil
		}
		if checked != nil && checked[pkg] {
			visited[pkg] = true
			return nil
		}
		visited[pkg] = true
		modulePath := ""
		if pkg.Module != nil {
			modulePath = pkg.Module.Path
		}
		localReplacement := pkg.Module != nil && pkg.Module.Replace != nil && pkg.Module.Replace.Dir != ""
		localSource := (mainModules[modulePath] || localReplacement) &&
			pkg.PkgPath != ruraqPackagePath && pkg.PkgPath != "ruraq.dev"
		if needed != nil && !needed[pkg] {
			if rootSet[pkg] || localSource {
				stub := types.NewPackage(pkg.PkgPath, pkg.Name)
				stub.MarkComplete()
				pkg.Types = stub
				if pkg.Fset == nil {
					pkg.Fset = token.NewFileSet()
				}
				if pkg.TypesInfo == nil {
					pkg.TypesInfo = &types.Info{}
				}
			}
			return nil
		}
		paths := make([]string, 0, len(pkg.Imports))
		for importPath := range pkg.Imports {
			paths = append(paths, importPath)
		}
		sort.Strings(paths)
		for _, importPath := range paths {
			if err := visit(pkg.Imports[importPath]); err != nil {
				return err
			}
		}
		if rootSet[pkg] || localSource {
			if err := typecheckLoadedRoot(pkg, overlay); err != nil {
				return err
			}
			if checked != nil {
				checked[pkg] = true
			}
			return nil
		}
		if pkg.PkgPath == ruraqPackagePath || pkg.PkgPath == "ruraq.dev" {
			if err := LoadPackageDirectiveSource(pkg, overlay); err != nil {
				return err
			}
			if checked != nil {
				checked[pkg] = true
			}
			return nil
		}
		return nil
	}
	for _, root := range roots {
		if err := visit(root); err != nil {
			return err
		}
	}
	return nil
}

func LoadPackageDirectiveSource(pkg *packages.Package, overlay map[string][]byte) error {
	if pkg == nil || pkg.Types == nil || pkg.Types.Scope() == nil {
		return nil
	}
	fset := token.NewFileSet()
	filenames := pkg.CompiledGoFiles
	if len(filenames) == 0 {
		filenames = pkg.GoFiles
	}
	syntax := make([]*ast.File, 0, len(filenames))
	info := &types.Info{Defs: make(map[*ast.Ident]types.Object)}
	for _, filename := range filenames {
		source, ok := packageOverlayFile(overlay, filename)
		if !ok {
			var err error
			source, err = os.ReadFile(filename)
			if err != nil {
				return diag.Wrap(fmt.Sprintf("ruraq: read directive source %q", filename), err)
			}
		}
		file, err := parser.ParseFile(fset, filename, source, parser.AllErrors|parser.ParseComments|parser.SkipObjectResolution)
		if err != nil {
			return diag.Wrap(fmt.Sprintf("ruraq: parse directive source %q", filename), err)
		}
		syntax = append(syntax, file)
		for _, declaration := range file.Decls {
			switch decl := declaration.(type) {
			case *ast.FuncDecl:
				if object := pkg.Types.Scope().Lookup(decl.Name.Name); object != nil {
					info.Defs[decl.Name] = object
				}
			case *ast.GenDecl:
				for _, spec := range decl.Specs {
					switch item := spec.(type) {
					case *ast.ValueSpec:
						for _, name := range item.Names {
							if object := pkg.Types.Scope().Lookup(name.Name); object != nil {
								info.Defs[name] = object
							}
						}
					case *ast.TypeSpec:
						if object := pkg.Types.Scope().Lookup(item.Name.Name); object != nil {
							info.Defs[item.Name] = object
						}
					}
				}
			}
		}
	}
	installRURAQIntrinsicExportTypes(pkg.Types)
	for _, file := range syntax {
		for _, declaration := range file.Decls {
			function, ok := declaration.(*ast.FuncDecl)
			if !ok || function.Doc == nil {
				continue
			}
			for _, comment := range function.Doc.List {
				line := strings.TrimSpace(strings.TrimPrefix(comment.Text, "//"))
				if !strings.HasPrefix(line, "ruraq:kfunc ") {
					continue
				}
				if err := installKfuncExportDeclaration(pkg.Types, info, function); err != nil {
					return diag.Wrap(fmt.Sprintf("ruraq: import kfunc declaration %s", function.Name.Name), err)
				}
				break
			}
		}
	}
	pkg.Fset = fset
	pkg.Syntax = syntax
	pkg.TypesInfo = info
	return nil
}

func installKfuncExportDeclaration(pkg *types.Package, info *types.Info, declaration *ast.FuncDecl) error {
	if pkg == nil || info == nil || declaration == nil || declaration.Type == nil {
		return diag.Errorf("incomplete kfunc declaration")
	}
	if existing := pkg.Scope().Lookup(declaration.Name.Name); existing != nil {
		function, ok := existing.(*types.Func)
		if !ok {
			return diag.Errorf("kfunc name %q conflicts with a non-function export", declaration.Name.Name)
		}
		info.Defs[declaration.Name] = function
		return nil
	}
	makeTuple := func(fields *ast.FieldList) (*types.Tuple, error) {
		if fields == nil {
			return types.NewTuple(), nil
		}
		var variables []*types.Var
		for _, field := range fields.List {
			typ, err := kfuncExportType(pkg, field.Type)
			if err != nil {
				return nil, err
			}
			if len(field.Names) == 0 {
				variables = append(variables, types.NewVar(field.Pos(), pkg, "", typ))
				continue
			}
			for _, name := range field.Names {
				variables = append(variables, types.NewVar(name.Pos(), pkg, name.Name, typ))
			}
		}
		return types.NewTuple(variables...), nil
	}
	parameters, err := makeTuple(declaration.Type.Params)
	if err != nil {
		return err
	}
	results, err := makeTuple(declaration.Type.Results)
	if err != nil {
		return err
	}
	signature := types.NewSignatureType(nil, nil, nil, parameters, results, declaration.Type.Params != nil && declaration.Type.Params.NumFields() > 0 && isEllipsisField(declaration.Type.Params.List[len(declaration.Type.Params.List)-1]))
	function := types.NewFunc(declaration.Name.Pos(), pkg, declaration.Name.Name, signature)
	pkg.Scope().Insert(function)
	info.Defs[declaration.Name] = function
	return nil
}

func isEllipsisField(field *ast.Field) bool {
	if field == nil {
		return false
	}
	_, ok := field.Type.(*ast.Ellipsis)
	return ok
}

func kfuncExportType(pkg *types.Package, expression ast.Expr) (types.Type, error) {
	switch expression := expression.(type) {
	case *ast.Ident:
		if object := pkg.Scope().Lookup(expression.Name); object != nil {
			if typeName, ok := object.(*types.TypeName); ok {
				return typeName.Type(), nil
			}
		}
		if object := types.Universe.Lookup(expression.Name); object != nil {
			if typeName, ok := object.(*types.TypeName); ok {
				return typeName.Type(), nil
			}
		}
		return nil, diag.Errorf("unknown type %q in kfunc declaration", expression.Name)
	case *ast.StarExpr:
		element, err := kfuncExportType(pkg, expression.X)
		if err != nil {
			return nil, err
		}
		return types.NewPointer(element), nil
	case *ast.ArrayType:
		element, err := kfuncExportType(pkg, expression.Elt)
		if err != nil {
			return nil, err
		}
		if expression.Len == nil {
			return types.NewSlice(element), nil
		}
		return nil, diag.Errorf("fixed arrays are not supported in kfunc declarations")
	case *ast.Ellipsis:
		element, err := kfuncExportType(pkg, expression.Elt)
		if err != nil {
			return nil, err
		}
		return types.NewSlice(element), nil
	default:
		return nil, diag.Errorf("unsupported type expression %T in kfunc declaration", expression)
	}
}

type packageImportMap map[string]*packages.Package

func (imports packageImportMap) Import(path string) (*types.Package, error) {
	if path == "unsafe" {
		return types.Unsafe, nil
	}
	pkg := imports[path]
	if pkg == nil || pkg.Types == nil || !pkg.Types.Complete() {
		return nil, diag.Errorf("ruraq: imported package %q has no complete export data", path)
	}
	return pkg.Types, nil
}

func typecheckLoadedRoot(root *packages.Package, overlay map[string][]byte) error {
	return typecheckLoadedRootWithReader(root, overlay, os.ReadFile)
}

func typecheckLoadedRootWithReader(root *packages.Package, overlay map[string][]byte, readFile func(string) ([]byte, error)) error {
	if root == nil || root.PkgPath == "" {
		return diag.Errorf("ruraq: package loader returned incomplete root metadata")
	}
	if readFile == nil {
		readFile = os.ReadFile
	}
	if root.Fset == nil {
		root.Fset = token.NewFileSet()
	}
	// NeedTypes may attach diagnostics produced before an overlay is applied to
	// the returned package. Rechecking the exact source below is authoritative
	// for roots and local source dependencies, so discard those stale diagnostics
	// before collecting the fresh parser and go/types results.
	root.Errors = nil
	root.Syntax = make([]*ast.File, 0, len(root.CompiledGoFiles))
	for _, filename := range root.CompiledGoFiles {
		source, ok := packageOverlayFile(overlay, filename)
		if !ok {
			var err error
			source, err = readFile(filename)
			if err != nil {
				return diag.Wrap(fmt.Sprintf("ruraq: read source file %q", filename), err)
			}
		}
		file, err := parser.ParseFile(root.Fset, filename, source, parser.AllErrors|parser.ParseComments|parser.SkipObjectResolution)
		if err != nil {
			return diag.Wrap(fmt.Sprintf("ruraq: parse source file %q", filename), err)
		}
		root.Syntax = append(root.Syntax, file)
	}
	info := &types.Info{
		Types:        make(map[ast.Expr]types.TypeAndValue),
		Defs:         make(map[*ast.Ident]types.Object),
		Uses:         make(map[*ast.Ident]types.Object),
		Implicits:    make(map[ast.Node]types.Object),
		Instances:    make(map[*ast.Ident]types.Instance),
		Scopes:       make(map[ast.Node]*types.Scope),
		Selections:   make(map[*ast.SelectorExpr]*types.Selection),
		FileVersions: make(map[*ast.File]string),
	}
	config := &types.Config{
		Importer: packageImportMap(root.Imports),
		Sizes:    root.TypesSizes,
		Error: func(err error) {
			position := "-"
			message := err.Error()
			var typeErr types.Error
			if errors.As(err, &typeErr) {
				if typeErr.Pos.IsValid() {
					position = root.Fset.Position(typeErr.Pos).String()
				}
				message = typeErr.Msg
			}
			// print and println are compiler intrinsics whose argument rules are
			// deliberately checked by ruraq so diagnostics stay consistent with
			// BPF lowering, including aggregate-value rejection.
			if strings.HasPrefix(message, "illegal types for operand: println") {
				return
			}
			root.Errors = append(root.Errors, packages.Error{Pos: position, Msg: message, Kind: packages.TypeError})
		},
	}
	if root.Module != nil && root.Module.GoVersion != "" {
		config.GoVersion = "go" + root.Module.GoVersion
	}
	typedPackage, err := config.Check(root.PkgPath, root.Fset, root.Syntax, info)
	if typedPackage != nil {
		root.Types = typedPackage
	}
	root.TypesInfo = info
	root.IllTyped = err != nil
	return nil
}

func packageOverlayFile(overlay map[string][]byte, filename string) ([]byte, bool) {
	if source, ok := overlay[filename]; ok {
		return source, true
	}
	clean := filepath.Clean(filename)
	for path, source := range overlay {
		if filepath.Clean(path) == clean {
			return source, true
		}
		if absolute, err := filepath.Abs(path); err == nil && filepath.Clean(absolute) == clean {
			return source, true
		}
	}
	return nil, false
}

func ContainsCompiledGoFile(files []string, requested string) bool {
	for _, file := range files {
		if SamePath(file, requested) {
			return true
		}
	}
	return false
}

type packageDiagnostic struct {
	packagePath string
	problem     packages.Error
}

type PackageLoadError struct {
	diagnostics []packageDiagnostic
}

func (err *PackageLoadError) Error() string {
	messages := make([]string, 0, len(err.diagnostics))
	for _, diagnostic := range err.diagnostics {
		messages = append(messages, diagnostic.problem.Error())
	}
	sort.Strings(messages)
	return "ruraq: package load failed: " + strings.Join(messages, "; ")
}

func (err *PackageLoadError) FormatBuild(dir string) (string, bool) {
	groups := make(map[string]map[string]struct{})
	for _, diagnostic := range err.diagnostics {
		if diagnostic.problem.Kind != packages.ParseError && diagnostic.problem.Kind != packages.TypeError {
			continue
		}
		position := diagnostic.problem.Pos
		if position != "" && position != "-" {
			position = shortPackagePosition(dir, position) + ": "
		} else {
			position = ""
		}
		line := position + diagnostic.problem.Msg
		if groups[diagnostic.packagePath] == nil {
			groups[diagnostic.packagePath] = make(map[string]struct{})
		}
		groups[diagnostic.packagePath][line] = struct{}{}
	}
	if len(groups) == 0 {
		return "", false
	}
	packagesByPath := make([]string, 0, len(groups))
	for packagePath := range groups {
		packagesByPath = append(packagesByPath, packagePath)
	}
	sort.Strings(packagesByPath)
	var output strings.Builder
	for _, packagePath := range packagesByPath {
		fmt.Fprintln(&output, "#", packagePath)
		lines := make([]string, 0, len(groups[packagePath]))
		for line := range groups[packagePath] {
			lines = append(lines, line)
		}
		sort.Strings(lines)
		for _, line := range lines {
			fmt.Fprintln(&output, line)
		}
	}
	return strings.TrimSuffix(output.String(), "\n"), true
}

func shortPackagePosition(dir, position string) string {
	// packages.Error stores the filename and numeric line and column together.
	end := len(position)
	for range 2 {
		separator := strings.LastIndexByte(position[:end], ':')
		if separator < 0 {
			break
		}
		if _, err := strconv.Atoi(position[separator+1 : end]); err != nil {
			break
		}
		end = separator
	}
	return diag.ShortPath(dir, position[:end]) + position[end:]
}

func CollectPackageErrors(roots []*packages.Package) error {
	var diagnostics []packageDiagnostic
	seen := make(map[string]struct{})
	packages.Visit(roots, nil, func(pkg *packages.Package) {
		for _, packageErr := range pkg.Errors {
			key := fmt.Sprintf("%s\x00%d\x00%s\x00%s", pkg.PkgPath, packageErr.Kind, packageErr.Pos, packageErr.Msg)
			if _, duplicate := seen[key]; duplicate {
				continue
			}
			seen[key] = struct{}{}
			diagnostics = append(diagnostics, packageDiagnostic{packagePath: pkg.PkgPath, problem: packageErr})
		}
	})
	if len(diagnostics) == 0 {
		return nil
	}
	return &PackageLoadError{diagnostics: diagnostics}
}

func CollectUnconditionalPackageErrors(roots []*packages.Package) error {
	var diagnostics []packageDiagnostic
	seen := make(map[string]struct{})
	packages.Visit(roots, nil, func(pkg *packages.Package) {
		for _, packageErr := range pkg.Errors {
			if packageErr.Kind == packages.TypeError {
				continue
			}
			key := fmt.Sprintf("%s\x00%d\x00%s\x00%s", pkg.PkgPath, packageErr.Kind, packageErr.Pos, packageErr.Msg)
			if _, duplicate := seen[key]; duplicate {
				continue
			}
			seen[key] = struct{}{}
			diagnostics = append(diagnostics, packageDiagnostic{packagePath: pkg.PkgPath, problem: packageErr})
		}
	})
	if len(diagnostics) == 0 {
		return nil
	}
	return &PackageLoadError{diagnostics: diagnostics}
}

func HasPackageErrors(roots []*packages.Package) bool {
	found := false
	packages.Visit(roots, nil, func(pkg *packages.Package) {
		if len(pkg.Errors) > 0 {
			found = true
		}
	})
	return found
}

func resolvePackageErrorPos(pkg *packages.Package, posStr string) token.Pos {
	if pkg == nil || pkg.Fset == nil || posStr == "" || posStr == "-" {
		return token.NoPos
	}
	// Format is "filename:line:col" or "filename:line".
	end := len(posStr)
	lastSep := strings.LastIndexByte(posStr[:end], ':')
	if lastSep < 0 {
		return token.NoPos
	}
	n1, err1 := strconv.Atoi(posStr[lastSep+1 : end])
	if err1 != nil {
		return token.NoPos
	}
	filename := posStr[:lastSep]
	line, col := n1, 1
	if prevSep := strings.LastIndexByte(filename, ':'); prevSep >= 0 {
		if n2, err2 := strconv.Atoi(filename[prevSep+1:]); err2 == nil {
			filename = filename[:prevSep]
			line, col = n2, n1
		}
	}
	resolved := token.NoPos
	pkg.Fset.Iterate(func(f *token.File) bool {
		if !SamePath(f.Name(), filename) {
			return true
		}
		if line >= 1 && line <= f.LineCount() {
			p := f.LineStart(line)
			if col > 1 {
				offset := col - 1
				if int(p)+offset <= f.Base()+f.Size() {
					p += token.Pos(offset)
				}
			}
			resolved = p
		}
		return false
	})
	return resolved
}

func CollectBPFReachableFuncs(roots []*packages.Package, entries []*types.Func) map[*types.Func]bool {
	type funcEntry struct {
		pkg  *packages.Package
		decl *ast.FuncDecl
	}
	type specEntry struct {
		pkg  *packages.Package
		node ast.Node
	}
	funcDecls := make(map[*types.Func]funcEntry)
	methodsByName := make(map[string][]*types.Func)
	objNodes := make(map[types.Object]specEntry)

	packages.Visit(roots, nil, func(pkg *packages.Package) {
		if pkg == nil || pkg.TypesInfo == nil || len(pkg.Syntax) == 0 {
			return
		}
		for _, file := range pkg.Syntax {
			if file == nil {
				continue
			}
			for _, decl := range file.Decls {
				switch d := decl.(type) {
				case *ast.FuncDecl:
					if fnObj, ok := pkg.TypesInfo.Defs[d.Name].(*types.Func); ok && fnObj != nil {
						funcDecls[fnObj] = funcEntry{pkg: pkg, decl: d}
						if d.Recv != nil {
							methodsByName[fnObj.Name()] = append(methodsByName[fnObj.Name()], fnObj)
						}
					}
				case *ast.GenDecl:
					for _, spec := range d.Specs {
						switch s := spec.(type) {
						case *ast.ValueSpec:
							for _, name := range s.Names {
								if obj := pkg.TypesInfo.Defs[name]; obj != nil {
									objNodes[obj] = specEntry{pkg: pkg, node: s}
								}
							}
						case *ast.TypeSpec:
							if obj := pkg.TypesInfo.Defs[s.Name]; obj != nil {
								objNodes[obj] = specEntry{pkg: pkg, node: s}
							}
						}
					}
				}
			}
		}
	})

	visitedObjs := make(map[types.Object]bool)
	reachableFuncs := make(map[*types.Func]bool)
	queue := make([]types.Object, 0, len(entries))
	enqueue := func(obj types.Object) {
		if obj == nil || visitedObjs[obj] {
			return
		}
		visitedObjs[obj] = true
		queue = append(queue, obj)
	}
	for _, entry := range entries {
		enqueue(entry)
	}

	walkNode := func(pkg *packages.Package, node ast.Node) {
		if pkg == nil || pkg.TypesInfo == nil || node == nil {
			return
		}
		ast.Inspect(node, func(n ast.Node) bool {
			switch x := n.(type) {
			case *ast.Ident:
				if used := pkg.TypesInfo.Uses[x]; used != nil {
					enqueue(used)
				}
			case *ast.SelectorExpr:
				if sel := pkg.TypesInfo.Selections[x]; sel != nil && sel.Obj() != nil {
					obj := sel.Obj()
					enqueue(obj)
					if sel.Kind() == types.MethodVal || sel.Kind() == types.MethodExpr {
						if _, isIface := types.Unalias(sel.Recv()).Underlying().(*types.Interface); isIface {
							for _, m := range methodsByName[obj.Name()] {
								enqueue(m)
							}
						}
					}
				}
			}
			return true
		})
	}

	for len(queue) > 0 {
		obj := queue[0]
		queue = queue[1:]
		if fnObj, ok := obj.(*types.Func); ok {
			reachableFuncs[fnObj] = true
			if fe, ok := funcDecls[fnObj]; ok {
				walkNode(fe.pkg, fe.decl.Type)
				walkNode(fe.pkg, fe.decl.Body)
			}
			continue
		}
		if se, ok := objNodes[obj]; ok {
			walkNode(se.pkg, se.node)
		}
	}
	return reachableFuncs
}

// CollectReachablePackageErrors filters packages.TypeError diagnostics by
// static BPF reachability from entries. Parse, list, and import errors always
// fail unconditionally; TypeErrors strictly inside the body of a non-BPF-
// reachable userspace function (and resulting unused-import errors in that same
// file) are tolerated so single-file `go generate` can bootstrap bindings.
func CollectReachablePackageErrors(roots []*packages.Package, entries []*types.Func) (map[*ast.FuncDecl]bool, error) {
	if err := CollectUnconditionalPackageErrors(roots); err != nil {
		return nil, err
	}
	if !HasPackageErrors(roots) {
		return nil, nil
	}
	if len(entries) == 0 {
		return nil, CollectPackageErrors(roots)
	}
	reachableFuncs := CollectBPFReachableFuncs(roots, entries)

	toleratedFuncs := make(map[*ast.FuncDecl]bool)
	var diagnostics []packageDiagnostic
	seen := make(map[string]struct{})
	addDiag := func(pkgPath string, problem packages.Error) {
		key := fmt.Sprintf("%s\x00%d\x00%s\x00%s", pkgPath, problem.Kind, problem.Pos, problem.Msg)
		if _, duplicate := seen[key]; duplicate {
			return
		}
		seen[key] = struct{}{}
		diagnostics = append(diagnostics, packageDiagnostic{packagePath: pkgPath, problem: problem})
	}

	packages.Visit(roots, nil, func(pkg *packages.Package) {
		if pkg == nil || len(pkg.Errors) == 0 {
			return
		}
		toleratedFiles := make(map[*ast.File]bool)
		type deferredUnused struct {
			file *ast.File
			err  packages.Error
		}
		var unusedImportErrs []deferredUnused

		for _, packageErr := range pkg.Errors {
			if packageErr.Kind != packages.TypeError {
				addDiag(pkg.PkgPath, packageErr)
				continue
			}
			pos := resolvePackageErrorPos(pkg, packageErr.Pos)
			if !pos.IsValid() || pkg.TypesInfo == nil {
				addDiag(pkg.PkgPath, packageErr)
				continue
			}
			var enclosingFile *ast.File
			for _, f := range pkg.Syntax {
				if f != nil && pos >= f.Pos() && pos <= f.End() {
					enclosingFile = f
					break
				}
			}
			if enclosingFile == nil {
				addDiag(pkg.PkgPath, packageErr)
				continue
			}
			var enclosingFn *ast.FuncDecl
			for _, decl := range enclosingFile.Decls {
				fn, ok := decl.(*ast.FuncDecl)
				if ok && fn.Body != nil && pos >= fn.Body.Pos() && pos <= fn.Body.End() {
					enclosingFn = fn
					break
				}
			}
			if enclosingFn != nil {
				fnObj, _ := pkg.TypesInfo.Defs[enclosingFn.Name].(*types.Func)
				if fnObj == nil || !reachableFuncs[fnObj] {
					toleratedFuncs[enclosingFn] = true
					toleratedFiles[enclosingFile] = true
					continue
				}
				addDiag(pkg.PkgPath, packageErr)
				continue
			}
			if strings.Contains(packageErr.Msg, "imported and not used") {
				unusedImportErrs = append(unusedImportErrs, deferredUnused{file: enclosingFile, err: packageErr})
				continue
			}
			addDiag(pkg.PkgPath, packageErr)
		}
		for _, item := range unusedImportErrs {
			if toleratedFiles[item.file] {
				continue
			}
			addDiag(pkg.PkgPath, item.err)
		}
	})
	if len(diagnostics) != 0 {
		return nil, &PackageLoadError{diagnostics: diagnostics}
	}
	return toleratedFuncs, nil
}

func SamePath(a, b string) bool {
	if filepath.Clean(a) == filepath.Clean(b) {
		return true
	}
	resolvedA, errA := filepath.EvalSymlinks(a)
	resolvedB, errB := filepath.EvalSymlinks(b)
	return errA == nil && errB == nil && resolvedA == resolvedB
}

func PackageInputs(dir string, patterns []string) ([]string, map[string][]byte, []string, string, error) {
	if len(patterns) == 0 {
		patterns = []string{"."}
	}
	fileCount := 0
	for _, pattern := range patterns {
		if filepath.Ext(pattern) == ".go" {
			fileCount++
		}
	}
	if fileCount == 0 {
		return patterns, nil, nil, dir, nil
	}
	if fileCount != len(patterns) {
		return nil, nil, nil, "", diag.Errorf("ruraq: Go source files cannot be mixed with package patterns")
	}

	files := make([]string, 0, len(patterns))
	packageName := ""
	commonDir := ""
	for _, pattern := range patterns {
		file := pattern
		if !filepath.IsAbs(file) {
			file = filepath.Join(dir, file)
		}
		file, err := filepath.Abs(file)
		if err != nil {
			return nil, nil, nil, "", diag.Wrap(fmt.Sprintf("ruraq: resolve source file %q", pattern), err)
		}
		if strings.HasSuffix(file, "_test.go") {
			return nil, nil, nil, "", diag.Errorf("ruraq: test source file %q cannot be compiled", pattern)
		}
		info, err := os.Stat(file)
		if err != nil {
			return nil, nil, nil, "", diag.Wrap(fmt.Sprintf("ruraq: source file %q", pattern), err)
		}
		if info.IsDir() {
			return nil, nil, nil, "", diag.Errorf("ruraq: source path %q is a directory", pattern)
		}
		fileDir := filepath.Dir(file)
		if commonDir != "" && commonDir != fileDir {
			return nil, nil, nil, "", diag.Errorf("ruraq: named Go files must all be in one directory")
		}
		commonDir = fileDir
		parsed, err := parser.ParseFile(token.NewFileSet(), file, nil, parser.PackageClauseOnly)
		if err != nil {
			return nil, nil, nil, "", diag.Wrap(fmt.Sprintf("ruraq: parse source file %q", pattern), err)
		}
		if packageName != "" && parsed.Name.Name != packageName {
			return nil, nil, nil, "", diag.Errorf("ruraq: named Go files have different package clauses")
		}
		packageName = parsed.Name.Name
		files = append(files, file)
	}
	selected := make(map[string]bool, len(files))
	for _, file := range files {
		selected[file] = true
	}
	entries, err := os.ReadDir(commonDir)
	if err != nil {
		return nil, nil, nil, "", diag.Wrap(fmt.Sprintf("ruraq: read source directory %q", commonDir), err)
	}
	overlay := make(map[string][]byte)
	for _, entry := range entries {
		name := entry.Name()
		if filepath.Ext(name) != ".go" || strings.HasSuffix(name, "_test.go") {
			continue
		}
		file := filepath.Join(commonDir, name)
		if selected[file] {
			continue
		}
		overlay[file] = []byte("package " + packageName + "\n")
	}
	return []string{"."}, overlay, files, commonDir, nil
}

func FirstCompiledFile(pkg *packages.Package) string {
	if pkg == nil {
		return ""
	}
	if len(pkg.CompiledGoFiles) != 0 {
		return pkg.CompiledGoFiles[0]
	}
	if len(pkg.GoFiles) != 0 {
		return filepath.Join(pkg.Dir, pkg.GoFiles[0])
	}
	return ""
}

func UniqueListedPackages(roots []*packages.Package) []*packages.Package {
	unique := roots[:0]
	seen := make(map[string]bool, len(roots))
	for _, pkg := range roots {
		key := pkg.ID + "\x00" + pkg.PkgPath + "\x00" + pkg.Dir
		if !seen[key] {
			seen[key] = true
			unique = append(unique, pkg)
		}
	}
	return unique
}

func PackageFunctionPositions(pkg *packages.Package) map[*types.Func]token.Position {
	positions := make(map[*types.Func]token.Position)
	for _, file := range pkg.Syntax {
		for _, declaration := range file.Decls {
			function, ok := declaration.(*ast.FuncDecl)
			if !ok || function.Recv != nil {
				continue
			}
			object, ok := pkg.TypesInfo.Defs[function.Name].(*types.Func)
			if !ok {
				continue
			}
			positions[object] = pkg.Fset.Position(function.Pos())
		}
	}
	return positions
}

func PackageFunctionSignature(function *types.Func) string {
	signature, ok := function.Type().(*types.Signature)
	if !ok {
		return ""
	}
	unnamedTuple := func(tuple *types.Tuple) *types.Tuple {
		variables := make([]*types.Var, tuple.Len())
		for index := range variables {
			variables[index] = types.NewVar(token.NoPos, nil, "", tuple.At(index).Type())
		}
		return types.NewTuple(variables...)
	}
	unnamed := types.NewSignatureType(
		nil,
		nil,
		nil,
		unnamedTuple(signature.Params()),
		unnamedTuple(signature.Results()),
		signature.Variadic(),
	)
	return types.TypeString(unnamed, PackageNameQualifier)
}

func PackageGoFiles(pkg *packages.Package) []string {
	files := make([]string, 0, len(pkg.GoFiles))
	for _, file := range pkg.GoFiles {
		files = append(files, filepath.Base(file))
	}
	sort.Strings(files)
	return files
}

func PackageImports(pkg *packages.Package) []string {
	imports := make([]string, 0, len(pkg.Imports))
	for importPath := range pkg.Imports {
		imports = append(imports, importPath)
	}
	sort.Strings(imports)
	return imports
}

func PackageNameQualifier(pkg *types.Package) string {
	return pkg.Name()
}

// NewAnalyzerModuleBuilder returns a per-pass module builder that constructs
// SSA lazily on first use and reuses it across entries in the same RunAnalyzer
// invocation.
func NewAnalyzerModuleBuilder(pass *analysis.Pass, hooks BuildHooks) func(entry *types.Func, sources SourcePackageMap, packagePath string) (*mir.Module, error) {
	var (
		ssaBuilt        bool
		sourceFunctions []*ssa.Function
	)
	return func(entry *types.Func, sources SourcePackageMap, packagePath string) (*mir.Module, error) {
		if pass == nil || entry == nil {
			return nil, diag.Errorf("ruraq: analyzer entry has no source function")
		}
		if !ssaBuilt {
			sourceFunctions = AnalyzerFunctions(pass)
			ssaBuilt = true
		}
		entryFunction := (*ssa.Function)(nil)
		for _, function := range sourceFunctions {
			object, _ := function.Object().(*types.Func)
			if object == entry {
				entryFunction = function
				break
			}
		}
		if entryFunction == nil {
			return nil, diag.Errorf("ruraq: analyzer could not build SSA for entry %s", entry.Name())
		}
		functions := make([]*ssa.Function, 0, len(sourceFunctions))
		functions = append(functions, entryFunction)
		for _, function := range sourceFunctions {
			if function != nil && function != entryFunction {
				functions = append(functions, function)
			}
		}
		module, _, err := BuildModuleIRFrontend(functions, sources, packagePath, hooks)
		if err != nil {
			return nil, err
		}
		if err := mir.VerifyModule(module); err != nil {
			return nil, err
		}
		return module, nil
	}
}

func AnalyzerSourcePackages(pass *analysis.Pass) SourcePackageMap {
	if pass == nil || pass.Pkg == nil {
		return nil
	}
	pkg := &packages.Package{
		Name: pass.Pkg.Name(), PkgPath: pass.Pkg.Path(), Types: pass.Pkg,
		TypesInfo: pass.TypesInfo, TypesSizes: pass.TypesSizes,
		Syntax: pass.Files, Fset: pass.Fset,
	}
	return SourcePackageMap{pass.Pkg: &SourcePackage{Package: pkg, Root: true}}
}

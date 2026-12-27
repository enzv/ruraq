// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package loader

import (
	"bytes"
	"cmp"
	"crypto/sha256"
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
	"maps"
	"os"
	"path"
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

const (
	LoadMode = packages.NeedName | packages.NeedFiles | packages.NeedCompiledGoFiles |
		packages.NeedImports | packages.NeedDeps | packages.NeedTypes | packages.NeedSyntax |
		packages.NeedTypesInfo | packages.NeedTypesSizes | packages.NeedEmbedFiles | packages.NeedEmbedPatterns
	DiscoverMode = packages.NeedName | packages.NeedFiles | packages.NeedImports | packages.NeedModule
	ClosureMode  = packages.NeedName | packages.NeedFiles | packages.NeedCompiledGoFiles |
		packages.NeedEmbedFiles | packages.NeedEmbedPatterns | packages.NeedImports |
		packages.NeedDeps | packages.NeedExportFile | packages.NeedTypesSizes | packages.NeedModule
	parseFlags = parser.AllErrors | parser.ParseComments | parser.SkipObjectResolution
)

func errf(f string, a ...any) error { return diag.Errorf(f, a...) }

func wrap(m string, e error) error { return diag.Wrap(m, e) }

func sortedKeys[V any](m map[string]V) []string { return slices.Sorted(maps.Keys(m)) }

type fc struct {
	b bool
	m string
}

func firstFail(cs ...fc) string {
	for _, c := range cs {
		if c.b {
			return c.m
		}
	}
	return ""
}

func cacheGet[K comparable, V any](mu *sync.RWMutex, m map[K]V, hits *atomic.Int64, k K, load func() V) V {
	mu.RLock()
	if v, ok := m[k]; ok {
		if hits != nil {
			hits.Add(1)
		}
		mu.RUnlock()
		return v
	}
	mu.RUnlock()
	v := load()
	mu.Lock()
	if ex, ok := m[k]; ok {
		mu.Unlock()
		return ex
	}
	m[k] = v
	mu.Unlock()
	return v
}

type (
	ToolchainEnv struct{ GoVersion, GOROOT string }
	tcKey        struct{ gr, path string }
	tcEntry      struct {
		env ToolchainEnv
		err error
	}
)

var (
	tcMu    sync.RWMutex
	tcCache = map[tcKey]tcEntry{}
)

func ResolveToolchainEnv(_ string) (ToolchainEnv, error) {
	k := tcKey{os.Getenv("GOROOT"), os.Getenv("PATH")}
	e := cacheGet(&tcMu, tcCache, nil, k, func() tcEntry {
		gr := strings.TrimSpace(k.gr)
		if gr != "" {
			gr = filepath.Clean(gr)
		}
		if gr == "" {
			bin := "go"
			if runtime.GOOS == "windows" {
				bin = "go.exe"
			}
			for _, d := range filepath.SplitList(k.path) {
				if d == "" {
					continue
				}
				cand := filepath.Join(d, bin)
				if fi, err := os.Stat(cand); err != nil || fi.IsDir() || (runtime.GOOS != "windows" && fi.Mode()&0o111 == 0) {
					continue
				}
				rb, err := filepath.EvalSymlinks(cand)
				if err != nil {
					rb = cand
				}
				root := filepath.Clean(filepath.Join(rb, "..", ".."))
				if vi, err := os.Stat(filepath.Join(root, "VERSION")); err == nil && !vi.IsDir() {
					gr = root
					break
				}
				if si, err := os.Stat(filepath.Join(root, "src", "runtime")); err == nil && si.IsDir() {
					gr = root
					break
				}
			}
		}
		if gr == "" {
			if c := strings.TrimSpace(build.Default.GOROOT); c != "" {
				gr = filepath.Clean(c)
			}
		}
		if gr == "" {
			return tcEntry{err: errf("ruraq: could not determine GOROOT")}
		}
		ver := ""
		if data, err := os.ReadFile(filepath.Join(gr, "VERSION")); err == nil {
			line, _, _ := strings.Cut(string(data), "\n")
			ver = strings.TrimSpace(line)
		}
		if ver = cmp.Or(ver, strings.TrimSpace(runtime.Version())); ver == "" {
			return tcEntry{err: errf("ruraq: could not determine Go toolchain version for %s", gr)}
		}
		return tcEntry{env: ToolchainEnv{ver, gr}}
	})
	return e.env, e.err
}

type (
	DiscoveredModule struct {
		Path, Dir, GoMod string
		GoVersion        string
		Main             bool
		Replace          *DiscoveredModule
	}
	DiscoveredPackage struct {
		Dir, ImportPath, Name        string
		ExportFile, ErrorMsg         string
		Standard, DepOnly, HasErrors bool
		GoFiles, CompiledGoFiles     []string
		EmbedFiles                   []string
		Imports, Deps                []string
		Module                       *DiscoveredModule
	}
	LoadedClosure struct {
		dir           string
		buildTags     []string
		overlay       map[string][]byte
		explicitFiles []string
		rawRoots      []*packages.Package
		roots         []*DiscoveredPackage
		byImportPath  map[string]*DiscoveredPackage
		allPackages   []*DiscoveredPackage
		mu            sync.Mutex
		typechecked   map[*packages.Package]bool
		materialized  map[*packages.Package]*CompiledPkg
	}
)

func (lc *LoadedClosure) Roots() []*DiscoveredPackage {
	if lc == nil {
		return nil
	}
	return lc.roots
}

func (lc *LoadedClosure) PackageByPath(p string) *DiscoveredPackage {
	if lc == nil {
		return nil
	}
	return lc.byImportPath[p]
}

func (lc *LoadedClosure) AllPackages() []*DiscoveredPackage {
	if lc == nil {
		return nil
	}
	return lc.allPackages
}

func (lc *LoadedClosure) ExplicitFiles() []string {
	if lc == nil {
		return nil
	}
	return slices.Clone(lc.explicitFiles)
}

func (lc *LoadedClosure) BuildTags() []string {
	if lc == nil {
		return nil
	}
	return slices.Clone(lc.buildTags)
}

func (lc *LoadedClosure) ClosureFor(importPath string) ([]*DiscoveredPackage, bool) {
	if lc == nil || lc.byImportPath[importPath] == nil {
		return nil, false
	}
	root := lc.byImportPath[importPath]
	out := make([]*DiscoveredPackage, 0, 1+len(root.Deps))
	rc := *root
	rc.DepOnly = false
	out = append(out, &rc)
	for _, dp := range root.Deps {
		if dp == importPath {
			continue
		}
		dep := lc.byImportPath[dp]
		if dep == nil {
			return nil, false
		}
		dc := *dep
		dc.DepOnly = true
		out = append(out, &dc)
	}
	return out, true
}

func NormalizeBuildTags(tags []string) []string {
	var out []string
	for _, t := range tags {
		if t = strings.TrimSpace(t); t != "" {
			out = append(out, t)
		}
	}
	slices.Sort(out)
	return slices.Compact(out)
}

func PackageConfig(dir string, tags []string, overlay map[string][]byte) *packages.Config {
	return newPkgConfig(dir, LoadMode, tags, overlay)
}

func newPkgConfig(dir string, mode packages.LoadMode, tags []string, ov map[string][]byte) *packages.Config {
	cfg := &packages.Config{
		Mode: mode, Dir: dir, Overlay: ov,
		ParseFile: func(fset *token.FileSet, fn string, src []byte) (*ast.File, error) {
			return parser.ParseFile(fset, fn, src, parseFlags)
		},
	}
	if n := NormalizeBuildTags(tags); len(n) != 0 {
		cfg.BuildFlags = []string{"-tags=" + strings.Join(n, ",")}
	}
	return cfg
}

type (
	stdlibDirKey   struct{ pkgDir, goarch, tagsKey string }
	stdlibDirEntry struct {
		files     []string
		hasSFiles bool
		err       error
	}
	stdlibFileEntry struct {
		data []byte
		err  error
	}
	stdlibSourceCache struct {
		mu                sync.RWMutex
		dirs              map[stdlibDirKey]stdlibDirEntry
		files             map[string]stdlibFileEntry
		dirHits, fileHits atomic.Int64
	}
)

func (sc *stdlibSourceCache) selectFiles(k stdlibDirKey, load func() ([]string, bool, error)) ([]string, bool, error) {
	if sc == nil {
		return load()
	}
	e := cacheGet(&sc.mu, sc.dirs, &sc.dirHits, k, func() stdlibDirEntry {
		f, s, err := load()
		return stdlibDirEntry{slices.Clone(f), s, err}
	})
	return slices.Clone(e.files), e.hasSFiles, e.err
}

func (sc *stdlibSourceCache) readFile(fn string) ([]byte, error) {
	if sc == nil {
		return os.ReadFile(fn)
	}
	clean := filepath.Clean(fn)
	e := cacheGet(&sc.mu, sc.files, &sc.fileHits, clean, func() stdlibFileEntry {
		d, err := os.ReadFile(clean)
		return stdlibFileEntry{d, err}
	})
	return e.data, e.err
}

type PackageCache struct {
	mu                sync.Mutex
	sourcePackagePath string
	packages          map[PackageKey]*CompiledPkg
	loading           map[PackageKey]*packageLoad
	packageLoads      int
	sharedLoads       *atomic.Int64
	stdlibSources     *stdlibSourceCache
}

func NewPackageCache(sourcePackagePath string) *PackageCache {
	return &PackageCache{
		sourcePackagePath: sourcePackagePath,
		packages:          map[PackageKey]*CompiledPkg{},
		loading:           map[PackageKey]*packageLoad{},
		sharedLoads:       &atomic.Int64{},
		stdlibSources:     &stdlibSourceCache{dirs: map[stdlibDirKey]stdlibDirEntry{}, files: map[string]stdlibFileEntry{}},
	}
}

func (c *PackageCache) initLocked() {
	if c.packages == nil {
		c.packages = map[PackageKey]*CompiledPkg{}
	}
	if c.loading == nil {
		c.loading = map[PackageKey]*packageLoad{}
	}
	if c.stdlibSources == nil {
		c.stdlibSources = &stdlibSourceCache{dirs: map[stdlibDirKey]stdlibDirEntry{}, files: map[string]stdlibFileEntry{}}
	}
}

func (c *PackageCache) sourceCache() *stdlibSourceCache {
	if c == nil {
		return nil
	}
	c.mu.Lock()
	c.initLocked()
	sc := c.stdlibSources
	c.mu.Unlock()
	return sc
}

func (c *PackageCache) NewChildView() *PackageCache {
	if c == nil {
		return NewPackageCache("ruraq.dev")
	}
	c.mu.Lock()
	c.initLocked()
	if c.sharedLoads == nil {
		c.sharedLoads = &atomic.Int64{}
		c.sharedLoads.Store(int64(c.packageLoads))
	}
	loads, sc, sp := c.sharedLoads, c.stdlibSources, c.sourcePackagePath
	c.mu.Unlock()
	return &PackageCache{
		sourcePackagePath: sp, packages: map[PackageKey]*CompiledPkg{}, loading: map[PackageKey]*packageLoad{},
		sharedLoads: loads, stdlibSources: sc,
	}
}

func (c *PackageCache) bumpLoad(locked bool) {
	if c == nil {
		return
	}
	if !locked {
		c.mu.Lock()
		defer c.mu.Unlock()
	}
	if c.sharedLoads != nil {
		c.sharedLoads.Add(1)
	} else {
		c.packageLoads++
	}
}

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

func (c *PackageCache) CachedPackageCount() int {
	if c == nil {
		return 0
	}
	c.mu.Lock()
	defer c.mu.Unlock()
	return len(c.packages)
}

func (c *PackageCache) HasRetainedSSA() bool {
	if c == nil {
		return false
	}
	c.mu.Lock()
	defer c.mu.Unlock()
	for _, p := range c.packages {
		p.ssaMu.Lock()
		r := p.ssaPackages != nil || p.ssaByTypes != nil || p.ssaBuilt
		p.ssaMu.Unlock()
		if r {
			return true
		}
	}
	return false
}

func (c *PackageCache) ReleaseSSA() {
	if c == nil {
		return
	}
	c.mu.Lock()
	pkgs := slices.Collect(maps.Values(c.packages))
	c.mu.Unlock()
	for _, p := range pkgs {
		p.ReleaseSSA()
	}
}

func (c *PackageCache) SeedPackage(key PackageKey, pkg *CompiledPkg) {
	if c != nil && pkg != nil {
		c.mu.Lock()
		c.initLocked()
		c.packages[key] = pkg
		c.mu.Unlock()
	}
}

func (c *PackageCache) wrapCompiled(pkgs []*packages.Package, tags []string, ov map[string][]byte, exp []string, memo map[*packages.Package]*CompiledPkg) ([]*CompiledPkg, error) {
	normTags, sc := NormalizeBuildTags(tags), c.sourceCache()
	out := make([]*CompiledPkg, 0, len(pkgs))
	for _, p := range pkgs {
		if p == nil || p.Types == nil {
			continue
		}
		for _, f := range exp {
			if !ContainsCompiledGoFile(p.CompiledGoFiles, f) {
				return nil, errf("file %s is not included in loaded package %s", f, p.PkgPath)
			}
		}
		var cp *CompiledPkg
		if memo != nil {
			cp = memo[p]
		}
		if cp == nil {
			cp = &CompiledPkg{
				Loaded: []*packages.Package{p}, Root: p,
				Sources: NewSourcePackageMap([]*packages.Package{p}), BuildTags: normTags, sourceCache: sc,
			}
			if memo != nil {
				memo[p] = cp
			}
		} else {
			cp.sourceCache = cmp.Or(cp.sourceCache, sc)
		}
		out = append(out, cp)
		if c != nil && len(ov) == 0 && len(exp) == 0 && len(p.Syntax) != 0 {
			if f := FirstCompiledFile(p); f != "" {
				k := PackageKeyFor(filepath.Dir(f), tags)
				c.mu.Lock()
				c.initLocked()
				if _, ex := c.packages[k]; !ex {
					c.packages[k] = cp
				}
				c.mu.Unlock()
			}
		}
	}
	return out, nil
}

func (c *PackageCache) LoadPackage(absPath string, buildTags []string, logger *slog.Logger) (*CompiledPkg, error) {
	started, dir := time.Now(), filepath.Dir(absPath)
	key := PackageKeyFor(dir, buildTags)
	c.mu.Lock()
	c.initLocked()
	if cached := c.packages[key]; cached != nil {
		c.mu.Unlock()
		return cached, nil
	}
	if in := c.loading[key]; in != nil {
		c.mu.Unlock()
		<-in.done
		return in.loaded, in.err
	}
	in := &packageLoad{done: make(chan struct{})}
	c.loading[key] = in
	c.mu.Unlock()

	pkgs, err := LoadCompilePackages(absPath, buildTags, c.sourcePackagePath)
	var loaded *CompiledPkg
	if err == nil {
		loaded = &CompiledPkg{Loaded: pkgs, BuildTags: NormalizeBuildTags(buildTags), sourceCache: c.sourceCache()}
		if len(pkgs) == 1 {
			loaded.Root, loaded.Sources = pkgs[0], NewSourcePackageMap(pkgs)
		}
	}
	c.mu.Lock()
	if err == nil {
		if cached := c.packages[key]; cached != nil {
			loaded = cached
		} else {
			c.packages[key] = loaded
			c.bumpLoad(true)
		}
	}
	in.loaded, in.err = loaded, err
	delete(c.loading, key)
	close(in.done)
	c.mu.Unlock()
	if err == nil && logger != nil && loaded != nil && loaded.Root != nil {
		logger.Debug("package loaded", "pkg", loaded.Root.PkgPath, "dir", dir, "files", len(loaded.Root.CompiledGoFiles), "duration", time.Since(started))
	}
	return loaded, err
}

func (c *PackageCache) LoadPackagePatterns(dir string, patterns, buildTags []string, overlay map[string][]byte, logger *slog.Logger) ([]*CompiledPkg, error) {
	started := time.Now()
	absDir, err := filepath.Abs(dir)
	if err != nil {
		return nil, wrap("resolve package directory", err)
	}
	if len(patterns) == 0 {
		patterns = []string{"."}
	}
	if len(overlay) == 0 && len(patterns) == 1 && patterns[0] == "." {
		c.mu.Lock()
		cached, ok := c.packages[PackageKeyFor(absDir, buildTags)]
		c.mu.Unlock()
		if ok {
			return []*CompiledPkg{cached}, nil
		}
	}
	_, ov, exp, roots, _, err := loadUniqueRaw(absDir, ClosureMode, patterns, buildTags, overlay)
	if err != nil {
		return nil, err
	}
	if err := typecheckSelected(roots, ov, c.sourcePackagePath, nil); err != nil {
		return nil, err
	}
	if err := CollectUnconditionalPackageErrors(roots); err != nil {
		return nil, err
	}
	if len(roots) == 0 {
		return nil, errf("no Go packages matched %s", strings.Join(patterns, ", "))
	}
	loaded, err := c.wrapCompiled(roots, buildTags, ov, exp, nil)
	if err != nil {
		return nil, err
	}
	c.bumpLoad(false)
	if logger != nil {
		logger.Debug("package patterns loaded", "dir", absDir, "packages", len(loaded), "duration", time.Since(started))
	}
	return loaded, nil
}

func DiscoverPackages(dir string, patterns, buildTags []string, overlay map[string][]byte) ([]*DiscoveredPackage, error) {
	_, _, _, roots, gs, err := loadUniqueRaw(dir, DiscoverMode, patterns, buildTags, overlay)
	if err != nil {
		return nil, err
	}
	out := make([]*DiscoveredPackage, 0, len(roots))
	for _, p := range roots {
		if p != nil {
			out = append(out, discoveredPkgFromRaw(p, false, gs, nil))
		}
	}
	return out, nil
}

func (c *PackageCache) DiscoverPackages(dir string, patterns, buildTags []string, overlay map[string][]byte) ([]*DiscoveredPackage, error) {
	pkgs, err := DiscoverPackages(dir, patterns, buildTags, overlay)
	if err == nil {
		c.bumpLoad(false)
	}
	return pkgs, err
}

func LoadClosurePackages(dir string, patterns, buildTags []string, overlay map[string][]byte) (*LoadedClosure, error) {
	loadDir, resOv, exp, roots, gs, err := loadUniqueRaw(dir, ClosureMode, patterns, buildTags, overlay)
	if err != nil {
		return nil, err
	}
	rootSet := map[*packages.Package]bool{}
	for _, r := range roots {
		rootSet[r] = true
	}
	depsMemo := map[*packages.Package][]string{}
	computeDeps := func(start *packages.Package) []string {
		if c, ok := depsMemo[start]; ok {
			return c
		}
		seen, paths := map[*packages.Package]bool{}, map[string]struct{}{}
		var walk func(*packages.Package)
		walk = func(p *packages.Package) {
			if p == nil || seen[p] {
				return
			}
			seen[p] = true
			for _, imp := range p.Imports {
				if imp != nil {
					if imp.PkgPath != "" && imp.PkgPath != start.PkgPath {
						paths[imp.PkgPath] = struct{}{}
					}
					walk(imp)
				}
			}
		}
		walk(start)
		d := sortedKeys(paths)
		depsMemo[start] = d
		return d
	}
	byPtr, byPath := map[*packages.Package]*DiscoveredPackage{}, map[string]*DiscoveredPackage{}
	var all []*DiscoveredPackage
	packages.Visit(roots, func(p *packages.Package) bool {
		if p == nil || byPtr[p] != nil {
			return false
		}
		dp := discoveredPkgFromRaw(p, !rootSet[p], gs, computeDeps(p))
		byPtr[p] = dp
		if dp.ImportPath != "" {
			if prev := byPath[dp.ImportPath]; prev == nil || (prev.DepOnly && !dp.DepOnly) {
				byPath[dp.ImportPath] = dp
			}
		}
		all = append(all, dp)
		return true
	}, nil)
	sort.Slice(all, func(i, j int) bool {
		return cmp.Or(cmp.Compare(all[i].ImportPath, all[j].ImportPath), cmp.Compare(all[i].Dir, all[j].Dir)) < 0
	})
	rv := make([]*DiscoveredPackage, 0, len(roots))
	for _, r := range roots {
		if dp := byPtr[r]; dp != nil {
			rv = append(rv, dp)
		}
	}
	return &LoadedClosure{
		dir: loadDir, buildTags: NormalizeBuildTags(buildTags), overlay: resOv, explicitFiles: exp,
		rawRoots: roots, roots: rv, byImportPath: byPath, allPackages: all,
	}, nil
}

func (c *PackageCache) LoadClosurePackages(dir string, patterns, buildTags []string, overlay map[string][]byte) (*LoadedClosure, error) {
	cl, err := LoadClosurePackages(dir, patterns, buildTags, overlay)
	if err == nil {
		c.bumpLoad(false)
	}
	return cl, err
}

func canonVariants(p string) (out []string) {
	if p == "" {
		return nil
	}
	out = append(out, p, filepath.Clean(p))
	if abs, err := filepath.Abs(p); err == nil {
		out = append(out, filepath.Clean(abs))
		if res, err := filepath.EvalSymlinks(abs); err == nil {
			out = append(out, filepath.Clean(res))
		}
	}
	return out
}

func (c *PackageCache) MaterializeClosureSubset(closure *LoadedClosure, rootDirs map[string]bool, logger *slog.Logger) ([]*CompiledPkg, error) {
	if closure == nil {
		return nil, errf("ruraq: nil package closure")
	}
	started := time.Now()
	closure.mu.Lock()
	defer closure.mu.Unlock()
	if rootDirs != nil && len(rootDirs) == 0 {
		return nil, nil
	}
	var sel []*packages.Package
	if rootDirs == nil {
		sel = slices.Clone(closure.rawRoots)
	} else {
		canon := map[string]bool{}
		for k, want := range rootDirs {
			if want {
				for _, v := range canonVariants(k) {
					canon[v] = true
				}
			}
		}
		for _, p := range closure.rawRoots {
			if p != nil && (rootDirs[p.PkgPath] || rootDirs[p.Dir] || slices.ContainsFunc(canonVariants(pkgDirOf(p)), func(v string) bool { return canon[v] })) {
				sel = append(sel, p)
			}
		}
	}
	sel = UniqueListedPackages(sel)
	if len(sel) == 0 {
		return nil, nil
	}
	if err := CollectUnconditionalPackageErrors(sel); err != nil {
		return nil, err
	}
	sp := "ruraq.dev"
	if c != nil && c.sourcePackagePath != "" {
		sp = c.sourcePackagePath
	}
	if closure.typechecked == nil {
		closure.typechecked = map[*packages.Package]bool{}
	}
	if err := typecheckSelected(sel, closure.overlay, sp, closure.typechecked); err != nil {
		return nil, err
	}
	if err := CollectUnconditionalPackageErrors(sel); err != nil {
		return nil, err
	}
	if closure.materialized == nil {
		closure.materialized = make(map[*packages.Package]*CompiledPkg, len(sel))
	}
	loaded, err := c.wrapCompiled(sel, closure.buildTags, closure.overlay, closure.explicitFiles, closure.materialized)
	if err == nil && logger != nil {
		logger.Debug("closure subset materialized", "dir", closure.dir, "packages", len(loaded), "duration", time.Since(started))
	}
	return loaded, err
}

func pkgDirOf(p *packages.Package) string {
	if p == nil {
		return ""
	}
	if p.Dir != "" {
		return p.Dir
	}
	if f := FirstCompiledFile(p); f != "" {
		return filepath.Dir(f)
	}
	return ""
}

type (
	packageLoad struct {
		done   chan struct{}
		loaded *CompiledPkg
		err    error
	}
	PackageKey  struct{ dir, buildTags string }
	CompiledPkg struct {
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
)

func (l *CompiledPkg) RootSource() *SourcePackage {
	if l == nil || l.Root == nil {
		return nil
	}
	return cmp.Or(l.Sources[l.Root.Types], &SourcePackage{Package: l.Root, Root: true})
}

func (l *CompiledPkg) CollectPackageErrors() error {
	if l == nil {
		return nil
	}
	return CollectPackageErrors(l.Loaded)
}

func (l *CompiledPkg) CollectUnconditionalPackageErrors() error {
	if l == nil {
		return nil
	}
	return CollectUnconditionalPackageErrors(l.Loaded)
}

func (l *CompiledPkg) CheckReachableErrors(entries []*types.Func) error {
	if l == nil {
		return nil
	}
	tol, err := CollectReachablePackageErrors(l.Loaded, entries)
	if err == nil {
		l.RecordToleratedFuncs(tol)
	}
	return err
}

func (l *CompiledPkg) RecordToleratedFuncs(tol map[*ast.FuncDecl]bool) {
	if l == nil || len(tol) == 0 {
		return
	}
	l.ssaMu.Lock()
	if l.toleratedFuncs == nil {
		l.toleratedFuncs = make(map[*ast.FuncDecl]bool, len(tol))
	}
	maps.Copy(l.toleratedFuncs, tol)
	l.ssaMu.Unlock()
}

func (l *CompiledPkg) SSAPackage(pkg *types.Package) *ssa.Package {
	if l == nil || pkg == nil {
		return nil
	}
	l.ssaMu.Lock()
	defer l.ssaMu.Unlock()
	return l.ssaByTypes[pkg]
}

func (l *CompiledPkg) SSAPackageMap() map[*types.Package]*ssa.Package {
	l.ssaMu.Lock()
	defer l.ssaMu.Unlock()
	return maps.Clone(l.ssaByTypes)
}

func (l *CompiledPkg) ReleaseSSA() {
	if l != nil {
		l.ssaMu.Lock()
		l.ssaPackages, l.ssaByTypes, l.builtSSAPackages, l.ssaBuilt = nil, nil, nil, false
		l.ssaMu.Unlock()
	}
}

func (l *CompiledPkg) BuildSSA() (*ssa.Package, error) {
	if l == nil || l.Root == nil {
		return nil, errf("ruraq: source file does not identify one package")
	}
	l.ssaMu.Lock()
	defer l.ssaMu.Unlock()
	if l.ssaPackages == nil {
		prog := buildSSAProgram(l.Loaded, l.toleratedFuncs)
		if prog == nil {
			return nil, errf("ruraq: could not construct package SSA")
		}
		l.ssaPackages = prog.AllPackages()
		l.ssaByTypes, l.builtSSAPackages = make(map[*types.Package]*ssa.Package, len(l.ssaPackages)), map[*ssa.Package]bool{}
		for _, p := range l.ssaPackages {
			if p != nil && p.Pkg != nil {
				l.ssaByTypes[p.Pkg] = p
			}
		}
	}
	if root := l.ssaByTypes[l.Root.Types]; root != nil {
		return root, nil
	}
	return nil, errf("ruraq: could not construct SSA for package %s", l.Root.PkgPath)
}

func buildSSAProgram(roots []*packages.Package, tol map[*ast.FuncDecl]bool) *ssa.Program {
	if len(roots) == 0 || roots[0] == nil || roots[0].Fset == nil {
		return nil
	}
	prog := ssa.NewProgram(roots[0].Fset, ssa.InstantiateGenerics)
	rootSet := map[*packages.Package]bool{}
	for _, r := range roots {
		rootSet[r] = true
	}
	srcTypes := map[*types.Package]*packages.Package{}
	packages.Visit(roots, nil, func(p *packages.Package) {
		if p != nil && p.Types != nil && (rootSet[p] || (p.PkgPath != "ruraq.dev" && len(p.Syntax) != 0)) {
			srcTypes[p.Types] = p
		}
	})
	vis := map[*types.Package]bool{}
	var ensureDep func(*types.Package)
	ensureDep = func(tp *types.Package) {
		if tp == nil || vis[tp] || srcTypes[tp] != nil {
			return
		}
		vis[tp] = true
		for _, imp := range tp.Imports() {
			ensureDep(imp)
		}
		if prog.Package(tp) == nil {
			prog.CreatePackage(tp, nil, nil, true)
		}
	}
	packages.Visit(roots, nil, func(p *packages.Package) {
		if p == nil || p.Types == nil || (p.IllTyped && (len(tol) == 0 || len(p.Syntax) == 0)) {
			return
		}
		for _, imp := range p.Types.Imports() {
			ensureDep(imp)
		}
		if prog.Package(p.Types) != nil {
			return
		}
		var files []*ast.File
		var info *types.Info
		if srcTypes[p.Types] == p {
			files, info = stripToleratedBodies(p.Syntax, tol), p.TypesInfo
		}
		prog.CreatePackage(p.Types, files, info, true)
	})
	return prog
}

func stripToleratedBodies(files []*ast.File, tol map[*ast.FuncDecl]bool) []*ast.File {
	if len(tol) == 0 || len(files) == 0 {
		return files
	}
	out := make([]*ast.File, len(files))
	for i, f := range files {
		if f == nil || !slices.ContainsFunc(f.Decls, func(d ast.Decl) bool { fn, ok := d.(*ast.FuncDecl); return ok && tol[fn] && fn.Body != nil }) {
			out[i] = f
			continue
		}
		fc := *f
		fc.Decls = slices.Clone(f.Decls)
		for j, d := range fc.Decls {
			if fn, ok := d.(*ast.FuncDecl); ok && tol[fn] && fn.Body != nil {
				c := *fn
				c.Body = nil
				fc.Decls[j] = &c
			}
		}
		out[i] = &fc
	}
	return out
}

func (l *CompiledPkg) EnsureFunctionBuilt(fn *ssa.Function) error {
	if l == nil || fn == nil {
		return errf("ruraq: cannot build a nil SSA function")
	}
	l.ssaMu.Lock()
	defer l.ssaMu.Unlock()
	if l.ssaPackages == nil {
		return errf("ruraq: SSA package was released before function build")
	}
	owner := fn.Pkg
	if owner == nil && fn.Origin() != nil {
		owner = fn.Origin().Pkg
	}
	if owner == nil {
		if obj, ok := fn.Object().(*types.Func); ok && obj.Pkg() != nil {
			owner = l.ssaByTypes[obj.Pkg()]
		}
	}
	if owner == nil {
		return errf("ruraq: SSA function %q has no owning package", fn.Name())
	}
	if !l.builtSSAPackages[owner] {
		owner.Build()
		l.builtSSAPackages[owner] = true
		if l.Root != nil && owner.Pkg == l.Root.Types {
			l.ssaBuilt = true
		}
	}
	return nil
}

type (
	SourcePackage struct {
		*packages.Package
		ModuleGoVersion string
		FileVersions    map[*ast.File]string
		Root            bool
		mirPkg          *mir.SourcePackage
	}
	SourcePackageMap map[*types.Package]*SourcePackage
)

func (s *SourcePackage) WalkImports(targetPath string, fn func(*SourcePackage) error) error {
	if s == nil || s.Package == nil {
		return nil
	}
	seen := map[*packages.Package]bool{}
	var walk func(*packages.Package) error
	walk = func(p *packages.Package) error {
		if p == nil || seen[p] {
			return nil
		}
		seen[p] = true
		if p.Types != nil && p.Types.Path() == targetPath {
			t := p
			if len(p.Syntax) == 0 {
				cp := *p
				if err := LoadPackageDirectiveSource(&cp, nil); err != nil {
					return err
				}
				t = &cp
			}
			if err := fn(&SourcePackage{Package: t}); err != nil {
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
	return walk(s.Package)
}

func (s *SourcePackage) FunctionPositions() map[*types.Func]token.Position {
	if s == nil {
		return nil
	}
	return PackageFunctionPositions(s.Package)
}

func (s *SourcePackage) GoFileNames() []string {
	if s == nil {
		return nil
	}
	return PackageGoFiles(s.Package)
}

func (s *SourcePackage) ImportPaths() []string {
	if s == nil {
		return nil
	}
	return PackageImports(s.Package)
}

func (s *SourcePackage) CollectPackageErrors() error {
	if s == nil || s.Package == nil {
		return nil
	}
	return CollectPackageErrors([]*packages.Package{s.Package})
}

func (s *SourcePackage) CheckReachableErrors(entries []*types.Func) error {
	if s == nil || s.Package == nil {
		return nil
	}
	_, err := CollectReachablePackageErrors([]*packages.Package{s.Package}, entries)
	return err
}

func (s *SourcePackage) FirstFile() string {
	if s == nil {
		return ""
	}
	return FirstCompiledFile(s.Package)
}

func (s *SourcePackage) FileGoVersion(f *ast.File) (string, bool) {
	if s == nil {
		return "", false
	}
	v, ok := s.FileVersions[f]
	return v, ok
}

func NewSyntheticSourcePackage(p *mir.SourcePackage) *SourcePackage {
	if p == nil {
		return nil
	}
	return &SourcePackage{
		Package: &packages.Package{
			PkgPath: p.PkgPath, Name: p.Name, Dir: p.Dir, GoFiles: p.GoFiles,
			Fset: p.Fset, Syntax: p.Syntax, Types: p.Types, TypesInfo: p.TypesInfo, TypesSizes: p.TypesSizes,
		},
		ModuleGoVersion: p.ModuleGoVersion, FileVersions: p.FileVersions, Root: p.Root,
	}
}

func (s *SourcePackage) MIRSource() *mir.SourcePackage {
	if s == nil {
		return nil
	}
	if s.mirPkg != nil {
		return s.mirPkg
	}
	sp := &mir.SourcePackage{Dir: s.Dir, ModuleGoVersion: s.ModuleGoVersion, FileVersions: s.FileVersions, Root: s.Root}
	if s.Package != nil {
		sp.PkgPath, sp.Name, sp.GoFiles = s.PkgPath, s.Name, s.GoFiles
		if s.Module != nil {
			sp.ModulePath, sp.ModuleDir = s.Module.Path, s.Module.Dir
		}
		if len(s.CompiledGoFiles) != 0 {
			sp.GoFiles = s.CompiledGoFiles
		}
		sp.Fset, sp.Syntax, sp.Types, sp.TypesInfo, sp.TypesSizes = s.Fset, s.Syntax, s.Types, s.TypesInfo, s.TypesSizes
	}
	s.mirPkg = sp
	return sp
}

func NewSourcePackageMap(roots []*packages.Package) SourcePackageMap {
	sources, rootSet := SourcePackageMap{}, map[*types.Package]bool{}
	for _, p := range roots {
		if p != nil && p.Types != nil {
			rootSet[p.Types] = true
		}
	}
	packages.Visit(roots, nil, func(p *packages.Package) {
		if p.Types == nil {
			return
		}
		mv := ""
		if p.Module != nil {
			mv = p.Module.GoVersion
		}
		var fv map[*ast.File]string
		if p.TypesInfo != nil {
			fv = p.TypesInfo.FileVersions
		}
		sources[p.Types] = &SourcePackage{Package: p, ModuleGoVersion: mv, FileVersions: fv, Root: rootSet[p.Types]}
	})
	return sources
}

func CollectLoadedUnconditionalErrors(loaded []*CompiledPkg) error {
	roots := make([]*packages.Package, 0, len(loaded))
	for _, p := range loaded {
		if p != nil && p.Root != nil {
			roots = append(roots, p.Root)
		}
	}
	return CollectUnconditionalPackageErrors(roots)
}

func ListLoadedPackages(dir string, patterns, buildTags []string, overlay map[string][]byte, sourcePackagePath string) ([]*SourcePackage, error) {
	roots, err := LoadGoPackages(dir, patterns, buildTags, overlay, sourcePackagePath)
	if err != nil {
		return nil, err
	}
	if err := CollectUnconditionalPackageErrors(roots); err != nil {
		return nil, err
	}
	uniq := UniqueListedPackages(roots)
	out := make([]*SourcePackage, len(uniq))
	for i, p := range uniq {
		out[i] = &SourcePackage{Package: p, Root: true}
	}
	return out, nil
}

func FindPackageByPath(roots []*packages.Package, pkgPath string) *packages.Package {
	var found *packages.Package
	packages.Visit(roots, func(p *packages.Package) bool {
		if found == nil && p != nil && p.PkgPath == pkgPath {
			found = p
		}
		return found == nil && p != nil
	}, nil)
	return found
}

func AnalyzerFunctions(pass *analysis.Pass) []*ssa.Function {
	if pass == nil || pass.Pkg == nil || pass.Fset == nil || pass.TypesInfo == nil {
		return nil
	}
	prog, created := ssa.NewProgram(pass.Fset, ssa.InstantiateGenerics), map[*types.Package]bool{}
	var addImp func([]*types.Package)
	addImp = func(pkgs []*types.Package) {
		for _, imp := range pkgs {
			if imp != nil && imp != types.Unsafe && imp != pass.Pkg && !created[imp] {
				created[imp] = true
				addImp(imp.Imports())
				prog.CreatePackage(imp, nil, nil, true)
			}
		}
	}
	addImp(pass.Pkg.Imports())
	ssaPkg := prog.CreatePackage(pass.Pkg, pass.Files, pass.TypesInfo, true)
	ssaPkg.Build()
	var fns, inst []*ssa.Function
	seen := map[*ssa.Function]bool{}
	var add func(*ssa.Function)
	add = func(f *ssa.Function) {
		if f != nil && !seen[f] {
			seen[f] = true
			fns = append(fns, f)
			for _, a := range f.AnonFuncs {
				add(a)
			}
		}
	}
	for _, f := range pass.Files {
		if f != nil {
			for _, d := range f.Decls {
				if fd, ok := d.(*ast.FuncDecl); ok && fd.Name != nil {
					if obj, ok := pass.TypesInfo.Defs[fd.Name].(*types.Func); ok && obj != nil {
						add(prog.FuncValue(obj))
					}
				}
			}
		}
	}
	for fn := range ssautil.AllFunctions(prog) {
		if fn != nil && fn.Pkg == ssaPkg && fn.Origin() != nil && !seen[fn] {
			inst = append(inst, fn)
		}
	}
	sort.Slice(inst, func(i, j int) bool { return inst[i].RelString(nil) < inst[j].RelString(nil) })
	for _, fn := range inst {
		add(fn)
	}
	return fns
}

func PackageKeyFor(dir string, buildTags []string) PackageKey {
	if abs, err := filepath.Abs(dir); err == nil {
		dir = abs
	}
	if res, err := filepath.EvalSymlinks(dir); err == nil {
		dir = res
	}
	return PackageKey{filepath.Clean(dir), strings.Join(NormalizeBuildTags(buildTags), "\x00")}
}

func CompilationSourceFilesIR(functions []*mir.Func, sourceRoot string) []string {
	root, err := filepath.Abs(sourceRoot)
	if err != nil {
		return nil
	}
	files := map[string]struct{}{}
	add := func(p string) {
		if abs, err := filepath.Abs(p); err == nil {
			if rel, err := filepath.Rel(root, abs); err == nil && filepath.IsLocal(rel) {
				if _, err := os.Stat(abs); err == nil {
					files[abs] = struct{}{}
				}
			}
		}
	}
	for _, fn := range functions {
		if fn != nil && fn.Source != nil {
			for _, p := range fn.Source.GoFiles {
				add(p)
			}
		}
	}
	add(filepath.Join(root, "go.mod"))
	add(filepath.Join(root, "go.sum"))
	return sortedKeys(files)
}

func loadUniqueRaw(dir string, mode packages.LoadMode, pats, tags []string, ov map[string][]byte) (string, map[string][]byte, []string, []*packages.Package, string, error) {
	absDir, err := filepath.Abs(cmp.Or(dir, "."))
	if err != nil {
		return "", nil, nil, nil, "", wrap("resolve package directory", err)
	}
	if len(pats) == 0 {
		pats = []string{"."}
	}
	resOv := make(map[string][]byte, len(ov))
	maps.Copy(resOv, ov)
	resPats, fileOv, exp, loadDir, err := PackageInputs(absDir, pats)
	if err != nil {
		return "", nil, nil, nil, "", err
	}
	for p, b := range fileOv {
		if _, ex := resOv[p]; !ex {
			resOv[p] = b
		}
	}
	absLoad, err := filepath.Abs(loadDir)
	if err != nil {
		return "", nil, nil, nil, "", wrap("resolve package directory", err)
	}
	if len(resPats) == 0 {
		resPats = []string{"."}
	}
	raw, err := packages.Load(newPkgConfig(absLoad, mode, tags, resOv), resPats...)
	if err != nil {
		return "", nil, nil, nil, "", err
	}
	roots := UniqueListedPackages(slices.Clone(raw))
	gs := deriveGorootSrc(roots)
	if gs == "" {
		if env, err := ResolveToolchainEnv(loadDir); err == nil && env.GOROOT != "" {
			gs = filepath.Join(env.GOROOT, "src")
		}
	}
	return loadDir, resOv, exp, roots, gs, nil
}

func discoveredPkgFromRaw(p *packages.Package, depOnly bool, gs string, deps []string) *DiscoveredPackage {
	dir := pkgDirOf(p)
	ms := make([]string, len(p.Errors))
	for i, e := range p.Errors {
		ms[i] = e.Error()
	}
	var convMod func(*packages.Module) *DiscoveredModule
	convMod = func(m *packages.Module) *DiscoveredModule {
		if m == nil {
			return nil
		}
		return &DiscoveredModule{
			Path:      m.Path,
			Dir:       m.Dir,
			GoMod:     m.GoMod,
			GoVersion: m.GoVersion,
			Main:      m.Main,
			Replace:   convMod(m.Replace),
		}
	}
	std := false
	if p.Module == nil {
		first, _, _ := strings.Cut(p.PkgPath, "/")
		std = p.PkgPath == "unsafe" || (gs != "" && dir != "" && isUnderDir(dir, gs)) || (gs == "" && p.PkgPath != "" && !strings.Contains(first, "."))
	}
	return &DiscoveredPackage{
		Dir: dir, ImportPath: p.PkgPath, Name: p.Name, Standard: std, DepOnly: depOnly,
		ExportFile: p.ExportFile, GoFiles: slices.Clone(p.GoFiles),
		CompiledGoFiles: slices.Clone(p.CompiledGoFiles), EmbedFiles: slices.Clone(p.EmbedFiles),
		Imports: PackageImports(p), Deps: slices.Clone(deps), Module: convMod(p.Module),
		HasErrors: len(p.Errors) > 0, ErrorMsg: strings.Join(ms, "; "),
	}
}

func LoadCompilePackages(absPath string, buildTags []string, ruraqPkg string) ([]*packages.Package, error) {
	return LoadGoPackages(filepath.Dir(absPath), []string{"."}, buildTags, nil, ruraqPkg)
}

func LoadGoPackages(dir string, patterns, buildTags []string, overlay map[string][]byte, ruraqPkg string) ([]*packages.Package, error) {
	absDir, err := filepath.Abs(dir)
	if err != nil {
		return nil, wrap("resolve package directory", err)
	}
	if len(patterns) == 0 {
		patterns = []string{"."}
	}
	roots, err := packages.Load(newPkgConfig(absDir, ClosureMode, buildTags, overlay), patterns...)
	if err != nil {
		return nil, err
	}
	return roots, typecheckSelected(roots, overlay, ruraqPkg, nil)
}

func typecheckSelected(roots []*packages.Package, ov map[string][]byte, ruraqPkg string, checked map[*packages.Package]bool) error {
	if err := loadDependencyExportTypes(roots, ruraqPkg); err != nil {
		return err
	}
	return typecheckLoadedPackagesWithMemo(roots, ov, ruraqPkg, checked)
}

func isRuraqPkg(p, ruraqPkg string) bool { return p == ruraqPkg || p == "ruraq.dev" }

func rootAndMainMods(roots []*packages.Package) (map[*packages.Package]bool, map[string]bool) {
	rs, mm := make(map[*packages.Package]bool, len(roots)), map[string]bool{}
	for _, r := range roots {
		if r != nil {
			rs[r] = true
			if r.Module != nil && r.Module.Main {
				mm[r.Module.Path] = true
			}
		}
	}
	return rs, mm
}

func isLocalSrcPkg(p *packages.Package, mm map[string]bool, ruraqPkg string) bool {
	return p != nil && p.Module != nil && !isRuraqPkg(p.PkgPath, ruraqPkg) &&
		(mm[p.Module.Path] || (p.Module.Replace != nil && p.Module.Replace.Dir != ""))
}

func loadDependencyExportTypes(roots []*packages.Package, ruraqPkg string) error {
	rootSet, mainMods := rootAndMainMods(roots)
	isLocal := func(p *packages.Package) bool {
		return isLocalSrcPkg(p, mainMods, ruraqPkg) && len(p.CompiledGoFiles) != 0
	}
	expByPath := map[string]string{}
	packages.Visit(roots, func(p *packages.Package) bool {
		if p != nil && !rootSet[p] && !isLocal(p) && p.PkgPath != "" && p.ExportFile != "" {
			if _, ex := expByPath[p.PkgPath]; !ex {
				expByPath[p.PkgPath] = p.ExportFile
			}
		}
		return p != nil
	}, nil)
	var active *packages.Package
	gcImp := importer.ForCompiler(token.NewFileSet(), "gc", func(p string) (io.ReadCloser, error) {
		if active != nil && active.PkgPath == p && active.ExportFile != "" {
			return os.Open(active.ExportFile)
		}
		if exp := expByPath[p]; exp != "" {
			return os.Open(exp)
		}
		return nil, errf("ruraq: dependency %q has no compiler export data", p)
	})
	state := map[*packages.Package]uint8{}
	var visit func(*packages.Package) error
	visit = func(p *packages.Package) error {
		if p == nil || state[p] == 2 {
			return nil
		}
		if state[p] == 1 {
			return errf("ruraq: import cycle while reading export data for %q", p.PkgPath)
		}
		state[p] = 1
		for _, ip := range PackageImports(p) {
			if err := visit(p.Imports[ip]); err != nil {
				return err
			}
		}
		switch {
		case rootSet[p] || isLocal(p):
		case p.PkgPath == "unsafe":
			p.Types = types.Unsafe
		case p.Types != nil && p.Types.Complete():
		case p.ExportFile == "":
			return errf("ruraq: dependency %q has no compiler export data", p.PkgPath)
		default:
			active = p
			tp, err := gcImp.Import(p.PkgPath)
			active = nil
			if err != nil {
				return wrap(fmt.Sprintf("ruraq: decode export data for %q", p.PkgPath), err)
			}
			p.Types = tp
			if isRuraqPkg(p.PkgPath, ruraqPkg) {
				installRURAQIntrinsicExportTypes(tp)
			}
		}
		state[p] = 2
		return nil
	}
	for _, r := range roots {
		if err := visit(r); err != nil {
			return err
		}
	}
	return nil
}

func installRURAQIntrinsicExportTypes(pkg *types.Package) {
	if pkg == nil || pkg.Scope() == nil {
		return
	}
	mk := func(n string) *types.Named {
		if pkg.Scope().Lookup(n) != nil {
			return nil
		}
		obj := types.NewTypeName(token.NoPos, pkg, n, nil)
		pkg.Scope().Insert(obj)
		return types.NewNamed(obj, types.NewStruct(nil, nil), nil)
	}
	for _, n := range []string{"kernelSocket", "ksockCreateOpts", "ksockAddr", "fileDynptr"} {
		mk(n)
	}
	if kf := mk("kernelFile"); kf != nil {
		v := func(n string, t types.Type) *types.Var { return types.NewVar(token.NoPos, pkg, n, t) }
		kf.AddMethod(types.NewFunc(token.NoPos, pkg, "ReadAt", types.NewSignatureType(
			v("r", types.NewPointer(kf)), nil, nil,
			types.NewTuple(v("p", types.NewSlice(types.Typ[types.Byte])), v("off", types.Typ[types.Int64])),
			types.NewTuple(v("n", types.Typ[types.Int]), v("err", types.Universe.Lookup("error").Type())), false,
		)))
	}
}

func readOverlayOrFile(ov map[string][]byte, fn string, rf func(string) ([]byte, error)) ([]byte, error) {
	if s, ok := ov[fn]; ok {
		return s, nil
	}
	clean := filepath.Clean(fn)
	for p, s := range ov {
		if filepath.Clean(p) == clean {
			return s, nil
		}
		if abs, err := filepath.Abs(p); err == nil && filepath.Clean(abs) == clean {
			return s, nil
		}
	}
	if rf == nil {
		rf = os.ReadFile
	}
	return rf(fn)
}

func parsePkgFiles(fset *token.FileSet, fns []string, ov map[string][]byte, rf func(string) ([]byte, error), kind string) ([]*ast.File, error) {
	out := make([]*ast.File, 0, len(fns))
	for _, fn := range fns {
		src, err := readOverlayOrFile(ov, fn, rf)
		if err != nil {
			return nil, wrap(fmt.Sprintf("ruraq: read %s %q", kind, fn), err)
		}
		f, err := parser.ParseFile(fset, fn, src, parseFlags)
		if err != nil {
			return nil, wrap(fmt.Sprintf("ruraq: parse %s %q", kind, fn), err)
		}
		out = append(out, f)
	}
	return out, nil
}

func isBPFCandidateRoot(r *packages.Package, ov map[string][]byte, ruraqPkg string) bool {
	if r == nil {
		return false
	}
	if isRuraqPkg(r.PkgPath, ruraqPkg) || len(r.Errors) > 0 || r.Imports[ruraqPkg] != nil || r.Imports["ruraq.dev"] != nil {
		return true
	}
	for _, imp := range r.Imports {
		if imp != nil && isRuraqPkg(imp.PkgPath, ruraqPkg) {
			return true
		}
	}
	for _, fn := range r.CompiledGoFiles {
		src, err := readOverlayOrFile(ov, fn, os.ReadFile)
		if err != nil {
			return true
		}
		if !bytes.Contains(src, []byte("//ruraq:")) {
			continue
		}
		fset := token.NewFileSet()
		var sc scanner.Scanner
		sc.Init(fset.AddFile(fn, fset.Base(), len(src)), src, nil, scanner.ScanComments)
		for pos, tok, lit := sc.Scan(); tok != token.EOF; pos, tok, lit = sc.Scan() {
			if tok == token.COMMENT {
				if dir, ok := ast.ParseDirective(pos, lit); ok && dir.Tool == "ruraq" {
					return true
				}
			}
		}
	}
	return false
}

func typecheckLoadedPackagesWithMemo(roots []*packages.Package, ov map[string][]byte, ruraqPkg string, checked map[*packages.Package]bool) error {
	rootSet, mainMods := rootAndMainMods(roots)
	var needed map[*packages.Package]bool
	if len(roots) > 1 {
		needed = map[*packages.Package]bool{}
		var mark func(*packages.Package)
		mark = func(p *packages.Package) {
			if p != nil && !needed[p] {
				needed[p] = true
				for _, d := range p.Imports {
					mark(d)
				}
			}
		}
		for _, r := range roots {
			if isBPFCandidateRoot(r, ov, ruraqPkg) {
				mark(r)
			}
		}
	}
	vis := map[*packages.Package]bool{}
	var visit func(*packages.Package) error
	visit = func(p *packages.Package) error {
		if p == nil || vis[p] || (checked != nil && checked[p]) {
			vis[p] = true
			return nil
		}
		vis[p] = true
		local := isLocalSrcPkg(p, mainMods, ruraqPkg)
		if needed != nil && !needed[p] {
			if rootSet[p] || local {
				stub := types.NewPackage(p.PkgPath, p.Name)
				stub.MarkComplete()
				p.Types, p.Fset, p.TypesInfo = stub, cmp.Or(p.Fset, token.NewFileSet()), cmp.Or(p.TypesInfo, &types.Info{})
			}
			return nil
		}
		for _, ip := range PackageImports(p) {
			if err := visit(p.Imports[ip]); err != nil {
				return err
			}
		}
		var err error
		if rootSet[p] || local {
			err = typecheckLoadedRoot(p, ov)
		} else if isRuraqPkg(p.PkgPath, ruraqPkg) {
			err = LoadPackageDirectiveSource(p, ov)
		} else {
			return nil
		}
		if err == nil && checked != nil {
			checked[p] = true
		}
		return err
	}
	for _, r := range roots {
		if err := visit(r); err != nil {
			return err
		}
	}
	return nil
}

func LoadPackageDirectiveSource(pkg *packages.Package, ov map[string][]byte) error {
	if pkg == nil || pkg.Types == nil || pkg.Types.Scope() == nil {
		return nil
	}
	fset, fns := token.NewFileSet(), pkg.CompiledGoFiles
	if len(fns) == 0 {
		fns = pkg.GoFiles
	}
	syntax, err := parsePkgFiles(fset, fns, ov, os.ReadFile, "directive source")
	if err != nil {
		return err
	}
	installRURAQIntrinsicExportTypes(pkg.Types)
	info := &types.Info{Defs: map[*ast.Ident]types.Object{}}
	bind := func(id *ast.Ident) {
		if obj := pkg.Types.Scope().Lookup(id.Name); obj != nil {
			info.Defs[id] = obj
		}
	}
	for _, file := range syntax {
		for _, d := range file.Decls {
			switch decl := d.(type) {
			case *ast.FuncDecl:
				bind(decl.Name)
				if decl.Doc != nil && slices.ContainsFunc(decl.Doc.List, func(c *ast.Comment) bool {
					return strings.HasPrefix(strings.TrimSpace(strings.TrimPrefix(c.Text, "//")), "ruraq:kfunc ")
				}) {
					if err := installKfuncExportDecl(pkg.Types, info, decl); err != nil {
						return wrap(fmt.Sprintf("ruraq: import kfunc declaration %s", decl.Name.Name), err)
					}
				}
			case *ast.GenDecl:
				for _, s := range decl.Specs {
					switch it := s.(type) {
					case *ast.ValueSpec:
						for _, id := range it.Names {
							bind(id)
						}
					case *ast.TypeSpec:
						bind(it.Name)
					}
				}
			}
		}
	}
	pkg.Fset, pkg.Syntax, pkg.TypesInfo = fset, syntax, info
	return nil
}

func installKfuncExportDecl(pkg *types.Package, info *types.Info, decl *ast.FuncDecl) error {
	if pkg == nil || info == nil || decl == nil || decl.Type == nil {
		return errf("incomplete kfunc declaration")
	}
	if ex := pkg.Scope().Lookup(decl.Name.Name); ex != nil {
		fn, ok := ex.(*types.Func)
		if !ok {
			return errf("kfunc name %q conflicts with a non-function export", decl.Name.Name)
		}
		info.Defs[decl.Name] = fn
		return nil
	}
	var kfType func(ast.Expr) (types.Type, error)
	kfType = func(expr ast.Expr) (types.Type, error) {
		switch e := expr.(type) {
		case *ast.Ident:
			for _, sc := range []*types.Scope{pkg.Scope(), types.Universe} {
				if tn, ok := sc.Lookup(e.Name).(*types.TypeName); ok {
					return tn.Type(), nil
				}
			}
			return nil, errf("unknown type %q in kfunc declaration", e.Name)
		case *ast.StarExpr:
			elt, err := kfType(e.X)
			if err != nil {
				return nil, err
			}
			return types.NewPointer(elt), nil
		case *ast.ArrayType, *ast.Ellipsis:
			var eltExpr ast.Expr
			if a, ok := e.(*ast.ArrayType); ok {
				if a.Len != nil {
					return nil, errf("fixed arrays are not supported in kfunc declarations")
				}
				eltExpr = a.Elt
			} else if el, ok := e.(*ast.Ellipsis); ok {
				eltExpr = el.Elt
			}
			elt, err := kfType(eltExpr)
			if err != nil {
				return nil, err
			}
			return types.NewSlice(elt), nil
		}
		return nil, errf("unsupported type expression %T in kfunc declaration", expr)
	}
	mkTuple := func(fl *ast.FieldList) (*types.Tuple, error) {
		var vars []*types.Var
		if fl != nil {
			for _, f := range fl.List {
				t, err := kfType(f.Type)
				if err != nil {
					return nil, err
				}
				if len(f.Names) == 0 {
					vars = append(vars, types.NewVar(f.Pos(), pkg, "", t))
				}
				for _, n := range f.Names {
					vars = append(vars, types.NewVar(n.Pos(), pkg, n.Name, t))
				}
			}
		}
		return types.NewTuple(vars...), nil
	}
	params, err := mkTuple(decl.Type.Params)
	if err != nil {
		return err
	}
	results, err := mkTuple(decl.Type.Results)
	if err != nil {
		return err
	}
	variadic := false
	if p := decl.Type.Params; p != nil && len(p.List) > 0 {
		_, variadic = p.List[len(p.List)-1].Type.(*ast.Ellipsis)
	}
	fn := types.NewFunc(decl.Name.Pos(), pkg, decl.Name.Name, types.NewSignatureType(nil, nil, nil, params, results, variadic))
	pkg.Scope().Insert(fn)
	info.Defs[decl.Name] = fn
	return nil
}

type packageImportMap map[string]*packages.Package

func (m packageImportMap) Import(p string) (*types.Package, error) {
	if p == "unsafe" {
		return types.Unsafe, nil
	}
	if pkg := m[p]; pkg != nil && pkg.Types != nil && pkg.Types.Complete() {
		return pkg.Types, nil
	}
	return nil, errf("ruraq: imported package %q has no complete export data", p)
}

func typecheckLoadedRoot(r *packages.Package, ov map[string][]byte) error {
	return typecheckLoadedRootWithReader(r, ov, os.ReadFile)
}

func typecheckLoadedRootWithReader(r *packages.Package, ov map[string][]byte, rf func(string) ([]byte, error)) error {
	if r == nil || r.PkgPath == "" {
		return errf("ruraq: package loader returned incomplete root metadata")
	}
	r.Fset, r.Errors = cmp.Or(r.Fset, token.NewFileSet()), nil
	syntax, err := parsePkgFiles(r.Fset, r.CompiledGoFiles, ov, rf, "source file")
	if err != nil {
		return err
	}
	r.Syntax = syntax
	info := &types.Info{
		Types: map[ast.Expr]types.TypeAndValue{}, Defs: map[*ast.Ident]types.Object{},
		Uses: map[*ast.Ident]types.Object{}, Implicits: map[ast.Node]types.Object{},
		Instances: map[*ast.Ident]types.Instance{}, Scopes: map[ast.Node]*types.Scope{},
		Selections: map[*ast.SelectorExpr]*types.Selection{}, FileVersions: map[*ast.File]string{},
	}
	cfg := &types.Config{
		Importer: packageImportMap(r.Imports), Sizes: r.TypesSizes,
		Error: func(err error) {
			pos, msg := "-", err.Error()
			var te types.Error
			if errors.As(err, &te) {
				if te.Pos.IsValid() {
					pos = r.Fset.Position(te.Pos).String()
				}
				msg = te.Msg
			}
			if !strings.HasPrefix(msg, "illegal types for operand: println") {
				r.Errors = append(r.Errors, packages.Error{Pos: pos, Msg: msg, Kind: packages.TypeError})
			}
		},
	}
	if r.Module != nil && r.Module.GoVersion != "" {
		cfg.GoVersion = "go" + r.Module.GoVersion
	}
	if tp, err := cfg.Check(r.PkgPath, r.Fset, r.Syntax, info); tp != nil {
		r.Types, r.IllTyped = tp, err != nil
	} else {
		r.IllTyped = err != nil
	}
	r.TypesInfo = info
	return nil
}

func ContainsCompiledGoFile(files []string, req string) bool {
	return slices.ContainsFunc(files, func(f string) bool { return SamePath(f, req) })
}

type (
	packageDiagnostic struct {
		packagePath string
		problem     packages.Error
	}
	PackageLoadError struct{ diagnostics []packageDiagnostic }
)

func (e *PackageLoadError) Error() string {
	ms := make([]string, len(e.diagnostics))
	for i, d := range e.diagnostics {
		ms[i] = d.problem.Error()
	}
	slices.Sort(ms)
	return "ruraq: package load failed: " + strings.Join(ms, "; ")
}

func (e *PackageLoadError) FormatBuild(dir string) (string, bool) {
	groups := map[string]map[string]struct{}{}
	for _, d := range e.diagnostics {
		if d.problem.Kind != packages.ParseError && d.problem.Kind != packages.TypeError {
			continue
		}
		pos := ""
		if p := d.problem.Pos; p != "" && p != "-" {
			end := len(p)
			for range 2 {
				sep := strings.LastIndexByte(p[:end], ':')
				if sep < 0 {
					break
				}
				if _, err := strconv.Atoi(p[sep+1 : end]); err != nil {
					break
				}
				end = sep
			}
			pos = diag.ShortPath(dir, p[:end]) + p[end:] + ": "
		}
		if groups[d.packagePath] == nil {
			groups[d.packagePath] = map[string]struct{}{}
		}
		groups[d.packagePath][pos+d.problem.Msg] = struct{}{}
	}
	if len(groups) == 0 {
		return "", false
	}
	var out strings.Builder
	for _, p := range sortedKeys(groups) {
		fmt.Fprintln(&out, "#", p)
		for _, l := range sortedKeys(groups[p]) {
			fmt.Fprintln(&out, l)
		}
	}
	return strings.TrimSuffix(out.String(), "\n"), true
}

func addDiag(diags *[]packageDiagnostic, seen map[string]struct{}, pkgPath string, pe packages.Error) {
	k := fmt.Sprintf("%s\x00%d\x00%s\x00%s", pkgPath, pe.Kind, pe.Pos, pe.Msg)
	if _, dup := seen[k]; !dup {
		seen[k] = struct{}{}
		*diags = append(*diags, packageDiagnostic{pkgPath, pe})
	}
}

func collectPkgErrs(roots []*packages.Package, skipType bool) error {
	var diags []packageDiagnostic
	seen := map[string]struct{}{}
	packages.Visit(roots, nil, func(p *packages.Package) {
		for _, pe := range p.Errors {
			if !skipType || pe.Kind != packages.TypeError {
				addDiag(&diags, seen, p.PkgPath, pe)
			}
		}
	})
	if len(diags) == 0 {
		return nil
	}
	return &PackageLoadError{diags}
}

func CollectPackageErrors(roots []*packages.Package) error { return collectPkgErrs(roots, false) }

func CollectUnconditionalPackageErrors(roots []*packages.Package) error {
	return collectPkgErrs(roots, true)
}

func HasPackageErrors(roots []*packages.Package) bool {
	found := false
	packages.Visit(roots, nil, func(p *packages.Package) { found = found || len(p.Errors) > 0 })
	return found
}

func resolvePkgErrPos(p *packages.Package, posStr string) token.Pos {
	if p == nil || p.Fset == nil || posStr == "" || posStr == "-" {
		return token.NoPos
	}
	sep := strings.LastIndexByte(posStr, ':')
	if sep < 0 {
		return token.NoPos
	}
	n1, err := strconv.Atoi(posStr[sep+1:])
	if err != nil {
		return token.NoPos
	}
	fn, line, col := posStr[:sep], n1, 1
	if prev := strings.LastIndexByte(fn, ':'); prev >= 0 {
		if n2, err2 := strconv.Atoi(fn[prev+1:]); err2 == nil {
			fn, line, col = fn[:prev], n2, n1
		}
	}
	res := token.NoPos
	p.Fset.Iterate(func(f *token.File) bool {
		if !SamePath(f.Name(), fn) {
			return true
		}
		if line >= 1 && line <= f.LineCount() {
			pos := f.LineStart(line)
			if col > 1 && int(pos)+col-1 <= f.Base()+f.Size() {
				pos += token.Pos(col - 1)
			}
			res = pos
		}
		return false
	})
	return res
}

func CollectBPFReachableFuncs(roots []*packages.Package, entries []*types.Func) map[*types.Func]bool {
	type pkgNode struct {
		p *packages.Package
		n ast.Node
	}
	nodes, methods := map[types.Object]pkgNode{}, map[string][]*types.Func{}
	packages.Visit(roots, nil, func(p *packages.Package) {
		if p == nil || p.TypesInfo == nil {
			return
		}
		for _, f := range p.Syntax {
			if f == nil {
				continue
			}
			for _, d := range f.Decls {
				switch d := d.(type) {
				case *ast.FuncDecl:
					if fn, ok := p.TypesInfo.Defs[d.Name].(*types.Func); ok && fn != nil {
						nodes[fn] = pkgNode{p, d}
						if d.Recv != nil {
							methods[fn.Name()] = append(methods[fn.Name()], fn)
						}
					}
				case *ast.GenDecl:
					for _, sp := range d.Specs {
						switch s := sp.(type) {
						case *ast.ValueSpec:
							for _, id := range s.Names {
								if o := p.TypesInfo.Defs[id]; o != nil {
									nodes[o] = pkgNode{p, s}
								}
							}
						case *ast.TypeSpec:
							if o := p.TypesInfo.Defs[s.Name]; o != nil {
								nodes[o] = pkgNode{p, s}
							}
						}
					}
				}
			}
		}
	})
	vis, reach := map[types.Object]bool{}, map[*types.Func]bool{}
	var q []types.Object
	enq := func(o types.Object) {
		if o != nil && !vis[o] {
			vis[o] = true
			q = append(q, o)
		}
	}
	for _, e := range entries {
		enq(e)
	}
	walk := func(p *packages.Package, n ast.Node) {
		if p == nil || p.TypesInfo == nil || n == nil {
			return
		}
		ast.Inspect(n, func(x ast.Node) bool {
			switch x := x.(type) {
			case *ast.Ident:
				enq(p.TypesInfo.Uses[x])
			case *ast.SelectorExpr:
				if sel := p.TypesInfo.Selections[x]; sel != nil && sel.Obj() != nil {
					enq(sel.Obj())
					if sel.Kind() == types.MethodVal || sel.Kind() == types.MethodExpr {
						if _, ok := types.Unalias(sel.Recv()).Underlying().(*types.Interface); ok {
							for _, m := range methods[sel.Obj().Name()] {
								enq(m)
							}
						}
					}
				}
			}
			return true
		})
	}
	for len(q) > 0 {
		o := q[0]
		q = q[1:]
		if fn, ok := o.(*types.Func); ok {
			reach[fn] = true
		}
		if pn, ok := nodes[o]; ok {
			if fd, ok := pn.n.(*ast.FuncDecl); ok {
				walk(pn.p, fd.Type)
				walk(pn.p, fd.Body)
			} else {
				walk(pn.p, pn.n)
			}
		}
	}
	return reach
}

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
	reach, tolFuncs, seen := CollectBPFReachableFuncs(roots, entries), map[*ast.FuncDecl]bool{}, map[string]struct{}{}
	var diags []packageDiagnostic
	packages.Visit(roots, nil, func(p *packages.Package) {
		if p == nil || len(p.Errors) == 0 {
			return
		}
		tolFiles := map[*ast.File]bool{}
		type unusedItem struct {
			f *ast.File
			e packages.Error
		}
		var unused []unusedItem
		for _, pe := range p.Errors {
			pos := token.NoPos
			if pe.Kind == packages.TypeError && p.TypesInfo != nil {
				pos = resolvePkgErrPos(p, pe.Pos)
			}
			var ef *ast.File
			if pos.IsValid() {
				for _, f := range p.Syntax {
					if f != nil && pos >= f.Pos() && pos <= f.End() {
						ef = f
						break
					}
				}
			}
			if ef == nil {
				addDiag(&diags, seen, p.PkgPath, pe)
				continue
			}
			var efn *ast.FuncDecl
			for _, d := range ef.Decls {
				if fn, ok := d.(*ast.FuncDecl); ok && fn.Body != nil && pos >= fn.Body.Pos() && pos <= fn.Body.End() {
					efn = fn
					break
				}
			}
			if efn != nil {
				if fnObj, _ := p.TypesInfo.Defs[efn.Name].(*types.Func); fnObj == nil || !reach[fnObj] {
					tolFuncs[efn], tolFiles[ef] = true, true
					continue
				}
			} else if strings.Contains(pe.Msg, "imported and not used") {
				unused = append(unused, unusedItem{ef, pe})
				continue
			}
			addDiag(&diags, seen, p.PkgPath, pe)
		}
		for _, u := range unused {
			if !tolFiles[u.f] {
				addDiag(&diags, seen, p.PkgPath, u.e)
			}
		}
	})
	if len(diags) != 0 {
		return nil, &PackageLoadError{diags}
	}
	return tolFuncs, nil
}

func SamePath(a, b string) bool {
	if filepath.Clean(a) == filepath.Clean(b) {
		return true
	}
	ra, ea := filepath.EvalSymlinks(a)
	rb, eb := filepath.EvalSymlinks(b)
	return ea == nil && eb == nil && ra == rb
}

func PackageInputs(dir string, pats []string) ([]string, map[string][]byte, []string, string, error) {
	if len(pats) == 0 {
		pats = []string{"."}
	}
	fcnt := 0
	for _, p := range pats {
		if filepath.Ext(p) == ".go" {
			fcnt++
		}
	}
	if fcnt == 0 {
		return pats, nil, nil, dir, nil
	}
	bad := func(e error) ([]string, map[string][]byte, []string, string, error) { return nil, nil, nil, "", e }
	if fcnt != len(pats) {
		return bad(errf("ruraq: Go source files cannot be mixed with package patterns"))
	}
	files, pkgName, commonDir := make([]string, 0, len(pats)), "", ""
	for _, p := range pats {
		f := p
		if !filepath.IsAbs(f) {
			f = filepath.Join(dir, f)
		}
		f, err := filepath.Abs(f)
		if err != nil {
			return bad(wrap(fmt.Sprintf("ruraq: resolve source file %q", p), err))
		}
		if strings.HasSuffix(f, "_test.go") {
			return bad(errf("ruraq: test source file %q cannot be compiled", p))
		}
		info, err := os.Stat(f)
		if err != nil {
			return bad(wrap(fmt.Sprintf("ruraq: source file %q", p), err))
		}
		if info.IsDir() {
			return bad(errf("ruraq: source path %q is a directory", p))
		}
		if fd := filepath.Dir(f); commonDir != "" && commonDir != fd {
			return bad(errf("ruraq: named Go files must all be in one directory"))
		} else {
			commonDir = fd
		}
		parsed, err := parser.ParseFile(token.NewFileSet(), f, nil, parser.PackageClauseOnly)
		if err != nil {
			return bad(wrap(fmt.Sprintf("ruraq: parse source file %q", p), err))
		}
		if pkgName != "" && parsed.Name.Name != pkgName {
			return bad(errf("ruraq: named Go files have different package clauses"))
		}
		pkgName = parsed.Name.Name
		files = append(files, f)
	}
	sel := make(map[string]bool, len(files))
	for _, f := range files {
		sel[f] = true
	}
	entries, err := os.ReadDir(commonDir)
	if err != nil {
		return bad(wrap(fmt.Sprintf("ruraq: read source directory %q", commonDir), err))
	}
	ov := map[string][]byte{}
	for _, e := range entries {
		if n := e.Name(); filepath.Ext(n) == ".go" && !strings.HasSuffix(n, "_test.go") {
			if f := filepath.Join(commonDir, n); !sel[f] {
				ov[f] = []byte("package " + pkgName + "\n")
			}
		}
	}
	return []string{"."}, ov, files, commonDir, nil
}

func FirstCompiledFile(p *packages.Package) string {
	if p == nil {
		return ""
	}
	if len(p.CompiledGoFiles) != 0 {
		return p.CompiledGoFiles[0]
	}
	if len(p.GoFiles) != 0 {
		return filepath.Join(p.Dir, p.GoFiles[0])
	}
	return ""
}

func UniqueListedPackages(roots []*packages.Package) []*packages.Package {
	out, seen := roots[:0], make(map[string]bool, len(roots))
	for _, p := range roots {
		k := p.ID + "\x00" + p.PkgPath + "\x00" + p.Dir
		if !seen[k] {
			seen[k] = true
			out = append(out, p)
		}
	}
	return out
}

func PackageFunctionPositions(p *packages.Package) map[*types.Func]token.Position {
	pos := map[*types.Func]token.Position{}
	for _, f := range p.Syntax {
		for _, d := range f.Decls {
			if fn, ok := d.(*ast.FuncDecl); ok && fn.Recv == nil {
				if obj, ok := p.TypesInfo.Defs[fn.Name].(*types.Func); ok {
					pos[obj] = p.Fset.Position(fn.Pos())
				}
			}
		}
	}
	return pos
}

func PackageFunctionSignature(fn *types.Func) string {
	sig, ok := fn.Type().(*types.Signature)
	if !ok {
		return ""
	}
	un := func(t *types.Tuple) *types.Tuple {
		vs := make([]*types.Var, t.Len())
		for i := range vs {
			vs[i] = types.NewVar(token.NoPos, nil, "", t.At(i).Type())
		}
		return types.NewTuple(vs...)
	}
	return types.TypeString(types.NewSignatureType(nil, nil, nil, un(sig.Params()), un(sig.Results()), sig.Variadic()), PackageNameQualifier)
}

func PackageGoFiles(p *packages.Package) []string {
	out := make([]string, len(p.GoFiles))
	for i, f := range p.GoFiles {
		out[i] = filepath.Base(f)
	}
	slices.Sort(out)
	return out
}

// PackageImports returns the sorted import paths of package p.
func PackageImports(p *packages.Package) []string { return sortedKeys(p.Imports) }

func PackageNameQualifier(p *types.Package) string { return p.Name() }

func NewAnalyzerModuleBuilder(pass *analysis.Pass, hooks BuildHooks) func(*types.Func, SourcePackageMap, string) (*mir.Module, error) {
	var built bool
	var srcFns []*ssa.Function
	return func(entry *types.Func, sources SourcePackageMap, pkgPath string) (*mir.Module, error) {
		if pass == nil || entry == nil {
			return nil, errf("ruraq: analyzer entry has no source function")
		}
		if !built {
			srcFns, built = AnalyzerFunctions(pass), true
		}
		idx := slices.IndexFunc(srcFns, func(fn *ssa.Function) bool { obj, ok := fn.Object().(*types.Func); return ok && obj == entry })
		if idx < 0 {
			return nil, errf("ruraq: analyzer could not build SSA for entry %s", entry.Name())
		}
		entryFn := srcFns[idx]
		fns := append([]*ssa.Function{entryFn}, slices.DeleteFunc(slices.Clone(srcFns), func(f *ssa.Function) bool { return f == nil || f == entryFn })...)
		analyzerHooks := hooks
		analyzerHooks.AnalyzerMode = true
		mod, _, err := BuildModuleIRFrontend(fns, sources, pkgPath, analyzerHooks)
		if err != nil {
			return nil, err
		}
		if err := mir.VerifyModule(mod); err != nil {
			return nil, err
		}
		return mod, nil
	}
}

func AnalyzerSourcePackages(pass *analysis.Pass) SourcePackageMap {
	if pass == nil || pass.Pkg == nil {
		return nil
	}
	p := &packages.Package{
		Name: pass.Pkg.Name(), PkgPath: pass.Pkg.Path(), Types: pass.Pkg,
		TypesInfo: pass.TypesInfo, TypesSizes: pass.TypesSizes, Syntax: pass.Files, Fset: pass.Fset,
	}
	return SourcePackageMap{pass.Pkg: &SourcePackage{Package: p, Root: true}}
}

type (
	EmbedKind    uint8
	EmbedEntry   = mir.EmbedEntry
	EmbedVarPlan struct {
		Obj     *types.Var
		Kind    EmbedKind
		Entries []EmbedEntry
	}
)

const (
	EmbedNone EmbedKind = iota
	EmbedString
	EmbedBytes
	EmbedFS
)

func SplitEmbedPath(name string) (dir, elem string, isDir bool) {
	if name != "" && name[len(name)-1] == '/' {
		isDir, name = true, name[:len(name)-1]
	}
	if i := strings.LastIndexByte(name, '/'); i >= 0 {
		return name[:i], name[i+1:], isDir
	}
	return ".", name, isDir
}

func EmbedFileLess(x, y string) bool {
	xd, xe, _ := SplitEmbedPath(x)
	yd, ye, _ := SplitEmbedPath(y)
	return xd < yd || (xd == yd && xe < ye)
}

func ValidateEmbedPattern(pat string) error { _, _, err := validateEmbedPattern(pat); return err }

func ParsePackageEmbeds(files []*ast.File, fset *token.FileSet, info *types.Info) (map[*types.Var]EmbedVarPlan, error) {
	if len(files) == 0 || fset == nil || info == nil {
		return nil, nil
	}
	ordered := slices.Clone(files)
	sort.SliceStable(ordered, func(i, j int) bool {
		if ordered[i] == nil || ordered[j] == nil {
			return ordered[i] != nil
		}
		return fset.Position(ordered[i].Pos()).Filename < fset.Position(ordered[j].Pos()).Filename
	})
	var res map[*types.Var]EmbedVarPlan
	for _, f := range ordered {
		if f == nil || len(f.Comments) == 0 {
			continue
		}
		pkgDir := filepath.Dir(fset.Position(f.Pos()).Filename)
		hasImp := slices.ContainsFunc(f.Imports, func(imp *ast.ImportSpec) bool {
			if imp == nil || imp.Path == nil {
				return false
			}
			u, err := strconv.Unquote(imp.Path.Value)
			return err == nil && u == "embed"
		})
		attach := func(vs *ast.ValueSpec, dirs []string, pos token.Pos) error {
			if !hasImp {
				return embedErr(fset, pos, `//go:embed requires importing "embed"`)
			}
			plan, err := buildEmbedVarPlan(fset, info, pkgDir, vs, dirs, pos)
			if err != nil {
				return err
			}
			if res == nil {
				res = map[*types.Var]EmbedVarPlan{}
			}
			res[plan.Obj] = plan
			return nil
		}
		for i, decl := range f.Decls {
			gd, ok := decl.(*ast.GenDecl)
			if !ok || gd.Tok != token.VAR {
				continue
			}
			prev := f.Name.End()
			if i > 0 {
				prev = f.Decls[i-1].End()
			}
			if dirs, pos := collectEmbedDirs(f, fset, prev, gd.Pos()); len(dirs) > 0 {
				if gd.Lparen != token.NoPos {
					return nil, embedErr(fset, pos, "//go:embed cannot apply to a var block")
				}
				if !hasImp {
					return nil, embedErr(fset, pos, `//go:embed requires importing "embed"`)
				}
				if len(gd.Specs) != 1 {
					return nil, embedErr(fset, pos, "//go:embed cannot apply to multiple vars")
				}
				vs, ok := gd.Specs[0].(*ast.ValueSpec)
				if !ok {
					return nil, embedErr(fset, pos, "//go:embed must apply to a var declaration")
				}
				if err := attach(vs, dirs, pos); err != nil {
					return nil, err
				}
				continue
			}
			if gd.Lparen == token.NoPos {
				continue
			}
			for j, sp := range gd.Specs {
				vs, ok := sp.(*ast.ValueSpec)
				if !ok {
					continue
				}
				spPrev := gd.Lparen
				if j > 0 {
					spPrev = gd.Specs[j-1].End()
				}
				if dirs, pos := collectEmbedDirs(f, fset, spPrev, vs.Pos()); len(dirs) > 0 {
					if err := attach(vs, dirs, pos); err != nil {
						return nil, err
					}
				}
			}
		}
	}
	return res, nil
}

func embedErr(fset *token.FileSet, pos token.Pos, msg string) error {
	e := &diag.Error{Pos: pos, Operation: "ruraq", Message: msg, Phase: diag.Load, Code: "invalid-directive"}
	if pos != token.NoPos && fset != nil {
		e.Position = fset.Position(pos)
	}
	return e
}

func collectEmbedDirs(f *ast.File, fset *token.FileSet, after, target token.Pos) ([]string, token.Pos) {
	if f == nil || fset == nil || !target.IsValid() {
		return nil, token.NoPos
	}
	var dirs []string
	first, afterLine, targetLine := token.NoPos, 0, fset.Position(target).Line
	if after.IsValid() {
		afterLine = fset.Position(after).Line
	}
	for _, cg := range f.Comments {
		if cg == nil {
			continue
		}
		for _, c := range cg.List {
			if c == nil || c.Pos() <= after || c.End() > target {
				continue
			}
			if l := fset.Position(c.Pos()).Line; l <= afterLine || l >= targetLine {
				continue
			}
			if strings.HasPrefix(c.Text, "/*") {
				dirs, first = nil, token.NoPos
			} else if strings.HasPrefix(c.Text, "//go:embed") && (len(c.Text) == 10 || c.Text[10] == ' ' || c.Text[10] == '\t') {
				if !first.IsValid() {
					first = c.Pos()
				}
				dirs = append(dirs, c.Text)
			}
		}
	}
	return dirs, first
}

func buildEmbedVarPlan(fset *token.FileSet, info *types.Info, pkgDir string, vs *ast.ValueSpec, dirs []string, pos token.Pos) (EmbedVarPlan, error) {
	if m := firstFail(
		fc{len(vs.Names) != 1, "//go:embed cannot apply to multiple vars"},
		fc{len(vs.Values) != 0, "//go:embed cannot apply to var with initializer"},
	); m != "" {
		return EmbedVarPlan{}, embedErr(fset, pos, m)
	}
	obj, ok := info.Defs[vs.Names[0]].(*types.Var)
	if !ok || obj == nil {
		return EmbedVarPlan{}, embedErr(fset, pos, "//go:embed target is not a package variable")
	}
	kind := EmbedNone
	switch {
	case isNamedType(obj.Type(), "embed", "FS"):
		kind = EmbedFS
	case obj.Type() != nil:
		if b, ok := obj.Type().Underlying().(*types.Basic); ok && b.Info()&types.IsString != 0 {
			kind = EmbedString
		} else if s, ok := obj.Type().Underlying().(*types.Slice); ok {
			if b, ok := s.Elem().Underlying().(*types.Basic); ok && b.Kind() == types.Uint8 {
				kind = EmbedBytes
			}
		}
	}
	if kind == EmbedNone {
		return EmbedVarPlan{}, embedErr(fset, pos, fmt.Sprintf("//go:embed cannot apply to var of type %s", obj.Type()))
	}
	var pats []string
	for _, line := range dirs {
		lp, err := parseEmbedPatterns(line)
		if err != nil {
			return EmbedVarPlan{}, embedErr(fset, pos, err.Error())
		}
		pats = append(pats, lp...)
	}
	entries, err := resolveEmbedPatterns(pkgDir, pats, kind)
	if err != nil {
		return EmbedVarPlan{}, embedErr(fset, pos, err.Error())
	}
	return EmbedVarPlan{obj, kind, entries}, nil
}

func parseEmbedPatterns(line string) ([]string, error) {
	rest := strings.TrimSpace(strings.TrimPrefix(line, "//go:embed"))
	var pats []string
	for rest = strings.TrimLeft(rest, " \t"); rest != ""; rest = strings.TrimLeft(rest, " \t") {
		if rest[0] == '"' || rest[0] == '`' {
			q, err := strconv.QuotedPrefix(rest)
			if err != nil {
				return nil, errf("invalid quoted //go:embed pattern: %v", err)
			}
			u, err := strconv.Unquote(q)
			if err != nil {
				return nil, errf("invalid quoted //go:embed pattern: %v", err)
			}
			pats, rest = append(pats, u), rest[len(q):]
			continue
		}
		end := strings.IndexAny(rest, " \t")
		if end < 0 {
			end = len(rest)
		}
		tok := rest[:end]
		if strings.ContainsAny(tok, "\"`") {
			return nil, errf("unexpected quote in //go:embed pattern %q", rest)
		}
		pats, rest = append(pats, tok), rest[end:]
	}
	if len(pats) == 0 {
		return nil, errf("invalid //go:embed directive: missing pattern")
	}
	return pats, nil
}

func validateEmbedPattern(raw string) (string, bool, error) {
	pat, hidden := strings.CutPrefix(raw, "all:")
	if pat == "" {
		return "", false, errf("pattern %s: empty embed pattern", raw)
	}
	if strings.HasPrefix(pat, "/") || strings.HasSuffix(pat, "/") || strings.ContainsRune(pat, '\\') {
		return "", false, errf("pattern %s: invalid pattern syntax", raw)
	}
	for _, s := range strings.Split(pat, "/") {
		if s == "" || s == "." || s == ".." {
			return "", false, errf("pattern %s: invalid pattern syntax", raw)
		}
		if s == ".git" || s == "vendor" {
			return "", false, errf("pattern %s: cannot embed %s", raw, s)
		}
	}
	if _, err := path.Match(pat, ""); err != nil {
		return "", false, errf("pattern %s: %v", raw, err)
	}
	return pat, hidden, nil
}

func collectEmbedPath(pkgDir, rel string, hidden, allowDir bool, byName map[string]EmbedEntry) (int, error) {
	abs := filepath.Join(pkgDir, filepath.FromSlash(rel))
	fi, err := os.Lstat(abs)
	if err != nil {
		return 0, err
	}
	if fi.Mode()&os.ModeSymlink != 0 {
		return 0, errf("cannot embed irregular file %s (symlink)", rel)
	}
	if fi.IsDir() {
		if !allowDir {
			return 0, errf("cannot embed directory %s into non-embed.FS variable", rel)
		}
		if _, err := os.Lstat(filepath.Join(abs, "go.mod")); err == nil {
			return 0, errf("cannot embed directory %s: contains nested go.mod", rel)
		}
		des, err := os.ReadDir(abs)
		if err != nil {
			return 0, err
		}
		count := 0
		for _, de := range des {
			if n := de.Name(); n != ".git" && n != "vendor" && (hidden || (n[0] != '.' && n[0] != '_')) {
				k, err := collectEmbedPath(pkgDir, rel+"/"+n, hidden, true, byName)
				if err != nil {
					return 0, err
				}
				count += k
			}
		}
		return count, nil
	}
	if !fi.Mode().IsRegular() {
		return 0, errf("cannot embed irregular file %s", rel)
	}
	data, err := os.ReadFile(abs)
	if err != nil {
		return 0, err
	}
	sum := sha256.Sum256(data)
	byName[rel] = EmbedEntry{Name: rel, Data: data, Hash: [16]byte(sum[:16])}
	return 1, nil
}

func resolveEmbedPatterns(pkgDir string, pats []string, kind EmbedKind) ([]EmbedEntry, error) {
	byName := map[string]EmbedEntry{}
	for _, raw := range pats {
		pe := func(err error) error { return errf("pattern %s: %v", raw, err) }
		pat, hidden, err := validateEmbedPattern(raw)
		if err != nil {
			return nil, err
		}
		matches, err := filepath.Glob(filepath.Join(pkgDir, filepath.FromSlash(pat)))
		if err != nil {
			return nil, pe(err)
		}
		slices.Sort(matches)
		matched := 0
		for _, abs := range matches {
			relOS, err := filepath.Rel(pkgDir, abs)
			if err != nil {
				return nil, pe(err)
			}
			rel, cur := filepath.ToSlash(relOS), pkgDir
			for _, part := range strings.Split(rel, "/") {
				if part == "" || part == "." || part == ".." {
					return nil, pe(errf("invalid embed path %q", rel))
				}
				if part == ".git" || part == "vendor" {
					return nil, pe(errf("cannot embed %s in %q", part, rel))
				}
				cur = filepath.Join(cur, part)
				fi, err := os.Lstat(cur)
				if err != nil {
					return nil, pe(err)
				}
				if fi.Mode()&os.ModeSymlink != 0 {
					return nil, pe(errf("cannot embed irregular file %s (symlink)", rel))
				}
				if fi.IsDir() {
					if _, err := os.Lstat(filepath.Join(cur, "go.mod")); err == nil {
						return nil, pe(errf("cannot embed directory %s: contains nested go.mod", rel))
					}
				}
			}
			n, err := collectEmbedPath(pkgDir, rel, hidden, kind == EmbedFS, byName)
			if err != nil {
				return nil, pe(err)
			}
			matched += n
		}
		if matched == 0 {
			return nil, errf("pattern %s: no matching files found", raw)
		}
	}
	if len(byName) == 0 {
		return nil, errf("//go:embed matched no files")
	}
	if kind == EmbedString || kind == EmbedBytes {
		if len(byName) != 1 {
			return nil, errf("//go:embed matched %d files; string and []byte require exactly 1 file", len(byName))
		}
		for _, e := range byName {
			if e.Data == nil {
				return nil, errf("//go:embed matched directory %s; string and []byte require a regular file", e.Name)
			}
			return []EmbedEntry{e}, nil
		}
	}
	for _, name := range sortedKeys(byName) {
		for d := path.Dir(name); d != "." && d != "/"; d = path.Dir(d) {
			if _, ok := byName[d+"/"]; !ok {
				byName[d+"/"] = EmbedEntry{Name: d + "/"}
			}
		}
	}
	entries := slices.Collect(maps.Values(byName))
	sort.Slice(entries, func(i, j int) bool { return EmbedFileLess(entries[i].Name, entries[j].Name) })
	return entries, nil
}

type (
	StructOpsTableBinding struct {
		VarObj  *types.Var
		BTFType string
		Decl    *ast.ValueSpec
		Pos     token.Pos
	}
	SectionDirective struct {
		Func    *types.Func
		Section string
		Pos     token.Pos
	}
	ExportDirective struct {
		Func   *types.Func
		Symbol string
		Pos    token.Pos
	}
	KfuncDirective struct {
		Func        *types.Func
		Decl        *ast.FuncDecl
		Symbol      string
		ArgPos, Pos token.Pos
	}
	KsymDirective struct {
		Var    *types.Var
		Symbol string
		Weak   bool
		Pos    token.Pos
	}
	RawDirectives struct {
		Sections        []SectionDirective
		Exports         map[*types.Func]ExportDirective
		Kfuncs          []KfuncDirective
		Ksyms           map[*types.Var]KsymDirective
		StructOpsTables map[string]StructOpsTableBinding
		MapDirectives   map[*types.Var]mir.MapDirectiveBinding
	}
)

func IsValidDirectiveName(name string) bool {
	if name == "" {
		return false
	}
	for i := range len(name) {
		if c := name[i]; (c < 'a' || c > 'z') && (i == 0 || c < '0' || c > '9') {
			return false
		}
	}
	return true
}

func ValidateDirectiveToken(arg string, allowWildcard, allowPath bool) error {
	if m := firstFail(
		fc{arg == "", "directive argument must not be empty"},
		fc{len(arg) > 256, "directive argument exceeds maximum length"},
		fc{strings.ContainsAny(arg, "\x00\r\n"), "directive argument contains invalid control character"},
		fc{!allowPath && strings.ContainsRune(arg, '/'), fmt.Sprintf("directive argument %q must not contain '/'", arg)},
		fc{!allowWildcard && strings.ContainsAny(arg, "*?[]"), fmt.Sprintf("directive argument %q must not contain wildcards", arg)},
	); m != "" {
		return errf("%s", m)
	}
	return nil
}

func IsValidKfuncSymbol(sym string) bool {
	if sym == "" {
		return false
	}
	for i := range len(sym) {
		c := sym[i]
		az := (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c == '_'
		if !az && (i == 0 || c < '0' || c > '9') {
			return false
		}
	}
	return true
}

func IsCanonicalIntrinsicStubBody(body *ast.BlockStmt) bool {
	if body == nil || len(body.List) != 1 {
		return false
	}
	es, ok := body.List[0].(*ast.ExprStmt)
	if !ok {
		return false
	}
	call, ok := es.X.(*ast.CallExpr)
	if !ok || len(call.Args) != 1 {
		return false
	}
	if id, ok := call.Fun.(*ast.Ident); !ok || id.Name != "panic" {
		return false
	}
	if a, ok := call.Args[0].(*ast.Ident); ok && a.Name == "errIntrinsic" {
		return true
	}
	lit, ok := call.Args[0].(*ast.BasicLit)
	return ok && lit.Kind == token.STRING && strings.HasPrefix(lit.Value, `"ruraq: `)
}

func directiveSourceError(fset *token.FileSet, pos token.Pos, msg string) error {
	e := &diag.Error{Pos: pos, Operation: "ruraq", Message: msg}
	if pos != token.NoPos && fset != nil {
		e.Position = fset.Position(pos)
	}
	return e
}

func wrapDirectiveSourceError(fset *token.FileSet, pos token.Pos, cause error) error {
	if cause == nil {
		return nil
	}
	var de *diag.Error
	if errors.As(cause, &de) {
		if de.Pos == token.NoPos && pos != token.NoPos {
			de.Pos = pos
		}
		if de.Position.Filename == "" && pos != token.NoPos && fset != nil {
			de.Position = fset.Position(pos)
		}
		return de
	}
	e := &diag.Error{Pos: pos, Operation: "ruraq", Message: cause.Error(), Cause: cause}
	if pos != token.NoPos && fset != nil {
		e.Position = fset.Position(pos)
	}
	return e
}

func isNamedType(t types.Type, pkgPath, name string) bool {
	if t == nil {
		return false
	}
	n, ok := types.Unalias(t).(*types.Named)
	return ok && n.Obj() != nil && n.Obj().Pkg() != nil && n.Obj().Pkg().Path() == pkgPath && n.Obj().Name() == name
}

type (
	declOwners struct {
		docs map[*ast.CommentGroup]ast.Decl
		vars map[*ast.CommentGroup]*ast.ValueSpec
	}
	dirCtx struct {
		fset       *token.FileSet
		info       *types.Info
		pkg        *types.Package
		srcPkg     string
		res        RawDirectives
		seenSec    map[*types.Func]bool
		seenExp    map[string]token.Pos
		seenKf     map[string]*types.Func
		seenKfFunc map[*types.Func]bool
	}
	dirHit struct {
		name   string
		pos    token.Pos
		group  *ast.CommentGroup
		args   []ast.DirectiveArg
		owners declOwners
	}
	dirRule struct {
		needDoc, isFunc, secStyle bool
		apply                     func(*dirCtx, dirHit, ast.Decl, *types.Func) error
	}
)

func (st *dirCtx) err(pos token.Pos, f string, a ...any) error {
	return directiveSourceError(st.fset, pos, fmt.Sprintf(f, a...))
}

func (st *dirCtx) checkSym(pos token.Pos, dir, kind, sym string) error {
	if err := ValidateDirectiveToken(sym, false, false); err != nil {
		return wrapDirectiveSourceError(st.fset, pos, err)
	}
	if !IsValidKfuncSymbol(sym) {
		return st.err(pos, "ruraq:%s %q is not a valid %s symbol identifier", dir, sym, kind)
	}
	return nil
}

var ruraqGrammar = map[string]dirRule{
	"map": {apply: func(st *dirCtx, h dirHit, _ ast.Decl, _ *types.Func) error {
		b, err := parseMapDirective(st.fset, st.info, st.pkg, h.group, h.pos, h.args, h.owners, st.srcPkg)
		if err != nil {
			return err
		}
		if _, dup := st.res.MapDirectives[b.VarObj]; dup {
			return st.err(h.pos, "duplicate ruraq:map directive on %s", b.VarObj.Name())
		}
		st.res.MapDirectives[b.VarObj] = b
		return nil
	}},
	"ksym": {needDoc: true, apply: func(st *dirCtx, h dirHit, owner ast.Decl, _ *types.Func) error {
		gd, ok := owner.(*ast.GenDecl)
		if !ok || gd.Tok != token.VAR || len(gd.Specs) != 1 {
			return st.err(h.pos, "ruraq:ksym must precede a single package-level var declaration")
		}
		vs, ok := gd.Specs[0].(*ast.ValueSpec)
		if !ok || len(vs.Names) != 1 || vs.Names[0].Name == "_" {
			return st.err(h.pos, "ruraq:ksym must precede a single named package-level var declaration")
		}
		if len(vs.Values) != 0 {
			return st.err(vs.Pos(), "ruraq:ksym %s must be uninitialized", vs.Names[0].Name)
		}
		if len(h.args) < 1 || len(h.args) > 2 {
			return st.err(h.pos, "ruraq:ksym requires a kernel symbol name and optional weak modifier")
		}
		sym := h.args[0].Arg
		if err := st.checkSym(h.args[0].Pos, "ksym", "kernel", sym); err != nil {
			return err
		}
		weak := false
		if len(h.args) == 2 {
			if h.args[1].Arg != "weak" {
				return st.err(h.args[1].Pos, "ruraq:ksym modifier %q must be \"weak\"", h.args[1].Arg)
			}
			weak = true
		}
		vo, ok := st.info.Defs[vs.Names[0]].(*types.Var)
		if !ok {
			return st.err(vs.Pos(), "ruraq:ksym target is not a package variable")
		}
		if _, isPtr := types.Unalias(vo.Type()).(*types.Pointer); !isPtr {
			return st.err(vs.Pos(), "ruraq:ksym %s must have a pointer type", vo.Name())
		}
		if _, hasMap := st.res.MapDirectives[vo]; hasMap {
			return st.err(h.pos, "%s cannot have both ruraq:map and ruraq:ksym", vo.Name())
		}
		if _, dup := st.res.Ksyms[vo]; dup {
			return st.err(h.pos, "duplicate ruraq:ksym directive on %s", vo.Name())
		}
		st.res.Ksyms[vo] = KsymDirective{
			Var:    vo,
			Symbol: sym,
			Weak:   weak,
			Pos:    h.pos,
		}
		return nil
	}},
	"structopstable": {needDoc: true, apply: func(st *dirCtx, h dirHit, owner ast.Decl, _ *types.Func) error {
		gd, ok := owner.(*ast.GenDecl)
		if !ok || gd.Tok != token.VAR || len(gd.Specs) != 1 {
			return st.err(h.pos, "ruraq:structopstable must precede a single package-level var declaration")
		}
		vs, ok := gd.Specs[0].(*ast.ValueSpec)
		if !ok || len(vs.Names) != 1 || vs.Names[0].Name == "_" {
			return st.err(h.pos, "ruraq:structopstable must precede a single named package-level var declaration")
		}
		if len(h.args) != 1 {
			return st.err(h.pos, "ruraq:structopstable requires exactly one BTF struct type name")
		}
		if err := ValidateDirectiveToken(h.args[0].Arg, false, false); err != nil {
			return wrapDirectiveSourceError(st.fset, h.args[0].Pos, err)
		}
		vo, ok := st.info.Defs[vs.Names[0]].(*types.Var)
		if !ok {
			return st.err(vs.Pos(), "ruraq:structopstable target is not a package variable")
		}
		if _, dup := st.res.StructOpsTables[vo.Name()]; dup {
			return st.err(h.pos, "duplicate ruraq:structopstable directive on %s", vo.Name())
		}
		st.res.StructOpsTables[vo.Name()] = StructOpsTableBinding{
			VarObj:  vo,
			BTFType: h.args[0].Arg,
			Decl:    vs,
			Pos:     h.pos,
		}
		return nil
	}},
	"section": {needDoc: true, isFunc: true, secStyle: true, apply: func(st *dirCtx, h dirHit, _ ast.Decl, fn *types.Func) error {
		if m := firstFail(
			fc{st.seenSec[fn], "multiple //ruraq:section directives on " + fn.Name()},
			fc{st.res.Exports[fn].Func != nil, fn.Name() + " cannot have both ruraq:export and an execution contract"},
		); m != "" {
			return st.err(h.pos, "%s", m)
		}
		st.seenSec[fn] = true
		st.res.Sections = append(st.res.Sections, SectionDirective{fn, h.args[0].Arg, h.pos})
		return nil
	}},
	"kfunc": {needDoc: true, isFunc: true, apply: func(st *dirCtx, h dirHit, owner ast.Decl, fn *types.Func) error {
		if len(h.args) != 1 {
			return st.err(h.pos, "ruraq:kfunc requires exactly one external kernel symbol")
		}
		fd, _ := owner.(*ast.FuncDecl)
		sym, sp := h.args[0].Arg, h.args[0].Pos
		if err := st.checkSym(sp, "kfunc", "kernel", sym); err != nil {
			return err
		}
		if sig, _ := fn.Type().(*types.Signature); sig == nil || sig.Variadic() {
			return st.err(fd.Pos(), "ruraq:kfunc %s must have a non-variadic signature", fn.Name())
		}
		if !IsCanonicalIntrinsicStubBody(fd.Body) {
			return st.err(fd.Body.Pos(), "ruraq:kfunc %s must have a canonical intrinsic panic stub body", fn.Name())
		}
		if m := firstFail(
			fc{st.seenSec[fn], fn.Name() + " cannot have both an execution contract and ruraq:kfunc"},
			fc{st.res.Exports[fn].Func != nil, fn.Name() + " cannot have both ruraq:export and ruraq:kfunc"},
			fc{st.seenKfFunc[fn], "duplicate ruraq:kfunc directive on " + fn.Name()},
		); m != "" {
			return st.err(h.pos, "%s", m)
		}
		if prev, dup := st.seenKf[sym]; dup && prev != fn {
			return st.err(sp, "ruraq:kfunc %s is already bound to %s", sym, prev.Name())
		}
		st.seenKf[sym], st.seenKfFunc[fn] = fn, true
		st.res.Kfuncs = append(st.res.Kfuncs, KfuncDirective{
			Func:   fn,
			Decl:   fd,
			Symbol: sym,
			ArgPos: sp,
			Pos:    h.pos,
		})
		return nil
	}},
	"export": {needDoc: true, isFunc: true, apply: func(st *dirCtx, h dirHit, _ ast.Decl, fn *types.Func) error {
		if st.seenKfFunc[fn] {
			return st.err(h.pos, "%s cannot have both ruraq:kfunc and ruraq:export", fn.Name())
		}
		if len(h.args) > 1 {
			return st.err(h.pos, "ruraq:export accepts at most one symbol name")
		}
		sym, sp := fn.Name(), h.pos
		if len(h.args) == 1 {
			sym, sp = h.args[0].Arg, h.args[0].Pos
		}
		if err := st.checkSym(sp, "export", "BPF", sym); err != nil {
			return err
		}
		if m := firstFail(
			fc{st.seenSec[fn], fn.Name() + " cannot have both an execution contract and ruraq:export"},
			fc{st.res.Exports[fn].Func != nil, "duplicate ruraq:export directive on " + fn.Name()},
		); m != "" {
			return st.err(h.pos, "%s", m)
		}
		if _, dup := st.seenExp[sym]; dup {
			return st.err(sp, "duplicate exported BPF symbol %q", sym)
		}
		st.seenExp[sym] = sp
		st.res.Exports[fn] = ExportDirective{fn, sym, h.pos}
		return nil
	}},
}

func scanRuraqDirectives(files []*ast.File, fset *token.FileSet, onlyMap bool, onHit func(dirHit) error) error {
	for _, f := range files {
		if filepath.Base(fset.Position(f.Pos()).Filename) == "zbpf.go" {
			continue
		}
		owners := declOwners{map[*ast.CommentGroup]ast.Decl{}, map[*ast.CommentGroup]*ast.ValueSpec{}}
		for _, decl := range f.Decls {
			switch d := decl.(type) {
			case *ast.FuncDecl:
				if d.Doc != nil {
					owners.docs[d.Doc] = d
				}
			case *ast.GenDecl:
				if d.Doc != nil {
					owners.docs[d.Doc] = d
				}
				if d.Tok == token.VAR && d.Lparen.IsValid() {
					for _, s := range d.Specs {
						if vs, ok := s.(*ast.ValueSpec); ok && vs.Doc != nil {
							owners.vars[vs.Doc] = vs
						}
					}
				}
			}
		}
		for _, g := range f.Comments {
			for _, c := range g.List {
				dir, ok := ast.ParseDirective(c.Slash, c.Text)
				if !ok {
					if !onlyMap && strings.HasPrefix(c.Text, "//ruraq:") {
						return directiveSourceError(fset, c.Slash, "malformed ruraq directive")
					}
					continue
				}
				if dir.Tool != "ruraq" || (onlyMap && dir.Name != "map") {
					continue
				}
				if !onlyMap && !IsValidDirectiveName(dir.Name) {
					return directiveSourceError(fset, c.Slash, fmt.Sprintf("unknown ruraq directive %q", dir.Name))
				}
				args, err := dir.ParseArgs()
				if err != nil {
					return directiveSourceError(fset, c.Slash, fmt.Sprintf("malformed ruraq:%s directive: %v", dir.Name, err))
				}
				hit := dirHit{
					name:   dir.Name,
					pos:    c.Slash,
					group:  g,
					args:   args,
					owners: owners,
				}
				if err := onHit(hit); err != nil {
					return err
				}
			}
		}
	}
	return nil
}

func ParseRawDirectives(files []*ast.File, fset *token.FileSet, info *types.Info, pkg *types.Package, srcPkg string) (RawDirectives, error) {
	st := dirCtx{
		fset: fset, info: info, pkg: pkg, srcPkg: srcPkg,
		res: RawDirectives{
			Exports:         map[*types.Func]ExportDirective{},
			Ksyms:           map[*types.Var]KsymDirective{},
			StructOpsTables: map[string]StructOpsTableBinding{},
			MapDirectives:   map[*types.Var]mir.MapDirectiveBinding{},
		},
		seenSec: map[*types.Func]bool{}, seenExp: map[string]token.Pos{},
		seenKf: map[string]*types.Func{}, seenKfFunc: map[*types.Func]bool{},
	}
	if fset == nil || info == nil {
		return st.res, nil
	}
	err := scanRuraqDirectives(files, fset, false, func(h dirHit) error {
		rule, ok := ruraqGrammar[h.name]
		if !ok {
			return st.err(h.pos, "unknown ruraq directive %q", h.name)
		}
		var owner ast.Decl
		if rule.needDoc {
			if owner, ok = h.owners.docs[h.group]; !ok {
				return st.err(h.pos, "ruraq:%s directive must immediately precede a package-level declaration", h.name)
			}
		}
		if rule.secStyle && len(h.args) != 1 {
			return st.err(h.pos, "//ruraq:section requires exactly one ELF section name")
		}
		var fnObj *types.Func
		if rule.isFunc {
			pfx := "ruraq:" + h.name
			if rule.secStyle {
				pfx = "//ruraq:section"
			}
			fd, ok := owner.(*ast.FuncDecl)
			if !ok {
				if rule.secStyle {
					return st.err(h.pos, "//ruraq:section may only be applied to function declarations")
				}
				return st.err(h.pos, "%s must precede a non-generic package-level function with a body", pfx)
			}
			if fd.Recv != nil || fd.Body == nil || (fd.Type.TypeParams != nil && fd.Type.TypeParams.NumFields() != 0) {
				return st.err(h.pos, "%s must precede a non-generic package-level function with a body", pfx)
			}
			if fnObj, ok = info.Defs[fd.Name].(*types.Func); !ok || fnObj.Pkg() != pkg {
				return st.err(fd.Pos(), "%s target is not a package-level function", pfx)
			}
		}
		return rule.apply(&st, h, owner, fnObj)
	})
	return st.res, err
}

func parseMapDirective(fset *token.FileSet, info *types.Info, pkg *types.Package, g *ast.CommentGroup, pos token.Pos, args []ast.DirectiveArg, owners declOwners, ruraqPkg string) (mir.MapDirectiveBinding, error) {
	fail := func(msg string) (mir.MapDirectiveBinding, error) {
		return mir.MapDirectiveBinding{}, directiveSourceError(fset, pos, "ruraq:map "+msg)
	}
	var vs *ast.ValueSpec
	if sp, ok := owners.vars[g]; ok {
		vs = sp
	} else if o, ok := owners.docs[g]; ok {
		if gd, ok := o.(*ast.GenDecl); ok && gd.Tok == token.VAR && !gd.Lparen.IsValid() && len(gd.Specs) == 1 {
			vs, _ = gd.Specs[0].(*ast.ValueSpec)
		}
	}
	if vs == nil {
		return fail("must immediately precede a single package-level var declaration")
	}
	if len(vs.Names) != 1 || vs.Names[0].Name == "_" {
		return fail("must immediately precede a single named package-level var declaration")
	}
	vo, ok := info.Defs[vs.Names[0]].(*types.Var)
	if !ok || vo.Pkg() != pkg {
		return mir.MapDirectiveBinding{}, directiveSourceError(fset, vs.Pos(), "ruraq:map target is not a package-level variable")
	}
	const optErr = "requires a comma-separated option list (lru, percpu, queue, perf, bloom, pin, exclusive, overwrite, rhash)"
	if len(args) == 0 {
		return fail(optErr)
	}
	parts := make([]string, len(args))
	for i, a := range args {
		if a.Arg == "" || (i > 0 && !strings.HasSuffix(args[i-1].Arg, ",") && !strings.HasPrefix(a.Arg, ",")) {
			return fail(optErr)
		}
		parts[i] = a.Arg
	}
	b := mir.MapDirectiveBinding{VarObj: vo, Pos: pos}
	opts := map[string]*bool{"lru": &b.LRU, "percpu": &b.PerCPU, "queue": &b.Queue, "perf": &b.Perf, "bloom": &b.Bloom, "pin": &b.Pin, "exclusive": &b.Exclusive, "overwrite": &b.Overwrite, "rhash": &b.RHash}
	for _, tok := range strings.Split(strings.Join(parts, ""), ",") {
		if f, ok := opts[tok]; ok {
			if *f {
				return fail(fmt.Sprintf("contains duplicate option %q", tok))
			}
			*f = true
		} else if strings.HasPrefix(tok, "max=") {
			return fail("max=<N> is not supported; declare capacity in Go syntax with make(..., N) or [N]T")
		} else {
			return fail(fmt.Sprintf("unknown or unsupported option %q", tok))
		}
	}
	hasVar, typ := b.LRU || b.PerCPU || b.Queue || b.Perf || b.Bloom, types.Unalias(vo.Type())
	isRedir := func(t types.Type) bool { return isNamedType(t, "net", "Interface") || isNamedType(t, "net", "Conn") }
	noOpt := func(s string) string { return "options are not supported on " + s }
	badType := fmt.Sprintf("is only valid on native Go map, array, or channel declarations (got %s)", vo.Type())
	var msg string
	switch u := typ.(type) {
	case *types.Map:
		_, isInner := types.Unalias(u.Elem()).(*types.Map)
		st, isStruct := types.Unalias(u.Elem()).Underlying().(*types.Struct)
		msg = firstFail(
			fc{b.Queue || b.Perf, "queue and perf are only valid on channel declarations"},
			fc{b.Bloom && (b.LRU || b.PerCPU), "bloom cannot be combined with lru or percpu"},
			fc{b.Bloom && !(isStruct && st.NumFields() == 0), "bloom requires a set map type map[V]struct{}"},
			fc{hasVar && mir.IsNamedPointerType(u.Key(), ruraqPkg, "Task"), noOpt("task storage maps")},
			fc{hasVar && isNamedType(u.Key(), "net/netip", "Prefix"), noOpt("LPM trie maps")},
			fc{hasVar && isRedir(u.Elem()), noOpt("redirection maps")},
			fc{hasVar && isInner, noOpt("hash-of-maps")},
		)
	case *types.Array:
		elem := types.Unalias(u.Elem())
		_, isSig := elem.(*types.Signature)
		_, isMap := elem.(*types.Map)
		redir := isRedir(elem)
		msg = firstFail(
			fc{u.Len() <= 0, "requires a positive-length array"},
			fc{b.LRU || b.Queue || b.Perf || b.Bloom, "only percpu is supported on array maps"},
			fc{isSig && hasVar, noOpt("program arrays")},
			fc{isMap && hasVar, noOpt("array-of-maps")},
			fc{redir && hasVar, noOpt("redirection arrays")},
			fc{!(isSig || isMap || redir) && len(vs.Values) != 0, "cannot be applied to initialized array variables"},
		)
	case *types.Chan:
		msg = firstFail(
			fc{b.LRU || b.PerCPU || b.Bloom, "lru, percpu, and bloom are not supported on channels"},
			fc{b.Queue && b.Perf, "queue and perf cannot be combined"},
			fc{u.Dir() == types.RecvOnly, "cannot be used on receive-only channels"},
		)
	case *types.Slice:
		isStack := false
		if len(vs.Values) == 1 {
			if call, ok := ast.Unparen(vs.Values[0]).(*ast.CallExpr); ok && len(call.Args) == 3 {
				if id, ok := call.Fun.(*ast.Ident); ok && info.Uses[id] == types.Universe.Lookup("make") {
					lv, cv := info.Types[call.Args[1]].Value, info.Types[call.Args[2]].Value
					isStack = lv != nil && cv != nil && lv.ExactString() == "0" && cv.ExactString() != "0" && !strings.HasPrefix(cv.ExactString(), "-")
				}
			}
		}
		msg = firstFail(fc{!isStack, badType}, fc{hasVar, noOpt("stack maps")})
	default:
		if n, ok := typ.(*types.Named); ok && n.Obj() != nil && n.Obj().Pkg() != nil && n.Obj().Pkg().Path() == ruraqPkg &&
			slices.Contains([]string{"CPUMap", "XSKMap", "Arena", "Kptr"}, n.Obj().Name()) {
			if hasVar {
				msg = noOpt(n.Obj().Name() + " maps")
			}
		} else {
			msg = badType
		}
	}
	if msg != "" {
		return fail(msg)
	}
	return b, nil
}

func CollectPackageMapDirectives(files []*ast.File, fset *token.FileSet, info *types.Info, pkg *types.Package, ruraqPkg string) (map[*types.Var]mir.MapDirectiveBinding, error) {
	res := map[*types.Var]mir.MapDirectiveBinding{}
	if fset == nil || info == nil {
		return res, nil
	}
	err := scanRuraqDirectives(files, fset, true, func(h dirHit) error {
		b, err := parseMapDirective(fset, info, pkg, h.group, h.pos, h.args, h.owners, ruraqPkg)
		if err != nil {
			return err
		}
		if _, dup := res[b.VarObj]; dup {
			return directiveSourceError(fset, h.pos, fmt.Sprintf("duplicate ruraq:map directive on %s", b.VarObj.Name()))
		}
		res[b.VarObj] = b
		return nil
	})
	if err != nil {
		return nil, err
	}
	return res, nil
}

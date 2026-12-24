// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package internal

import (
	"context"
	"fmt"
	"go/types"
	"log/slog"
	"os"
	pathpkg "path"
	"path/filepath"
	"sort"
	"strings"
	"sync"
	"time"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/btf"
	"golang.org/x/tools/go/analysis"

	"ruraq.dev/internal/loader"
)

func withCallPathIR(callPath []*FunctionIR, packageSources sourcePackageMap, sourcePackagePath string, err error) error {
	if err == nil || len(callPath) < 2 {
		return err
	}
	names := make([]string, 0, len(callPath))
	for _, function := range callPath {
		names = append(names, qualifiedFunctionWithSourcesIR(function, packageSources, sourcePackagePath))
	}
	return WrapError(fmt.Sprintf("ruraq: call chain %s", strings.Join(names, " -> ")), err)
}

func qualifiedFunctionWithSourcesIR(function *FunctionIR, packageSources sourcePackageMap, sourcePackagePath string) string {
	if function == nil {
		return "<unknown function>"
	}
	var source *sourcePackage
	if function.Source != nil && function.Source.Types != nil {
		source = packageSources[function.Source.Types]
	}
	if source == nil {
		return qualifiedFunctionIR(function)
	}
	if source.Root && source.Name != "" && (function.PkgPath == "command-line-arguments" || source.Module == nil || source.Module.Path != sourcePackagePath) {
		return source.Name + "." + function.Name
	}
	if source.Module == nil || source.Module.Path == "" {
		return qualifiedFunctionIR(function)
	}
	relative, err := filepath.Rel(source.Module.Dir, source.Dir)
	if err != nil || relative == ".." || strings.HasPrefix(relative, ".."+string(filepath.Separator)) {
		return qualifiedFunctionIR(function)
	}
	packagePath := source.Module.Path
	if relative != "." {
		packagePath = pathpkg.Join(packagePath, filepath.ToSlash(relative))
	}
	return packagePath + "." + function.Name
}

// Compiler owns the source-package cache for a batch of compilations. Package
// loads and SSA function builds are synchronized independently so concurrent
// callers can share immutable frontend state without serializing compilation.
type Compiler struct {
	mu                sync.Mutex
	sourcePackagePath string
	logger            *slog.Logger
	cache             *loader.PackageCache
}

// Analyzer checks exported BPF entries and their reachable Go helpers.
var Analyzer = &analysis.Analyzer{
	Name:     "ruraq",
	Doc:      "check ruraq hook signatures, packet access, resources and kernel ownership",
	Requires: loader.AnalyzerSSARequirements(),
	Run:      runAnalyzer,
}

func newCompiler() *Compiler {
	return NewCompiler("ruraq.dev")
}

// NewCompiler creates a compiler bound to the import path of ruraq source declarations.
func NewCompiler(sourcePackagePath string) *Compiler {
	if sourcePackagePath == "" {
		sourcePackagePath = "ruraq.dev"
	}
	return &Compiler{
		sourcePackagePath: sourcePackagePath,
		cache:             loader.NewPackageCache(sourcePackagePath),
	}
}

// SetLogger attaches a structured logger to compiler. Pass nil to disable logging.
func (compiler *Compiler) SetLogger(logger *slog.Logger) {
	if compiler == nil {
		return
	}
	compiler.mu.Lock()
	compiler.logger = logger
	compiler.mu.Unlock()
}

func (compiler *Compiler) log(phase Phase) *slog.Logger {
	if compiler == nil {
		return slog.New(slog.DiscardHandler)
	}
	compiler.mu.Lock()
	logger := compiler.logger
	compiler.mu.Unlock()
	if logger == nil {
		return slog.New(slog.DiscardHandler)
	}
	return logger.With("phase", string(phase))
}

func (compiler *Compiler) currentLogger() *slog.Logger {
	if compiler == nil {
		return nil
	}
	compiler.mu.Lock()
	logger := compiler.logger
	compiler.mu.Unlock()
	return logger
}

// PackageLoadCount returns the number of go/packages loads performed by compiler.
func (compiler *Compiler) PackageLoadCount() int {
	if compiler == nil || compiler.cache == nil {
		return 0
	}
	return compiler.cache.PackageLoadCount()
}

// CachedPackageCount returns the number of source packages currently cached by compiler.
func (compiler *Compiler) CachedPackageCount() int {
	if compiler == nil || compiler.cache == nil {
		return 0
	}
	return compiler.cache.CachedPackageCount()
}

// ReleaseSSA drops cached frontend graphs owned by compiler.
func (compiler *Compiler) ReleaseSSA() {
	if compiler == nil || compiler.cache == nil {
		return
	}
	compiler.cache.ReleaseSSA()
}

func (compiler *Compiler) loadPackage(absPath string, buildTags []string) (*compilePackage, error) {
	return compiler.cache.LoadPackage(absPath, buildTags, compiler.log(PhaseLoad))
}

func (compiler *Compiler) loadPackagePatterns(dir string, patterns, buildTags []string, overlay map[string][]byte) ([]*compilePackage, error) {
	return compiler.cache.LoadPackagePatterns(dir, patterns, buildTags, overlay, compiler.log(PhaseLoad))
}

func (compiler *Compiler) reachableModuleIR(loaded *compilePackage, entry *types.Func, ruraqPackagePath string, sources sourcePackageMap) (*ModuleIR, map[*FunctionIR][]*FunctionIR, map[*types.Var]bool, error) {
	return loader.ReachableModuleIR(loaded, entry, ruraqPackagePath, sources, compiler.reachableHooks())
}

// PackageInfo describes a Go package and the eBPF entry signatures found in it.
// It does not establish that a program body can be compiled or accepted by a kernel.
type PackageInfo struct {
	Dir        string           `json:"Dir"`
	ImportPath string           `json:"ImportPath"`
	Name       string           `json:"Name"`
	Module     *PackageModule   `json:"Module,omitempty"`
	GoFiles    []string         `json:"GoFiles"`
	Imports    []string         `json:"Imports"`
	Programs   []PackageProgram `json:"Programs"`
}

// PackageModule contains the module fields shown by go list for a package.
type PackageModule struct {
	Path      string `json:"Path"`
	Main      bool   `json:"Main"`
	Dir       string `json:"Dir"`
	GoMod     string `json:"GoMod"`
	GoVersion string `json:"GoVersion"`
}

// PackageProgram describes a package function with a supported eBPF entry signature.
type PackageProgram struct {
	Name       string `json:"Name"`
	Type       string `json:"Type"`
	Contract   string `json:"Contract,omitempty"`
	AttachType string `json:"AttachType,omitempty"`
	Target     string `json:"Target,omitempty"`
	Binding    string `json:"Binding,omitempty"`
	Sleepable  bool   `json:"Sleepable,omitempty"`
	ABIStatus  string `json:"ABIStatus,omitempty"`
	File       string `json:"File"`
	Line       int    `json:"Line"`
	Signature  string `json:"Signature"`
}

// ListPackages loads package metadata using this compiler's source package identity.
func (compiler *Compiler) ListPackages(dir string, patterns, buildTags []string) ([]PackageInfo, error) {
	return compiler.ListPackagesWithOverlay(dir, patterns, buildTags, nil)
}

// ListPackagesWithOverlay loads package metadata with an optional go/packages
// source overlay.
func (compiler *Compiler) ListPackagesWithOverlay(dir string, patterns, buildTags []string, overlay map[string][]byte) ([]PackageInfo, error) {
	started := time.Now()
	logger := compiler.log(PhaseLoad)
	if dir == "" {
		dir = "."
	}
	if len(patterns) == 0 {
		patterns = []string{"."}
	}
	absDir, err := filepath.Abs(dir)
	if err != nil {
		return nil, WrapError("ruraq: resolve package directory", err)
	}
	roots, err := loader.ListLoadedPackages(absDir, patterns, buildTags, overlay, compiler.sourcePackagePath)
	if err != nil {
		return nil, err
	}
	if len(roots) == 0 {
		return nil, FormatError("ruraq: no Go packages matched %s", strings.Join(patterns, ", "))
	}
	if logger.Enabled(context.Background(), slog.LevelInfo) {
		for _, pkg := range roots {
			logger.Info("package loaded", "pkg", pkg.PkgPath, "cache_hit", false, "duration_ms", time.Since(started).Milliseconds())
		}
	}

	sort.Slice(roots, func(i, j int) bool {
		if roots[i].PkgPath != roots[j].PkgPath {
			return roots[i].PkgPath < roots[j].PkgPath
		}
		return roots[i].Dir < roots[j].Dir
	})

	listed := make([]PackageInfo, 0, len(roots))
	for _, pkg := range roots {
		if pkg.Types == nil || pkg.TypesInfo == nil || pkg.Fset == nil {
			return nil, FormatError("ruraq: package loader returned incomplete type information for %s", pkg.PkgPath)
		}
		functions, err := packageEntryFunctions(pkg, "", "", compiler.sourcePackagePath)
		if err != nil {
			if errPkg := pkg.CollectPackageErrors(); errPkg != nil {
				return nil, errPkg
			}
			return nil, err
		}
		entries := make([]*types.Func, 0, len(functions))
		for _, fn := range functions {
			entries = append(entries, fn.function)
		}
		if err := pkg.CheckReachableErrors(entries); err != nil {
			return nil, err
		}
		info, err := packageInfo(pkg, compiler.sourcePackagePath)
		if err != nil {
			return nil, err
		}
		listed = append(listed, info)
	}
	return listed, nil
}

func packageInfo(pkg *sourcePackage, sourcePackagePath string) (PackageInfo, error) {
	functions, err := packageEntryFunctions(pkg, "", "", sourcePackagePath)
	if err != nil {
		return PackageInfo{}, err
	}
	positions := pkg.FunctionPositions()
	info := PackageInfo{
		Dir:        pkg.Dir,
		ImportPath: pkg.PkgPath,
		Name:       pkg.Name,
		GoFiles:    pkg.GoFileNames(),
		Imports:    pkg.ImportPaths(),
		Programs:   make([]PackageProgram, 0, len(functions)),
	}
	if pkg.Module != nil {
		info.Module = &PackageModule{
			Path:      pkg.Module.Path,
			Main:      pkg.Module.Main,
			Dir:       pkg.Module.Dir,
			GoMod:     pkg.Module.GoMod,
			GoVersion: pkg.Module.GoVersion,
		}
	}
	for _, function := range functions {
		position, ok := positions[function.function]
		if !ok {
			return PackageInfo{}, FormatError("ruraq: source declaration for %s.%s is missing from package syntax", pkg.PkgPath, function.function.Name())
		}
		file, err := filepath.Rel(pkg.Dir, position.Filename)
		if err != nil {
			return PackageInfo{}, WrapError(fmt.Sprintf("ruraq: locate entry %s.%s", pkg.PkgPath, function.function.Name()), err)
		}
		attachType := ""
		if function.contract.hasAttachType {
			attachType = function.contract.attachType.String()
		}
		abiStatus := "resolved"
		if function.contract.trampoline || function.contract.kind == ebpf.Extension || function.contract.contextBTF != "" {
			abiStatus = "unresolved"
		}
		info.Programs = append(info.Programs, PackageProgram{
			Name:       function.function.Name(),
			Type:       function.contract.name,
			Contract:   function.contract.contractName(),
			AttachType: attachType,
			Target:     function.contract.attachTo,
			Binding:    function.contract.bindingMode,
			Sleepable:  function.contract.isSleepable(),
			ABIStatus:  abiStatus,
			File:       filepath.ToSlash(file),
			Line:       position.Line,
			Signature:  packageFunctionSignature(function.function),
		})
	}
	return info, nil
}

// CompiledPackage holds all compiled ELF objects for one matched Go package.
// Packages with no matching eBPF entries have an empty Objects slice.
type CompiledPackage struct {
	PackagePath  string
	PackageName  string
	PackageDir   string
	IsMainModule bool
	Objects      []PackageObject
}

// CompilePackageELFs compiles supported entries in each selected package into
// one ELF per package. Each entry remains a separate BPF program, while maps
// with the same package-level identity are emitted once and shared.
func CompilePackageELFs(dir string, patterns []string, entry string, opts *Options) ([]PackageObject, error) {
	compiler := newCompiler()
	defer compiler.ReleaseSSA()
	return compiler.CompilePackageELFs(dir, patterns, entry, opts)
}

// CompilePackageELFs compiles supported entries in each selected package into
// one ELF per package.
func (compiler *Compiler) CompilePackageELFs(dir string, patterns []string, entry string, opts *Options) ([]PackageObject, error) {
	pkgs, err := compiler.CompilePackages(dir, patterns, entry, false, opts)
	if err != nil {
		return nil, err
	}
	var objects []PackageObject
	for _, pkg := range pkgs {
		objects = append(objects, pkg.Objects...)
	}
	return objects, nil
}

// CompilePackages compiles supported entries in each matched Go package into
// either one grouped ELF per package (split == false) or one ELF per entry
// (split == true). Every matched package is returned, including packages with
// zero entries, so callers can detect previously managed packages that became
// empty.
func (compiler *Compiler) CompilePackages(dir string, patterns []string, entry string, split bool, opts *Options) ([]CompiledPackage, error) {
	if opts != nil && opts.Logger != nil {
		compiler.SetLogger(opts.Logger)
	}
	if opts == nil || strings.TrimSpace(opts.License) == "" {
		return nil, FormatError("ruraq: object compilation requires an explicit license")
	}
	if dir == "" {
		dir = "."
	}
	absDir, err := filepath.Abs(dir)
	if err != nil {
		return nil, WrapError("ruraq: resolve package directory", err)
	}
	patterns, overlay, selectedFiles, loadDir, err := packageInputs(absDir, patterns)
	if err != nil {
		return nil, err
	}
	if len(opts.Overlay) != 0 {
		if overlay == nil {
			overlay = make(map[string][]byte, len(opts.Overlay))
		}
		for filePath, contents := range opts.Overlay {
			if _, exists := overlay[filePath]; !exists {
				overlay[filePath] = contents
			}
		}
	}
	loaded, err := compiler.loadPackagePatterns(loadDir, patterns, opts.BuildTags, overlay)
	if err != nil {
		return nil, err
	}
	if len(loaded) == 0 {
		return nil, FormatError("ruraq: no Go packages matched %s", strings.Join(patterns, ", "))
	}
	programCompiler := compiler
	if len(overlay) != 0 {
		// Named-file and user-overlay packages are intentionally not inserted
		// into the reusable directory cache. Compile each entry against the
		// exact loaded package graph instead of reloading the directory without
		// its overlay in compileProgram.
		programCompiler = &Compiler{
			sourcePackagePath: compiler.sourcePackagePath,
			logger:            compiler.currentLogger(),
			cache:             loader.NewPackageCache(compiler.sourcePackagePath),
		}
		for _, pkg := range loaded {
			if pkg == nil || pkg.Root == nil {
				continue
			}
			rootFile := pkg.RootSource().FirstFile()
			if rootFile == "" {
				continue
			}
			key := loader.PackageKeyFor(filepath.Dir(rootFile), opts.BuildTags)
			programCompiler.cache.SeedPackage(key, pkg)
		}
		defer programCompiler.ReleaseSSA()
	}
	if err := loader.CollectLoadedUnconditionalErrors(loaded); err != nil {
		return nil, err
	}
	if len(selectedFiles) != 0 {
		for _, file := range selectedFiles {
			if !containsCompiledGoFile(loaded[0].Root.CompiledGoFiles, file) {
				return nil, wrapPackageDiagnostic(loaded[0].Root.PkgPath, "", sourceFileContextError(file, "requested source file is excluded by the current build context"))
			}
		}
	}
	byteOrder, err := objectByteOrder(opts.ByteOrder)
	if err != nil {
		return nil, err
	}
	includeBTF := opts.EnableBTF || opts.EnableCORE
	hostBTFLoader := &kernelBTFLoader{Explicit: opts.KernelBTF}
	moduleBTFCache := make(map[string]*kernelBTFLoader)
	compiled := make([]CompiledPackage, 0, len(loaded))
	totalObjects := 0
	for _, pkg := range loaded {
		if pkg.Root.Types == nil || pkg.Root.TypesInfo == nil || pkg.Root.Fset == nil {
			return nil, FormatError("ruraq: package loader returned incomplete type information for %s", pkg.Root.PkgPath)
		}
		pkgBTFLoader := hostBTFLoader
		if opts.KernelBTF == nil && pkg.Root.Module != nil && pkg.Root.Module.Dir != "" {
			if cached, ok := moduleBTFCache[pkg.Root.Module.Dir]; ok {
				pkgBTFLoader = cached
			} else {
				defaultBTFPath := filepath.Join(pkg.Root.Module.Dir, "vmlinux.btf")
				if info, statErr := os.Stat(defaultBTFPath); statErr == nil && !info.IsDir() {
					pkgBTFLoader = &kernelBTFLoader{Path: defaultBTFPath}
				}
				moduleBTFCache[pkg.Root.Module.Dir] = pkgBTFLoader
			}
		}
		pkgDir := pkg.Root.Dir
		if pkgDir == "" {
			pkgDir = filepath.Dir(pkg.RootSource().FirstFile())
		}
		isMainModule := pkg.Root.Module != nil && pkg.Root.Module.Main
		pkgResult := CompiledPackage{
			PackagePath:  pkg.Root.PkgPath,
			PackageName:  pkg.Root.Name,
			PackageDir:   pkgDir,
			IsMainModule: isMainModule,
		}
		candidates, err := packageEntryFunctions(pkg.RootSource(), entry, opts.Section, compiler.sourcePackagePath)
		if err != nil {
			if errPkg := pkg.CollectPackageErrors(); errPkg != nil {
				return nil, errPkg
			}
			return nil, wrapPackageDiagnostic(pkg.Root.PkgPath, "", err)
		}
		if len(candidates) == 0 {
			if errPkg := pkg.CollectPackageErrors(); errPkg != nil {
				return nil, errPkg
			}
			compiled = append(compiled, pkgResult)
			continue
		}
		entryFuncs := make([]*types.Func, 0, len(candidates))
		for _, candidate := range candidates {
			entryFuncs = append(entryFuncs, candidate.function)
		}
		if err := pkg.CheckReachableErrors(entryFuncs); err != nil {
			return nil, err
		}
		if err := validateStructOpsTableSelection(pkg.RootSource(), candidates, entry, split, compiler.sourcePackagePath); err != nil {
			return nil, wrapPackageDiagnostic(pkg.Root.PkgPath, "", err)
		}

		results := make([]*compileResult, len(candidates))
		sectionErrors := make([]error, len(candidates))
		packageNeedsBTF := includeBTF
		for index, candidate := range candidates {
			name := candidate.function.Name()
			position := pkg.Root.Fset.Position(candidate.function.Pos())
			// Resolve before lowering. Package compilation has historically reported
			// semantic and target errors before section errors.
			contract, sectionErr := candidate.contract.resolveSection(opts.Section, name)
			contract.kernelBTF = opts.KernelBTF
			contract.btfLoader = pkgBTFLoader
			candidates[index].contract = contract
			sectionErrors[index] = sectionErr
			result, err := programCompiler.compile(CompileRequest{
				Path:           position.Filename,
				Entry:          name,
				Contract:       contract,
				AllowMaps:      true,
				BuildTags:      opts.BuildTags,
				IncludeBTF:     includeBTF,
				EnableCORE:     opts.EnableCORE,
				ImplicitMapBTF: true,
			})
			if err != nil {
				return nil, wrapPackageDiagnostic(pkg.Root.PkgPath, fmt.Sprintf("ruraq: compile %s.%s", pkg.Root.PkgPath, name), err)
			}
			if err := resolveAsyncKfuncObjectReferences(result.program, opts.KernelBTF); err != nil {
				return nil, WrapError(fmt.Sprintf("ruraq: compile %s.%s", pkg.Root.PkgPath, name), err)
			}
			results[index] = result
			packageNeedsBTF = packageNeedsBTF || result.includeBTF
		}

		if split {
			for index, candidate := range candidates {
				name := candidate.function.Name()
				result := results[index]
				if err := sectionErrors[index]; err != nil {
					return nil, err
				}
				result.program.License = opts.License
				candidate.contract = result.contract
				candidate.contract.setELFMetadata(result.program)
				result.program.ByteOrder = byteOrder
				prog := objectProgram{
					program:         result.program,
					contract:        &result.contract,
					functionSymbols: result.functionSymbols,
					dataSections:    result.dataSections,
					includeBTF:      result.includeBTF,
					coreRelocations: result.coreRelocations,
					btfTypes:        result.btfTypes,
					btfSources:      result.btfSources,
					structOps:       result.contract.structOps,
					slogSites:       result.slogSites,
				}
				object, err := writeELFPrograms([]objectProgram{prog}, result.maps, result.mapResources, byteOrder, result.includeBTF, compiler.sourcePackagePath)
				if err != nil {
					return nil, WrapError(fmt.Sprintf("ruraq: write %s.%s ELF", pkg.Root.PkgPath, name), err)
				}
				pkgResult.Objects = append(pkgResult.Objects, PackageObject{
					PackagePath:  pkg.Root.PkgPath,
					PackageName:  pkg.Root.Name,
					PackageDir:   pkgDir,
					IsMainModule: isMainModule,
					SourceFiles:  uniqueSortedPaths(append([]string(nil), result.sourceFiles...)),
					Entry:        name,
					ProgramType:  candidate.contract.kind,
					Programs:     []PackageObjectProgram{{Entry: name, ProgramType: candidate.contract.kind}},
					Object:       object,
				})
				totalObjects++
			}
			compiled = append(compiled, pkgResult)
			continue
		}

		if packageNeedsBTF {
			for index, candidate := range candidates {
				if results[index].includeBTF {
					continue
				}
				position := pkg.Root.Fset.Position(candidate.function.Pos())
				result, err := compiler.compile(CompileRequest{
					Path:           position.Filename,
					Entry:          candidate.function.Name(),
					Contract:       candidate.contract,
					AllowMaps:      true,
					BuildTags:      opts.BuildTags,
					IncludeBTF:     true,
					EnableCORE:     opts.EnableCORE,
					ImplicitMapBTF: true,
				})
				if err != nil {
					return nil, wrapPackageDiagnostic(pkg.Root.PkgPath, fmt.Sprintf("ruraq: compile BTF for %s.%s", pkg.Root.PkgPath, candidate.function.Name()), err)
				}
				if err := resolveAsyncKfuncObjectReferences(result.program, opts.KernelBTF); err != nil {
					return nil, WrapError(fmt.Sprintf("ruraq: compile BTF for %s.%s", pkg.Root.PkgPath, candidate.function.Name()), err)
				}
				results[index] = result
			}
		}

		programs := make([]objectProgram, 0, len(candidates))
		mapSpecs := make(map[string]*ebpf.MapSpec)
		mapResources := make(map[string]mapResource)
		packagePrograms := make([]PackageObjectProgram, 0, len(candidates))
		for index, candidate := range candidates {
			name := candidate.function.Name()
			result := results[index]
			if err := sectionErrors[index]; err != nil {
				return nil, err
			}
			result.program.License = opts.License
			candidate.contract = result.contract
			candidate.contract.setELFMetadata(result.program)
			result.program.ByteOrder = byteOrder
			if err := namespaceCompileResult(result, fmt.Sprintf("ruraq_program_%03d_", index)); err != nil {
				return nil, WrapError(fmt.Sprintf("ruraq: namespace %s.%s", pkg.Root.PkgPath, name), err)
			}
			if err := mergeCompileMaps(mapSpecs, mapResources, result.maps, result.mapResources); err != nil {
				return nil, WrapError(fmt.Sprintf("ruraq: merge maps for %s.%s", pkg.Root.PkgPath, name), err)
			}
			programs = append(programs, objectProgram{
				program: result.program, contract: &result.contract, functionSymbols: result.functionSymbols,
				dataSections: result.dataSections,
				includeBTF:   result.includeBTF, coreRelocations: result.coreRelocations,
				btfTypes: result.btfTypes, btfSources: result.btfSources,
				structOps: result.contract.structOps, slogSites: result.slogSites,
			})
			packagePrograms = append(packagePrograms, PackageObjectProgram{Entry: name, ProgramType: candidate.contract.kind})
		}
		object, err := writeELFPrograms(programs, mapSpecs, mapResources, byteOrder, packageNeedsBTF, compiler.sourcePackagePath)
		if err != nil {
			return nil, WrapError(fmt.Sprintf("ruraq: write package %s ELF", pkg.Root.PkgPath), err)
		}
		var sourceFiles []string
		for _, result := range results {
			sourceFiles = append(sourceFiles, result.sourceFiles...)
		}
		item := PackageObject{
			PackagePath:  pkg.Root.PkgPath,
			PackageName:  pkg.Root.Name,
			PackageDir:   pkgDir,
			IsMainModule: isMainModule,
			SourceFiles:  uniqueSortedPaths(sourceFiles),
			Programs:     packagePrograms,
			Object:       object,
		}
		if len(packagePrograms) == 1 {
			item.Entry = packagePrograms[0].Entry
			item.ProgramType = packagePrograms[0].ProgramType
		}
		pkgResult.Objects = []PackageObject{item}
		totalObjects++
		compiled = append(compiled, pkgResult)
	}
	if entry != "" && totalObjects == 0 {
		if len(loaded) == 1 {
			return nil, FormatError("ruraq: entry %q not found in package %s", entry, loaded[0].Root.PkgPath)
		}
		return nil, FormatError("ruraq: entry %q not found in the selected Go packages", entry)
	}
	return compiled, nil
}

func validateStructOpsTableSelection(pkg *sourcePackage, candidates []packageEntry, entry string, split bool, sourcePackagePath string) error {
	directives, err := parsePackageDirectives(pkg, sourcePackagePath)
	if err != nil {
		return err
	}
	if len(directives.structOpsMembers) == 0 {
		return nil
	}
	selectedByTable := make(map[string]int)
	for _, candidate := range candidates {
		if candidate.contract.target.kind == targetStructOps && candidate.contract.target.table != "" {
			selectedByTable[candidate.contract.target.table]++
		}
	}
	for tableName, selectedCount := range selectedByTable {
		totalCount := len(directives.structOpsMembers[tableName])
		if totalCount > 1 && split {
			return FormatError("ruraq: struct_ops table %q has %d callbacks and cannot be split across separate ELFs with -split", tableName, totalCount)
		}
		if entry != "" && selectedCount < totalCount {
			return FormatError("ruraq: struct_ops table %q has %d callbacks and cannot be partially selected with -entry %q", tableName, totalCount, entry)
		}
	}
	return nil
}

func uniqueSortedPaths(paths []string) []string {
	sort.Strings(paths)
	if len(paths) < 2 {
		return paths
	}
	unique := paths[:1]
	for _, path := range paths[1:] {
		if path != unique[len(unique)-1] {
			unique = append(unique, path)
		}
	}
	return unique
}

func namespaceCompileResult(result *compileResult, prefix string) error {
	replacements := make(map[string]string, len(result.functionSymbols))
	for index, symbol := range result.functionSymbols {
		if symbol == "" {
			return FormatError("empty function symbol at index %d", index)
		}
		replacements[symbol] = prefix + symbol
	}
	for index := range result.program.Instructions {
		instruction := result.program.Instructions[index]
		if replacement := replacements[instruction.Symbol()]; replacement != "" {
			instruction = instruction.WithSymbol(replacement)
		}
		if replacement := replacements[instruction.Reference()]; replacement != "" {
			instruction = instruction.WithReference(replacement)
		}
		if metadata := btf.FuncMetadata(&instruction); metadata != nil {
			copy := *metadata
			if copy.Linkage != btf.GlobalFunc || index == 0 {
				copy.Name = prefix + metadata.Name
			}
			instruction = btf.WithFuncMetadata(instruction, &copy)
		}
		result.program.Instructions[index] = instruction
	}
	for index := range result.dataSections {
		oldName := result.dataSections[index].Name
		if isGlobalDataSection(oldName) {
			continue
		}
		newName := oldName + "." + strings.TrimSuffix(strings.Trim(prefix, "_"), "_")
		if spec := result.maps[oldName]; spec != nil {
			delete(result.maps, oldName)
			spec.Name = newName
			result.maps[newName] = spec
		}
		if resource, ok := result.mapResources[oldName]; ok {
			delete(result.mapResources, oldName)
			resource.Name = newName
			result.mapResources[newName] = resource
		}
		result.dataSections[index].Name = newName
		for instructionIndex := range result.program.Instructions {
			instruction := result.program.Instructions[instructionIndex]
			if instruction.Reference() == oldName {
				result.program.Instructions[instructionIndex] = instruction.WithReference(newName)
			}
		}
	}
	for index, symbol := range result.functionSymbols {
		result.functionSymbols[index] = replacements[symbol]
	}
	for index := range result.coreRelocations {
		if replacement := replacements[result.coreRelocations[index].Symbol]; replacement != "" {
			result.coreRelocations[index].Symbol = replacement
		}
	}
	if result.btfSources != nil {
		sources := make(map[string]btfSourceLocation, len(result.btfSources))
		for symbol, source := range result.btfSources {
			if replacement := replacements[symbol]; replacement != "" {
				symbol = replacement
			}
			sources[symbol] = source
		}
		result.btfSources = sources
	}
	return nil
}

func mergeCompileMaps(specs map[string]*ebpf.MapSpec, resources map[string]mapResource, addSpecs map[string]*ebpf.MapSpec, addResources map[string]mapResource) error {
	for name, spec := range addSpecs {
		if previous := specs[name]; previous != nil {
			previousResource, previousOK := resources[name]
			resource, resourceOK := addResources[name]
			if previousOK && resourceOK && previousResource.DataSection && resource.DataSection {
				if previous.Type != spec.Type || previous.KeySize != spec.KeySize || previous.MaxEntries != spec.MaxEntries || previous.Flags != spec.Flags {
					return FormatError("data section %q has conflicting map definitions", name)
				}
				continue
			}
			if previousOK != resourceOK || (previousOK && previousResource.DataSection != resource.DataSection) {
				return FormatError("map %q conflicts with a data section", name)
			}
			if previous.Type != spec.Type || previous.KeySize != spec.KeySize || previous.ValueSize != spec.ValueSize || previous.MaxEntries != spec.MaxEntries || previous.Flags != spec.Flags || previous.Pinning != spec.Pinning {
				return FormatError("map %q has conflicting definitions", name)
			}
			if previousOK != resourceOK || (previousOK && (previousResource.Kind != resource.Kind || previousResource.KeySize != resource.KeySize || previousResource.ValueSize != resource.ValueSize || previousResource.MaxEntries != resource.MaxEntries || previousResource.ChannelIdentity != resource.ChannelIdentity)) {
				return FormatError("map %q has conflicting BTF layouts", name)
			}
			if previousOK {
				mergedSites, err := mergeChannelDiagnosticSites(name, previousResource.ChannelDiagnosticSites, resource.ChannelDiagnosticSites, spec.MaxEntries)
				if err != nil {
					return err
				}
				previousResource.ChannelDiagnosticSites = mergedSites
				resources[name] = previousResource
			}
			continue
		}
		specs[name] = spec
		if resource, ok := addResources[name]; ok {
			resources[name] = resource
		}
	}
	return nil
}

func mergeChannelDiagnosticSites(name string, left, right map[uint32]string, limit uint32) (map[uint32]string, error) {
	if len(left) == 0 && len(right) == 0 {
		return nil, nil
	}
	merged := make(map[uint32]string, len(left)+len(right))
	for id, site := range left {
		merged[id] = site
	}
	for id, site := range right {
		if previous, exists := merged[id]; exists && previous != site {
			return nil, FormatError("map %q has a channel diagnostic ID collision between %s and %s", name, previous, site)
		}
		merged[id] = site
	}
	if uint64(len(merged)) > uint64(limit) {
		return nil, FormatError("map %q requires %d channel diagnostic entries; the package ELF limit is %d", name, len(merged), limit)
	}
	return merged, nil
}


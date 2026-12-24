// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package internal

import (
	"context"
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"log/slog"
	"math"
	"math/big"
	"os"
	pathpkg "path"
	"path/filepath"
	"sort"
	"strings"
	"sync"
	"time"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/asm"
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

func functionSetIR(module *ModuleIR) map[*FunctionIR]struct{} {
	result := make(map[*FunctionIR]struct{})
	if module == nil {
		return result
	}
	for _, function := range module.Functions {
		if function != nil {
			result[function] = struct{}{}
		}
	}
	return result
}

func validateNativeIntegerWidthsIR(function *FunctionIR, sizes types.Sizes) error {
	if sizes == nil {
		return FormatError("source type sizes are unavailable")
	}
	if sizes.Sizeof(types.Typ[types.Int]) == 8 && sizes.Sizeof(types.Typ[types.Uint]) == 8 && sizes.Sizeof(types.Typ[types.Uintptr]) == 8 {
		return nil
	}
	if function == nil {
		return FormatError("ruraq: native integer validation requires a function")
	}
	if typeContainsNativeInt(function.Signature, make(map[types.Type]bool)) {
		return FormatError("int, uint, and uintptr require a 64-bit source ABI")
	}
	for _, value := range function.Values {
		if value != nil && typeContainsNativeInt(value.Type, make(map[types.Type]bool)) {
			return FormatError("int, uint, and uintptr require a 64-bit source ABI")
		}
	}
	return nil
}

func (b *backend) goMapStorageForIR(instance *goMapInstance) (localStorage, bool) {
	if b == nil || instance == nil || instance.make == nil {
		return localStorage{}, false
	}
	storage, ok := b.goMapStorageIR[instance.make]
	return storage, ok
}

func goMapValueLabelIR(b *backend, value ValueID, suffix string) string {
	return fmt.Sprintf("%s_irv%d_%s", b.functionSym, value, suffix)
}

// planBoundedRecursiveCalls accepts a recursive component only when every
// synchronous call entering it has one integer argument whose flow-sensitive
// range is small and every value in that range evaluates to one integer result.
// The component itself is then removed from the reachable BPF call graph.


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

func syncAtomicOperationExternal(function *ExternalFunc) (atomicOperationName, bool) {
	if function == nil {
		return "", false
	}
	return syncAtomicOperationObject(function.Object)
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
			resource.name = newName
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
			if previousOK && resourceOK && previousResource.dataSection && resource.dataSection {
				if previous.Type != spec.Type || previous.KeySize != spec.KeySize || previous.MaxEntries != spec.MaxEntries || previous.Flags != spec.Flags {
					return FormatError("data section %q has conflicting map definitions", name)
				}
				continue
			}
			if previousOK != resourceOK || (previousOK && previousResource.dataSection != resource.dataSection) {
				return FormatError("map %q conflicts with a data section", name)
			}
			if previous.Type != spec.Type || previous.KeySize != spec.KeySize || previous.ValueSize != spec.ValueSize || previous.MaxEntries != spec.MaxEntries || previous.Flags != spec.Flags || previous.Pinning != spec.Pinning {
				return FormatError("map %q has conflicting definitions", name)
			}
			if previousOK != resourceOK || (previousOK && (previousResource.kind != resource.kind || previousResource.keySize != resource.keySize || previousResource.valueSize != resource.valueSize || previousResource.maxEntries != resource.maxEntries || previousResource.channelIdentity != resource.channelIdentity)) {
				return FormatError("map %q has conflicting BTF layouts", name)
			}
			if previousOK {
				mergedSites, err := mergeChannelDiagnosticSites(name, previousResource.channelDiagnosticSites, resource.channelDiagnosticSites, spec.MaxEntries)
				if err != nil {
					return err
				}
				previousResource.channelDiagnosticSites = mergedSites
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


func typeAssertExtractsIR(assertion *InstructionIR) (valueResult, okResult ValueID) {
	if assertion == nil || assertion.Block == nil || assertion.Block.Function == nil || assertion.ID == NoValue {
		return NoValue, NoValue
	}
	value := assertion.Block.Function.Value(assertion.ID)
	if value == nil {
		return NoValue, NoValue
	}
	for _, user := range value.Users {
		if user == nil || user.Operation != IROpExtract {
			continue
		}
		switch user.FieldIdx {
		case 0:
			valueResult = user.ID
		case 1:
			okResult = user.ID
		}
	}
	return valueResult, okResult
}

type staticTypeAssertPlanIR struct {
	assertedType types.Type
	concrete     []types.Type
	matches      []bool
	tagPhi       *InstructionIR
}

func staticInterfaceAlternativesIR(function *FunctionIR, id ValueID, visiting map[ValueID]bool) ([]*InstructionIR, bool) {
	if function == nil || id == NoValue || visiting[id] {
		return nil, false
	}
	value := function.Value(id)
	if value == nil || value.Kind != ValInstr || value.Def == nil {
		return nil, false
	}
	switch instruction := value.Def; instruction.Operation {
	case IROpMakeInterface:
		if len(instruction.Args) != 1 {
			return nil, false
		}
		concrete := function.Value(instruction.Args[0])
		if concrete == nil || !supportedStaticInterfaceConcreteValue(concrete.Type) {
			return nil, false
		}
		return []*InstructionIR{instruction}, true
	case IROpPhi:
		if _, ok := types.Unalias(value.Type).Underlying().(*types.Interface); !ok || len(instruction.PhiEdges) == 0 {
			return nil, false
		}
		visiting[id] = true
		defer delete(visiting, id)
		var alternatives []*InstructionIR
		for _, edge := range instruction.PhiEdges {
			edgeAlternatives, ok := staticInterfaceAlternativesIR(function, edge.Value, visiting)
			if !ok {
				return nil, false
			}
			alternatives = append(alternatives, edgeAlternatives...)
		}
		return alternatives, len(alternatives) != 0
	default:
		return nil, false
	}
}

func staticInterfacePhiNeedsTagIR(function *FunctionIR, phi *InstructionIR) bool {
	if function == nil || phi == nil || phi.Operation != IROpPhi || len(phi.PhiEdges) < 2 {
		return false
	}
	for _, edge := range phi.PhiEdges {
		value := function.Value(edge.Value)
		if value == nil || value.Kind != ValInstr || value.Def == nil || value.Def.Operation != IROpMakeInterface {
			return false
		}
	}
	alternatives, ok := staticInterfaceAlternativesIR(function, phi.ID, make(map[ValueID]bool))
	if !ok {
		return false
	}
	typesSeen := make([]types.Type, 0, len(alternatives))
	for _, alternative := range alternatives {
		concrete := function.Value(alternative.Args[0])
		if concrete == nil || !isScalar(concrete.Type) {
			return false
		}
		if !containsIdenticalType(typesSeen, concrete.Type) {
			typesSeen = append(typesSeen, concrete.Type)
		}
	}
	return len(typesSeen) > 1
}

func planStaticTypeAssertIR(assertion *InstructionIR) (*staticTypeAssertPlanIR, bool) {
	if assertion == nil || assertion.Operation != IROpTypeAssert || assertion.Block == nil ||
		assertion.Block.Function == nil || len(assertion.Args) != 1 || assertion.Asserted == nil || !isScalar(assertion.Asserted) {
		return nil, false
	}
	function := assertion.Block.Function
	source := function.Value(assertion.Args[0])
	if source == nil {
		return nil, false
	}
	alternatives, ok := staticInterfaceAlternativesIR(function, source.ID, make(map[ValueID]bool))
	if !ok || len(alternatives) == 0 {
		return nil, false
	}
	plan := &staticTypeAssertPlanIR{assertedType: assertion.Asserted}
	if source.Kind == ValInstr && source.Def != nil && staticInterfacePhiNeedsTagIR(function, source.Def) {
		plan.tagPhi = source.Def
	}
	for _, alternative := range alternatives {
		if len(alternative.Args) != 1 {
			return nil, false
		}
		concrete := function.Value(alternative.Args[0])
		if concrete == nil || !isScalar(concrete.Type) {
			return nil, false
		}
		if containsIdenticalType(plan.concrete, concrete.Type) {
			continue
		}
		plan.concrete = append(plan.concrete, concrete.Type)
		plan.matches = append(plan.matches, types.Identical(types.Unalias(concrete.Type), types.Unalias(assertion.Asserted)))
	}
	return plan, len(plan.concrete) != 0
}

func (plan *staticTypeAssertPlanIR) alwaysSucceeds() bool {
	if plan == nil || len(plan.matches) == 0 {
		return false
	}
	for _, match := range plan.matches {
		if !match {
			return false
		}
	}
	return true
}

func (plan *staticTypeAssertPlanIR) alwaysFails() bool {
	if plan == nil || len(plan.matches) == 0 {
		return false
	}
	for _, match := range plan.matches {
		if match {
			return false
		}
	}
	return true
}

func (plan *staticTypeAssertPlanIR) tagMatches() []int {
	var indices []int
	for index, match := range plan.matches {
		if match {
			indices = append(indices, index)
		}
	}
	return indices
}

func (b *backend) interfaceTagSlotForIR(phi *InstructionIR) (int16, bool) {
	if b == nil || b.irFunction == nil || phi == nil || phi.Operation != IROpPhi {
		return 0, false
	}
	offset, ok := b.interfaceTagSlotsIR[phi]
	return offset, ok
}

func (b *backend) lowerStaticTypeAssertIR(assertionIR *InstructionIR) error {
	if assertionIR == nil || assertionIR.Operation != IROpTypeAssert || len(assertionIR.Args) != 1 {
		return FormatError("type assertion has no MIR representation")
	}
	if recoverTypeAssertAlwaysFailsIR(assertionIR, b.callSymbolsIR) {
		valueResult, okResult := typeAssertExtractsIR(assertionIR)
		if valueResult != NoValue {
			b.emit(asm.Mov.Imm(asm.R0, 0))
			if err := b.storeIR(valueResult, asm.R0); err != nil {
				return err
			}
		}
		if okResult != NoValue {
			b.emit(asm.Mov.Imm(asm.R0, 0))
			if err := b.storeIR(okResult, asm.R0); err != nil {
				return err
			}
		}
		return nil
	}
	plan, supported := planStaticTypeAssertIR(assertionIR)
	if !supported {
		return FormatError("type assertion has no closed set of scalar concrete types")
	}
	valueResult := assertionIR.ID
	okResult := NoValue
	if assertionIR.CommaOk {
		valueResult, okResult = typeAssertExtractsIR(assertionIR)
		if valueResult != NoValue {
			b.emit(asm.Mov.Imm(asm.R0, 0))
			if err := b.storeIR(valueResult, asm.R0); err != nil {
				return err
			}
		}
		if okResult != NoValue {
			b.emit(asm.Mov.Imm(asm.R0, 0))
			if err := b.storeIR(okResult, asm.R0); err != nil {
				return err
			}
		}
	}
	if plan.alwaysFails() {
		return nil
	}
	storeResult := func() error {
		if valueResult == NoValue {
			return nil
		}
		return b.storeIR(valueResult, asm.R0)
	}
	if plan.tagPhi == nil || plan.alwaysSucceeds() {
		if err := b.loadIR(assertionIR.Args[0], asm.R0); err != nil {
			return err
		}
		b.normalize(asm.R0, assertionIR.Asserted)
		if err := storeResult(); err != nil {
			return err
		}
		if okResult != NoValue {
			b.emit(asm.Mov.Imm(asm.R0, 1))
			if err := b.storeIR(okResult, asm.R0); err != nil {
				return err
			}
		}
		return nil
	}
	tagOffset, ok := b.interfaceTagSlotForIR(plan.tagPhi)
	if !ok {
		return FormatError("type assertion has no concrete-type tag slot")
	}
	matches := plan.tagMatches()
	labels := make([]string, len(matches))
	for index := range labels {
		labels[index] = b.newLabel("type_assert_match")
	}
	done := b.newLabel("type_assert_done")
	b.emit(asm.LoadMem(asm.R0, asm.R10, tagOffset, asm.Byte))
	for index, concreteIndex := range matches {
		b.emit(asm.JEq.Imm(asm.R0, int32(concreteIndex), labels[index]))
	}
	b.emit(asm.Ja.Label(done))
	for _, label := range labels {
		b.mark(label)
		if err := b.loadIR(assertionIR.Args[0], asm.R0); err != nil {
			return err
		}
		b.normalize(asm.R0, assertionIR.Asserted)
		if err := storeResult(); err != nil {
			return err
		}
		if okResult != NoValue {
			b.emit(asm.Mov.Imm(asm.R0, 1))
			if err := b.storeIR(okResult, asm.R0); err != nil {
				return err
			}
		}
		b.emit(asm.Ja.Label(done))
	}
	b.mark(done)
	return nil
}


// result: it overrides a heap classification only when every closure binding
// that retains the allocation is proven to be a direct synchronous callback.
func callbackClosureAllocationCanStayOnStackIR(allocation *InstructionIR, plans map[*ValueIR]FunctionParameterPlanIR) bool {
	if allocation == nil || allocation.Operation != IROpAlloc || allocation.ID == NoValue || allocation.Block == nil ||
		allocation.Block.Function == nil || len(plans) == 0 {
		return false
	}
	value := allocation.Block.Function.Value(allocation.ID)
	if value == nil || len(value.Users) == 0 {
		return false
	}
	found := false
	return callbackClosureValueCanStayOnStackIR(value, plans, make(map[ValueID]bool), make(map[ValueID]bool), &found) && found
}

func callbackClosureValueCanStayOnStackIR(value *ValueIR, plans map[*ValueIR]FunctionParameterPlanIR, visiting, complete map[ValueID]bool, found *bool) bool {
	if value == nil || value.Function == nil || value.ID == NoValue {
		return false
	}
	if complete[value.ID] || visiting[value.ID] {
		return true
	}
	if len(value.Users) == 0 {
		return false
	}
	visiting[value.ID] = true
	defer delete(visiting, value.ID)
	for _, user := range value.Users {
		if user == nil || user.Block == nil || user.Block.Function != value.Function {
			return false
		}
		function := user.Block.Function
		switch user.Operation {
		case IROpUnOp:
			if user.Token != token.MUL || len(user.Args) != 1 || user.Args[0] != value.ID {
				return false
			}
		case IROpStore:
			if len(user.Args) != 2 || user.Args[0] != value.ID {
				return false
			}
			stored := function.Value(user.Args[1])
			if stored == nil || !isScalar(stored.Type) {
				return false
			}
		case IROpMakeClosure:
			captured := false
			for _, binding := range user.Args[1:] {
				if binding == value.ID {
					captured = true
					break
				}
			}
			if !captured || !callbackClosureDoesNotEscapeIR(user, plans) {
				return false
			}
			*found = true
		case IROpPhi:
			if _, ok := types.Unalias(user.Type).Underlying().(*types.Pointer); !ok || len(user.PhiEdges) == 0 {
				return false
			}
			for _, edge := range user.PhiEdges {
				edgeValue := function.Value(edge.Value)
				if edgeValue == nil || !types.Identical(types.Unalias(edgeValue.Type), types.Unalias(user.Type)) ||
					!callbackClosureValueCanStayOnStackIR(edgeValue, plans, visiting, complete, found) {
					return false
				}
			}
			if !callbackClosureValueCanStayOnStackIR(function.Value(user.ID), plans, visiting, complete, found) {
				return false
			}
		case IROpChangeType:
			if len(user.Args) != 1 || user.Args[0] != value.ID ||
				!types.Identical(types.Unalias(user.Type), types.Unalias(value.Type)) ||
				!callbackClosureValueCanStayOnStackIR(function.Value(user.ID), plans, visiting, complete, found) {
				return false
			}
		default:
			return false
		}
	}
	complete[value.ID] = true
	return true
}

func callbackClosureDoesNotEscapeIR(closure *InstructionIR, plans map[*ValueIR]FunctionParameterPlanIR) bool {
	if closure == nil || closure.Operation != IROpMakeClosure || closure.ID == NoValue || closure.Block == nil ||
		closure.Block.Function == nil || len(closure.Args) == 0 {
		return false
	}
	function := closure.Block.Function
	functionValue := function.Value(closure.Args[0])
	if functionValue == nil || functionValue.Kind != ValFunc || functionValue.Callee == nil {
		return false
	}
	found := false
	for _, user := range function.Value(closure.ID).Users {
		if user == nil || user.Operation != IROpCall || user.Call == nil {
			return false
		}
		matched := false
		for _, plan := range plans {
			if plan.Target != functionValue.Callee || plan.Index >= len(user.Call.Args) || user.Call.Args[plan.Index] != closure.ID {
				continue
			}
			for _, site := range plan.Calls {
				if site == user {
					matched = true
					break
				}
			}
			if matched {
				break
			}
		}
		if !matched {
			return false
		}
		found = true
	}
	return found
}


// object intrinsic. The call remains an invoke so ownership and lowering use
// its original receiver and arguments.
func bindDynamicObjectInterfaceExternalCalls(module *ModuleIR) {
	if module == nil {
		return
	}
	for _, function := range module.Functions {
		if function == nil {
			continue
		}
		for _, block := range function.Blocks {
			for _, instruction := range block.Instructions {
				if instruction == nil || instruction.Operation != IROpCall || instruction.Call == nil ||
					!instruction.Call.IsInvoke || instruction.Call.StaticCallee != nil ||
					len(instruction.Call.StaticTargets) != 0 || len(instruction.Call.ExternalTargets) != 1 {
					continue
				}
				external := instruction.Call.ExternalTargets[0]
				if isDynamicObjectIntrinsicIR(objectCalleeFromExternal(external), module.SourcePackagePath) {
					instruction.Call.StaticExt = external
				}
			}
		}
	}
}

// bindXDPFragmentReadAtExternalCalls records a frontend-validated fragment
// ReadAt as a statically known external intrinsic. This prevents the escape
// pass from treating its destination slice as an unknown interface escape;
// lowerCall emits the verified packet-read operation directly at the call.
func bindXDPFragmentReadAtExternalCalls(module *ModuleIR) {
	if module == nil {
		return
	}
	for _, function := range module.Functions {
		if function == nil {
			continue
		}
		for _, block := range function.Blocks {
			for _, instruction := range block.Instructions {
				if !xdpFragmentReadAtCallIR(function, instruction) || instruction.Call.StaticCallee != nil || len(instruction.Call.ExternalTargets) != 1 {
					continue
				}
				external := instruction.Call.ExternalTargets[0]
				if !isXDPFragmentReadAtExternal(external, module.SourcePackagePath) {
					continue
				}
				instruction.Call.StaticCallee = &FunctionIR{
					Name: external.Name, RelName: external.RelName, PkgPath: external.PkgPath,
					Signature: external.Signature, Object: external.Object,
					TypeArgs: append([]types.Type(nil), external.TypeArgs...), TypeParams: external.TypeParams,
				}
			}
		}
	}
}

func isXDPFragmentReadAtExternal(external *ExternalFunc, packagePath string) bool {
	if external == nil || external.Name != "ReadAt" || external.Signature == nil || external.Signature.Recv() == nil ||
		external.Signature.Params().Len() != 2 || external.Signature.Results().Len() != 2 {
		return false
	}
	callee := objectCallee{
		PkgPath: external.PkgPath, Name: external.Name, Signature: external.Signature, Object: external.Object,
	}
	if !isObjectReaderAt(callee, packagePath) || !isContextType(external.Signature.Recv().Type(), packagePath, "fragmentReader") {
		return false
	}
	buffer, ok := types.Unalias(external.Signature.Params().At(0).Type()).Underlying().(*types.Slice)
	return ok && types.Identical(types.Unalias(buffer.Elem()), types.Typ[types.Byte]) &&
		types.Identical(types.Unalias(external.Signature.Params().At(1).Type()), types.Typ[types.Int64]) &&
		types.Identical(types.Unalias(external.Signature.Results().At(0).Type()), types.Typ[types.Int]) &&
		isErrorType(external.Signature.Results().At(1).Type())
}

const maxRangeAnalysisPasses = 256

// flowStateIR is the compiler's canonical flow state. Values are identified by
// function-local ValueID, and allocations, origins, and CFG facts never retain
// frontend SSA objects.
type flowStateIR struct {
	function      *FunctionIR
	ranges        map[ValueID]integerRange
	orders        map[valueOrderIR]bool
	nonZero       map[ValueID]bool
	pointers      map[ValueID]pointerFactIR
	nonNil        map[ValueID]bool
	memory        map[memoryLocationIR]integerRange
	nonZeroMemory map[memoryLocationIR]bool
	invalidMemory map[ValueID]bool
}

type valueOrderIR struct {
	left  ValueID
	right ValueID
}

type memoryLocationIR struct {
	allocation ValueID
	origin     ValueID
	offset     int64
	size       int64
	typ        types.Type
}

type dynamicSliceProofIR struct {
	backing       ValueID
	element       types.Type
	low           integerRange
	length        integerRange
	capacity      integerRange
	capacityUpper int64
	startOffset   integerRange
	backingEnd    integerRange
}

type dynamicAppendProofIR struct {
	base          dynamicSliceProofIR
	result        dynamicSliceProofIR
	appendSize    int64
	source        staticSliceLayoutIR
	fromSlice     bool
	fromString    bool
	stringVal     string
	needsCapCheck bool
}

type pointerFactIR struct {
	kind             pointerKind
	allocation       ValueID
	global           *GlobalIR
	allocationExtent int64
	externalStack    bool
	mapGlobal        *GlobalIR
	origin           ValueID
	invalidated      bool
	offset           integerRange
	extent           int64
	alignment        int
	kernel           *kernelProjection
	trusted          bool
	readOnly         bool
	isScratch        bool
}

type functionAnalysis struct {
	packetArgumentsIR       map[*ValueIR]bool
	packetsIR               map[ValueID]packetViewIR
	packetGuardsIR          map[*InstructionIR]packetGuardIR
	packagePath             string
	sizes                   types.Sizes
	globals                 *globalLayout
	parameterSliceProofsIR  map[*ValueIR]dynamicSliceProofIR
	kernelParametersIR      map[*ValueIR]kernelPointerProof
	kernelFieldsIR          map[*InstructionIR]kernelFieldAccess
	kernelPhisIR            map[*InstructionIR]bool
	functionParameterIR     map[*ValueIR]FunctionParameterPlanIR
	irFunction              *FunctionIR
	interfaceParamTypesIR   map[*ValueIR]types.Type
	parameterStringBoundsIR map[ValueID]int64
	deferLoopPlansIR        map[*InstructionIR]repeatedDeferPlanIR
	indexProofsIR           map[*InstructionIR]bool
	indexRangesIR           map[*InstructionIR]integerRange
	indexValueProofsIR      map[*InstructionIR]bool
	makeSliceBoundsIR       map[*InstructionIR]int64
	dynamicSliceBoundsIR    map[*InstructionIR]dynamicSliceProofIR
	dynamicPhiSlicesIR      map[*InstructionIR]dynamicSliceProofIR
	dynamicAppendBoundsIR   map[*InstructionIR]dynamicAppendProofIR
	safeDereferencesIR      map[*InstructionIR]bool
	stateBeforeIR           map[*InstructionIR]flowStateIR
	omittedRangeInstrsIR    map[*InstructionIR]bool
}

func newFunctionAnalysisIR(function *FunctionIR, packagePath string, sizes types.Sizes, info *types.Info, summaries map[*FunctionIR]EffectSummary, parameterSliceProofs map[*ValueIR]dynamicSliceProofIR, kernelParameters map[*ValueIR]kernelPointerProof, interfaceParamTypes map[*ValueIR]types.Type, globals *globalLayout) (*functionAnalysis, error) {
	if function == nil {
		return nil, FormatError("ruraq: function flow analysis requires a FunctionIR")
	}
	analysis := &functionAnalysis{
		packagePath: packagePath, sizes: sizes, globals: globals, irFunction: function,
		parameterSliceProofsIR: parameterSliceProofs, kernelParametersIR: kernelParameters,
		interfaceParamTypesIR: interfaceParamTypes,
		kernelFieldsIR:        make(map[*InstructionIR]kernelFieldAccess),
		kernelPhisIR:          make(map[*InstructionIR]bool),
		functionParameterIR:   make(map[*ValueIR]FunctionParameterPlanIR),
		deferLoopPlansIR:      planRepeatedDefersIR(function, info, function.Blocks, sizes, packagePath),
		indexProofsIR:         make(map[*InstructionIR]bool),
		indexRangesIR:         make(map[*InstructionIR]integerRange),
		indexValueProofsIR:    make(map[*InstructionIR]bool),
		makeSliceBoundsIR:     make(map[*InstructionIR]int64),
		dynamicSliceBoundsIR:  make(map[*InstructionIR]dynamicSliceProofIR),
		dynamicPhiSlicesIR:    make(map[*InstructionIR]dynamicSliceProofIR),
		dynamicAppendBoundsIR: make(map[*InstructionIR]dynamicAppendProofIR),
		safeDereferencesIR:    make(map[*InstructionIR]bool),
		stateBeforeIR:         make(map[*InstructionIR]flowStateIR),
		omittedRangeInstrsIR:  constantArrayRangeOmissionsIR(function, info),
	}
	if len(function.Blocks) == 0 {
		return analysis, nil
	}
	initial := initialFlowStateIR(function, packagePath, sizes, parameterSliceProofs, kernelParameters, interfaceParamTypes, globals)
	inStates := make(map[*BlockIR]flowStateIR, len(function.Blocks))
	outStates := make(map[*BlockIR]flowStateIR, len(function.Blocks))
	updates := make(map[*BlockIR]int, len(function.Blocks))
	phiRanges := make(map[*InstructionIR]integerRange)
	converged := false
	for pass := 0; pass < maxRangeAnalysisPasses; pass++ {
		changed := false
		for _, block := range function.Blocks {
			incoming, ok := incomingFlowStateIR(block, function.Blocks[0], initial, outStates, updates[block] >= 4, phiRanges)
			if !ok {
				continue
			}
			if old, exists := inStates[block]; exists && updates[block] >= 8 {
				incoming = widenFlowStateIR(old, incoming)
			}
			if old, exists := inStates[block]; !exists || !equalFlowStateIR(old, incoming) {
				inStates[block] = incoming
				updates[block]++
				changed = true
			}
			outgoing := transferBlockIR(block, incoming, sizes, packagePath, summaries, parameterSliceProofs, interfaceParamTypes, analysis)
			if old, exists := outStates[block]; !exists || !equalFlowStateIR(old, outgoing) {
				outStates[block] = outgoing
				changed = true
			}
		}
		if !changed {
			converged = true
			break
		}
	}
	if !converged {
		return nil, FormatError("range and provenance analysis did not converge within %d passes; safety could not be proven", maxRangeAnalysisPasses)
	}
	for _, block := range function.Blocks {
		incoming, ok := incomingFlowStateIR(block, function.Blocks[0], initial, outStates, false, phiRanges)
		if !ok {
			continue
		}
		state := incoming
		for _, instruction := range block.Instructions {
			if analysis.omittedRangeInstrsIR[instruction] {
				continue
			}
			analysis.stateBeforeIR[instruction] = cloneFlowStateIR(state)
			analysis.collectInstructionProofsIR(instruction, state, sizes)
			if err := validateMapPointerProofsIR(instruction, state, packagePath); err != nil {
				if function.Source != nil && function.Source.Fset != nil {
					return nil, sourceError(function.Source.Fset, instruction.Position, err.Error())
				}
				return nil, err
			}
			state = transferInstructionIR(state, instruction, sizes, packagePath, summaries, parameterSliceProofs, interfaceParamTypes, analysis)
		}
	}
	return analysis, nil
}

func initialFlowStateIR(function *FunctionIR, packagePath string, sizes types.Sizes, sliceProofs map[*ValueIR]dynamicSliceProofIR, kernelProofs map[*ValueIR]kernelPointerProof, interfaceParamTypes map[*ValueIR]types.Type, globals *globalLayout) flowStateIR {
	state := flowStateIR{
		function: function, ranges: make(map[ValueID]integerRange), orders: make(map[valueOrderIR]bool),
		nonZero: make(map[ValueID]bool), pointers: make(map[ValueID]pointerFactIR),
		nonNil: make(map[ValueID]bool), memory: make(map[memoryLocationIR]integerRange),
		nonZeroMemory: make(map[memoryLocationIR]bool), invalidMemory: make(map[ValueID]bool),
	}
	if function == nil {
		return state
	}
	if globals != nil {
		for _, value := range function.Values {
			if value == nil || value.Kind != ValGlobal || value.Global == nil {
				continue
			}
			location, ok := globals.Locations[value.Global]
			if ok && location.Size >= 0 {
				extent := max(location.Size, int64(1))
				state.pointers[value.ID] = pointerFactIR{kind: pointerGlobalData, global: value.Global, allocationExtent: extent,
					offset: exactRange(new(big.Int)), extent: location.Size, alignment: location.Alignment}
				state.nonNil[value.ID] = true
				continue
			}
			// Persistent maps and channels are globals too, although their
			// descriptors are intentionally absent from ordinary data sections.
			// SSA reads them through the address of the package variable, so
			// record the bounded storage fact for that descriptor load here.
			globalType := types.Unalias(value.Global.Type)
			globalPointer, pointerType := globalType.Underlying().(*types.Pointer)
			if !pointerType || !isMapDescriptorIR(value.Global, packagePath) && !isChannelType(globalPointer.Elem()) {
				continue
			}
			size := sizes.Sizeof(globalPointer.Elem())
			if size <= 0 {
				continue
			}
			state.pointers[value.ID] = pointerFactIR{kind: pointerGlobalData, global: value.Global, allocationExtent: size,
				offset: exactRange(new(big.Int)), extent: size, alignment: max(1, int(sizes.Alignof(globalPointer.Elem())))}
			state.nonNil[value.ID] = true
		}
	}
	for _, id := range function.Params {
		parameter := function.Value(id)
		if parameter == nil {
			continue
		}
		if proof, ok := kernelProofs[parameter]; ok {
			state.pointers[id] = pointerFactIR{kind: pointerKernel, origin: id, kernel: proof.projection, trusted: proof.trusted}
			if proof.nonNil {
				state.nonNil[id] = true
			}
			continue
		}
		paramType := parameter.Type
		if specialized := interfaceParamTypes[parameter]; specialized != nil {
			paramType = specialized
			if isKernelSocketPointerType(specialized, packagePath) {
				state.nonNil[id] = true
			}
		}
		if pointer, ok := types.Unalias(paramType).Underlying().(*types.Pointer); ok && isMemoryType(pointer.Elem()) {
			size := sizes.Sizeof(pointer.Elem())
			if size > 0 && size <= maxScratchpadValueSize {
				state.pointers[id] = pointerFactIR{kind: pointerStack, allocation: id, externalStack: true,
					allocationExtent: size, offset: exactRange(new(big.Int)), extent: size, alignment: int(sizes.Alignof(pointer.Elem()))}
				state.nonNil[id] = true
			}
		}
		if proof, ok := sliceProofs[parameter]; ok {
			stride := sizes.Sizeof(proof.element)
			if stride > 0 && proof.capacityUpper > 0 && proof.capacityUpper <= maxScratchpadValueSize/stride {
				size := proof.capacityUpper * stride
				state.pointers[id] = pointerFactIR{kind: pointerStack, allocation: id, externalStack: true,
					allocationExtent: size, offset: exactRange(new(big.Int)), extent: size, alignment: int(sizes.Alignof(proof.element))}
				state.nonNil[id] = true
			}
		}
	}
	for _, id := range function.FreeVars {
		freevar := function.Value(id)
		if freevar == nil {
			continue
		}
		pointer, ok := types.Unalias(freevar.Type).Underlying().(*types.Pointer)
		if !ok || !isMemoryType(pointer.Elem()) {
			continue
		}
		size := sizes.Sizeof(pointer.Elem())
		if size > 0 && size <= maxScratchpadValueSize {
			state.pointers[id] = pointerFactIR{kind: pointerStack, allocation: id, externalStack: true,
				allocationExtent: size, offset: exactRange(new(big.Int)), extent: size, alignment: int(sizes.Alignof(pointer.Elem()))}
			state.nonNil[id] = true
		}
	}
	_ = packagePath
	return state
}

func incomingFlowStateIR(block, entry *BlockIR, initial flowStateIR, outputs map[*BlockIR]flowStateIR, widen bool, phiRanges map[*InstructionIR]integerRange) (flowStateIR, bool) {
	if block == nil {
		return flowStateIR{}, false
	}
	states := make([]flowStateIR, 0, len(block.Predecessors)+1)
	edgeStates := make(map[*BlockIR]flowStateIR, len(block.Predecessors))
	if block == entry {
		states = append(states, initial)
	}
	for _, predecessor := range block.Predecessors {
		output, ok := outputs[predecessor]
		if !ok || !flowEdgeFeasibleIR(predecessor, block, output) {
			continue
		}
		edge := flowStateForEdgeIR(predecessor, block, output)
		edgeStates[predecessor] = edge
		states = append(states, edge)
	}
	if len(states) == 0 {
		return flowStateIR{}, false
	}
	joined := cloneFlowStateIR(states[0])
	for _, state := range states[1:] {
		joined = joinFlowStatesIR(joined, state, widen)
	}
	populatePhiFactsIR(block, joined, edgeStates, widen, phiRanges)
	return joined, true
}

func flowEdgeFeasibleIR(from, to *BlockIR, state flowStateIR) bool {
	if from == nil || to == nil || len(from.Instructions) == 0 {
		return true
	}
	branch := from.Instructions[len(from.Instructions)-1]
	if branch == nil || branch.Operation != IROpIf || len(branch.Args) != 1 || len(branch.Targets) != 2 {
		return true
	}
	if known, ok := constantFlowBoolIR(from.Function, branch.Args[0]); ok {
		return to == branch.Targets[0] == known
	}
	conditionValue := from.Function.Value(branch.Args[0])
	if conditionValue == nil {
		return true
	}
	condition := rangeOfValueIR(from.Function, branch.Args[0], state)
	if isBool(conditionValue.Type) && condition.min != nil && condition.max != nil && condition.min.Cmp(condition.max) == 0 {
		return (condition.min.Sign() != 0) == (to == branch.Targets[0])
	}
	return true
}

func constantFlowBoolIR(function *FunctionIR, id ValueID) (bool, bool) {
	if function == nil {
		return false, false
	}
	return constantFlowBoolValueIR(function.Value(id), make(map[ValueID]bool))
}

func constantFlowBoolValueIR(value *ValueIR, seen map[ValueID]bool) (bool, bool) {
	if value == nil || seen[value.ID] {
		return false, false
	}
	if value.IsConst() {
		if value.Const == nil || value.Const.Kind() != constant.Bool {
			return false, false
		}
		return constant.BoolVal(value.Const), true
	}
	if value.Def == nil || value.Function == nil {
		return false, false
	}
	seen[value.ID] = true
	defer delete(seen, value.ID)
	switch value.Def.Operation {
	case IROpUnOp:
		if value.Def.Token != token.NOT || len(value.Def.Args) != 1 {
			return false, false
		}
		result, known := constantFlowBoolValueIR(value.Function.Value(value.Def.Args[0]), seen)
		return !result, known
	case IROpBinOp:
		if len(value.Def.Args) != 2 {
			return false, false
		}
		left := value.Function.Value(value.Def.Args[0])
		right := value.Function.Value(value.Def.Args[1])
		if value.Def.Token == token.LAND || value.Def.Token == token.LOR {
			lv, lok := constantFlowBoolValueIR(left, seen)
			if !lok {
				return false, false
			}
			if value.Def.Token == token.LAND && !lv {
				return false, true
			}
			if value.Def.Token == token.LOR && lv {
				return true, true
			}
			rv, rok := constantFlowBoolValueIR(right, seen)
			return rv, rok
		}
		l, lok := irConstantRange(left)
		r, rok := irConstantRange(right)
		if !lok || !rok {
			return false, false
		}
		comparison := l.min.Cmp(r.min)
		switch value.Def.Token {
		case token.EQL:
			return comparison == 0, true
		case token.NEQ:
			return comparison != 0, true
		case token.LSS:
			return comparison < 0, true
		case token.LEQ:
			return comparison <= 0, true
		case token.GTR:
			return comparison > 0, true
		case token.GEQ:
			return comparison >= 0, true
		}
	}
	return false, false
}

func flowStateForEdgeIR(predecessor, successor *BlockIR, state flowStateIR) flowStateIR {
	state = cloneFlowStateIR(state)
	if predecessor == nil || successor == nil || len(predecessor.Instructions) == 0 {
		return state
	}
	branch := predecessor.Instructions[len(predecessor.Instructions)-1]
	if branch == nil || branch.Operation != IROpIf || len(branch.Args) != 1 || len(branch.Targets) != 2 {
		return state
	}
	refineConditionIR(&state, branch.Args[0], successor == branch.Targets[0])
	recordComparisonOrderIR(&state, predecessor.Function, branch.Args[0], successor == branch.Targets[0])
	return state
}

func populatePhiFactsIR(block *BlockIR, state flowStateIR, edgeStates map[*BlockIR]flowStateIR, widen bool, previous map[*InstructionIR]integerRange) {
	for _, instruction := range block.Instructions {
		if instruction == nil || instruction.Operation != IROpPhi {
			break
		}
		value := block.Function.Value(instruction.ID)
		if value == nil {
			continue
		}
		var joined integerRange
		have := false
		for _, edge := range instruction.PhiEdges {
			edgeState, ok := edgeStates[edge.Pred]
			if !ok {
				continue
			}
			rangeOnEdge := rangeOfValueIR(block.Function, edge.Value, edgeState)
			if !have {
				joined, have = rangeOnEdge, true
			} else {
				joined = joinRange(joined, rangeOnEdge, value.Type, false)
			}
		}
		if have && (isInteger(value.Type) || isBool(value.Type)) {
			if old, ok := previous[instruction]; ok {
				joined = joinRange(old, joined, value.Type, widen)
			}
			setRangeIR(state, value, joined)
			previous[instruction] = copyRange(joined)
		}
		var pointer pointerFactIR
		pointerSet, pointerCompatible, allNonNil := false, true, true
		nonNilEdges := 0
		for _, edge := range instruction.PhiEdges {
			edgeState, ok := edgeStates[edge.Pred]
			if !ok {
				continue
			}
			edgeValue := block.Function.Value(edge.Value)
			if edgeValue == nil {
				pointerCompatible, allNonNil = false, false
				continue
			}
			if edgeValue.IsNil() {
				// Preserve the non-nil alternative's provenance through a
				// pointer-or-nil Phi. A later != nil branch can then prove the
				// pointer usable; the Phi itself remains nullable.
				allNonNil = false
				continue
			}
			fact, ok := edgeState.pointers[edge.Value]
			if !ok {
				pointerCompatible = false
				continue
			}
			nonNilEdges++
			if !pointerSet {
				pointer, pointerSet = fact, true
			} else if merged, ok := joinPointerFactsIR(pointer, fact, widen); ok {
				pointer = merged
			} else {
				pointerCompatible = false
			}
			if !edgeState.nonNil[edge.Value] {
				allNonNil = false
			}
		}
		if pointerSet && pointerCompatible && (!widen || nonNilEdges == 1) {
			pointer.origin = value.ID
			state.pointers[value.ID] = pointer
			if allNonNil {
				state.nonNil[value.ID] = true
			} else {
				delete(state.nonNil, value.ID)
			}
		} else {
			delete(state.pointers, value.ID)
			delete(state.nonNil, value.ID)
		}
	}
}

func transferBlockIR(block *BlockIR, state flowStateIR, sizes types.Sizes, packagePath string, summaries map[*FunctionIR]EffectSummary, sliceProofs map[*ValueIR]dynamicSliceProofIR, interfaceTypes map[*ValueIR]types.Type, analysis *functionAnalysis) flowStateIR {
	state = cloneFlowStateIR(state)
	for _, instruction := range block.Instructions {
		if analysis != nil && analysis.omittedRangeInstrsIR[instruction] {
			continue
		}
		state = transferInstructionIR(state, instruction, sizes, packagePath, summaries, sliceProofs, interfaceTypes, analysis)
	}
	return state
}

func transferInstructionIR(state flowStateIR, instruction *InstructionIR, sizes types.Sizes, packagePath string, summaries map[*FunctionIR]EffectSummary, sliceProofs map[*ValueIR]dynamicSliceProofIR, interfaceTypes map[*ValueIR]types.Type, analysis *functionAnalysis) flowStateIR {
	if instruction == nil || state.function == nil {
		return state
	}
	function := state.function
	value := function.Value(instruction.ID)
	switch instruction.Operation {
	case IROpAlloc:
		if pointer, ok := types.Unalias(instruction.Type).Underlying().(*types.Pointer); ok {
			element := types.Unalias(pointer.Elem())
			size, alignment := sizes.Sizeof(element), int(sizes.Alignof(element))
			if size >= 0 && size <= maxScratchpadValueSize && alignment > 0 {
				state.pointers[instruction.ID] = pointerFactIR{kind: pointerStack, allocation: instruction.ID,
					allocationExtent: size, offset: exactRange(new(big.Int)), extent: size, alignment: alignment}
			}
		}
		delete(state.invalidMemory, instruction.ID)
		for location := range state.memory {
			if location.allocation == instruction.ID {
				delete(state.memory, location)
				delete(state.nonZeroMemory, location)
			}
		}
	case IROpBinOp:
		if value != nil && len(instruction.Args) == 2 {
			setRangeIR(state, value, binaryRangeIR(instruction, state))
		}
	case IROpUnOp:
		if value != nil && len(instruction.Args) == 1 {
			switch instruction.Token {
			case token.NOT:
				operand := rangeOfValueIR(function, instruction.Args[0], state)
				if isZeroRange(operand) {
					setRangeIR(state, value, exactRange(big.NewInt(1)))
				} else if operand.min != nil && operand.max != nil && operand.min.Cmp(big.NewInt(1)) == 0 && operand.max.Cmp(operand.min) == 0 {
					setRangeIR(state, value, exactRange(new(big.Int)))
				}
			case token.MUL:
				if analysis != nil {
					if cv, ok := rodataStructPtrScalarFieldForValueIR(function, value, analysis.globals); ok && cv != nil {
						if cv.Kind() == constant.Int {
							if iv, ok := constant.Int64Val(cv); ok {
								setRangeIR(state, value, exactRange(big.NewInt(iv)))
								break
							}
						} else if cv.Kind() == constant.Bool {
							if constant.BoolVal(cv) {
								setRangeIR(state, value, exactRange(big.NewInt(1)))
							} else {
								setRangeIR(state, value, exactRange(new(big.Int)))
							}
							break
						}
					}
					if rodataSliceElementFieldNonZeroIR(function, value, analysis.globals, sizes) {
						state.nonZero[value.ID] = true
					}
				}
				if pointer, ok := state.pointers[instruction.Args[0]]; ok && pointer.kind == pointerStack && pointer.offset.min != nil && pointer.offset.max != nil && pointer.offset.min.Cmp(pointer.offset.max) == 0 {
					location := memoryLocationIR{allocation: pointer.allocation, origin: pointer.origin, offset: pointer.offset.min.Int64(), size: sizes.Sizeof(instruction.Type), typ: instruction.Type}
					if stored, ok := state.memory[location]; ok {
						setRangeIR(state, value, stored)
					} else if pointer.allocation != NoValue && !state.invalidMemory[pointer.allocation] {
						overlaps := false
						for old := range state.memory {
							if sameMemoryRegionIR(old, location) && rangesOverlap(old.offset, old.size, location.offset, location.size) {
								overlaps = true
								break
							}
						}
						if !overlaps {
							setRangeIR(state, value, exactRange(new(big.Int)))
						}
					}
					if state.nonZeroMemory[location] {
						state.nonZero[value.ID] = true
					}
				}
			}
		}
	case IROpField:
		if value != nil && analysis != nil && rodataSliceElementFieldNonZeroIR(function, value, analysis.globals, sizes) {
			state.nonZero[value.ID] = true
		}
	case IROpConvert, IROpChangeType, IROpMultiConvert:
		if value != nil && len(instruction.Args) == 1 {
			setRangeIR(state, value, convertRange(rangeOfValueIR(function, instruction.Args[0], state), instruction.Type))
			if source := function.Value(instruction.Args[0]); source != nil && (preservesMemoryRepresentation(source.Type, instruction.Type) || isUnsafePointerConversionIR(source.Type, instruction.Type)) {
				if pointer, ok := state.pointers[source.ID]; ok {
					state.pointers[value.ID] = pointer
					if state.nonNil[source.ID] {
						state.nonNil[value.ID] = true
					}
				}
			}
		}
	case IROpFieldAddr:
		if value != nil && len(instruction.Args) == 1 {
			baseID := instruction.Args[0]
			if pointer, ok := state.pointers[baseID]; ok && pointer.kind == pointerKernel && pointer.kernel != nil {
				state.pointers[value.ID] = pointer
				if state.nonNil[baseID] || pointer.origin != NoValue && state.nonNil[pointer.origin] {
					state.nonNil[value.ID] = true
				}
			}
			if pointer, ok := state.pointers[baseID]; ok && isAddressablePointerKind(pointer.kind) {
				if base := function.Value(baseID); base != nil {
					if p, ok := types.Unalias(base.Type).Underlying().(*types.Pointer); ok {
						if structure, ok := types.Unalias(p.Elem()).Underlying().(*types.Struct); ok && instruction.FieldIdx >= 0 && instruction.FieldIdx < structure.NumFields() {
							offsets := sizes.Offsetsof(structFields(structure))
							field := structure.Field(instruction.FieldIdx)
							pointer.offset = addExactOffset(pointer.offset, offsets[instruction.FieldIdx])
							pointer.extent, pointer.alignment = sizes.Sizeof(field.Type()), gcd(pointer.alignment, int(sizes.Alignof(field.Type())))
							state.pointers[value.ID] = pointer
							if state.nonNil[baseID] || (pointer.origin != NoValue && state.nonNil[pointer.origin]) {
								state.nonNil[value.ID] = true
							}
						}
					}
				}
			}
		}
	case IROpIndexAddr:
		if value != nil && len(instruction.Args) == 2 {
			base, index := function.Value(instruction.Args[0]), function.Value(instruction.Args[1])
			if base != nil {
				if global := resourceGlobalFromValueIR(function, base.ID, make(map[ValueID]bool)); global != nil &&
					(global.NativeMapKind == ebpf.Array || global.NativeMapKind == ebpf.PerCPUArray) {
					if pointerType, ok := types.Unalias(instruction.Type).Underlying().(*types.Pointer); ok {
						size := sizes.Sizeof(pointerType.Elem())
						if size > 0 {
							state.pointers[value.ID] = pointerFactIR{kind: pointerMapValue, mapGlobal: global, origin: value.ID,
								allocationExtent: size, offset: exactRange(new(big.Int)), extent: size, alignment: max(1, int(sizes.Alignof(pointerType.Elem())))}
							state.nonNil[value.ID] = true
						}
					}
				}
			}
			if base != nil && index != nil {
				pointer, known := state.pointers[base.ID]
				if !known && analysis != nil {
					if global, info, isROSlice := rodataSliceGlobalForValueIR(function, base, analysis.globals); isROSlice {
						pointer = pointerFactIR{
							kind:             pointerMapValue,
							mapGlobal:        global,
							origin:           value.ID,
							allocationExtent: info.Length * info.Stride,
							offset:           exactRange(new(big.Int)),
							extent:           info.Length * info.Stride,
							alignment:        max(1, info.Align),
						}
						state.nonNil[value.ID] = true
						known = true
					}
				}
				if !known && analysis != nil {
					pointer, known = localStackPointerFactIR(base, instruction, analysis, make(map[ValueID]bool))
					if known {
						state.pointers[base.ID] = pointer
					}
				}
				if known && isAddressablePointerKind(pointer.kind) {
					var element types.Type
					switch typ := types.Unalias(base.Type).Underlying().(type) {
					case *types.Pointer:
						if array, ok := types.Unalias(typ.Elem()).Underlying().(*types.Array); ok {
							element = array.Elem()
						}
					case *types.Slice:
						element = typ.Elem()
					}
					if element != nil {
						stride := sizes.Sizeof(element)
						indexRange := rangeOfValueIR(function, index.ID, state)
						outOfAlloc := indexRange.min == nil || indexRange.max == nil || indexRange.min.Sign() < 0 ||
							(pointer.allocationExtent > 0 && stride > 0 && indexRange.max.Cmp(big.NewInt(pointer.allocationExtent/stride)) >= 0)
						if outOfAlloc {
							if indRange, ok := rangeIndexInductionRangeIR(function, instruction, base.ID, index.ID, analysis, state); ok {
								indexRange = indRange
							} else if rtRange, ok := runtimeCheckedSliceIndexRangeIR(function, base.ID, index.ID, analysis); ok {
								indexRange = rtRange
							}
						}
						pointer.offset = addExactRanges(pointer.offset, multiplyRange(indexRange, stride))
						pointer.extent, pointer.alignment = stride, gcd(pointer.alignment, gcd(int(stride), int(sizes.Alignof(element))))
						state.pointers[value.ID] = pointer
						if state.nonNil[base.ID] || (pointer.origin != NoValue && state.nonNil[pointer.origin]) {
							state.nonNil[value.ID] = true
						}
					}
				}
			}
		}
	case IROpLookup:
		if value != nil && len(instruction.Args) >= 1 {
			base := function.Value(instruction.Args[0])
			if base != nil {
				if global := resourceGlobalFromValueIR(function, base.ID, make(map[ValueID]bool)); isMapPointerValueGlobal(global, packagePath) {
					if pointerType, ok := types.Unalias(instruction.Type).Underlying().(*types.Pointer); ok {
						size := sizes.Sizeof(pointerType.Elem())
						if size > 0 && !instruction.CommaOk {
							state.pointers[value.ID] = pointerFactIR{kind: pointerMapValue, mapGlobal: global, origin: value.ID,
								allocationExtent: size, offset: exactRange(new(big.Int)), extent: size, alignment: max(1, int(sizes.Alignof(pointerType.Elem())))}
						}
					}
				}
			}
		}
	case IROpExtract:
		if value != nil && instruction.FieldIdx == 0 && len(instruction.Args) == 1 {
			lookup := function.Value(instruction.Args[0])
			if lookup != nil && lookup.Def != nil && lookup.Def.Operation == IROpLookup && len(lookup.Def.Args) >= 1 {
				base := function.Value(lookup.Def.Args[0])
				if base != nil {
					if global := resourceGlobalFromValueIR(function, base.ID, make(map[ValueID]bool)); isMapPointerValueGlobal(global, packagePath) {
						if pointerType, ok := types.Unalias(instruction.Type).Underlying().(*types.Pointer); ok {
							size := sizes.Sizeof(pointerType.Elem())
							if size > 0 {
								state.pointers[value.ID] = pointerFactIR{kind: pointerMapValue, mapGlobal: global, origin: value.ID,
									allocationExtent: size, offset: exactRange(new(big.Int)), extent: size, alignment: max(1, int(sizes.Alignof(pointerType.Elem())))}
							}
						}
					}
				}
			} else {
				tuple := function.Value(instruction.Args[0])
				if tuple != nil && tuple.Def != nil && tuple.Def.Operation == IROpNext && len(tuple.Def.Args) == 1 {
					iterator := function.Value(tuple.Def.Args[0])
					if iterator != nil && iterator.Def != nil && iterator.Def.Operation == IROpRange && len(iterator.Def.Args) == 1 {
						sequence := function.Value(iterator.Def.Args[0])
						if length, ok := staticSequenceLengthIR(function, sequence, "len"); ok {
							if length > 0 {
								setRangeIR(state, value, integerRange{min: new(big.Int), max: big.NewInt(length - 1)})
							}
						} else if analysis != nil {
							if proof, ok := sliceProofForValueIR(sequence, analysis.parameterSliceProofsIR, analysis); ok &&
								proof.length.min != nil && proof.length.max != nil && proof.length.min.Sign() >= 0 && proof.length.max.Sign() > 0 {
								maxIndex := new(big.Int).Sub(new(big.Int).Set(proof.length.max), big.NewInt(1))
								setRangeIR(state, value, integerRange{min: new(big.Int), max: maxIndex})
							}
						}
					}
				}
			}
		}
	case IROpSlice:
		if value != nil {
			if layout, ok := staticSliceLayoutOfIR(function, value, make(map[ValueID]bool)); ok {
				if pointer, ok := state.pointers[layout.backing]; ok && pointer.kind == pointerStack {
					stride := sizes.Sizeof(layout.element)
					pointer.offset = addExactOffset(pointer.offset, layout.offset*stride)
					pointer.extent = max(int64(0), pointer.allocationExtent-pointer.offset.max.Int64())
					pointer.alignment = gcd(pointer.alignment, int(sizes.Alignof(layout.element)))
					state.pointers[value.ID] = pointer
				}
			} else if analysis != nil {
				proof, ok := analysis.dynamicSliceBoundsIR[instruction]
				if ok && proof.backing != NoValue && proof.element != nil && proof.startOffset.min != nil &&
					proof.startOffset.max != nil && proof.capacity.max != nil && proof.capacity.max.Sign() >= 0 {
					backing := function.Value(proof.backing)
					pointer, known := state.pointers[proof.backing]
					if !known {
						pointer, known = localStackPointerFactIR(backing, instruction, analysis, make(map[ValueID]bool))
					}
					stride := sizes.Sizeof(proof.element)
					if known && pointer.kind == pointerStack && !pointer.invalidated && stride > 0 &&
						proof.capacity.max.IsInt64() && proof.capacity.max.Int64() <= math.MaxInt64/stride {
						offset := addExactRanges(pointer.offset, multiplyRange(proof.startOffset, stride))
						extent := proof.capacity.max.Int64() * stride
						if offset.min != nil && offset.max != nil && offset.min.Sign() >= 0 &&
							new(big.Int).Add(offset.max, big.NewInt(extent)).Cmp(big.NewInt(pointer.allocationExtent)) <= 0 {
							pointer.offset, pointer.extent = offset, extent
							pointer.alignment = gcd(pointer.alignment, int(sizes.Alignof(proof.element)))
							state.pointers[value.ID] = pointer
						}
					}
				}
			}
		}
	case IROpSliceToArrayPointer:
		if value != nil && len(instruction.Args) == 1 {
			if src := function.Value(instruction.Args[0]); src != nil {
				pointer, known := state.pointers[src.ID]
				if !known && analysis != nil {
					pointer, known = localStackPointerFactIR(src, instruction, analysis, make(map[ValueID]bool))
				}
				if known && isAddressablePointerKind(pointer.kind) {
					if ptrType, ok := types.Unalias(instruction.Type).Underlying().(*types.Pointer); ok {
						if arrType, ok := types.Unalias(ptrType.Elem()).Underlying().(*types.Array); ok {
							need := arrType.Len() * sizes.Sizeof(arrType.Elem())
							if need >= 0 && pointer.allocationExtent >= need {
								pointer.extent = need
							}
							state.pointers[value.ID] = pointer
							if arrType.Len() > 0 {
								state.nonNil[value.ID] = true
							}
						}
					}
				}
			}
		}
	case IROpMakeSlice:
		if value != nil && len(instruction.Args) == 2 {
			slice, ok := types.Unalias(instruction.Type).Underlying().(*types.Slice)
			capacityID := instruction.Args[1]
			if capacityID == NoValue {
				capacityID = instruction.Args[0]
			}
			capacity, known := constantInt64IR(function, capacityID)
			if !known && analysis != nil {
				capacity, known = analysis.makeSliceBoundsIR[instruction]
			}
			if !known {
				capacityRange := rangeOfValueIR(function, capacityID, state)
				if capacityRange.max != nil && capacityRange.max.Sign() >= 0 && capacityRange.max.IsInt64() {
					capacity, known = capacityRange.max.Int64(), true
				}
			}
			if ok && known && capacity >= 0 {
				stride := sizes.Sizeof(slice.Elem())
				if stride >= 0 && capacity <= maxScratchpadValueSize/max(int64(1), stride) {
					size := capacity * stride
					state.pointers[value.ID] = pointerFactIR{kind: pointerStack, allocation: value.ID, externalStack: true,
						allocationExtent: size, offset: exactRange(new(big.Int)), extent: size, alignment: int(sizes.Alignof(slice.Elem()))}
				}
			}
		}
	case IROpStore:
		if len(instruction.Args) == 2 {
			pointer, stored := state.pointers[instruction.Args[0]], function.Value(instruction.Args[1])
			if stored != nil && pointer.kind == pointerStack && pointer.offset.min != nil && pointer.offset.max != nil && pointer.offset.min.Cmp(pointer.offset.max) == 0 {
				location := memoryLocationIR{allocation: pointer.allocation, origin: pointer.origin, offset: pointer.offset.min.Int64(), size: sizes.Sizeof(stored.Type), typ: stored.Type}
				for old := range state.memory {
					if sameMemoryRegionIR(old, location) && rangesOverlap(old.offset, old.size, location.offset, location.size) {
						delete(state.memory, old)
						delete(state.nonZeroMemory, old)
					}
				}
				storedRange := rangeOfValueIR(function, stored.ID, state)
				state.memory[location] = storedRange
				if storedRange.min != nil && (storedRange.min.Sign() > 0 || storedRange.max.Sign() < 0) {
					state.nonZeroMemory[location] = true
				}
			}
		}
	case IROpMapUpdate:
		if len(instruction.Args) != 0 {
			if global := resourceGlobalFromValueIR(function, instruction.Args[0], make(map[ValueID]bool)); global != nil {
				for id, pointer := range state.pointers {
					if pointer.kind != pointerMapValue || pointer.mapGlobal != global {
						continue
					}
					pointer.invalidated = true
					state.pointers[id] = pointer
					delete(state.nonNil, id)
					if pointer.origin != NoValue {
						delete(state.nonNil, pointer.origin)
					}
				}
			}
		}
	case IROpCall:
		invalidateMapPointersForCallIR(&state, instruction.Call, packagePath, summaries)
		if value != nil && instruction.Call != nil {
			call := instruction.Call
			if call.Builtin == "append" && len(call.Args) != 0 {
				baseID := call.Args[0]
				if appended, fixed := staticAppendLayoutForLowerIR(function, instruction); fixed {
					if pointer, known := state.pointers[appended.base.backing]; known && pointer.kind == pointerStack {
						stride := sizes.Sizeof(appended.base.element)
						if stride > 0 && appended.result.offset <= math.MaxInt64/stride && appended.result.capacity <= math.MaxInt64/stride {
							pointer.offset = addExactOffset(pointer.offset, appended.result.offset*stride)
							pointer.extent = appended.result.capacity * stride
							pointer.alignment = gcd(pointer.alignment, int(sizes.Alignof(appended.base.element)))
							state.pointers[value.ID] = pointer
							invalidatePointerMemoryIR(&state, pointer)
						}
					}
				} else if _, proven := analysis.dynamicAppendBoundsIR[instruction]; proven {
					pointer, known := state.pointers[baseID]
					if !known && analysis != nil {
						if base := function.Value(baseID); base != nil {
							pointer, known = analysis.pointerAtIR(base, instruction)
						}
					}
					if known && pointer.kind == pointerStack && !pointer.invalidated {
						state.pointers[value.ID] = pointer
						invalidatePointerMemoryIR(&state, pointer)
					}
				}
			}
			if isUnsafeNoEscapeFunctionIR(call.StaticExt) && len(call.Args) == 1 {
				argID := call.Args[0]
				if ptr, ok := state.pointers[argID]; ok {
					state.pointers[value.ID] = ptr
				}
				if state.nonNil[argID] {
					state.nonNil[value.ID] = true
				}
			} else if isUnsafeSliceDataCallIR(call) && len(call.Args) == 1 {
				argID := call.Args[0]
				if ptr, ok := state.pointers[argID]; ok {
					state.pointers[value.ID] = ptr
				}
				if state.nonNil[argID] {
					state.nonNil[value.ID] = true
				}
			}
			if taskOwnershipKfuncIR(objectCalleeForCall(nil, function, instruction), packagePath) == taskAcquireKfunc {
				// Acquire returns an owned kernel task reference, but allocation can
				// fail. Preserve its trusted projection while keeping it nullable
				// until the source program's nil check refines this flow state.
				state.pointers[value.ID] = pointerFactIR{
					kind: pointerKernel, origin: value.ID, kernel: &taskProjection, trusted: true,
				}
				delete(state.nonNil, value.ID)
			}
			if pointer, ok := arenaAllocationPointerFactIR(function, instruction, packagePath, sizes); ok {
				state.pointers[value.ID] = pointer
				delete(state.nonNil, value.ID)
			}
			invalidateArenaPointerForCallIR(&state, call, packagePath)
			if builtin := call.Builtin; builtin == "len" || builtin == "cap" {
				if len(call.Args) == 1 {
					argument := function.Value(call.Args[0])
					packetLength := false
					if builtin == "len" && analysis != nil && argument != nil {
						if view, packet := analysis.packetViewForIR(argument.ID); packet {
							if view.end >= 0 {
								setRangeIR(state, value, exactRange(big.NewInt(view.end-view.start)))
							} else {
								setRangeIR(state, value, integerRange{min: new(big.Int), max: new(big.Int).SetUint64(math.MaxUint32)})
							}
							packetLength = true
						}
					}
					if !packetLength {
						if _, info, isROSlice := rodataSliceGlobalForValueIR(function, argument, analysis.globals); isROSlice {
							setRangeIR(state, value, exactRange(big.NewInt(info.Length)))
						} else if length, ok := staticSequenceLengthIR(function, argument, builtin); ok {
							setRangeIR(state, value, exactRange(big.NewInt(length)))
						} else if proof, ok := sliceProofForValueIR(argument, sliceProofs, analysis); ok {
							if builtin == "len" {
								setRangeIR(state, value, copyRange(proof.length))
							} else {
								setRangeIR(state, value, copyRange(proof.capacity))
							}
						} else if isStringType(argument.Type) && builtin == "len" {
							if bound, ok := boundedStringLengthIR(argument, analysis, make(map[*ValueIR]bool)); ok && bound >= 0 {
								setRangeIR(state, value, integerRange{min: new(big.Int), max: big.NewInt(bound)})
							} else {
								setRangeIR(state, value, integerRange{min: new(big.Int), max: fullRange(value.Type).max})
							}
						} else {
							// Go's len and cap results are non-negative even when the
							// source length is not statically bounded.
							setRangeIR(state, value, integerRange{min: new(big.Int), max: fullRange(value.Type).max})
						}
					}
				}
			} else if isByteIndexSearchCallIR(call) && len(call.Args) >= 1 {
				argument := function.Value(call.Args[0])
				if length, ok := staticSequenceLengthIR(function, argument, "len"); ok {
					setRangeIR(state, value, integerRange{min: big.NewInt(-1), max: big.NewInt(length - 1)})
				} else if proof, ok := sliceProofForValueIR(argument, sliceProofs, analysis); ok && proof.length.max != nil {
					setRangeIR(state, value, integerRange{min: big.NewInt(-1), max: new(big.Int).Sub(proof.length.max, big.NewInt(1))})
				}
			} else if isSequenceIndexCallIR(call) && len(call.Args) >= 2 {
				haystack := function.Value(call.Args[0])
				needle := function.Value(call.Args[1])
				var maxHay *big.Int
				if length, ok := staticSequenceLengthIR(function, haystack, "len"); ok {
					maxHay = big.NewInt(length)
				} else if proof, ok := sliceProofForValueIR(haystack, sliceProofs, analysis); ok && proof.length.max != nil {
					maxHay = new(big.Int).Set(proof.length.max)
				}
				if maxHay != nil {
					minNeedle := new(big.Int)
					if nlen, ok := staticSequenceLengthIR(function, needle, "len"); ok {
						minNeedle = big.NewInt(nlen)
					} else if nproof, ok := sliceProofForValueIR(needle, sliceProofs, analysis); ok && nproof.length.min != nil && nproof.length.min.Sign() >= 0 {
						minNeedle = new(big.Int).Set(nproof.length.min)
					}
					maxIdx := new(big.Int).Sub(maxHay, minNeedle)
					if maxIdx.Cmp(big.NewInt(-1)) < 0 {
						maxIdx = big.NewInt(-1)
					}
					setRangeIR(state, value, integerRange{min: big.NewInt(-1), max: maxIdx})
				}
			} else if operation, ok := kernelOperationForExternal(call.StaticExt, packagePath); ok {
				state.pointers[value.ID] = pointerFactIR{kind: pointerKernel, origin: value.ID, kernel: operation.result, trusted: operation.trusted}
				state.nonNil[value.ID] = true
			} else if call.StaticExt != nil {
				operation, mapOperation := resolveMapCallOperationIR(function, call, packagePath)
				if mapOperation && (operation.op == mapOpSockRedirectSKB || operation.op == mapOpSockRedirectMsg) {
					setRangeIR(state, value, integerRange{min: new(big.Int), max: big.NewInt(1)})
				} else if mapOperation &&
					(operation.op == mapOpLookup || operation.op == mapOpTaskStorageLookup || operation.op == mapOpTaskStorageLoadOrStore) && len(call.Args) != 0 {
					if pointerType, ok := types.Unalias(instruction.Type).Underlying().(*types.Pointer); ok {
						size := sizes.Sizeof(pointerType.Elem())
						if size > 0 {
							state.pointers[value.ID] = pointerFactIR{
								kind:      pointerMapValue,
								mapGlobal: resourceGlobalFromValueIR(function, call.Args[0], make(map[ValueID]bool)),
								origin:    value.ID, allocationExtent: size, offset: exactRange(new(big.Int)),
								extent: size, alignment: max(1, int(sizes.Alignof(pointerType.Elem()))),
							}
						}
					}
				}
			}
		}
	case IROpIf:
		// Branch facts are applied to successor states.
	}
	if value != nil && (isInteger(value.Type) || isBool(value.Type)) {
		if _, known := state.ranges[value.ID]; !known && !value.IsConst() {
			setRangeIR(state, value, fullRange(value.Type))
		}
	}
	return state
}

func invalidatePointerMemoryIR(state *flowStateIR, pointer pointerFactIR) {
	if state == nil || pointer.kind != pointerStack {
		return
	}
	if pointer.allocation != NoValue {
		state.invalidMemory[pointer.allocation] = true
	}
	for location := range state.memory {
		if pointer.allocation != NoValue && location.allocation == pointer.allocation ||
			pointer.allocation == NoValue && pointer.origin != NoValue && location.origin == pointer.origin {
			delete(state.memory, location)
			delete(state.nonZeroMemory, location)
		}
	}
}

func validateMapPointerProofsIR(instruction *InstructionIR, state flowStateIR, packagePath string) error {
	if instruction == nil || state.function == nil {
		return nil
	}
	function := state.function
	if instruction.Operation == IROpUnOp && instruction.Token == token.MUL && len(instruction.Args) == 1 {
		id := instruction.Args[0]
		if pointer, ok := state.pointers[id]; ok && pointer.kind == pointerMapValue &&
			(pointer.invalidated || !state.nonNil[id] && (pointer.origin == NoValue || !state.nonNil[pointer.origin])) {
			return FormatError("map lookup result is not checked against nil")
		}
	}
	base := NoValue
	switch instruction.Operation {
	case IROpLookup, IROpMapUpdate, IROpIndexAddr:
		base = firstIRArg(instruction)
	case IROpCall:
		if instruction.Call != nil && len(instruction.Call.Args) != 0 {
			if _, ok := resolveMapCallOperationIR(function, instruction.Call, packagePath); ok {
				base = instruction.Call.Args[0]
			}
		}
	}
	if base == NoValue {
		return nil
	}
	baseValue := function.Value(base)
	if baseValue == nil {
		return nil
	}
	outer := resourceGlobalFromValueIR(function, base, make(map[ValueID]bool))
	if outer == nil {
		return nil
	}
	outerType, ok := mapResourceTypeForGlobal(outer, packagePath)
	if !ok || outerType.kind != ebpf.ArrayOfMaps && outerType.kind != ebpf.HashOfMaps {
		return nil
	}
	baseType, ok := mapResourceType(baseValue.Type, packagePath)
	if ok && (baseType.kind == ebpf.ArrayOfMaps || baseType.kind == ebpf.HashOfMaps) {
		return nil
	}
	if pointer, ok := state.pointers[base]; ok && pointer.origin != NoValue && state.nonNil[pointer.origin] {
		return nil
	}
	if state.nonNil[base] {
		return nil
	}
	return FormatError("map-of-maps inner operation requires a non-nil handle")
}

func resolveMapCallOperationIR(function *FunctionIR, call *CallCommonIR, packagePath string) (mapOperationContract, bool) {
	if call == nil {
		return mapOperationContract{}, false
	}
	external := call.ExternalFunction()
	if external == nil || external.Signature == nil {
		return mapOperationContract{}, false
	}
	if external.Signature.Recv() != nil {
		return resolveMapOperationIR(external, packagePath)
	}
	if function == nil || len(call.Args) == 0 {
		return mapOperationContract{}, false
	}
	receiver := function.Value(call.Args[0])
	if receiver == nil {
		return mapOperationContract{}, false
	}
	signature := types.NewSignatureType(
		types.NewVar(token.NoPos, nil, "receiver", receiver.Type), nil, nil,
		external.Signature.Params(), external.Signature.Results(), external.Signature.Variadic(),
	)
	resolved := *external
	resolved.Signature = signature
	return resolveMapOperationIR(&resolved, packagePath)
}

func mapWritesReachableIR(function *FunctionIR, packagePath string, seen map[*FunctionIR]bool) map[*GlobalIR]bool {
	writes := make(map[*GlobalIR]bool)
	if function == nil || seen[function] {
		return writes
	}
	seen[function] = true
	for _, block := range function.Blocks {
		if block == nil {
			continue
		}
		for _, instruction := range block.Instructions {
			if instruction == nil {
				continue
			}
			if instruction.Operation == IROpMapUpdate && len(instruction.Args) != 0 {
				if global := resourceGlobalFromValueIR(function, instruction.Args[0], make(map[ValueID]bool)); global != nil {
					writes[global] = true
				}
				continue
			}
			if instruction.Operation != IROpCall || instruction.Call == nil {
				continue
			}
			call := instruction.Call
			if call.Builtin == "delete" && len(call.Args) != 0 {
				if global := resourceGlobalFromValueIR(function, call.Args[0], make(map[ValueID]bool)); global != nil {
					writes[global] = true
				}
			}
			if operation, ok := resolveMapCallOperationIR(function, call, packagePath); ok && operation.writesMap && len(call.Args) != 0 {
				if global := resourceGlobalFromValueIR(function, call.Args[0], make(map[ValueID]bool)); global != nil {
					writes[global] = true
				}
			}
			for global := range mapWritesReachableIR(call.StaticCallee, packagePath, seen) {
				writes[global] = true
			}
		}
	}
	return writes
}

func invalidateMapPointersForCallIR(state *flowStateIR, call *CallCommonIR, packagePath string, summaries map[*FunctionIR]EffectSummary) {
	if state == nil || state.function == nil || call == nil {
		return
	}
	invalidate := func(global *GlobalIR) {
		if global == nil {
			return
		}
		for id, pointer := range state.pointers {
			if pointer.kind != pointerMapValue || pointer.mapGlobal != global {
				continue
			}
			pointer.invalidated = true
			state.pointers[id] = pointer
			delete(state.nonNil, id)
			if pointer.origin != NoValue {
				delete(state.nonNil, pointer.origin)
			}
		}
	}
	if call.Builtin == "delete" && len(call.Args) != 0 {
		invalidate(resourceGlobalFromValueIR(state.function, call.Args[0], make(map[ValueID]bool)))
	}
	if operation, ok := resolveMapCallOperationIR(state.function, call, packagePath); ok && operation.writesMap && len(call.Args) != 0 {
		invalidate(resourceGlobalFromValueIR(state.function, call.Args[0], make(map[ValueID]bool)))
	}
	var effects EffectSummary
	if call.StaticCallee != nil {
		if summaries != nil {
			effects = summaries[call.StaticCallee]
		}
		if effects.WriteRegions == nil && call.StaticCallee.Effects.WriteRegions != nil {
			effects = call.StaticCallee.Effects
		}
		for global := range mapWritesReachableIR(call.StaticCallee, packagePath, make(map[*FunctionIR]bool)) {
			invalidate(global)
		}
	}
	for region := range effects.WriteRegions {
		if region.Kind != RegionGlobal && region.Kind != RegionMapValue {
			continue
		}
		global := region.GlobalIR
		if global == nil {
			global = region.Global
		}
		invalidate(global)
	}
	for access := range effects.WriteAccesses {
		if access.Region.Kind != RegionGlobal && access.Region.Kind != RegionMapValue {
			continue
		}
		global := access.Region.GlobalIR
		if global == nil {
			global = access.Region.Global
		}
		invalidate(global)
	}
}

func (analysis *functionAnalysis) collectInstructionProofsIR(instruction *InstructionIR, state flowStateIR, sizes types.Sizes) {
	if instruction == nil || analysis == nil || analysis.irFunction == nil {
		return
	}
	function := analysis.irFunction
	if instruction.Operation == IROpCall && instruction.Call != nil && instruction.ID != NoValue {
		value := function.Value(instruction.ID)
		if value != nil && isByteSliceType(value.Type) && isCommMethodCallIR(instruction.Call, analysis.packagePath) && len(instruction.Call.Args) != 0 {
			zero := exactRange(new(big.Int))
			capacity := exactRange(big.NewInt(16))
			analysis.dynamicSliceBoundsIR[instruction] = dynamicSliceProofIR{
				backing: instruction.Call.Args[0], element: types.Typ[types.Byte],
				low: zero, length: integerRange{min: new(big.Int), max: big.NewInt(16)},
				capacity: capacity, capacityUpper: 16, startOffset: zero, backingEnd: capacity,
			}
		}
	}
	if instruction.Operation == IROpIndexAddr || instruction.Operation == IROpIndex {
		if len(instruction.Args) == 2 {
			if base := function.Value(instruction.Args[0]); base != nil {
				// The first flow pass can visit an index before its dynamic slice
				// descriptor has been installed. Reconstruct it here from the
				// saved state so the dominating len guard can refine the proof.
				if proof, proven := dynamicSliceProofForValueIR(base, analysis); proven {
					if observed := observedSliceLengthAtIR(function, base.ID, instruction); observed != nil {
						if before, exists := analysis.stateBeforeIR[instruction]; exists && dominatingSliceLengthIsNonZeroIR(function, base.ID, instruction, before) {
							observedRange := intersectRange(rangeOfValueIR(function, observed.ID, before), proof.length)
							if observedRange.min != nil && observedRange.max != nil && observedRange.max.Cmp(big.NewInt(1)) >= 0 && observedRange.min.Cmp(big.NewInt(1)) < 0 {
								observedRange.min = big.NewInt(1)
							}
							if observedRange.min != nil && observedRange.max != nil && observedRange.min.Cmp(observedRange.max) <= 0 {
								setRangeIR(before, observed, observedRange)
								analysis.stateBeforeIR[instruction] = before
								state = before
							}
						}
					}
					refreshSliceIndexProofsIR(base, proof, analysis)
				}
			}
			index := function.Value(instruction.Args[1])
			if index != nil {
				valueRange := rangeOfValueIR(function, index.ID, state)
				proven := analysis.indexProofsIR[instruction] || analysis.indexValueProofsIR[instruction] ||
					proveIndexIR(function, instruction.Args[0], index.ID, valueRange, sizes, analysis)
				if !proven && instruction.Block != nil && indexLessThanLenAtIR(function, index.ID, instruction.Args[0], instruction.Block) {
					if c, isConst := constantInt64IR(function, index.ID); isConst && c >= 0 {
						valueRange = exactRange(big.NewInt(c))
						proven = true
					} else if valueRange.min != nil && valueRange.min.Sign() >= 0 {
						proven = true
					}
				}
				if !proven {
					if rangeIndex, ok := rangeIndexInductionRangeIR(function, instruction, instruction.Args[0], index.ID, analysis, state); ok {
						valueRange = rangeIndex
						setRangeIR(state, index, rangeIndex)
						analysis.stateBeforeIR[instruction] = cloneFlowStateIR(state)
						proven = true
					} else if rtlRange, ok := rightToLeftArrayCursorRangeIR(function, instruction, instruction.Args[0], index.ID, state); ok {
						valueRange = rtlRange
						proven = true
					} else if constArrRange, ok := constantArrayElementIndexRangeIR(function, instruction, instruction.Args[0], index.ID, analysis, state); ok {
						valueRange = constArrRange
						proven = true
					} else if rtRange, ok := runtimeCheckedSliceIndexRangeIR(function, instruction.Args[0], index.ID, analysis); ok {
						valueRange = rtRange
						proven = true
					}
				}
				if instruction.Operation == IROpIndexAddr {
					analysis.indexRangesIR[instruction] = copyRange(valueRange)
				}
				if proven {
					if instruction.Operation == IROpIndexAddr {
						analysis.indexProofsIR[instruction] = true
					} else {
						analysis.indexValueProofsIR[instruction] = true
					}
				}
			}
		}
	}
	if instruction.Operation == IROpCall && instruction.Call != nil && instruction.Call.Builtin == "append" {
		if proof, ok := dynamicAppendProofForCallIR(function, instruction, analysis); ok {
			analysis.dynamicAppendBoundsIR[instruction] = proof
		}
	}
	if instruction.Operation == IROpSlice {
		if value := function.Value(instruction.ID); value != nil {
			if proof, ok := dynamicSliceProofIRAt(value, state, analysis, sizes); ok {
				analysis.dynamicSliceBoundsIR[instruction] = proof
			} else if proof, ok := ensureDynamicSliceBoundsIR(instruction, analysis); ok {
				analysis.dynamicSliceBoundsIR[instruction] = proof
			}
		}
	}
	if instruction.Operation == IROpUnOp && instruction.Token == token.MUL && len(instruction.Args) == 1 {
		proven := proveDereferenceIR(function, instruction.Args[0], state, sizes, instruction.Type)
		analysis.safeDereferencesIR[instruction] = proven
		if proven {
			operand := function.Value(instruction.Args[0])
			if operand != nil && operand.Def != nil && operand.Def.Operation == IROpFieldAddr {
				if access, planned := analysis.kernelFieldsIR[operand.Def]; planned {
					// Semantic validation visits the scalar load, while the
					// projection plan belongs to its FieldAddr. Mirror the plan
					// only after the dereference proof succeeds so nullable and
					// fabricated kernel pointers still fail closed.
					analysis.kernelFieldsIR[instruction] = access
				}
			}
		}
	}
	if instruction.Operation == IROpMakeSlice && len(instruction.Args) == 2 {
		if value := function.Value(instruction.ID); value != nil {
			if sliceType, ok := types.Unalias(value.Type).Underlying().(*types.Slice); ok && isScratchpadSliceElementType(sliceType.Elem()) {
				capID := instruction.Args[1]
				if capID == NoValue {
					capID = instruction.Args[0]
				}
				capacityRange := rangeOfValueIR(function, capID, state)
				stride := sizes.Sizeof(sliceType.Elem())
				if stride <= 0 {
					if isStringType(sliceType.Elem()) {
						stride = 16
					} else if isByteSliceType(sliceType.Elem()) {
						stride = 24
					}
				}
				if stride >= 0 {
					elemStride := max(int64(1), stride)
					if bound, ok := makeSliceCapacityBoundIR(function, capID, analysis, state, make(map[ValueID]bool)); ok && bound >= 0 {
						if bound <= maxScratchpadValueSize/elemStride && (capacityRange.min == nil || capacityRange.min.Sign() >= 0) {
							analysis.makeSliceBoundsIR[instruction] = bound
						}
					} else if capacityRange.min != nil && capacityRange.max != nil && capacityRange.min.Sign() >= 0 && capacityRange.max.IsInt64() {
						maxCap := maxStackBytes / elemStride
						if _, isConstCap := constantInt64IR(function, capID); isConstCap {
							maxCap = maxScratchpadValueSize / elemStride
						} else if _, isAffineCap := affineUpperBoundIR(function, capID, make(map[ValueID]bool)); isAffineCap {
							maxCap = maxScratchpadValueSize / elemStride
						}
						if capacityRange.max.Int64() <= maxCap {
							analysis.makeSliceBoundsIR[instruction] = capacityRange.max.Int64()
						}
					} else if function.PkgPath != "" && function.PkgPath != analysis.packagePath &&
						(capacityRange.min == nil || capacityRange.min.Sign() >= 0) {
						// Capped dynamic scratchpad allocation (1024 B) for hydrated stdlib
						// helpers (bytes.Repeat, slices.Grow, sha3.SumSHAKE*, etc.) while
						// keeping root CompileFile DynamicSliceMakeRejected intact.
						capped := int64(1024) / elemStride
						if capped > 0 {
							analysis.makeSliceBoundsIR[instruction] = capped
						}
					}
				}
			}
		}
	}
	if instruction.Operation == IROpFieldAddr && len(instruction.Args) == 1 {
		base := function.Value(instruction.Args[0])
		pointer, known := state.pointers[instruction.Args[0]]
		if known && base != nil && pointer.kind == pointerKernel {
			access, err := planKernelFieldAccessIR(instruction, pointer.kernel, analysis.packagePath)
			if err == nil {
				analysis.kernelFieldsIR[instruction] = access
			}
		}
	}
}

func dominatingSliceLengthIsNonZeroIR(function *FunctionIR, slice ValueID, at *InstructionIR, state flowStateIR) bool {
	if function == nil || slice == NoValue || at == nil {
		return false
	}
	for _, candidate := range function.Values {
		if candidate == nil || candidate.Def == nil || candidate.Def.Operation != IROpCall || candidate.Def.Call == nil ||
			candidate.Def.Call.Builtin != "len" || len(candidate.Def.Call.Args) != 1 || candidate.Def.Call.Args[0] != slice ||
			!instructionDominatedByIR(candidate.Def, at) {
			continue
		}
		if state.nonZero[candidate.ID] {
			return true
		}
		valueRange := rangeOfValueIR(function, candidate.ID, state)
		if valueRange.min != nil && (valueRange.min.Sign() > 0 || valueRange.max != nil && valueRange.max.Sign() < 0) {
			return true
		}
	}
	return false
}

func dynamicAppendProofForCallIR(function *FunctionIR, call *InstructionIR, analysis *functionAnalysis) (dynamicAppendProofIR, bool) {
	if function == nil || call == nil || call.Operation != IROpCall || call.Call == nil ||
		call.Call.Builtin != "append" || len(call.Call.Args) < 2 || analysis == nil {
		return dynamicAppendProofIR{}, false
	}
	if _, fixed := staticAppendLayoutForLowerIR(function, call); fixed {
		return dynamicAppendProofIR{}, false
	}
	baseValue := function.Value(call.Call.Args[0])
	base, ok := dynamicSliceProofForValueIR(baseValue, analysis)
	if !ok && baseValue != nil && baseValue.IsNil() {
		// Zero-cap idiomatic cloning: append([]T(nil), s...) / bytes.Clone / slices.Clone.
		if sliceType, isSlice := types.Unalias(baseValue.Type).Underlying().(*types.Slice); isSlice && isScratchpadSliceElementType(sliceType.Elem()) {
			zero := exactRange(new(big.Int))
			base = dynamicSliceProofIR{
				backing: call.ID, element: sliceType.Elem(),
				low: copyRange(zero), length: copyRange(zero), capacity: copyRange(zero),
				capacityUpper: 0, startOffset: copyRange(zero), backingEnd: copyRange(zero),
			}
			ok = true
		}
	}
	if !ok || !isScratchpadSliceElementType(base.element) || base.length.min == nil || base.length.max == nil ||
		base.capacity.min == nil || base.capacity.max == nil || base.capacityUpper < 0 {
		return dynamicAppendProofIR{}, false
	}
	appendSize := int64(len(call.Call.Args) - 1)
	proof := dynamicAppendProofIR{base: base}
	if len(call.Call.Args) == 2 {
		value := function.Value(call.Call.Args[1])
		if value == nil {
			return dynamicAppendProofIR{}, false
		}
		if isByteType(base.element) && isStringType(value.Type) {
			if value.IsConst() && value.Const != nil && value.Const.Kind() == constant.String {
				s := constant.StringVal(value.Const)
				if len(s) == 0 {
					return dynamicAppendProofIR{}, false
				}
				proof.fromString = true
				proof.stringVal = s
				appendSize = int64(len(s))
			} else if bound, bounded := boundedStringLengthIR(value, analysis, make(map[*ValueIR]bool)); bounded && bound > 0 {
				proof.fromString = true
				appendSize = bound
			}
		} else if sourceType, isSlice := types.Unalias(value.Type).Underlying().(*types.Slice); isSlice {
			if !types.Identical(types.Unalias(sourceType.Elem()), types.Unalias(base.element)) {
				return dynamicAppendProofIR{}, false
			}
			if source, static := staticSliceLayoutOfIR(function, value, make(map[ValueID]bool)); static && isScratchpadSliceElementType(source.element) && source.backing != base.backing {
				proof.source = source
				proof.fromSlice = true
				appendSize = source.length
			} else if srcProof, srcOK := dynamicSliceProofForValueIR(value, analysis); srcOK && srcProof.capacityUpper > 0 {
				// Support in-place shrinking slices.Delete: append(s[:i], s[j:]...)
				// where both share the same backing and i + (len(s)-j) <= cap(s), as well
				// as zero-cap cloning append([]T(nil), s...) / append(s[:0:0], s...).
				if srcProof.backing == base.backing && base.capacityUpper > 0 {
					proof.fromSlice = true
					appendSize = srcProof.capacityUpper
				} else if base.capacityUpper == 0 {
					proof.fromSlice = true
					appendSize = srcProof.capacityUpper
				} else {
					return dynamicAppendProofIR{}, false
				}
			} else {
				return dynamicAppendProofIR{}, false
			}
		}
	}
	if !proof.fromSlice && !proof.fromString {
		for _, id := range call.Call.Args[1:] {
			value := function.Value(id)
			if value == nil {
				return dynamicAppendProofIR{}, false
			}
			if _, isSlice := types.Unalias(value.Type).Underlying().(*types.Slice); isSlice ||
				!isScratchpadSliceElementType(value.Type) || !types.AssignableTo(value.Type, base.element) {
				return dynamicAppendProofIR{}, false
			}
		}
	}
	if appendSize <= 0 {
		return dynamicAppendProofIR{}, false
	}
	resultLength := addExactRanges(base.length, exactRange(big.NewInt(appendSize)))
	if resultLength.min == nil || resultLength.max == nil || base.length.min.Sign() < 0 || base.capacity.min.Sign() < 0 {
		return dynamicAppendProofIR{}, false
	}
	// Zero-cap idiomatic cloning (append([]T(nil), s...) / append(s[:0:0], s...)):
	// allocate a fresh scratchpad backing sized to appendSize (up to 1024 B).
	if base.capacityUpper == 0 {
		stride := int64(1)
		if analysis.sizes != nil {
			if s := analysis.sizes.Sizeof(base.element); s > 0 {
				stride = s
			}
		}
		if appendSize > maxScratchpadValueSize/stride {
			return dynamicAppendProofIR{}, false
		}
		result := base
		result.backing = call.ID
		result.length = integerRange{min: new(big.Int), max: big.NewInt(appendSize)}
		result.capacity = exactRange(big.NewInt(appendSize))
		result.capacityUpper = appendSize
		result.backingEnd = exactRange(big.NewInt(appendSize))
		proof.appendSize = appendSize
		proof.result = result
		return proof, true
	}
	if resultLength.max.Cmp(base.capacity.min) > 0 || !resultLength.max.IsInt64() || resultLength.max.Int64() > base.capacityUpper {
		// Allow runtime-checked bounded append when the base slice has fixed
		// backing capacity > 0, does not statically always overflow, and is not
		// a make([]T, n) with len == cap.
		if base.backing == NoValue || base.capacityUpper <= 0 || base.capacityUpper > 256 ||
			base.capacity.max == nil || resultLength.min.Cmp(base.capacity.max) > 0 {
			return dynamicAppendProofIR{}, false
		}
		if baseValue != nil && baseValue.Def != nil && baseValue.Def.Operation == IROpMakeSlice &&
			len(baseValue.Def.Args) >= 2 && baseValue.Def.Args[0] == baseValue.Def.Args[1] {
			return dynamicAppendProofIR{}, false
		}
		proof.needsCapCheck = true
		clampedMax := big.NewInt(base.capacityUpper)
		if resultLength.max.Cmp(clampedMax) < 0 {
			clampedMax = new(big.Int).Set(resultLength.max)
		}
		if base.capacity.max.Cmp(clampedMax) < 0 {
			clampedMax = new(big.Int).Set(base.capacity.max)
		}
		resultLength = integerRange{min: new(big.Int).Set(resultLength.min), max: clampedMax}
	}
	result := base
	result.length = resultLength
	proof.appendSize = appendSize
	proof.result = result
	return proof, true
}

func sliceProofForValueIR(value *ValueIR, proofs map[*ValueIR]dynamicSliceProofIR, analysis *functionAnalysis) (dynamicSliceProofIR, bool) {
	if value == nil {
		return dynamicSliceProofIR{}, false
	}
	if proof, ok := proofs[value]; ok {
		return proof, true
	}
	if analysis != nil {
		return dynamicSliceProofForValueIR(value, analysis)
	}
	return dynamicSliceProofIR{}, false
}

func dynamicSliceProofIRAt(value *ValueIR, state flowStateIR, analysis *functionAnalysis, sizes types.Sizes) (dynamicSliceProofIR, bool) {
	if value == nil || value.Function == nil || value.Def == nil || value.Def.Operation != IROpSlice || len(value.Def.Args) < 4 {
		return dynamicSliceProofIR{}, false
	}
	baseValue := value.Function.Value(value.Def.Args[0])
	base, ok := sliceProofForValueIR(baseValue, analysis.parameterSliceProofsIR, analysis)
	if !ok && baseValue != nil && sliceFeedsStringConversionIR(value) {
		if ptr, isPtr := types.Unalias(baseValue.Type).Underlying().(*types.Pointer); isPtr {
			if arr, isArr := types.Unalias(ptr.Elem()).Underlying().(*types.Array); isArr && arr.Len() > 0 {
				n := big.NewInt(arr.Len())
				base = dynamicSliceProofIR{
					backing:       baseValue.ID,
					element:       arr.Elem(),
					low:           exactRange(new(big.Int)),
					length:        exactRange(n),
					capacity:      exactRange(n),
					capacityUpper: arr.Len(),
					startOffset:   exactRange(new(big.Int)),
					backingEnd:    exactRange(n),
				}
				ok = true
			}
		}
	}
	if !ok || base.length.min == nil || base.capacity.min == nil {
		return dynamicSliceProofIR{}, false
	}
	low, high, maximum := exactRange(new(big.Int)), copyRange(base.length), copyRange(base.capacity)
	if value.Def.Args[1] != NoValue {
		low = rangeOfValueIR(value.Function, value.Def.Args[1], state)
	}
	if value.Def.Args[2] != NoValue {
		high = rangeOfValueIR(value.Function, value.Def.Args[2], state)
	}
	if value.Def.Args[3] != NoValue {
		maximum = rangeOfValueIR(value.Function, value.Def.Args[3], state)
	}
	if low.min == nil || low.max == nil || high.min == nil || high.max == nil || maximum.min == nil || maximum.max == nil || low.min.Sign() < 0 || high.max.Cmp(base.length.min) > 0 || maximum.max.Cmp(base.capacity.min) > 0 || high.min.Cmp(low.max) < 0 || maximum.min.Cmp(high.max) < 0 {
		// Runtime-checked subslicing on proven fixed-backing slices: keep
		// statically out-of-bounds constants and local-stack dynamic low offsets
		// rejected while allowing packet/parameter slices and string-conversion
		// slices to lower with runtime bounds checks.
		if base.backing == NoValue || base.capacityUpper <= 0 {
			return dynamicSliceProofIR{}, false
		}
		if baseValue != nil && baseValue.Def != nil && baseValue.Def.Operation == IROpMakeSlice {
			return dynamicSliceProofIR{}, false
		}
		lowConst, hasLowConst := int64(0), value.Def.Args[1] == NoValue
		if !hasLowConst {
			lowConst, hasLowConst = constantInt64IR(value.Function, value.Def.Args[1])
		}
		if hasLowConst && (lowConst < 0 || lowConst > base.capacityUpper) {
			return dynamicSliceProofIR{}, false
		}
		highConst, hasHighConst := int64(0), false
		if value.Def.Args[2] != NoValue {
			highConst, hasHighConst = constantInt64IR(value.Function, value.Def.Args[2])
			if hasHighConst && (highConst < 0 || highConst > base.capacityUpper) {
				return dynamicSliceProofIR{}, false
			}
			if hasLowConst && hasHighConst && lowConst > highConst {
				return dynamicSliceProofIR{}, false
			}
		}
		if !hasLowConst && !sliceFeedsStringConversionIR(value) {
			// Preserve DynamicResliceLowOffsetRejected on direct local fixed-array slicing
			// (e.g. arr[low:8]) while allowing reslicing of slice values (s[i:]).
			if baseValue != nil {
				if _, isPtr := types.Unalias(baseValue.Type).Underlying().(*types.Pointer); isPtr {
					return dynamicSliceProofIR{}, false
				}
			}
		}
		capMax := big.NewInt(base.capacityUpper)
		remMax := base.capacityUpper
		if hasLowConst {
			low = exactRange(big.NewInt(lowConst))
			remMax = base.capacityUpper - lowConst
		} else {
			low = integerRange{min: new(big.Int), max: new(big.Int).Set(capMax)}
		}
		if hasHighConst {
			high = exactRange(big.NewInt(highConst))
			if highConst < remMax {
				remMax = highConst
			}
		} else {
			high = integerRange{min: new(big.Int), max: new(big.Int).Set(capMax)}
		}
		remBig := big.NewInt(remMax)
		element := base.element
		if element == nil {
			slice, ok := types.Unalias(value.Type).Underlying().(*types.Slice)
			if !ok {
				return dynamicSliceProofIR{}, false
			}
			element = slice.Elem()
		}
		if sizes.Sizeof(element) <= 0 {
			return dynamicSliceProofIR{}, false
		}
		start := addExactRanges(base.startOffset, low)
		return dynamicSliceProofIR{
			backing:       base.backing,
			element:       element,
			low:           low,
			length:        integerRange{min: new(big.Int), max: new(big.Int).Set(remBig)},
			capacity:      integerRange{min: new(big.Int), max: new(big.Int).Set(remBig)},
			capacityUpper: remMax,
			startOffset:   start,
			backingEnd:    copyRange(base.backingEnd),
		}, true
	}
	element := base.element
	if element == nil {
		slice, ok := types.Unalias(value.Type).Underlying().(*types.Slice)
		if !ok {
			return dynamicSliceProofIR{}, false
		}
		element = slice.Elem()
	}
	stride := sizes.Sizeof(element)
	if stride <= 0 {
		return dynamicSliceProofIR{}, false
	}
	length := integerRange{min: new(big.Int).Sub(high.min, low.max), max: new(big.Int).Sub(high.max, low.min)}
	capacity := integerRange{min: new(big.Int).Sub(maximum.min, low.max), max: new(big.Int).Sub(maximum.max, low.min)}
	if length.min.Sign() < 0 || capacity.min.Sign() < 0 || !capacity.max.IsInt64() || capacity.max.Int64() > base.capacityUpper {
		return dynamicSliceProofIR{}, false
	}
	start := addExactRanges(base.startOffset, low)
	return dynamicSliceProofIR{backing: base.backing, element: element, low: low, length: length, capacity: capacity, capacityUpper: base.capacityUpper, startOffset: start, backingEnd: copyRange(base.backingEnd)}, true
}

func proveDereferenceIR(function *FunctionIR, id ValueID, state flowStateIR, sizes types.Sizes, typ types.Type) bool {
	pointer, ok := state.pointers[id]
	if !ok {
		return false
	}
	switch pointer.kind {
	case pointerStack:
		if pointer.allocation == NoValue && !pointer.externalStack || pointer.offset.min == nil || pointer.offset.max == nil || pointer.offset.min.Sign() < 0 || pointer.extent <= 0 || pointer.allocationExtent <= 0 {
			return false
		}
		return new(big.Int).Add(pointer.offset.max, big.NewInt(pointer.extent)).Cmp(big.NewInt(pointer.allocationExtent)) <= 0
	case pointerMapValue:
		return !pointer.invalidated && (state.nonNil[id] || pointer.origin != NoValue && state.nonNil[pointer.origin])
	case pointerKernel:
		return pointer.kernel != nil && (state.nonNil[id] || pointer.origin != NoValue && state.nonNil[pointer.origin])
	case pointerOwnedObject:
		return (state.nonNil[id] || pointer.origin != NoValue && state.nonNil[pointer.origin]) && pointer.offset.min != nil && pointer.offset.max != nil && pointer.offset.min.Sign() >= 0 && pointer.extent > 0 && new(big.Int).Add(pointer.offset.max, big.NewInt(pointer.extent)).Cmp(big.NewInt(pointer.allocationExtent)) <= 0
	case pointerArena:
		return !pointer.invalidated && (state.nonNil[id] || pointer.origin != NoValue && state.nonNil[pointer.origin]) && pointer.offset.min != nil && pointer.offset.max != nil && pointer.offset.min.Sign() >= 0 && pointer.extent > 0 && new(big.Int).Add(pointer.offset.max, big.NewInt(pointer.extent)).Cmp(big.NewInt(pointer.allocationExtent)) <= 0
	case pointerGlobalData:
		if pointer.global != nil && sizes != nil && typ != nil && sizes.Sizeof(typ) == 0 {
			return true
		}
		return pointer.global != nil && pointer.offset.min != nil && pointer.offset.max != nil && pointer.offset.min.Sign() >= 0 && pointer.extent > 0 && new(big.Int).Add(pointer.offset.max, big.NewInt(pointer.extent)).Cmp(big.NewInt(pointer.allocationExtent)) <= 0
	}
	_ = function
	return false
}

func arenaAllocationPointerFactIR(function *FunctionIR, instruction *InstructionIR, packagePath string, sizes types.Sizes) (pointerFactIR, bool) {
	if function == nil || instruction == nil || instruction.Operation != IROpCall || instruction.Call == nil ||
		!isArenaResourceMethod(instruction.Call, packagePath) || len(instruction.Call.Args) == 0 {
		return pointerFactIR{}, false
	}
	method := arenaCallMethodName(instruction.Call)
	if method != "Alloc" && method != "AllocPages" {
		return pointerFactIR{}, false
	}
	receiver := function.Value(instruction.Call.Args[0])
	global := arenaGlobalFromValue(function, instruction.Call.Args[0])
	if receiver == nil || global == nil {
		return pointerFactIR{}, false
	}
	kind, ok := mapResourceType(global.Type, packagePath)
	if !ok || kind.kind != ebpf.Arena {
		return pointerFactIR{}, false
	}
	pointer, ok := types.Unalias(instruction.Type).Underlying().(*types.Pointer)
	if !ok || sizes == nil {
		return pointerFactIR{}, false
	}
	element := pointer.Elem()
	size := sizes.Sizeof(element)
	if size <= 0 {
		return pointerFactIR{}, false
	}
	pages := int64(1)
	if method == "AllocPages" {
		if len(instruction.Call.Args) != 2 {
			return pointerFactIR{}, false
		}
		pagesValue, constant := constantInt64IR(function, instruction.Call.Args[1])
		if !constant || pagesValue <= 0 || pagesValue > int64(^uint64(0)>>1)/4096 {
			return pointerFactIR{}, false
		}
		pages = pagesValue
	}
	pageExtent := pages * 4096
	if size > pageExtent {
		return pointerFactIR{}, false
	}
	return pointerFactIR{
		kind: pointerArena, origin: instruction.ID, allocationExtent: pageExtent,
		offset: exactRange(new(big.Int)), extent: size, alignment: max(1, int(sizes.Alignof(element))),
	}, true
}

func invalidateArenaPointerForCallIR(state *flowStateIR, call *CallCommonIR, packagePath string) {
	if state == nil || state.function == nil || call == nil || len(call.Args) < 2 ||
		!isArenaResourceMethod(call, packagePath) || arenaCallMethodName(call) != "Free" {
		return
	}
	value := state.function.Value(call.Args[1])
	if value == nil {
		return
	}
	pointer, ok := state.pointers[value.ID]
	if !ok || pointer.kind != pointerArena {
		return
	}
	origin := pointer.origin
	for id, candidate := range state.pointers {
		if candidate.kind == pointerArena && (id == value.ID || origin != NoValue && candidate.origin == origin) {
			candidate.invalidated = true
			state.pointers[id] = candidate
			delete(state.nonNil, id)
			if candidate.origin != NoValue {
				delete(state.nonNil, candidate.origin)
			}
		}
	}
}

func rangeOfValueIR(function *FunctionIR, id ValueID, state flowStateIR) integerRange {
	if id == NoValue || function == nil {
		return integerRange{min: new(big.Int), max: new(big.Int)}
	}
	value := function.Value(id)
	if value == nil {
		return integerRange{}
	}
	if value.IsConst() && value.Const != nil && value.Const.Kind() == constant.Int {
		if integer, ok := new(big.Int).SetString(value.Const.ExactString(), 0); ok {
			return exactRange(integer)
		}
	}
	if known, ok := state.ranges[id]; ok {
		return copyRange(known)
	}
	return fullRange(value.Type)
}

func setRangeIR(state flowStateIR, value *ValueIR, valueRange integerRange) {
	if value == nil || valueRange.min == nil || valueRange.max == nil {
		return
	}
	valueRange = clampRange(valueRange, value.Type)
	if equalRange(valueRange, fullRange(value.Type)) {
		delete(state.ranges, value.ID)
		return
	}
	state.ranges[value.ID] = copyRange(valueRange)
}

func binaryRangeIR(instruction *InstructionIR, state flowStateIR) integerRange {
	if instruction == nil || instruction.Block == nil || instruction.Block.Function == nil || len(instruction.Args) != 2 {
		return integerRange{}
	}
	function := instruction.Block.Function
	if isComparison(instruction.Token) {
		return fullRange(instruction.Type)
	}
	left, right := rangeOfValueIR(function, instruction.Args[0], state), rangeOfValueIR(function, instruction.Args[1], state)
	switch instruction.Token {
	case token.ADD:
		return addRanges(left, right, instruction.Type)
	case token.SUB:
		return subtractRanges(left, right, instruction.Type)
	case token.MUL:
		return multiplyRanges(left, right, instruction.Type)
	case token.QUO:
		if left.min != nil && left.max != nil && left.min.Sign() >= 0 && right.min != nil && right.max != nil && right.min.Sign() > 0 {
			return integerRange{
				min: new(big.Int).Quo(new(big.Int).Set(left.min), right.max),
				max: new(big.Int).Quo(new(big.Int).Set(left.max), right.min),
			}
		}
	case token.AND:
		for _, operand := range instruction.Args {
			if value := function.Value(operand); value != nil && value.IsConst() && value.Const != nil && value.Const.Kind() == constant.Int {
				if maxValue, ok := new(big.Int).SetString(value.Const.ExactString(), 0); ok && maxValue.Sign() >= 0 {
					return integerRange{min: new(big.Int), max: minBig(maxValue, fullRange(instruction.Type).max)}
				}
			}
		}
	case token.SHR:
		if !isSigned(instruction.Type) && right.min != nil && right.min.Sign() >= 0 && right.min.IsInt64() {
			shift := uint(right.min.Int64())
			if shift == 1 && right.max != nil && right.max.Cmp(big.NewInt(1)) == 0 {
				if midRange, ok := unsignedMidpointRangeIR(function, instruction, state); ok {
					return midRange
				}
			}
			full := fullRange(instruction.Type)
			if full.max != nil && shift < 64 {
				upper := left.max
				if upper == nil || upper.Cmp(full.max) > 0 {
					upper = full.max
				}
				return integerRange{min: new(big.Int), max: new(big.Int).Rsh(new(big.Int).Set(upper), shift)}
			}
		}
	}
	return fullRange(instruction.Type)
}

func unsignedMidpointRangeIR(fn *FunctionIR, shr *InstructionIR, state flowStateIR) (integerRange, bool) {
	if fn == nil || shr == nil || shr.Block == nil || len(shr.Args) != 2 {
		return integerRange{}, false
	}
	lhs := fn.Value(shr.Args[0])
	for lhs != nil && lhs.Def != nil && lhs.Def.Operation == IROpConvert && len(lhs.Def.Args) == 1 && isInteger(lhs.Type) {
		lhs = fn.Value(lhs.Def.Args[0])
	}
	if lhs == nil || lhs.Def == nil || lhs.Def.Operation != IROpBinOp || lhs.Def.Token != token.ADD || len(lhs.Def.Args) != 2 {
		return integerRange{}, false
	}
	aID, bID := lhs.Def.Args[0], lhs.Def.Args[1]
	aRange, bRange := rangeOfValueIR(fn, aID, state), rangeOfValueIR(fn, bID, state)
	if aRange.min == nil || aRange.max == nil || bRange.min == nil || bRange.max == nil {
		return integerRange{}, false
	}
	if aRange.min.Sign() < 0 || bRange.min.Sign() < 0 {
		return integerRange{}, false
	}
	// Check if a < b is proven (either by range or a dominating `a < b` / `b > a` branch).
	// When 0 <= a < b <= N, uint(a+b)>>1 lies in [a.min, b.max-1].
	if aRange.max.Cmp(bRange.max) < 0 || strictLessDominatingIR(fn, aID, bID, shr.Block) {
		if bRange.max.Sign() > 0 {
			maxMid := new(big.Int).Sub(new(big.Int).Set(bRange.max), big.NewInt(1))
			if aRange.min.Cmp(maxMid) <= 0 {
				return integerRange{min: new(big.Int).Set(aRange.min), max: maxMid}, true
			}
		}
	}
	if bRange.max.Cmp(aRange.max) < 0 || strictLessDominatingIR(fn, bID, aID, shr.Block) {
		if aRange.max.Sign() > 0 {
			maxMid := new(big.Int).Sub(new(big.Int).Set(aRange.max), big.NewInt(1))
			if bRange.min.Cmp(maxMid) <= 0 {
				return integerRange{min: new(big.Int).Set(bRange.min), max: maxMid}, true
			}
		}
	}
	return integerRange{}, false
}

func strictLessDominatingIR(fn *FunctionIR, loID, hiID ValueID, atBlock *BlockIR) bool {
	if fn == nil || atBlock == nil || loID == NoValue || hiID == NoValue {
		return false
	}
	for cur := atBlock; cur != nil && cur.Idom != nil; cur = cur.Idom {
		dom := cur.Idom
		if len(dom.Instructions) == 0 || len(cur.Predecessors) != 1 || cur.Predecessors[0] != dom {
			continue
		}
		term := dom.Instructions[len(dom.Instructions)-1]
		if term == nil || term.Operation != IROpIf || len(term.Args) != 1 || len(term.Targets) != 2 {
			continue
		}
		cond := fn.Value(term.Args[0])
		if cond == nil || cond.Def == nil || cond.Def.Operation != IROpBinOp || len(cond.Def.Args) != 2 {
			continue
		}
		op := cond.Def.Token
		if cur == term.Targets[1] {
			op = inverseComparison(op)
		}
		x, y := cond.Def.Args[0], cond.Def.Args[1]
		if (op == token.LSS && x == loID && y == hiID) || (op == token.GTR && x == hiID && y == loID) {
			return true
		}
	}
	return false
}

func recordComparisonOrderIR(state *flowStateIR, function *FunctionIR, id ValueID, truth bool) {
	if state == nil || function == nil {
		return
	}
	value := function.Value(id)
	if value == nil || value.Def == nil || value.Def.Operation != IROpBinOp || len(value.Def.Args) != 2 || !isComparison(value.Def.Token) {
		return
	}
	x, y, op := value.Def.Args[0], value.Def.Args[1], value.Def.Token
	add := func(left, right ValueID) { state.orders[valueOrderIR{left, right}] = true }
	recordPlusOneLE := func(smaller, larger ValueID) {
		// Rule B4: strict inequality `smaller < larger` implies `smaller + 1 <= larger`.
		for _, cand := range function.Values {
			if cand == nil || cand.Def == nil || cand.Def.Operation != IROpBinOp || cand.Def.Token != token.ADD || len(cand.Def.Args) != 2 {
				continue
			}
			a, b := cand.Def.Args[0], cand.Def.Args[1]
			if a == smaller {
				if c, ok := constantInt64IR(function, b); ok && c == 1 {
					add(cand.ID, larger)
				}
			} else if b == smaller {
				if c, ok := constantInt64IR(function, a); ok && c == 1 {
					add(cand.ID, larger)
				}
			}
		}
		// If smaller is itself `base + 1`, then `base < larger` -> `base <= larger`.
		if sv := function.Value(smaller); sv != nil && sv.Def != nil && sv.Def.Operation == IROpBinOp && sv.Def.Token == token.ADD && len(sv.Def.Args) == 2 {
			if c, ok := constantInt64IR(function, sv.Def.Args[1]); ok && c == 1 {
				add(sv.Def.Args[0], larger)
			} else if c, ok := constantInt64IR(function, sv.Def.Args[0]); ok && c == 1 {
				add(sv.Def.Args[1], larger)
			}
		}
	}
	if op == token.EQL && truth {
		add(x, y)
		add(y, x)
		return
	}
	if !truth {
		op = inverseComparison(op)
	}
	switch op {
	case token.LSS:
		add(x, y)
		recordPlusOneLE(x, y)
	case token.LEQ:
		add(x, y)
	case token.GTR:
		add(y, x)
		recordPlusOneLE(y, x)
	case token.GEQ:
		add(y, x)
	case token.NEQ:
		// Rule B4: after loop exit `i <= len(s)` and `if i == len(s) { return }`,
		// on the fallthrough edge `i != len(s)`, refine `i + 1 <= len(s)`.
		if state.orders[valueOrderIR{x, y}] {
			recordPlusOneLE(x, y)
		}
		if state.orders[valueOrderIR{y, x}] {
			recordPlusOneLE(y, x)
		}
	}
}

func refineConditionIR(state *flowStateIR, id ValueID, truth bool) {
	if state == nil || state.function == nil || id == NoValue {
		return
	}
	function := state.function
	if known, ok := constantFlowBoolIR(function, id); ok {
		if known != truth {
			state.ranges = make(map[ValueID]integerRange)
			state.nonZero = make(map[ValueID]bool)
		}
		return
	}
	value := function.Value(id)
	if value == nil {
		return
	}
	if truth && value.Def != nil && value.Def.Operation == IROpExtract && value.Def.FieldIdx == 1 && len(value.Def.Args) == 1 {
		tuple := function.Value(value.Def.Args[0])
		if tuple != nil && tuple.Def != nil && tuple.Def.Operation == IROpLookup && tuple.Def.CommaOk {
			for _, candidate := range function.Values {
				if candidate == nil || candidate.Def == nil || candidate.Def.Operation != IROpExtract ||
					candidate.Def.FieldIdx != 0 || len(candidate.Def.Args) != 1 || candidate.Def.Args[0] != tuple.ID {
					continue
				}
				state.nonNil[candidate.ID] = true
				if pointer, ok := state.pointers[candidate.ID]; ok && pointer.origin != NoValue {
					state.nonNil[pointer.origin] = true
				}
			}
		}
	}
	if value.Def == nil {
		if isBool(value.Type) {
			if truth {
				setRangeIR(*state, value, exactRange(big.NewInt(1)))
			} else {
				setRangeIR(*state, value, exactRange(new(big.Int)))
			}
		}
		return
	}
	inst := value.Def
	if inst.Operation == IROpUnOp && inst.Token == token.NOT && len(inst.Args) == 1 {
		refineConditionIR(state, inst.Args[0], !truth)
		return
	}
	if inst.Operation != IROpBinOp || len(inst.Args) != 2 {
		return
	}
	if inst.Token == token.LAND || inst.Token == token.LOR {
		if inst.Token == token.LAND && truth {
			refineConditionIR(state, inst.Args[0], true)
			refineConditionIR(state, inst.Args[1], true)
			return
		}
		if inst.Token == token.LOR && !truth {
			refineConditionIR(state, inst.Args[0], false)
			refineConditionIR(state, inst.Args[1], false)
			return
		}
		left, right := cloneFlowStateIR(*state), cloneFlowStateIR(*state)
		if inst.Token == token.LAND {
			refineConditionIR(&left, inst.Args[0], false)
			refineConditionIR(&right, inst.Args[0], true)
			refineConditionIR(&right, inst.Args[1], false)
		} else {
			refineConditionIR(&left, inst.Args[0], true)
			refineConditionIR(&right, inst.Args[0], false)
			refineConditionIR(&right, inst.Args[1], true)
		}
		*state = joinFlowStatesIR(left, right, false)
		return
	}
	op := inst.Token
	if !truth {
		op = inverseComparison(op)
	}
	if !isComparison(op) {
		return
	}
	leftID, rightID := inst.Args[0], inst.Args[1]
	left, right := rangeOfValueIR(function, leftID, *state), rangeOfValueIR(function, rightID, *state)
	leftValue, rightValue := function.Value(leftID), function.Value(rightID)
	if leftValue == nil || rightValue == nil {
		return
	}
	if op == token.NEQ {
		if leftValue.IsNil() && isNilableIRType(rightValue.Type) {
			state.nonNil[rightID] = true
		}
		if rightValue.IsNil() && isNilableIRType(leftValue.Type) {
			state.nonNil[leftID] = true
		}
		markNonZero := func(val *ValueIR) {
			if val == nil {
				return
			}
			state.nonZero[val.ID] = true
			for cur := val; cur != nil && cur.Def != nil && cur.Def.Operation == IROpConvert && len(cur.Def.Args) == 1; {
				src := function.Value(cur.Def.Args[0])
				if src == nil || !isInteger(src.Type) || !isInteger(cur.Type) {
					break
				}
				srcSigned, dstSigned := isSigned(src.Type), isSigned(cur.Type)
				srcWidth, dstWidth := scalarWidth(src.Type), scalarWidth(cur.Type)
				if !((srcSigned == dstSigned && dstWidth >= srcWidth) || (!srcSigned && dstSigned && dstWidth > srcWidth)) {
					break
				}
				state.nonZero[src.ID] = true
				cur = src
			}
		}
		if isZeroRange(left) {
			markNonZero(rightValue)
		}
		if isZeroRange(right) {
			markNonZero(leftValue)
		}
	}
	_, leftConst := irConstantRange(leftValue)
	_, rightConst := irConstantRange(rightValue)
	if leftConst && !rightConst {
		op = reverseComparison(op)
		leftID, rightID, left, right = rightID, leftID, right, left
		leftConst, rightConst = rightConst, leftConst
	}
	propagateConvertRange := func(val *ValueIR, narrowed integerRange) {
		if val == nil || val.Def == nil || val.Def.Operation != IROpConvert || len(val.Def.Args) != 1 {
			return
		}
		src := function.Value(val.Def.Args[0])
		if src == nil || !isInteger(src.Type) || !isInteger(val.Type) {
			return
		}
		srcSigned, dstSigned := isSigned(src.Type), isSigned(val.Type)
		srcWidth, dstWidth := scalarWidth(src.Type), scalarWidth(val.Type)
		lossless := (srcSigned == dstSigned && dstWidth >= srcWidth) || (!srcSigned && dstSigned && dstWidth > srcWidth)
		if !lossless {
			return
		}
		cur := rangeOfValueIR(function, src.ID, *state)
		merged := intersectRange(cur, narrowed)
		if merged.min != nil && merged.max != nil && merged.min.Cmp(merged.max) <= 0 {
			setRangeIR(*state, src, merged)
		}
	}
	if rightConst && !leftConst {
		newRange, _ := refineIntervals(rangeOfValueIR(function, leftID, *state), right, op)
		lv := function.Value(leftID)
		setRangeIR(*state, lv, newRange)
		propagateConvertRange(lv, newRange)
		if newRange.min != nil && newRange.max != nil && (newRange.min.Sign() > 0 || newRange.max.Sign() < 0) {
			state.nonZero[leftID] = true
		}
	} else if !leftConst && !rightConst {
		newLeft, newRight := refineIntervals(left, right, op)
		lv, rv := function.Value(leftID), function.Value(rightID)
		setRangeIR(*state, lv, newLeft)
		setRangeIR(*state, rv, newRight)
		propagateConvertRange(lv, newLeft)
		propagateConvertRange(rv, newRight)
		if newLeft.min != nil && newLeft.max != nil && (newLeft.min.Sign() > 0 || newLeft.max.Sign() < 0) {
			state.nonZero[leftID] = true
		}
		if newRight.min != nil && newRight.max != nil && (newRight.min.Sign() > 0 || newRight.max.Sign() < 0) {
			state.nonZero[rightID] = true
		}
	}
}

func isNilableIRType(typ types.Type) bool {
	if typ == nil {
		return false
	}
	switch types.Unalias(typ).Underlying().(type) {
	case *types.Pointer, *types.Map, *types.Slice, *types.Chan, *types.Interface, *types.Signature:
		return true
	default:
		return false
	}
}

func irConstantRange(value *ValueIR) (integerRange, bool) {
	if value == nil || !value.IsConst() || value.Const == nil || value.Const.Kind() != constant.Int {
		return integerRange{}, false
	}
	integer, ok := new(big.Int).SetString(value.Const.ExactString(), 0)
	if !ok {
		return integerRange{}, false
	}
	return exactRange(integer), true
}

func joinPointerFactsIR(left, right pointerFactIR, widen bool) (pointerFactIR, bool) {
	if left.kind != right.kind || left.allocation != right.allocation || left.global != right.global || left.externalStack != right.externalStack || left.mapGlobal != right.mapGlobal || left.extent != right.extent || left.kernel != right.kernel || left.offset.min == nil || right.offset.min == nil {
		return pointerFactIR{}, false
	}
	left.offset = joinRange(left.offset, right.offset, types.Typ[types.Int64], widen)
	if left.origin != right.origin {
		left.origin = NoValue
	}
	left.invalidated = left.invalidated || right.invalidated
	left.alignment = gcd(left.alignment, right.alignment)
	left.trusted = left.trusted && right.trusted
	left.readOnly = left.readOnly || right.readOnly
	left.isScratch = left.isScratch || right.isScratch
	return left, true
}

func joinFlowStatesIR(left, right flowStateIR, widen bool) flowStateIR {
	joined := cloneFlowStateIR(left)
	for order := range joined.orders {
		if !right.orders[order] {
			delete(joined.orders, order)
		}
	}
	for id := range joined.nonZero {
		if !right.nonZero[id] {
			delete(joined.nonZero, id)
		}
	}
	for id := range left.ranges {
		leftRange := rangeOfValueIR(left.function, id, left)
		rightRange := rangeOfValueIR(right.function, id, right)
		setRangeIR(joined, left.function.Value(id), joinRange(leftRange, rightRange, left.function.Value(id).Type, widen))
	}
	for id := range right.ranges {
		if _, exists := left.ranges[id]; !exists {
			value := right.function.Value(id)
			if value != nil {
				setRangeIR(joined, value, joinRange(rangeOfValueIR(left.function, id, left), rangeOfValueIR(right.function, id, right), value.Type, widen))
			}
		}
	}
	for id, pointer := range joined.pointers {
		other, ok := right.pointers[id]
		if !ok {
			delete(joined.pointers, id)
			continue
		}
		if merged, ok := joinPointerFactsIR(pointer, other, widen); ok {
			joined.pointers[id] = merged
		} else {
			delete(joined.pointers, id)
		}
	}
	for id := range joined.nonNil {
		if !right.nonNil[id] {
			delete(joined.nonNil, id)
		}
	}
	for loc, leftMem := range joined.memory {
		rightMem, ok := right.memory[loc]
		if !ok {
			delete(joined.memory, loc)
			continue
		}
		joined.memory[loc] = joinRange(leftMem, rightMem, types.Typ[types.Int64], widen)
	}
	for loc := range joined.nonZeroMemory {
		if !right.nonZeroMemory[loc] {
			delete(joined.nonZeroMemory, loc)
		}
	}
	for id := range right.invalidMemory {
		joined.invalidMemory[id] = true
	}
	return joined
}

func widenFlowStateIR(old, cur flowStateIR) flowStateIR {
	widened := cloneFlowStateIR(old)
	for order := range widened.orders {
		if !cur.orders[order] {
			delete(widened.orders, order)
		}
	}
	for id := range widened.nonZero {
		if !cur.nonZero[id] {
			delete(widened.nonZero, id)
		}
	}
	for id := range old.ranges {
		val := old.function.Value(id)
		if val == nil {
			continue
		}
		oldRange := rangeOfValueIR(old.function, id, old)
		curRange := rangeOfValueIR(cur.function, id, cur)
		setRangeIR(widened, val, joinRange(oldRange, curRange, val.Type, true))
	}
	for id := range cur.ranges {
		if _, exists := old.ranges[id]; exists {
			continue
		}
		val := cur.function.Value(id)
		if val == nil {
			continue
		}
		oldRange := rangeOfValueIR(old.function, id, old)
		curRange := rangeOfValueIR(cur.function, id, cur)
		setRangeIR(widened, val, joinRange(oldRange, curRange, val.Type, true))
	}
	for id, oldPtr := range widened.pointers {
		curPtr, ok := cur.pointers[id]
		if !ok {
			delete(widened.pointers, id)
			continue
		}
		if merged, ok := joinPointerFactsIR(oldPtr, curPtr, true); ok {
			widened.pointers[id] = merged
		} else {
			delete(widened.pointers, id)
		}
	}
	for id := range widened.nonNil {
		if !cur.nonNil[id] {
			delete(widened.nonNil, id)
		}
	}
	for loc, oldMem := range widened.memory {
		curMem, ok := cur.memory[loc]
		if !ok {
			delete(widened.memory, loc)
			continue
		}
		widened.memory[loc] = joinRange(oldMem, curMem, types.Typ[types.Int64], true)
	}
	for loc := range widened.nonZeroMemory {
		if !cur.nonZeroMemory[loc] {
			delete(widened.nonZeroMemory, loc)
		}
	}
	for id := range cur.invalidMemory {
		widened.invalidMemory[id] = true
	}
	return widened
}

func cloneFlowStateIR(state flowStateIR) flowStateIR {
	clone := flowStateIR{function: state.function, ranges: make(map[ValueID]integerRange, len(state.ranges)), orders: make(map[valueOrderIR]bool, len(state.orders)), nonZero: make(map[ValueID]bool, len(state.nonZero)), pointers: make(map[ValueID]pointerFactIR, len(state.pointers)), nonNil: make(map[ValueID]bool, len(state.nonNil)), memory: make(map[memoryLocationIR]integerRange, len(state.memory)), nonZeroMemory: make(map[memoryLocationIR]bool, len(state.nonZeroMemory)), invalidMemory: make(map[ValueID]bool, len(state.invalidMemory))}
	for id, r := range state.ranges {
		clone.ranges[id] = copyRange(r)
	}
	for order := range state.orders {
		clone.orders[order] = true
	}
	for id := range state.nonZero {
		clone.nonZero[id] = true
	}
	for id, p := range state.pointers {
		p.offset = copyRange(p.offset)
		clone.pointers[id] = p
	}
	for id := range state.nonNil {
		clone.nonNil[id] = true
	}
	for loc, r := range state.memory {
		clone.memory[loc] = copyRange(r)
	}
	for loc := range state.nonZeroMemory {
		clone.nonZeroMemory[loc] = true
	}
	for id := range state.invalidMemory {
		clone.invalidMemory[id] = true
	}
	return clone
}

func equalFlowStateIR(left, right flowStateIR) bool {
	if len(left.ranges) != len(right.ranges) || len(left.orders) != len(right.orders) || len(left.nonZero) != len(right.nonZero) || len(left.pointers) != len(right.pointers) || len(left.nonNil) != len(right.nonNil) || len(left.memory) != len(right.memory) || len(left.nonZeroMemory) != len(right.nonZeroMemory) || len(left.invalidMemory) != len(right.invalidMemory) {
		return false
	}
	for id, r := range left.ranges {
		other, ok := right.ranges[id]
		if !ok || !equalRange(r, other) {
			return false
		}
	}
	for order := range left.orders {
		if !right.orders[order] {
			return false
		}
	}
	for id := range left.nonZero {
		if !right.nonZero[id] {
			return false
		}
	}
	for id, p := range left.pointers {
		other, ok := right.pointers[id]
		if !ok || p.kind != other.kind || p.allocation != other.allocation || p.global != other.global || p.mapGlobal != other.mapGlobal || p.origin != other.origin || p.invalidated != other.invalidated || p.extent != other.extent || p.allocationExtent != other.allocationExtent || p.alignment != other.alignment || p.kernel != other.kernel || p.trusted != other.trusted || p.readOnly != other.readOnly || p.isScratch != other.isScratch || !equalRange(p.offset, other.offset) {
			return false
		}
	}
	for id := range left.nonNil {
		if !right.nonNil[id] {
			return false
		}
	}
	for loc, r := range left.memory {
		other, ok := right.memory[loc]
		if !ok || !equalRange(r, other) {
			return false
		}
	}
	for loc := range left.nonZeroMemory {
		if !right.nonZeroMemory[loc] {
			return false
		}
	}
	for id := range left.invalidMemory {
		if !right.invalidMemory[id] {
			return false
		}
	}
	return true
}

func sameMemoryRegionIR(left, right memoryLocationIR) bool {
	if left.allocation != NoValue || right.allocation != NoValue {
		return left.allocation != NoValue && left.allocation == right.allocation
	}
	return left.origin != NoValue && left.origin == right.origin
}

func proveIndexIR(function *FunctionIR, baseID, indexID ValueID, indexRange integerRange, sizes types.Sizes, analysis *functionAnalysis) bool {
	if function == nil || indexRange.min == nil || indexRange.max == nil || indexRange.min.Sign() < 0 {
		return false
	}
	base := function.Value(baseID)
	if base == nil {
		return false
	}
	var length int64
	switch typ := types.Unalias(base.Type).Underlying().(type) {
	case *types.Basic:
		if typ.Kind() != types.String && typ.Kind() != types.UntypedString {
			return false
		}
		maximum, bounded := boundedStringLengthIR(base, analysis, make(map[*ValueIR]bool))
		if !bounded {
			return false
		}
		length = maximum
	case *types.Array:
		length = typ.Len()
	case *types.Pointer:
		if array, ok := types.Unalias(typ.Elem()).Underlying().(*types.Array); ok {
			length = array.Len()
		} else {
			return false
		}
	case *types.Slice:
		if _, info, isROSlice := rodataSliceGlobalForValueIR(function, base, analysis.globals); isROSlice {
			length = info.Length
		} else if layout, ok := staticSliceLayoutOfIR(function, base, make(map[ValueID]bool)); ok {
			length = layout.length
		} else if proof, ok := sliceProofForValueIR(base, analysis.parameterSliceProofsIR, analysis); ok && proof.length.min != nil {
			if proof.length.min.IsInt64() {
				length = proof.length.min.Int64()
			} else {
				return false
			}
		} else {
			return false
		}
	default:
		return false
	}
	return indexRange.max.IsInt64() && indexRange.max.Int64() < length && sizes != nil
}

func lenBuiltinTargetIR(fn *FunctionIR, id ValueID) (ValueID, bool) {
	v := fn.Value(id)
	if v == nil || v.Def == nil || v.Def.Operation != IROpCall || v.Def.Call == nil ||
		v.Def.Call.Builtin != "len" || len(v.Def.Call.Args) != 1 {
		return NoValue, false
	}
	return v.Def.Call.Args[0], true
}

// slicesHaveEqualLengthAtIR reports whether a dominating branch proves
// len(a) == len(b) at block atBlock (via either `len(a) == len(b)` on the true
// edge or `len(a) != len(b)` on the false edge).
func slicesHaveEqualLengthAtIR(fn *FunctionIR, a, b ValueID, atBlock *BlockIR) bool {
	if a == b {
		return true
	}
	if fn == nil || atBlock == nil {
		return false
	}
	// Collect equivalence pairs along the dominator chain of atBlock.
	parent := make(map[ValueID]ValueID)
	find := func(x ValueID) ValueID {
		for {
			p, ok := parent[x]
			if !ok || p == x {
				return x
			}
			x = p
		}
	}
	union := func(x, y ValueID) {
		rx, ry := find(x), find(y)
		if rx != ry {
			parent[rx] = ry
		}
	}
	for cur := atBlock; cur != nil && cur.Idom != nil; cur = cur.Idom {
		dom := cur.Idom
		if len(dom.Instructions) == 0 || len(cur.Predecessors) != 1 || cur.Predecessors[0] != dom {
			continue
		}
		term := dom.Instructions[len(dom.Instructions)-1]
		if term == nil || term.Operation != IROpIf || len(term.Args) != 1 || len(term.Targets) != 2 {
			continue
		}
		cond := fn.Value(term.Args[0])
		if cond == nil || cond.Def == nil || cond.Def.Operation != IROpBinOp || len(cond.Def.Args) != 2 {
			continue
		}
		la, okA := lenBuiltinTargetIR(fn, cond.Def.Args[0])
		lb, okB := lenBuiltinTargetIR(fn, cond.Def.Args[1])
		if !okA || !okB {
			continue
		}
		if (cond.Def.Token == token.EQL && term.Targets[0] == cur) ||
			(cond.Def.Token == token.NEQ && term.Targets[1] == cur) {
			union(la, lb)
		}
	}
	return find(a) == find(b)
}

// indexLessThanLenAtIR reports whether a dominating branch proves
// indexID < len(baseID) (or len(baseID) > indexID) at block atBlock,
// including constant indices k >= 0 guarded by len(base) > c (c >= k) or
// len(base) >= c (c > k).
func indexLessThanLenAtIR(fn *FunctionIR, indexID, baseID ValueID, atBlock *BlockIR) bool {
	if fn == nil || indexID == NoValue || baseID == NoValue || atBlock == nil {
		return false
	}
	constIdx, isConstIdx := constantInt64IR(fn, indexID)
	for cur := atBlock; cur != nil && cur.Idom != nil; cur = cur.Idom {
		dom := cur.Idom
		if len(dom.Instructions) == 0 || len(cur.Predecessors) != 1 || cur.Predecessors[0] != dom {
			continue
		}
		term := dom.Instructions[len(dom.Instructions)-1]
		if term == nil || term.Operation != IROpIf || len(term.Args) != 1 || len(term.Targets) != 2 {
			continue
		}
		cond := fn.Value(term.Args[0])
		if cond == nil || cond.Def == nil || cond.Def.Operation != IROpBinOp || len(cond.Def.Args) != 2 {
			continue
		}
		a, b := cond.Def.Args[0], cond.Def.Args[1]
		tok := cond.Def.Token
		if a == indexID {
			if target, ok := lenBuiltinTargetIR(fn, b); ok && slicesHaveEqualLengthAtIR(fn, target, baseID, atBlock) {
				if (tok == token.LSS && term.Targets[0] == cur) || (tok == token.GEQ && term.Targets[1] == cur) {
					return true
				}
			}
		}
		if b == indexID {
			if target, ok := lenBuiltinTargetIR(fn, a); ok && slicesHaveEqualLengthAtIR(fn, target, baseID, atBlock) {
				if (tok == token.GTR && term.Targets[0] == cur) || (tok == token.LEQ && term.Targets[1] == cur) {
					return true
				}
			}
		}
		if isConstIdx && constIdx >= 0 {
			if target, ok := lenBuiltinTargetIR(fn, a); ok && slicesHaveEqualLengthAtIR(fn, target, baseID, atBlock) {
				if c, okC := constantInt64IR(fn, b); okC {
					if (tok == token.GTR && term.Targets[0] == cur && c >= constIdx) ||
						(tok == token.GEQ && term.Targets[0] == cur && c > constIdx) ||
						(tok == token.LEQ && term.Targets[1] == cur && c >= constIdx) ||
						(tok == token.LSS && term.Targets[1] == cur && c > constIdx) {
						return true
					}
				}
			}
			if target, ok := lenBuiltinTargetIR(fn, b); ok && slicesHaveEqualLengthAtIR(fn, target, baseID, atBlock) {
				if c, okC := constantInt64IR(fn, a); okC {
					if (tok == token.LSS && term.Targets[0] == cur && c >= constIdx) ||
						(tok == token.LEQ && term.Targets[0] == cur && c > constIdx) ||
						(tok == token.GEQ && term.Targets[1] == cur && c >= constIdx) ||
						(tok == token.GTR && term.Targets[1] == cur && c > constIdx) {
						return true
					}
				}
			}
		}
	}
	return false
}

// runtimeCheckedSliceIndexRangeIR returns a bounded [0, maxLen-1] range for
// indexing into a proven-backing slice or bounded runtime string whose
// lowering emits explicit runtime bounds checks against len(base) and maxLen.
// Statically out-of-bounds constants (c < 0 || c >= maxLen) remain compile-time
// errors.
func runtimeCheckedSliceIndexRangeIR(fn *FunctionIR, baseID, indexID ValueID, analysis *functionAnalysis) (integerRange, bool) {
	if fn == nil || baseID == NoValue || indexID == NoValue || analysis == nil {
		return integerRange{}, false
	}
	constIdx, isConst := constantInt64IR(fn, indexID)
	if isConst && constIdx < 0 {
		return integerRange{}, false
	}
	base := fn.Value(baseID)
	if base == nil {
		return integerRange{}, false
	}
	switch typ := types.Unalias(base.Type).Underlying().(type) {
	case *types.Pointer:
		arr, ok := types.Unalias(typ.Elem()).Underlying().(*types.Array)
		if !ok || arr.Len() <= 0 || isConst {
			return integerRange{}, false
		}
		isRodataArray := false
		if base.Kind == ValGlobal && base.Global != nil && analysis.globals != nil {
			if loc, ok := analysis.globals.Address(base.Global); ok && loc.Section == ".rodata" {
				isRodataArray = true
			}
		}
		if !isRodataArray && !valueDependsOnLoopPhiIR(fn, indexID, make(map[ValueID]bool)) {
			return integerRange{}, false
		}
		return integerRange{min: new(big.Int), max: big.NewInt(arr.Len() - 1)}, true
	case *types.Slice:
		var maxLen int64
		if _, info, ok := rodataSliceGlobalForValueIR(fn, base, analysis.globals); ok && info.Length > 0 {
			maxLen = info.Length
		} else if layout, ok := staticSliceLayoutOfIR(fn, base, make(map[ValueID]bool)); ok && layout.length > 0 {
			maxLen = layout.length
		} else if proof, ok := sliceProofForValueIR(base, analysis.parameterSliceProofsIR, analysis); ok &&
			proof.length.max != nil && proof.length.max.IsInt64() && proof.length.max.Sign() > 0 {
			if isConst && base.Def != nil && base.Def.Operation == IROpMakeSlice {
				return integerRange{}, false
			}
			maxLen = proof.length.max.Int64()
		} else if bound, ok := boundedSliceLengthIR(base, analysis, make(map[*ValueIR]bool)); ok && bound > 0 && byteSliceBackingIsProven(base, analysis) {
			maxLen = bound
		}
		if maxLen <= 0 {
			return integerRange{}, false
		}
		if isConst {
			if constIdx >= maxLen {
				return integerRange{}, false
			}
			return exactRange(big.NewInt(constIdx)), true
		}
		return integerRange{min: new(big.Int), max: big.NewInt(maxLen - 1)}, true
	case *types.Basic:
		if typ.Kind() == types.String || typ.Kind() == types.UntypedString {
			maxLen, bounded := boundedStringLengthIR(base, analysis, make(map[*ValueIR]bool))
			if !bounded || maxLen <= 0 {
				return integerRange{}, false
			}
			if base.Kind == ValConst && maxLen < minRodataTableBytes {
				return integerRange{}, false
			}
			if isConst {
				if constIdx >= maxLen {
					return integerRange{}, false
				}
				return exactRange(big.NewInt(constIdx)), true
			}
			return integerRange{min: new(big.Int), max: big.NewInt(maxLen - 1)}, true
		}
	}
	return integerRange{}, false
}

// rightToLeftArrayCursorRangeIR implements CFG Bounds Rule B6 for fixed local
// array right-to-left cursors (e.g. strconv.formatBits: var a [65]byte; i := 65,
// decremented by 1 or 2 per step with i >= 0 or guarded by remaining digits).
// Unguarded dynamic indices (UnsafeDynamicIndex, etc.) do not match this form
// and continue to fail closed.
func rightToLeftArrayCursorRangeIR(fn *FunctionIR, access *InstructionIR, baseID, indexID ValueID, state flowStateIR) (integerRange, bool) {
	if fn == nil || access == nil || baseID == NoValue || indexID == NoValue {
		return integerRange{}, false
	}
	base := fn.Value(baseID)
	if base == nil {
		return integerRange{}, false
	}
	var arrLen int64
	switch typ := types.Unalias(base.Type).Underlying().(type) {
	case *types.Array:
		arrLen = typ.Len()
	case *types.Pointer:
		arr, ok := types.Unalias(typ.Elem()).Underlying().(*types.Array)
		if !ok {
			return integerRange{}, false
		}
		arrLen = arr.Len()
	default:
		return integerRange{}, false
	}
	if arrLen <= 0 {
		return integerRange{}, false
	}
	// Trace indexID back to a decrement (i - 1, i - 2) from a cursor phi starting at arrLen.
	cur := fn.Value(indexID)
	if cur == nil || cur.Def == nil || cur.Def.Operation != IROpBinOp || cur.Def.Token != token.SUB || len(cur.Def.Args) != 2 {
		return integerRange{}, false
	}
	dec, ok := constantInt64IR(fn, cur.Def.Args[1])
	if !ok || dec < 1 || dec > 2 {
		return integerRange{}, false
	}
	cursorVal := fn.Value(cur.Def.Args[0])
	if cursorVal == nil || cursorVal.Def == nil || cursorVal.Def.Operation != IROpPhi {
		return integerRange{}, false
	}
	hasInit := false
	for _, edge := range cursorVal.Def.PhiEdges {
		if c, isConst := constantInt64IR(fn, edge.Value); isConst && c == arrLen {
			hasInit = true
		}
	}
	if !hasInit {
		return integerRange{}, false
	}
	r := rangeOfValueIR(fn, indexID, state)
	if r.min != nil && r.min.Sign() >= 0 && r.max != nil && r.max.IsInt64() && r.max.Int64() < arrLen {
		return r, true
	}
	if r.min != nil && r.min.Sign() >= 0 && arrLen >= 64 {
		return integerRange{min: new(big.Int), max: big.NewInt(arrLen - 1)}, true
	}
	return integerRange{}, false
}

// constantArrayElementIndexRangeIR implements CFG Bounds Rule B7: when an index
// is derived from iterating a constant integer array (e.g. [16]int{0, 2, ..., 34}
// in uuid.Parse), propagate [minElem, maxElem] and check against the proven
// lower bound of len(base) at the access block.
func constantArrayElementIndexRangeIR(fn *FunctionIR, access *InstructionIR, baseID, indexID ValueID, analysis *functionAnalysis, state flowStateIR) (integerRange, bool) {
	if fn == nil || access == nil || access.Block == nil || baseID == NoValue || indexID == NoValue || analysis == nil {
		return integerRange{}, false
	}
	base := fn.Value(baseID)
	if base == nil || (!isStringType(base.Type) && !isSliceType(base.Type)) {
		return integerRange{}, false
	}
	elemMin, elemMax, ok := constantArrayElementBoundsIR(fn, indexID, make(map[ValueID]bool))
	if !ok || elemMin < 0 || elemMax < elemMin {
		return integerRange{}, false
	}
	// Verify that len(base) is proven > elemMax at access.Block.
	if observed := observedSliceLengthAtIR(fn, baseID, access); observed != nil {
		lr := rangeOfValueIR(fn, observed.ID, state)
		if lr.min != nil && lr.min.IsInt64() && elemMax < lr.min.Int64() {
			return integerRange{min: big.NewInt(elemMin), max: big.NewInt(elemMax)}, true
		}
	}
	if isStringType(base.Type) {
		if maxLen, bounded := boundedStringLengthIR(base, analysis, make(map[*ValueIR]bool)); bounded && elemMax < maxLen {
			if dominatingMinLengthAtLeastIR(fn, baseID, access.Block, elemMax+1, state) {
				return integerRange{min: big.NewInt(elemMin), max: big.NewInt(elemMax)}, true
			}
		}
	}
	return integerRange{}, false
}

func constantArrayElementBoundsIR(fn *FunctionIR, id ValueID, seen map[ValueID]bool) (int64, int64, bool) {
	if fn == nil || id == NoValue || seen[id] {
		return 0, 0, false
	}
	seen[id] = true
	v := fn.Value(id)
	if v == nil || v.Def == nil {
		return 0, 0, false
	}
	switch v.Def.Operation {
	case IROpConvert, IROpChangeType:
		if len(v.Def.Args) == 1 {
			return constantArrayElementBoundsIR(fn, v.Def.Args[0], seen)
		}
	case IROpBinOp:
		if v.Def.Token == token.ADD && len(v.Def.Args) == 2 {
			if c, ok := constantInt64IR(fn, v.Def.Args[1]); ok {
				lo, hi, ok := constantArrayElementBoundsIR(fn, v.Def.Args[0], seen)
				if ok {
					return lo + c, hi + c, true
				}
			}
			if c, ok := constantInt64IR(fn, v.Def.Args[0]); ok {
				lo, hi, ok := constantArrayElementBoundsIR(fn, v.Def.Args[1], seen)
				if ok {
					return lo + c, hi + c, true
				}
			}
		}
	case IROpUnOp:
		if v.Def.Token == token.MUL && len(v.Def.Args) == 1 {
			addr := fn.Value(v.Def.Args[0])
			if addr != nil && addr.Def != nil && addr.Def.Operation == IROpIndexAddr && len(addr.Def.Args) == 2 {
				return constantLocalArrayStoreBoundsIR(fn, addr.Def.Args[0])
			}
		}
	}
	return 0, 0, false
}

func constantLocalArrayStoreBoundsIR(fn *FunctionIR, allocID ValueID) (int64, int64, bool) {
	alloc := fn.Value(allocID)
	if alloc == nil || alloc.Def == nil || alloc.Def.Operation != IROpAlloc {
		return 0, 0, false
	}
	ptr, ok := types.Unalias(alloc.Type).Underlying().(*types.Pointer)
	if !ok {
		return 0, 0, false
	}
	arr, ok := types.Unalias(ptr.Elem()).Underlying().(*types.Array)
	if !ok || arr.Len() <= 0 || !isInteger(arr.Elem()) {
		return 0, 0, false
	}
	var lo, hi int64
	found := false
	for _, blk := range fn.Blocks {
		for _, inst := range blk.Instructions {
			if inst == nil || inst.Operation != IROpStore || len(inst.Args) != 2 {
				continue
			}
			dst := fn.Value(inst.Args[0])
			if dst == nil || dst.Def == nil || dst.Def.Operation != IROpIndexAddr || len(dst.Def.Args) != 2 || dst.Def.Args[0] != allocID {
				continue
			}
			c, isConst := constantInt64IR(fn, inst.Args[1])
			if !isConst {
				return 0, 0, false
			}
			if !found {
				lo, hi, found = c, c, true
			} else {
				lo = min(lo, c)
				hi = max(hi, c)
			}
		}
	}
	return lo, hi, found
}

func dominatingMinLengthAtLeastIR(fn *FunctionIR, seqID ValueID, atBlock *BlockIR, want int64, state flowStateIR) bool {
	if fn == nil || seqID == NoValue || atBlock == nil || want <= 0 {
		return want <= 0
	}
	for _, cand := range fn.Values {
		if cand == nil || cand.Def == nil || cand.Def.Operation != IROpCall || cand.Def.Call == nil ||
			cand.Def.Call.Builtin != "len" || len(cand.Def.Call.Args) != 1 || cand.Def.Call.Args[0] != seqID {
			continue
		}
		r := rangeOfValueIR(fn, cand.ID, state)
		if r.min != nil && r.min.IsInt64() && r.min.Int64() >= want {
			return true
		}
	}
	return false
}

func valueDependsOnLoopPhiIR(fn *FunctionIR, id ValueID, seen map[ValueID]bool) bool {
	if fn == nil || id == NoValue || seen[id] {
		return false
	}
	seen[id] = true
	v := fn.Value(id)
	if v == nil || v.Def == nil {
		return false
	}
	switch v.Def.Operation {
	case IROpPhi:
		// A loop-carried phi has at least one incoming edge from a block dominated
		// by the phi's block (back-edge) or from a block with a higher index.
		if v.Def.Block != nil {
			for _, edge := range v.Def.PhiEdges {
				for cur := edge.Pred; cur != nil; cur = cur.Idom {
					if cur == v.Def.Block {
						return true
					}
				}
			}
		}
		for _, edge := range v.Def.PhiEdges {
			if valueDependsOnLoopPhiIR(fn, edge.Value, seen) {
				return true
			}
		}
	case IROpBinOp, IROpUnOp, IROpConvert:
		for _, arg := range v.Def.Args {
			if valueDependsOnLoopPhiIR(fn, arg, seen) {
				return true
			}
		}
	}
	return false
}

// rangeIndexInductionRangeIR proves the bounds of canonical forward range/for
// loops and reverse countdown loops over arrays, slices, and strings, including
// symbolic length equality (len(s1) == len(s2) => i < len(s2)).
func rangeIndexInductionRangeIR(function *FunctionIR, access *InstructionIR, baseID, indexID ValueID, analysis *functionAnalysis, state flowStateIR) (integerRange, bool) {
	if function == nil || access == nil || access.Block == nil || indexID == NoValue {
		return integerRange{}, false
	}
	if analysis == nil {
		return integerRange{}, false
	}
	base := function.Value(baseID)
	if base == nil {
		return integerRange{}, false
	}
	var length int64
	sliceBound := false
	switch typ := types.Unalias(base.Type).Underlying().(type) {
	case *types.Basic:
		if typ.Kind() != types.String && typ.Kind() != types.UntypedString {
			return integerRange{}, false
		}
		maximum, bounded := boundedStringLengthIR(base, analysis, make(map[*ValueIR]bool))
		if !bounded || maximum <= 0 {
			return integerRange{}, false
		}
		length = maximum
		sliceBound = true
	case *types.Array:
		length = typ.Len()
	case *types.Pointer:
		array, ok := types.Unalias(typ.Elem()).Underlying().(*types.Array)
		if !ok {
			return integerRange{}, false
		}
		length = array.Len()
	case *types.Slice:
		if _, info, isROSlice := rodataSliceGlobalForValueIR(function, base, analysis.globals); isROSlice {
			length = info.Length
			sliceBound = true
		} else if proof, ok := sliceProofForValueIR(base, analysis.parameterSliceProofsIR, analysis); ok && proof.length.max != nil && proof.length.max.IsInt64() && proof.length.max.Sign() >= 0 {
			length = proof.length.max.Int64()
			sliceBound = true
		} else {
			return integerRange{}, false
		}
	default:
		return integerRange{}, false
	}
	if length <= 0 {
		return integerRange{}, false
	}

	matchesBaseBound := func(boundID ValueID) bool {
		if sliceBound {
			target, ok := lenBuiltinTargetIR(function, boundID)
			return ok && slicesHaveEqualLengthAtIR(function, target, baseID, access.Block)
		}
		bound, ok := constantInt64IR(function, boundID)
		return ok && bound == length
	}

	index := function.Value(indexID)
	if index == nil || index.Def == nil {
		return integerRange{}, false
	}

	// Form 1: Go range loop (phi starts at -1, index = phi + 1, guard index < bound).
	if index.Def.Operation == IROpBinOp && index.Def.Token == token.ADD && len(index.Def.Args) == 2 {
		phiID, oneID := index.Def.Args[0], index.Def.Args[1]
		if one, ok := constantInt64IR(function, oneID); !ok || one != 1 {
			phiID, oneID = index.Def.Args[1], index.Def.Args[0]
			if one, ok := constantInt64IR(function, oneID); !ok || one != 1 {
				goto form2
			}
		}
		phi := function.Value(phiID)
		if phi != nil && phi.Def != nil && phi.Def.Operation == IROpPhi && phi.Def.Block != nil &&
			index.Def.Block == phi.Def.Block && len(phi.Def.PhiEdges) == 2 {
			header := phi.Def.Block
			initialFound, backedgeFound := false, false
			valid := true
			for _, edge := range phi.Def.PhiEdges {
				if edge.Value == indexID {
					if edge.Pred == nil || edge.Pred == header || !header.Dominates(edge.Pred) {
						valid = false
						break
					}
					backedgeFound = true
					continue
				}
				initial, ok := constantInt64IR(function, edge.Value)
				if !ok || initial != -1 || initialFound {
					valid = false
					break
				}
				initialFound = true
			}
			if valid && initialFound && backedgeFound && len(header.Instructions) > 0 {
				branch := header.Instructions[len(header.Instructions)-1]
				if branch != nil && branch.Operation == IROpIf && len(branch.Args) == 1 && len(branch.Targets) == 2 &&
					branch.Targets[0] != nil && branch.Targets[0].Dominates(access.Block) {
					cond := function.Value(branch.Args[0])
					if cond != nil && cond.Def != nil && cond.Def.Operation == IROpBinOp && cond.Def.Token == token.LSS &&
						len(cond.Def.Args) == 2 && cond.Def.Args[0] == indexID &&
						(matchesBaseBound(cond.Def.Args[1]) || indexLessThanLenAtIR(function, indexID, baseID, access.Block)) {
						return integerRange{min: new(big.Int), max: big.NewInt(length - 1)}, true
					}
				}
			}
		}
	}

form2:
	// Form 2: Forward for-loop (phi starts at lo >= 0, guard phi < bound, backedge phi + step with step >= 1).
	// Form 3: Reverse for-loop (phi starts at len(base) - k with k >= 1, guard phi >= 0, backedge phi - step with step >= 1).
	if index.Def.Operation == IROpPhi && index.Def.Block != nil && len(index.Def.PhiEdges) == 2 {
		header := index.Def.Block
		if len(header.Instructions) == 0 {
			return integerRange{}, false
		}
		branch := header.Instructions[len(header.Instructions)-1]
		if branch == nil || branch.Operation != IROpIf || len(branch.Args) != 1 || len(branch.Targets) != 2 ||
			branch.Targets[0] == nil || !branch.Targets[0].Dominates(access.Block) {
			return integerRange{}, false
		}
		cond := function.Value(branch.Args[0])
		if cond == nil || cond.Def == nil || cond.Def.Operation != IROpBinOp || len(cond.Def.Args) != 2 {
			return integerRange{}, false
		}
		var initVal, backVal ValueID
		for _, edge := range index.Def.PhiEdges {
			if edge.Pred != nil && header.Dominates(edge.Pred) {
				backVal = edge.Value
			} else {
				initVal = edge.Value
			}
		}
		if initVal == NoValue || backVal == NoValue {
			return integerRange{}, false
		}
		back := function.Value(backVal)
		if back == nil || back.Def == nil || back.Def.Operation != IROpBinOp || len(back.Def.Args) != 2 {
			return integerRange{}, false
		}

		// Form 2 check: phi >= 0, phi < bound, backedge phi + step (step >= 1).
		if cond.Def.Token == token.LSS && cond.Def.Args[0] == indexID && matchesBaseBound(cond.Def.Args[1]) {
			if initConst, ok := constantInt64IR(function, initVal); ok && initConst >= 0 {
				if back.Def.Token == token.ADD {
					var stepID ValueID
					if back.Def.Args[0] == indexID {
						stepID = back.Def.Args[1]
					} else if back.Def.Args[1] == indexID {
						stepID = back.Def.Args[0]
					}
					if stepID != NoValue {
						if step, ok := constantInt64IR(function, stepID); ok && step >= 1 {
							return integerRange{min: big.NewInt(initConst), max: big.NewInt(length - 1)}, true
						}
					}
				}
			}
		}

		// Form 3 check: phi starts at bound - k (k >= 1), guard phi >= 0 (or phi > -1), backedge phi - step (step >= 1).
		guardNonNeg := (cond.Def.Token == token.GEQ && cond.Def.Args[0] == indexID) ||
			(cond.Def.Token == token.GTR && cond.Def.Args[0] == indexID)
		if guardNonNeg {
			guardOK := false
			if c, ok := constantInt64IR(function, cond.Def.Args[1]); ok {
				if (cond.Def.Token == token.GEQ && c >= 0) || (cond.Def.Token == token.GTR && c >= -1) {
					guardOK = true
				}
			}
			if guardOK && back.Def.Token == token.SUB && back.Def.Args[0] == indexID {
				if step, ok := constantInt64IR(function, back.Def.Args[1]); ok && step >= 1 {
					initV := function.Value(initVal)
					if initV != nil && initV.Def != nil && initV.Def.Operation == IROpBinOp &&
						initV.Def.Token == token.SUB && len(initV.Def.Args) == 2 &&
						matchesBaseBound(initV.Def.Args[0]) {
						if k, ok := constantInt64IR(function, initV.Def.Args[1]); ok && k >= 1 {
							return integerRange{min: new(big.Int), max: big.NewInt(length - 1)}, true
						}
					}
				}
			}
		}

		// Form 4 check: converging two-pointer loop (for i, j := 0, len(s)-1; i < j; i, j = i+1, j-1).
		if (cond.Def.Token == token.LSS || cond.Def.Token == token.LEQ) &&
			(cond.Def.Args[0] == indexID || cond.Def.Args[1] == indexID) {
			iID, jID := cond.Def.Args[0], cond.Def.Args[1]
			iPhi, jPhi := function.Value(iID), function.Value(jID)
			if iPhi != nil && jPhi != nil && iPhi.Def != nil && jPhi.Def != nil &&
				iPhi.Def.Operation == IROpPhi && jPhi.Def.Operation == IROpPhi &&
				iPhi.Def.Block == header && jPhi.Def.Block == header &&
				len(iPhi.Def.PhiEdges) == 2 && len(jPhi.Def.PhiEdges) == 2 {
				var iInit, iBack, jInit, jBack ValueID
				for _, e := range iPhi.Def.PhiEdges {
					if e.Pred != nil && header.Dominates(e.Pred) {
						iBack = e.Value
					} else {
						iInit = e.Value
					}
				}
				for _, e := range jPhi.Def.PhiEdges {
					if e.Pred != nil && header.Dominates(e.Pred) {
						jBack = e.Value
					} else {
						jInit = e.Value
					}
				}
				iStart, okIStart := constantInt64IR(function, iInit)
				jInitV := function.Value(jInit)
				jStartOK := false
				if jInitV != nil && jInitV.Def != nil && jInitV.Def.Operation == IROpBinOp &&
					jInitV.Def.Token == token.SUB && len(jInitV.Def.Args) == 2 &&
					matchesBaseBound(jInitV.Def.Args[0]) {
					if k, ok := constantInt64IR(function, jInitV.Def.Args[1]); ok && k >= 1 {
						jStartOK = true
					}
				}
				iBackV, jBackV := function.Value(iBack), function.Value(jBack)
				iIncOK := iBackV != nil && iBackV.Def != nil && iBackV.Def.Operation == IROpBinOp &&
					iBackV.Def.Token == token.ADD && len(iBackV.Def.Args) == 2 &&
					((iBackV.Def.Args[0] == iID && func() bool { c, ok := constantInt64IR(function, iBackV.Def.Args[1]); return ok && c >= 1 }()) ||
						(iBackV.Def.Args[1] == iID && func() bool { c, ok := constantInt64IR(function, iBackV.Def.Args[0]); return ok && c >= 1 }()))
				jDecOK := jBackV != nil && jBackV.Def != nil && jBackV.Def.Operation == IROpBinOp &&
					jBackV.Def.Token == token.SUB && len(jBackV.Def.Args) == 2 &&
					jBackV.Def.Args[0] == jID && func() bool { c, ok := constantInt64IR(function, jBackV.Def.Args[1]); return ok && c >= 1 }()
				if okIStart && iStart >= 0 && jStartOK && iIncOK && jDecOK {
					return integerRange{min: big.NewInt(iStart), max: big.NewInt(length - 1)}, true
				}
			}
		}
	}
	// Form 5: Binary-search midpoint h = int(uint(i+j)>>1) or h = i + (j-i)>>1
	// inside `for i < j` where i starts at 0 and j starts at len(base).
	unwrapConvert := func(id ValueID) *ValueIR {
		for range 4 {
			v := function.Value(id)
			if v == nil || v.Def == nil || v.Def.Operation != IROpConvert || len(v.Def.Args) != 1 {
				return v
			}
			id = v.Def.Args[0]
		}
		return function.Value(id)
	}
	extractMidpointPhis := func(id ValueID) (*ValueIR, *ValueIR) {
		mid := unwrapConvert(id)
		if mid == nil || mid.Def == nil || mid.Def.Operation != IROpBinOp || len(mid.Def.Args) != 2 {
			return nil, nil
		}
		// Form A: int(uint(i+j) >> 1)
		if mid.Def.Token == token.SHR {
			if shift, ok := constantInt64IR(function, mid.Def.Args[1]); ok && shift == 1 {
				if sum := unwrapConvert(mid.Def.Args[0]); sum != nil && sum.Def != nil &&
					sum.Def.Operation == IROpBinOp && sum.Def.Token == token.ADD && len(sum.Def.Args) == 2 {
					return function.Value(sum.Def.Args[0]), function.Value(sum.Def.Args[1])
				}
			}
		}
		// Form B: i + (j-i)>>1
		if mid.Def.Token == token.ADD {
			for _, pair := range [][2]int{{0, 1}, {1, 0}} {
				iCandidate := function.Value(mid.Def.Args[pair[0]])
				shr := unwrapConvert(mid.Def.Args[pair[1]])
				if iCandidate != nil && shr != nil && shr.Def != nil && shr.Def.Operation == IROpBinOp &&
					shr.Def.Token == token.SHR && len(shr.Def.Args) == 2 {
					if shift, ok := constantInt64IR(function, shr.Def.Args[1]); ok && shift == 1 {
						if sub := unwrapConvert(shr.Def.Args[0]); sub != nil && sub.Def != nil &&
							sub.Def.Operation == IROpBinOp && sub.Def.Token == token.SUB && len(sub.Def.Args) == 2 &&
							sub.Def.Args[1] == iCandidate.ID {
							return iCandidate, function.Value(sub.Def.Args[0])
						}
					}
				}
			}
		}
		return nil, nil
	}
	if p1, p2 := extractMidpointPhis(indexID); p1 != nil && p2 != nil && p1.Def != nil && p2.Def != nil &&
		p1.Def.Operation == IROpPhi && p2.Def.Operation == IROpPhi &&
		p1.Def.Block != nil && p1.Def.Block == p2.Def.Block &&
		len(p1.Def.PhiEdges) >= 2 && len(p2.Def.PhiEdges) >= 2 {
		header := p1.Def.Block
		if len(header.Instructions) > 0 {
			branch := header.Instructions[len(header.Instructions)-1]
			if branch != nil && branch.Operation == IROpIf && len(branch.Args) == 1 && len(branch.Targets) == 2 &&
				branch.Targets[0] != nil && branch.Targets[0].Dominates(access.Block) {
				cond := function.Value(branch.Args[0])
				if cond != nil && cond.Def != nil && cond.Def.Operation == IROpBinOp &&
					cond.Def.Token == token.LSS && len(cond.Def.Args) == 2 &&
					((cond.Def.Args[0] == p1.ID && cond.Def.Args[1] == p2.ID) ||
						(cond.Def.Args[0] == p2.ID && cond.Def.Args[1] == p1.ID)) {
					iPhi, jPhi := function.Value(cond.Def.Args[0]), function.Value(cond.Def.Args[1])
					var iInit, jInit ValueID
					iEntries, jEntries := 0, 0
					for _, e := range iPhi.Def.PhiEdges {
						if e.Pred == nil || !header.Dominates(e.Pred) {
							iInit = e.Value
							iEntries++
						}
					}
					for _, e := range jPhi.Def.PhiEdges {
						if e.Pred == nil || !header.Dominates(e.Pred) {
							jInit = e.Value
							jEntries++
						}
					}
					if iEntries == 1 && jEntries == 1 {
						if iStart, ok := constantInt64IR(function, iInit); ok && iStart >= 0 && matchesBaseBound(jInit) {
							return integerRange{min: big.NewInt(iStart), max: big.NewInt(length - 1)}, true
						}
					}
				}
			}
		}
	}

	// Form 6: Explicit dominating `index < len(base)` (or `len(base) > k`)
	// when index is proven non-negative (constant >= 0, unsigned, range >= 0,
	// or a non-negative loop phi starting at >= 0), plus bit-clearing `x &^ 1`
	// and even-length bit-setting `x | 1`.
	proveNonNegLessThanLen := func(id ValueID) bool {
		if !sliceBound {
			return false
		}
		if !indexLessThanLenAtIR(function, id, baseID, access.Block) {
			return false
		}
		if c, ok := constantInt64IR(function, id); ok && c >= 0 && c < length {
			return true
		}
		v := function.Value(id)
		if v != nil && isInteger(v.Type) && !isSigned(v.Type) {
			return true
		}
		if rng := rangeOfValueIR(function, id, state); rng.min != nil && rng.min.Sign() >= 0 {
			return true
		}
		if v != nil && v.Def != nil && v.Def.Operation == IROpPhi && v.Def.Block != nil {
			allNonNeg := len(v.Def.PhiEdges) > 0
			for _, e := range v.Def.PhiEdges {
				if e.Value == id {
					continue
				}
				if c, ok := constantInt64IR(function, e.Value); ok && c >= 0 {
					continue
				}
				ev := function.Value(e.Value)
				if ev != nil && ev.Def != nil && ev.Def.Operation == IROpBinOp && ev.Def.Token == token.ADD && len(ev.Def.Args) == 2 {
					if c, ok := constantInt64IR(function, ev.Def.Args[1]); ok && c >= 1 {
						if p1, p2 := extractMidpointPhis(ev.Def.Args[0]); p1 != nil && p2 != nil && (p1.ID == id || p2.ID == id) {
							continue
						}
					}
				}
				allNonNeg = false
				break
			}
			return allNonNeg
		}
		return false
	}
	if proveNonNegLessThanLen(indexID) {
		if c, ok := constantInt64IR(function, indexID); ok && c >= 0 && c < length {
			return exactRange(big.NewInt(c)), true
		}
		return integerRange{min: new(big.Int), max: big.NewInt(length - 1)}, true
	}
	if sliceBound && index.Def.Operation == IROpBinOp && len(index.Def.Args) == 2 {
		if index.Def.Token == token.AND_NOT {
			if mask, ok := constantInt64IR(function, index.Def.Args[1]); ok && mask >= 0 && proveNonNegLessThanLen(index.Def.Args[0]) {
				return integerRange{min: new(big.Int), max: big.NewInt(length - 1)}, true
			}
		} else if index.Def.Token == token.AND {
			if mask, ok := constantInt64IR(function, index.Def.Args[1]); ok && mask == -2 && proveNonNegLessThanLen(index.Def.Args[0]) {
				return integerRange{min: new(big.Int), max: big.NewInt(length - 1)}, true
			}
		} else if index.Def.Token == token.OR && length%2 == 0 {
			if mask, ok := constantInt64IR(function, index.Def.Args[1]); ok && mask == 1 && proveNonNegLessThanLen(index.Def.Args[0]) {
				return integerRange{min: new(big.Int), max: big.NewInt(length - 1)}, true
			}
		}
	}

	return integerRange{}, false
}

// bindIR attaches the canonical function representation and indexes flow
// snapshots by the corresponding IR instruction. Consumers that plan from
// ModuleIR can then look up the proof state without using an SSA instruction
// as the key.

// flowStateAnalysisAtIR builds the narrow MIR proof view required by unsafe
// intrinsics while the frontend flow analysis still owns the mutable state.
// Source identities stay in this packages.go adapter; the unsafe proof
// routines receive only MIR instructions and values.

// rangeBeforeIR exposes the flow range for one MIR value at one MIR
// instruction. Range facts are still computed by the frontend flow pass, so
// this method performs the narrow source-identity lookup at the packages.go
// boundary and leaves callers with only IR identifiers.
func (analysis *functionAnalysis) rangeBeforeIR(instruction *InstructionIR, id ValueID) integerRange {
	if analysis == nil || analysis.irFunction == nil || instruction == nil {
		return integerRange{}
	}
	value := analysis.irFunction.Value(id)
	if value == nil {
		return integerRange{}
	}
	state, ok := analysis.stateBeforeIR[instruction]
	if !ok {
		return integerRange{}
	}
	return rangeOfValueIR(analysis.irFunction, id, state)
}

// provesNonZeroIR keeps the lowerer on IR identities while consulting the
// frontend flow facts that still use source value keys internally.
func (analysis *functionAnalysis) provesNonZeroIR(id ValueID, instruction *InstructionIR) bool {
	return analysis.provesNonZeroSeenIR(id, instruction, make(map[ValueID]bool))
}

func (analysis *functionAnalysis) provesNonZeroSeenIR(id ValueID, instruction *InstructionIR, seen map[ValueID]bool) bool {
	if analysis == nil || analysis.irFunction == nil || instruction == nil || id == NoValue || seen[id] {
		return false
	}
	seen[id] = true
	fn := analysis.irFunction
	value := fn.Value(id)
	if value == nil {
		return false
	}
	state, ok := analysis.stateBeforeIR[instruction]
	if !ok {
		return false
	}
	if state.nonZero[id] {
		return true
	}
	if rodataSliceElementFieldNonZeroIR(fn, value, analysis.globals, analysis.sizes) {
		return true
	}
	valueRange := rangeOfValueIR(fn, id, state)
	if valueRange.min != nil && valueRange.max != nil && (valueRange.min.Sign() > 0 || valueRange.max.Sign() < 0) {
		return true
	}
	if value.Def == nil {
		return false
	}
	// Widening or same-width integer conversion preserves non-zero.
	if value.Def.Operation == IROpConvert && len(value.Def.Args) == 1 && isInteger(value.Type) {
		if src := fn.Value(value.Def.Args[0]); src != nil && isInteger(src.Type) && scalarWidth(value.Type) >= scalarWidth(src.Type) {
			return analysis.provesNonZeroSeenIR(src.ID, instruction, seen)
		}
	}
	// Bitwise OR with any proven non-zero operand is non-zero.
	if value.Def.Operation == IROpBinOp && value.Def.Token == token.OR && len(value.Def.Args) == 2 && isInteger(value.Type) {
		if analysis.provesNonZeroSeenIR(value.Def.Args[0], instruction, seen) || analysis.provesNonZeroSeenIR(value.Def.Args[1], instruction, seen) {
			return true
		}
	}
	// Right-shift of a normalized non-zero unsigned integer `(y << s) >> k` (k < width)
	// where y is proven non-zero and s = LeadingZeros{,32,64}(y) preserves bit width-1-k.
	if value.Def.Operation == IROpBinOp && value.Def.Token == token.SHR && len(value.Def.Args) == 2 && isInteger(value.Type) && !isSigned(value.Type) {
		if k, ok := constantInt64IR(fn, value.Def.Args[1]); ok && k >= 0 && int(k) < scalarWidth(value.Type) {
			lhs := fn.Value(value.Def.Args[0])
			for lhs != nil && lhs.Def != nil && lhs.Def.Operation == IROpConvert && len(lhs.Def.Args) == 1 &&
				isInteger(lhs.Type) && scalarWidth(lhs.Type) == scalarWidth(value.Type) {
				lhs = fn.Value(lhs.Def.Args[0])
			}
			if lhs != nil && lhs.Def != nil && lhs.Def.Operation == IROpBinOp && lhs.Def.Token == token.SHL && len(lhs.Def.Args) == 2 {
				if isLeadingZerosShiftIR(fn, lhs.Def.Args[1], lhs.Def.Args[0]) && analysis.provesNonZeroSeenIR(lhs.Def.Args[0], instruction, seen) {
					return true
				}
			}
		}
	}
	return false
}

func isLeadingZerosShiftIR(fn *FunctionIR, shiftID, baseID ValueID) bool {
	if fn == nil || shiftID == NoValue || baseID == NoValue {
		return false
	}
	unwrapIntConvert := func(id ValueID) ValueID {
		for range 4 {
			v := fn.Value(id)
			if v == nil || v.Def == nil || v.Def.Operation != IROpConvert || len(v.Def.Args) != 1 || !isInteger(v.Type) {
				break
			}
			src := fn.Value(v.Def.Args[0])
			if src == nil || !isInteger(src.Type) {
				break
			}
			id = src.ID
		}
		return id
	}
	shiftVal := fn.Value(unwrapIntConvert(shiftID))
	if shiftVal == nil || shiftVal.Def == nil || shiftVal.Def.Operation != IROpCall || shiftVal.Def.Call == nil || len(shiftVal.Def.Call.Args) != 1 {
		return false
	}
	pkgPath, name := "", ""
	if callee := shiftVal.Def.Call.StaticCallee; callee != nil {
		pkgPath, name = callee.PkgPath, callee.Name
	} else if ext := shiftVal.Def.Call.StaticExt; ext != nil {
		pkgPath, name = ext.PkgPath, ext.Name
	}
	if pkgPath != "math/bits" {
		return false
	}
	switch name {
	case "LeadingZeros", "LeadingZeros32", "LeadingZeros64":
		return unwrapIntConvert(shiftVal.Def.Call.Args[0]) == unwrapIntConvert(baseID)
	default:
		return false
	}
}

// deriveStringParameterBoundsIR computes bounded string parameters from MIR
// call edges. The SSA-keyed bound map is filled as a temporary lowering view;
// new planning and call discovery use ValueIDs.
func deriveStringParameterBoundsIR(module *ModuleIR, analyses map[*FunctionIR]*functionAnalysis) {
	type callArgument struct {
		caller *functionAnalysis
		value  *ValueIR
	}
	if module == nil {
		return
	}
	parameters := make([]*ValueIR, 0)
	incoming := make(map[*ValueIR][]callArgument)
	for _, function := range module.Functions {
		analysis := analyses[function]
		if analysis == nil {
			continue
		}
		analysis.parameterStringBoundsIR = make(map[ValueID]int64)
		for _, id := range function.Params {
			parameter := function.Value(id)
			if parameter != nil && isStringType(parameter.Type) {
				parameters = append(parameters, parameter)
			}
		}
	}
	for _, caller := range module.Functions {
		analysis := analyses[caller]
		if analysis == nil {
			continue
		}
		for _, block := range caller.Blocks {
			for _, instruction := range block.Instructions {
				if instruction.Operation != IROpCall || instruction.Call == nil || instruction.Call.StaticCallee == nil {
					continue
				}
				callee := instruction.Call.StaticCallee
				if len(instruction.Call.Args) != len(callee.Params) {
					continue
				}
				for index, parameterID := range callee.Params {
					parameter := callee.Value(parameterID)
					if parameter == nil || !isStringType(parameter.Type) {
						continue
					}
					argument := caller.Value(instruction.Call.Args[index])
					incoming[parameter] = append(incoming[parameter], callArgument{caller: analysis, value: argument})
				}
			}
		}
	}

	for pass := 0; pass < maxRangeAnalysisPasses; pass++ {
		changed := false
		for _, parameter := range parameters {
			var maximum int64
			known := false
			for _, argument := range incoming[parameter] {
				bound, ok := boundedStringLengthIR(argument.value, argument.caller, make(map[*ValueIR]bool))
				if !ok || bound > maxScratchpadValueSize {
					continue
				}
				maximum = max(maximum, bound)
				known = true
			}
			if !known || parameter.Function == nil {
				continue
			}
			analysis := analyses[parameter.Function]
			if analysis == nil {
				continue
			}
			previous, exists := analysis.parameterStringBoundsIR[parameter.ID]
			if !exists || maximum > previous {
				analysis.parameterStringBoundsIR[parameter.ID] = maximum
				changed = true
			}
		}
		if !changed {
			break
		}
	}

	valid := make(map[*ValueIR]bool, len(parameters))
	for _, parameter := range parameters {
		analysis := analyses[parameter.Function]
		bound, bounded := int64(0), false
		if analysis != nil {
			bound, bounded = analysis.parameterStringBoundsIR[parameter.ID]
		}
		valid[parameter] = bounded && len(incoming[parameter]) != 0
		for _, argument := range incoming[parameter] {
			callBound, ok := boundedStringLengthIR(argument.value, argument.caller, make(map[*ValueIR]bool))
			if !ok || callBound > bound {
				valid[parameter] = false
			}
		}
	}
	for changed := true; changed; {
		changed = false
		for _, parameter := range parameters {
			if !valid[parameter] {
				continue
			}
			for _, argument := range incoming[parameter] {
				if valueUsesUnboundedStringParameterIR(argument.value, valid, make(map[*ValueIR]bool)) {
					valid[parameter] = false
					changed = true
					break
				}
			}
		}
	}
	for _, parameter := range parameters {
		if valid[parameter] {
			continue
		}
		if analysis := analyses[parameter.Function]; analysis != nil {
			delete(analysis.parameterStringBoundsIR, parameter.ID)
		}
	}
	refreshStringIndexProofsIR(module, analyses)
}

// refreshStringIndexProofsIR reruns string index checks after interprocedural
// parameter bounds have been finalized. Function analyses are built before
// those bounds exist, so an index in a helper can otherwise retain a false
// proof result even when its callers establish a finite byte bound.
func refreshStringIndexProofsIR(module *ModuleIR, analyses map[*FunctionIR]*functionAnalysis) {
	if module == nil {
		return
	}
	for _, function := range module.Functions {
		analysis := analyses[function]
		if analysis == nil {
			continue
		}
		for _, block := range function.Blocks {
			for _, instruction := range block.Instructions {
				if instruction == nil || instruction.Operation != IROpIndex || len(instruction.Args) != 2 {
					continue
				}
				base := function.Value(instruction.Args[0])
				if base == nil || !isStringType(base.Type) {
					continue
				}
				state, ok := analysis.stateBeforeIR[instruction]
				if !ok {
					continue
				}
				indexRange := rangeOfValueIR(function, instruction.Args[1], state)
				proven := analysis.indexValueProofsIR[instruction] ||
					proveIndexIR(function, instruction.Args[0], instruction.Args[1], indexRange, analysis.sizes, analysis)
				if !proven {
					if loopRange, canonical := canonicalStringLoopIndexRangeIR(function, instruction, instruction.Args[0], instruction.Args[1], analysis); canonical {
						proven = proveIndexIR(function, instruction.Args[0], instruction.Args[1], loopRange, analysis.sizes, analysis)
					} else if _, ok := runtimeCheckedSliceIndexRangeIR(function, instruction.Args[0], instruction.Args[1], analysis); ok {
						proven = true
					}
				}
				analysis.indexValueProofsIR[instruction] = proven
			}
		}
	}
}

// canonicalStringLoopIndexRangeIR recognizes a loop whose body is dominated
// by `index := 0; index < len(value); index++`. The branch itself proves every
// body access is below the runtime string length, independent of interval
// widening in the loop state.
func canonicalStringLoopIndexRangeIR(function *FunctionIR, access *InstructionIR, stringID, indexID ValueID, analysis *functionAnalysis) (integerRange, bool) {
	if function == nil || access == nil || access.Block == nil || analysis == nil {
		return integerRange{}, false
	}
	index := function.Value(indexID)
	if index == nil || index.Def == nil || index.Def.Operation != IROpPhi || index.Def.Block == nil || len(index.Def.PhiEdges) != 2 {
		return integerRange{}, false
	}
	header := index.Def.Block
	if len(header.Instructions) == 0 {
		return integerRange{}, false
	}
	branch := header.Instructions[len(header.Instructions)-1]
	if branch == nil || branch.Operation != IROpIf || len(branch.Args) != 1 || len(branch.Targets) != 2 ||
		branch.Targets[0] == nil || !branch.Targets[0].Dominates(access.Block) {
		return integerRange{}, false
	}
	condition := function.Value(branch.Args[0])
	if condition == nil || condition.Def == nil || condition.Def.Operation != IROpBinOp || condition.Def.Token != token.LSS ||
		len(condition.Def.Args) != 2 || condition.Def.Args[0] != indexID {
		return integerRange{}, false
	}
	bound := function.Value(condition.Def.Args[1])
	if bound == nil || bound.Def == nil || bound.Def.Operation != IROpCall || bound.Def.Call == nil ||
		bound.Def.Call.Builtin != "len" || len(bound.Def.Call.Args) != 1 || bound.Def.Call.Args[0] != stringID {
		return integerRange{}, false
	}
	maximum, bounded := boundedStringLengthIR(function.Value(stringID), analysis, make(map[*ValueIR]bool))
	if !bounded || maximum < 0 {
		return integerRange{}, false
	}
	initialFound, backedgeFound := false, false
	for _, edge := range index.Def.PhiEdges {
		if edge.Value == NoValue || edge.Pred == nil {
			return integerRange{}, false
		}
		if initial, constant := constantInt64IR(function, edge.Value); constant && initial == 0 && edge.Pred != header {
			if initialFound {
				return integerRange{}, false
			}
			initialFound = true
			continue
		}
		increment := function.Value(edge.Value)
		if increment == nil || increment.Def == nil || increment.Def.Operation != IROpBinOp || increment.Def.Token != token.ADD ||
			increment.Def.Block != edge.Pred || len(increment.Def.Args) != 2 || !header.Dominates(edge.Pred) {
			return integerRange{}, false
		}
		left, right := increment.Def.Args[0], increment.Def.Args[1]
		if left != indexID {
			left, right = right, left
		}
		one, constant := constantInt64IR(function, right)
		if left != indexID || !constant || one != 1 || backedgeFound {
			return integerRange{}, false
		}
		backedgeFound = true
	}
	if !initialFound || !backedgeFound || maximum == 0 {
		return integerRange{}, false
	}
	return integerRange{min: new(big.Int), max: big.NewInt(maximum - 1)}, true
}

func valueUsesUnboundedStringParameterIR(value *ValueIR, valid map[*ValueIR]bool, seen map[*ValueIR]bool) bool {
	if value == nil || seen[value] {
		return false
	}
	seen[value] = true
	if value.Kind == ValParam && isStringType(value.Type) {
		return !valid[value]
	}
	if value.Def == nil || value.Function == nil {
		return false
	}
	for _, argument := range value.Def.Args {
		if valueUsesUnboundedStringParameterIR(value.Function.Value(argument), valid, seen) {
			return true
		}
	}
	return false
}

func internStringLiteralsFromIR(module *ModuleIR, omitted map[*InstructionIR]bool, rodata *rodataBuilder) (map[string]uint32, error) {
	literals := make(map[string]struct{})
	if module != nil {
		for _, function := range module.Functions {
			if function == nil {
				continue
			}
			for _, block := range function.Blocks {
				for _, instruction := range block.Instructions {
					if omitted[instruction] {
						continue
					}
					for argIdx, id := range instruction.Args {
						if isConstantFoldedStringIndex(instruction, function, argIdx) {
							continue
						}
						value := function.Value(id)
						if value != nil && value.Kind == ValConst && value.Const != nil && value.Const.Kind() == constant.String {
							literals[constant.StringVal(value.Const)] = struct{}{}
						}
					}
				}
			}
		}
	}
	ordered := make([]string, 0, len(literals))
	for literal := range literals {
		ordered = append(ordered, literal)
	}
	sort.Strings(ordered)
	offsets := make(map[string]uint32, len(ordered))
	for _, literal := range ordered {
		offset, err := rodata.Intern(1, []byte(literal))
		if err != nil {
			return nil, err
		}
		offsets[literal] = offset
	}
	return offsets, nil
}

type integerRange struct {
	min *big.Int
	max *big.Int
}

func isZeroRange(value integerRange) bool {
	return value.min != nil && value.max != nil && value.min.Sign() == 0 && value.max.Sign() == 0
}

func refineIntervals(left, right integerRange, operator token.Token) (integerRange, integerRange) {
	newLeft, newRight := copyRange(left), copyRange(right)
	switch operator {
	case token.EQL:
		newLeft = intersectRange(left, right)
		newRight = intersectRange(right, left)
	case token.NEQ:
		if right.min != nil && right.max != nil && right.min.Cmp(right.max) == 0 &&
			newLeft.min != nil && newLeft.max != nil && newLeft.min.Cmp(newLeft.max) < 0 {
			if newLeft.min.Cmp(right.min) == 0 {
				newLeft.min = new(big.Int).Add(newLeft.min, big.NewInt(1))
			} else if newLeft.max.Cmp(right.max) == 0 {
				newLeft.max = new(big.Int).Sub(newLeft.max, big.NewInt(1))
			}
		}
		if left.min != nil && left.max != nil && left.min.Cmp(left.max) == 0 &&
			newRight.min != nil && newRight.max != nil && newRight.min.Cmp(newRight.max) < 0 {
			if newRight.min.Cmp(left.min) == 0 {
				newRight.min = new(big.Int).Add(newRight.min, big.NewInt(1))
			} else if newRight.max.Cmp(left.max) == 0 {
				newRight.max = new(big.Int).Sub(newRight.max, big.NewInt(1))
			}
		}
	case token.LSS:
		newLeft.max = minBig(newLeft.max, new(big.Int).Sub(right.max, big.NewInt(1)))
		newRight.min = maxBig(newRight.min, new(big.Int).Add(left.min, big.NewInt(1)))
	case token.LEQ:
		newLeft.max = minBig(newLeft.max, right.max)
		newRight.min = maxBig(newRight.min, left.min)
	case token.GTR:
		newLeft.min = maxBig(newLeft.min, new(big.Int).Add(right.min, big.NewInt(1)))
		newRight.max = minBig(newRight.max, new(big.Int).Sub(left.max, big.NewInt(1)))
	case token.GEQ:
		newLeft.min = maxBig(newLeft.min, right.min)
		newRight.max = minBig(newRight.max, left.max)
	}
	return newLeft, newRight
}

func inverseComparison(operator token.Token) token.Token {
	switch operator {
	case token.EQL:
		return token.NEQ
	case token.NEQ:
		return token.EQL
	case token.LSS:
		return token.GEQ
	case token.LEQ:
		return token.GTR
	case token.GTR:
		return token.LEQ
	case token.GEQ:
		return token.LSS
	default:
		return operator
	}
}

func reverseComparison(operator token.Token) token.Token {
	switch operator {
	case token.LSS:
		return token.GTR
	case token.LEQ:
		return token.GEQ
	case token.GTR:
		return token.LSS
	case token.GEQ:
		return token.LEQ
	default:
		return operator
	}
}

func fullRange(typ types.Type) integerRange {
	if isBool(typ) {
		return integerRange{min: new(big.Int), max: big.NewInt(1)}
	}
	width := scalarWidth(typ)
	if isSigned(typ) {
		limit := new(big.Int).Lsh(big.NewInt(1), uint(width-1))
		return integerRange{min: new(big.Int).Neg(limit), max: new(big.Int).Sub(limit, big.NewInt(1))}
	}
	max := new(big.Int).Sub(new(big.Int).Lsh(big.NewInt(1), uint(width)), big.NewInt(1))
	return integerRange{min: new(big.Int), max: max}
}

func exactRange(value *big.Int) integerRange {
	return integerRange{min: new(big.Int).Set(value), max: new(big.Int).Set(value)}
}

func copyRange(value integerRange) integerRange {
	if value.min == nil || value.max == nil {
		return integerRange{}
	}
	return integerRange{min: new(big.Int).Set(value.min), max: new(big.Int).Set(value.max)}
}

func clampRange(valueRange integerRange, typ types.Type) integerRange {
	bounds := fullRange(typ)
	clamped := integerRange{min: maxBig(valueRange.min, bounds.min), max: minBig(valueRange.max, bounds.max)}
	if clamped.min.Cmp(clamped.max) > 0 {
		return bounds
	}
	return clamped
}

func joinRange(left, right integerRange, typ types.Type, widen bool) integerRange {
	joined := integerRange{min: minBig(left.min, right.min), max: maxBig(left.max, right.max)}
	if widen {
		bounds := fullRange(typ)
		if left.min.Cmp(joined.min) > 0 {
			joined.min = bounds.min
		}
		if left.max.Cmp(joined.max) < 0 {
			joined.max = bounds.max
		}
	}
	return clampRange(joined, typ)
}

func intersectRange(left, right integerRange) integerRange {
	return integerRange{min: maxBig(left.min, right.min), max: minBig(left.max, right.max)}
}

func addRanges(left, right integerRange, typ types.Type) integerRange {
	result := integerRange{min: new(big.Int).Add(left.min, right.min), max: new(big.Int).Add(left.max, right.max)}
	return checkedRange(result, typ)
}

func subtractRanges(left, right integerRange, typ types.Type) integerRange {
	result := integerRange{min: new(big.Int).Sub(left.min, right.max), max: new(big.Int).Sub(left.max, right.min)}
	return checkedRange(result, typ)
}

func multiplyRanges(left, right integerRange, typ types.Type) integerRange {
	products := []*big.Int{
		new(big.Int).Mul(left.min, right.min),
		new(big.Int).Mul(left.min, right.max),
		new(big.Int).Mul(left.max, right.min),
		new(big.Int).Mul(left.max, right.max),
	}
	minimum, maximum := products[0], products[0]
	for _, product := range products[1:] {
		minimum, maximum = minBig(minimum, product), maxBig(maximum, product)
	}
	return checkedRange(integerRange{min: minimum, max: maximum}, typ)
}

func multiplyRange(value integerRange, factor int64) integerRange {
	return integerRange{
		min: new(big.Int).Mul(value.min, big.NewInt(factor)),
		max: new(big.Int).Mul(value.max, big.NewInt(factor)),
	}
}

func addExactOffset(value integerRange, offset int64) integerRange {
	return integerRange{min: new(big.Int).Add(value.min, big.NewInt(offset)), max: new(big.Int).Add(value.max, big.NewInt(offset))}
}

func addExactRanges(left, right integerRange) integerRange {
	return integerRange{min: new(big.Int).Add(left.min, right.min), max: new(big.Int).Add(left.max, right.max)}
}

func checkedRange(value integerRange, typ types.Type) integerRange {
	bounds := fullRange(typ)
	if value.min.Cmp(bounds.min) < 0 || value.max.Cmp(bounds.max) > 0 {
		return bounds
	}
	return value
}

func convertRange(valueRange integerRange, destination types.Type) integerRange {
	if valueRange.min.Cmp(fullRange(destination).min) >= 0 && valueRange.max.Cmp(fullRange(destination).max) <= 0 {
		return valueRange
	}
	return fullRange(destination)
}

func minBig(left, right *big.Int) *big.Int {
	if left.Cmp(right) <= 0 {
		return new(big.Int).Set(left)
	}
	return new(big.Int).Set(right)
}

func maxBig(left, right *big.Int) *big.Int {
	if left.Cmp(right) >= 0 {
		return new(big.Int).Set(left)
	}
	return new(big.Int).Set(right)
}

func equalRange(left, right integerRange) bool {
	if left.min == nil || left.max == nil || right.min == nil || right.max == nil {
		return left.min == nil && left.max == nil && right.min == nil && right.max == nil
	}
	return left.min.Cmp(right.min) == 0 && left.max.Cmp(right.max) == 0
}

func rangeString(value integerRange) string {
	if value.min == nil || value.max == nil {
		return "unknown"
	}
	return fmt.Sprintf("[%s, %s]", value.min.String(), value.max.String())
}

func indexRangeDescription(value integerRange, typ types.Type) string {
	if equalRange(value, fullRange(typ)) {
		return "unknown"
	}
	return rangeString(value)
}

// constantArrayRangeOmissions identifies SSA work produced for the expression
// of an index-only array range. Go does not evaluate that expression when its
// length is constant. The frontend can still leave dead loads or address
// computations for the expression in SSA, so remove only instructions whose
// results have no uses outside that expression. Calls and receives make the
// length nonconstant and are deliberately excluded. Source positions form a
// coarse candidate set, not a one-to-one AST-to-SSA mapping; the use walk keeps
// any candidate that contributes to an operation outside the range expression.
func constantArrayRangeOmissionsIR(function *FunctionIR, info *types.Info) map[*InstructionIR]bool {
	omitted := make(map[*InstructionIR]bool)
	if function == nil || info == nil {
		return omitted
	}
	var body *ast.BlockStmt
	switch syntax := function.Syntax.(type) {
	case *ast.FuncDecl:
		body = syntax.Body
	case *ast.FuncLit:
		body = syntax.Body
	default:
		return omitted
	}
	if body == nil {
		return omitted
	}
	ast.Inspect(body, func(node ast.Node) bool {
		if node == nil {
			return false
		}
		if _, nested := node.(*ast.FuncLit); nested {
			return false
		}
		rangeStmt, ok := node.(*ast.RangeStmt)
		if !ok || rangeStmt.Value != nil || !isConstantLengthArrayType(info.TypeOf(rangeStmt.X)) || rangeExpressionHasCallOrReceive(rangeStmt.X) {
			return true
		}
		candidates := make(map[*InstructionIR]bool)
		producers := make(map[ValueID]*InstructionIR)
		for _, block := range function.Blocks {
			for _, instruction := range block.Instructions {
				if instruction == nil || !instruction.Position.IsValid() || instruction.Position < rangeStmt.X.Pos() || instruction.Position >= rangeStmt.X.End() {
					continue
				}
				candidates[instruction] = true
				if instruction.ID != NoValue {
					producers[instruction.ID] = instruction
				}
			}
		}
		if len(candidates) == 0 {
			return true
		}
		live := make(map[*InstructionIR]bool)
		worklist := make([]*InstructionIR, 0, len(candidates))
		markLive := func(instruction *InstructionIR) {
			if instruction != nil && candidates[instruction] && !live[instruction] {
				live[instruction] = true
				worklist = append(worklist, instruction)
			}
		}
		for instruction := range candidates {
			if instruction.Operation == IROpStore && rangeLiteralStoreIR(function, instruction, producers, make(map[ValueID]bool)) {
				continue
			}
			if instruction.ID == NoValue {
				markLive(instruction)
				continue
			}
			value := function.Value(instruction.ID)
			if value == nil || len(value.Users) == 0 {
				continue
			}
			for _, user := range value.Users {
				if !candidates[user] && user.Operation != IROpRange {
					markLive(instruction)
					break
				}
			}
		}
		for len(worklist) != 0 {
			instruction := worklist[0]
			worklist = worklist[1:]
			// For an index-only range over a fixed array, the range iterator
			// obtains its length from the type and does not evaluate the source
			// expression. Keep the range operation but do not keep its operands.
			if instruction.Operation == IROpRange {
				continue
			}
			for _, operand := range instruction.Args {
				if producer := producers[operand]; producer != nil {
					markLive(producer)
				}
			}
		}
		for instruction := range candidates {
			if !live[instruction] {
				omitted[instruction] = true
			}
		}
		return true
	})
	return omitted
}

func rangeLiteralStoreIR(function *FunctionIR, store *InstructionIR, candidates map[ValueID]*InstructionIR, seen map[ValueID]bool) bool {
	if function == nil || store == nil || store.Operation != IROpStore || len(store.Args) != 2 {
		return false
	}
	var candidateAddress func(ValueID) bool
	candidateAddress = func(id ValueID) bool {
		if id == NoValue || seen[id] {
			return false
		}
		seen[id] = true
		defer delete(seen, id)
		producer := candidates[id]
		if producer == nil {
			return false
		}
		switch producer.Operation {
		case IROpAlloc:
			return true
		case IROpFieldAddr, IROpIndexAddr, IROpChangeType, IROpConvert:
			if len(producer.Args) == 0 {
				return false
			}
			return candidateAddress(producer.Args[0])
		default:
			return false
		}
	}
	return candidateAddress(store.Args[0])
}

func isConstantLengthArrayType(typ types.Type) bool {
	if typ == nil {
		return false
	}
	switch typ := types.Unalias(typ).Underlying().(type) {
	case *types.Array:
		return true
	case *types.Pointer:
		_, ok := types.Unalias(typ.Elem()).Underlying().(*types.Array)
		return ok
	default:
		return false
	}
}

func rangeExpressionHasCallOrReceive(expression ast.Expr) bool {
	hasCallOrReceive := false
	ast.Inspect(expression, func(node ast.Node) bool {
		if node == nil || hasCallOrReceive {
			return false
		}
		switch node := node.(type) {
		case *ast.CallExpr:
			hasCallOrReceive = true
		case *ast.UnaryExpr:
			hasCallOrReceive = node.Op == token.ARROW
		case *ast.FuncLit:
			return false
		}
		return !hasCallOrReceive
	})
	return hasCallOrReceive
}

type sliceParameterProofAccumulatorIR struct {
	proof       dynamicSliceProofIR
	seen        int
	valid       bool
	initialized bool
}

// nilSliceDescriptorProofIR describes a typed nil slice without claiming that
// it has backing storage. Its zero descriptor is still useful when a nil slice
// crosses a variadic call boundary: the callee receives exact length and
// capacity facts, while backing remains NoValue.
func nilSliceDescriptorProofIR(value *ValueIR) (dynamicSliceProofIR, bool) {
	if value == nil || !value.IsNil() {
		return dynamicSliceProofIR{}, false
	}
	slice, ok := types.Unalias(value.Type).Underlying().(*types.Slice)
	if !ok {
		return dynamicSliceProofIR{}, false
	}
	zero := exactRange(new(big.Int))
	return dynamicSliceProofIR{
		backing: NoValue, element: slice.Elem(), low: copyRange(zero),
		length: copyRange(zero), capacity: copyRange(zero), capacityUpper: 0,
		startOffset: copyRange(zero), backingEnd: copyRange(zero),
	}, true
}

func exactZeroRange(value integerRange) bool {
	return value.min != nil && value.max != nil && value.min.Sign() == 0 && value.max.Sign() == 0
}

func equalParameterSliceProofsIR(left, right map[*ValueIR]dynamicSliceProofIR) bool {
	if len(left) != len(right) {
		return false
	}
	for parameter, a := range left {
		b, ok := right[parameter]
		if !ok || a.backing != b.backing || !types.Identical(a.element, b.element) || a.capacityUpper != b.capacityUpper ||
			!equalRange(a.length, b.length) || !equalRange(a.capacity, b.capacity) || !equalRange(a.backingEnd, b.backingEnd) {
			return false
		}
	}
	return true
}

func deriveSliceParameterProofsIR(module *ModuleIR, analyses map[*FunctionIR]*functionAnalysis) map[*FunctionIR]map[*ValueIR]dynamicSliceProofIR {
	accumulators := make(map[*FunctionIR]map[*ValueIR]*sliceParameterProofAccumulatorIR)
	accumulatorFor := func(function *FunctionIR, parameter *ValueIR) *sliceParameterProofAccumulatorIR {
		byParameter := accumulators[function]
		if byParameter == nil {
			byParameter = make(map[*ValueIR]*sliceParameterProofAccumulatorIR)
			accumulators[function] = byParameter
		}
		accumulator := byParameter[parameter]
		if accumulator == nil {
			accumulator = &sliceParameterProofAccumulatorIR{valid: true}
			byParameter[parameter] = accumulator
		}
		return accumulator
	}
	if module == nil {
		return nil
	}
	for _, edge := range module.CallEdges {
		if edge == nil || edge.Caller == nil || edge.Callee == nil || edge.CallSite == nil ||
			(edge.Kind != CallDirect && edge.Kind != CallInterface) || len(edge.Arguments) != len(edge.Callee.Params) {
			continue
		}
		callerAnalysis := analyses[edge.Caller]
		if callerAnalysis == nil {
			continue
		}
		_, hasState := callerAnalysis.stateBeforeIR[edge.CallSite]
		for index, parameterID := range edge.Callee.Params {
			parameter := edge.Callee.Value(parameterID)
			if parameter == nil || !supportedSliceParameterType(parameter.Type) {
				continue
			}
			accumulator := accumulatorFor(edge.Callee, parameter)
			accumulator.seen++
			if !hasState {
				accumulator.valid = false
				continue
			}
			argument := edge.Caller.Value(edge.Arguments[index])
			proof, ok := dynamicSliceProofForValueIR(argument, callerAnalysis)
			if !ok {
				proof, ok = nilSliceDescriptorProofIR(argument)
			}
			emptyWithoutBacking := ok && proof.backing == NoValue && proof.capacityUpper == 0 &&
				exactZeroRange(proof.low) && exactZeroRange(proof.length) && exactZeroRange(proof.capacity) &&
				exactZeroRange(proof.startOffset) && exactZeroRange(proof.backingEnd)
			if !ok || (!emptyWithoutBacking && (proof.backing == NoValue || proof.capacityUpper <= 0)) || proof.length.min == nil || proof.length.max == nil ||
				proof.capacity.min == nil || proof.capacity.max == nil || proof.backingEnd.max == nil || proof.length.min.Sign() < 0 ||
				proof.capacity.min.Sign() < 0 || !proof.capacity.max.IsInt64() || !proof.backingEnd.max.IsInt64() {
				accumulator.valid = false
				continue
			}
			sliceType, ok := types.Unalias(parameter.Type).Underlying().(*types.Slice)
			if !ok {
				accumulator.valid = false
				continue
			}
			element := sliceType.Elem()
			stride := callerAnalysis.sizes.Sizeof(element)
			if stride < 0 || (stride == 0 && !emptyWithoutBacking) ||
				(stride > 0 && proof.capacityUpper > maxStackBytes/stride) ||
				proof.capacity.max.Int64() > proof.capacityUpper || proof.length.max.Cmp(proof.capacity.min) > 0 {
				accumulator.valid = false
				continue
			}
			if !emptyWithoutBacking {
				proof.backing = parameter.ID
			}
			proof.element = element
			proof.low = exactRange(big.NewInt(0))
			proof.startOffset = exactRange(big.NewInt(0))
			proof.backingEnd = copyRange(proof.capacity)
			if !accumulator.initialized {
				accumulator.proof = proof
				accumulator.initialized = true
				continue
			}
			if !types.Identical(types.Unalias(accumulator.proof.element), types.Unalias(proof.element)) {
				accumulator.valid = false
				continue
			}
			accumulator.proof.length = joinRange(accumulator.proof.length, proof.length, types.Typ[types.Int], false)
			accumulator.proof.capacity = joinRange(accumulator.proof.capacity, proof.capacity, types.Typ[types.Int], false)
			accumulator.proof.capacityUpper = max(accumulator.proof.capacityUpper, proof.capacityUpper)
			if accumulator.proof.backing == NoValue && proof.backing != NoValue {
				accumulator.proof.backing = parameter.ID
			}
			accumulator.proof.backingEnd = copyRange(accumulator.proof.capacity)
		}
	}
	result := make(map[*FunctionIR]map[*ValueIR]dynamicSliceProofIR)
	for function, byParameter := range accumulators {
		for parameter, accumulator := range byParameter {
			if !accumulator.valid || !accumulator.initialized || accumulator.seen == 0 {
				continue
			}
			if result[function] == nil {
				result[function] = make(map[*ValueIR]dynamicSliceProofIR)
			}
			result[function][parameter] = accumulator.proof
		}
	}
	return result
}

// exactStringLengthSSA keeps constant string length analysis on the Go frontend
// side of the MIR boundary. Backend passes use exactStringLength on ValueIR.

type pointerKind uint8

const (
	pointerUnknown pointerKind = iota
	pointerStack
	pointerGlobalData
	pointerMapValue
	pointerContext
	pointerOwnedObject
	pointerArena
	pointerKernel
)

type kernelPointerProof struct {
	projection *kernelProjection
	trusted    bool
	nonNil     bool
}

func entryParameterProofsIR(function *FunctionIR, plan *entryABIPlan) (map[*ValueIR]dynamicSliceProofIR, map[*ValueIR]kernelPointerProof) {
	if function == nil || plan == nil {
		return nil, nil
	}
	var slices map[*ValueIR]dynamicSliceProofIR
	var kernels map[*ValueIR]kernelPointerProof
	for _, param := range plan.params {
		if param.sourceIndex < 0 || param.sourceIndex >= len(function.Params) {
			continue
		}
		parameter := function.Value(function.Params[param.sourceIndex])
		if parameter == nil || parameter.Kind != ValParam {
			continue
		}
		if param.projection != nil {
			if kernels == nil {
				kernels = make(map[*ValueIR]kernelPointerProof)
			}
			kernels[parameter] = kernelPointerProof{
				projection: param.projection,
				trusted:    true,
				nonNil:     !param.nullable,
			}
		}
		if param.role == paramRoleVariadic {
			if sliceType, ok := types.Unalias(param.typ).Underlying().(*types.Slice); ok {
				if slices == nil {
					slices = make(map[*ValueIR]dynamicSliceProofIR)
				}
				count := int64(param.variadicCount)
				slices[parameter] = dynamicSliceProofIR{
					backing:       parameter.ID,
					element:       sliceType.Elem(),
					low:           exactRange(big.NewInt(0)),
					length:        exactRange(big.NewInt(count)),
					capacity:      exactRange(big.NewInt(count)),
					capacityUpper: count,
					startOffset:   exactRange(big.NewInt(0)),
					backingEnd:    exactRange(big.NewInt(count)),
				}
			}
		}
		if param.kernelPointer == "Task" {
			if kernels == nil {
				kernels = make(map[*ValueIR]kernelPointerProof)
			}
			kernels[parameter] = kernelPointerProof{
				projection: &taskProjection,
				// bindTrampolineParam accepts this marker only after matching the
				// source parameter against a BTF task_struct pointer. Preserve that
				// entry provenance, while retaining the nullable check below.
				trusted: isBTFStructPointerNamed(param.reference, "task_struct"),
				nonNil:  !param.nullable,
			}
		}
		if param.kernelPointer == "BinaryParameters" {
			if kernels == nil {
				kernels = make(map[*ValueIR]kernelPointerProof)
			}
			kernels[parameter] = kernelPointerProof{
				projection: &binaryParametersProjection,
				trusted:    true,
				nonNil:     !param.nullable,
			}
		}
	}
	return slices, kernels
}

func deriveKernelParameterProofsIR(module *ModuleIR, analyses map[*FunctionIR]*functionAnalysis) map[*FunctionIR]map[*ValueIR]kernelPointerProof {
	results := make(map[*FunctionIR]map[*ValueIR]kernelPointerProof)
	rejected := make(map[*ValueIR]bool)
	if module == nil {
		return results
	}
	for _, edge := range module.CallEdges {
		if edge == nil || edge.Callee == nil || edge.Caller == nil || edge.CallSite == nil || edge.Kind != CallDirect {
			continue
		}
		callee := edge.Callee
		caller := analyses[edge.Caller]
		for index, parameterID := range callee.Params {
			parameter := callee.Value(parameterID)
			if parameter == nil || rejected[parameter] {
				continue
			}
			interfaceType := module.InterfaceParamIR[parameter]
			isKernelInterfaceParam := interfaceType != nil && isKernelFilePointerType(interfaceType, module.SourcePackagePath)
			if !isPointerType(parameter.Type) && !isKernelInterfaceParam {
				continue
			}

			var proof kernelPointerProof
			if caller != nil && index < len(edge.Arguments) {
				argument := edge.Caller.Value(edge.Arguments[index])
				if pointer, ok := caller.pointerAtIR(argument, edge.CallSite); ok && pointer.kind == pointerKernel && pointer.kernel != nil {
					if pointer.kernel.Identifies(parameter.Type, module.SourcePackagePath) ||
						(isKernelInterfaceParam && pointer.kernel == &kernelFileProjection) {
						state := caller.stateBeforeIR[edge.CallSite]
						proof = kernelPointerProof{
							projection: pointer.kernel,
							trusted:    pointer.trusted,
							nonNil:     isNonNilValueIR(argument, pointer, state),
						}
					}
				}
			}

			prior, known := results[callee][parameter]
			if proof.projection == nil || known && prior.projection != proof.projection {
				delete(results[callee], parameter)
				rejected[parameter] = true
				continue
			}
			if results[callee] == nil {
				results[callee] = make(map[*ValueIR]kernelPointerProof)
			}
			if known {
				proof.trusted = proof.trusted && prior.trusted
				proof.nonNil = proof.nonNil && prior.nonNil
			}
			results[callee][parameter] = proof
		}
	}
	return results
}

func isNonNilValueIR(value *ValueIR, pointer pointerFactIR, state flowStateIR) bool {
	if value == nil {
		return false
	}
	if state.nonNil[value.ID] {
		return true
	}
	return pointer.origin != NoValue && state.nonNil[pointer.origin]
}

func (analysis *functionAnalysis) pointerAtIR(value *ValueIR, instruction *InstructionIR) (pointerFactIR, bool) {
	if analysis == nil || value == nil || instruction == nil {
		return pointerFactIR{}, false
	}
	state, ok := analysis.stateBeforeIR[instruction]
	if !ok {
		return pointerFactIR{}, false
	}
	fact, ok := state.pointers[value.ID]
	return fact, ok
}

func (analysis *functionAnalysis) hasStackPointerIR(value *ValueIR, instruction *InstructionIR, accessSize int64) bool {
	pointer, ok := analysis.pointerAtIR(value, instruction)
	if !ok || pointer.kind != pointerStack || pointer.allocation == NoValue && !pointer.externalStack ||
		pointer.offset.min == nil || pointer.offset.min.Sign() < 0 || pointer.extent < accessSize ||
		pointer.allocationExtent <= 0 || accessSize <= 0 || pointer.offset.max == nil {
		return false
	}
	end := new(big.Int).Add(pointer.offset.max, big.NewInt(accessSize))
	return end.Cmp(big.NewInt(pointer.allocationExtent)) <= 0
}

func (analysis *functionAnalysis) hasGlobalPointerIR(value *ValueIR, instruction *InstructionIR, accessSize int64) bool {
	pointer, ok := analysis.pointerAtIR(value, instruction)
	if !ok || pointer.kind != pointerGlobalData || pointer.global == nil || pointer.offset.min == nil || pointer.offset.max == nil ||
		pointer.offset.min.Sign() < 0 || pointer.extent < accessSize || pointer.allocationExtent <= 0 || accessSize <= 0 {
		return false
	}
	end := new(big.Int).Add(pointer.offset.max, big.NewInt(accessSize))
	return end.Cmp(big.NewInt(pointer.allocationExtent)) <= 0
}

func (analysis *functionAnalysis) hasAddressPointerIR(value *ValueIR, instruction *InstructionIR, accessSize int64) bool {
	if analysis == nil || value == nil || instruction == nil || accessSize <= 0 {
		return false
	}
	if analysis.hasStackPointerIR(value, instruction, accessSize) || analysis.hasGlobalPointerIR(value, instruction, accessSize) {
		return true
	}
	pointer, ok := analysis.pointerAtIR(value, instruction)
	if !ok || pointer.invalidated || (pointer.kind != pointerMapValue && pointer.kind != pointerOwnedObject && pointer.kind != pointerArena) ||
		pointer.extent < accessSize || pointer.offset.min == nil || pointer.offset.max == nil || pointer.offset.min.Sign() < 0 ||
		pointer.allocationExtent < accessSize || pointer.offset.max.Cmp(big.NewInt(pointer.allocationExtent-accessSize)) > 0 {
		return false
	}
	state := analysis.stateBeforeIR[instruction]
	if !state.nonNil[value.ID] && (pointer.origin == NoValue || !state.nonNil[pointer.origin]) {
		return false
	}
	return true
}

func isAddressablePointerKind(kind pointerKind) bool {
	return kind == pointerStack || kind == pointerGlobalData || kind == pointerMapValue || kind == pointerOwnedObject || kind == pointerArena
}

func rangesOverlap(leftOffset, leftSize, rightOffset, rightSize int64) bool {
	return leftOffset < rightOffset+rightSize && rightOffset < leftOffset+leftSize
}

func gcd(left, right int) int {
	if left <= 0 {
		return right
	}
	if right <= 0 {
		return left
	}
	for right != 0 {
		left, right = right, left%right
	}
	return left
}

type memoryEffects struct {
	writePacket bool
}

// buildAnalyzerModuleIR assembles the analyzer's package-local source graph at
// the SSA boundary and returns only its typed MIR representation to analysis.go.
// Unlike BuildModuleIR, it does not specialize function-valued parameters: the
// analyzer follows every statically visible callback target itself.

func validateAnalyzerResourcePlanIR(module *ModuleIR, sources sourcePackageMap, path string) error {
	_, err := planResourcesIR(module, sources, path)
	return err
}

func validateAnalyzerMutexFlowIR(function *FunctionIR, flow *functionAnalysis, resources map[string]mapResource, path string, fset *token.FileSet, contract programContract) error {
	if function == nil || !functionHasSyncMutexCallsIR(function) {
		return nil
	}
	if function.Source == nil {
		return FormatError("sync.Mutex analysis requires source type information")
	}
	if flow == nil {
		return FormatError("sync.Mutex analysis requires MIR flow state")
	}
	return validateSyncMutexFlowIR(function, function.Blocks, resources, path, fset, contract, flow)
}

func functionHasSyncMutexCallsIR(function *FunctionIR) bool {
	if function == nil {
		return false
	}
	for _, block := range function.Blocks {
		for _, instruction := range block.Instructions {
			if instruction == nil || instruction.Call == nil ||
				(instruction.Operation != IROpCall && instruction.Operation != IROpDefer) {
				continue
			}
			if _, ok := syncMutexOperationIR(instruction.Call); ok {
				return true
			}
		}
	}
	return false
}


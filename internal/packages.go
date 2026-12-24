// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package internal

import (
	"context"
	"errors"
	"fmt"
	"go/ast"
	"go/constant"
	"go/parser"
	"go/token"
	"go/types"
	"log/slog"
	"math"
	"math/big"
	"os"
	pathpkg "path"
	"path/filepath"
	"sort"
	"strconv"
	"strings"
	"sync"
	"time"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/asm"
	"github.com/cilium/ebpf/btf"
	"golang.org/x/tools/go/analysis"
	"golang.org/x/tools/go/analysis/passes/buildssa"
	"golang.org/x/tools/go/gcexportdata"
	"golang.org/x/tools/go/packages"
	"golang.org/x/tools/go/ssa"
	"golang.org/x/tools/go/ssa/ssautil"
)

// ssaFunctionPackagePath is used only while loading or walking frontend
// functions that have not yet been associated with a FunctionIR.
func ssaFunctionPackagePath(function *ssa.Function) string {
	if function == nil {
		return ""
	}
	if function.Pkg != nil && function.Pkg.Pkg != nil {
		return function.Pkg.Pkg.Path()
	}
	if object, ok := function.Object().(*types.Func); ok && object.Pkg() != nil {
		return object.Pkg().Path()
	}
	return ""
}

func (layout *globalLayout) bindGlobals(module *ModuleIR) {
	if layout == nil {
		return
	}
	layout.bindModuleGlobals(module)
}

func (layout *globalLayout) resolveNetipInitializer(global *GlobalIR) (any, error) {
	if layout == nil || global == nil {
		return nil, FormatError("netip global requires a constant MustParse initializer")
	}
	return netipInitializer(global, layout.module)
}

// programArrayInvocationSource is used during frontend reachability, before
// the call has an InstructionIR and the canonical programArrayInvocationIR
// can classify it.
func programArrayInvocationSource(call *ssa.Call, packagePath string) bool {
	if call == nil || call.Call.IsInvoke() || !supportedProgramArraySignature(call.Call.Signature(), packagePath) {
		return false
	}
	current := call.Call.Value
	seen := make(map[ssa.Value]bool)
	for current != nil && !seen[current] {
		seen[current] = true
		switch value := current.(type) {
		case *ssa.ChangeType:
			current = value.X
		case *ssa.Convert:
			current = value.X
		case *ssa.MultiConvert:
			current = value.X
		case *ssa.UnOp:
			if value.Op != token.MUL {
				return false
			}
			current = value.X
		case *ssa.IndexAddr:
			return isProgramArrayType(value.X.Type(), packagePath)
		default:
			return false
		}
	}
	return false
}

// planGlobalDataFromModuleIR consumes the compilation module directly. It
// finds other package entry points that may mutate globals from the loaded
// source package, without requiring the caller to project reachable MIR
// functions back to frontend SSA functions.
func planGlobalDataFromModuleIR(sources sourcePackageMap, module *ModuleIR, packageModified map[*types.Var]bool, ruraqPackagePath string) (*globalLayout, error) {
	layout := newGlobalLayout()
	var root *sourcePackage
	for _, source := range sources {
		if source.root {
			root = source
			break
		}
	}
	if root == nil || root.Types == nil || root.TypesInfo == nil || root.TypesSizes == nil {
		layout.bindGlobals(module)
		for global := range referencedPackageGlobalsIR(module) {
			layout.markUsed(global)
		}
		if len(layout.usedIR) != 0 {
			return nil, FormatError("ruraq: package global layout is unavailable")
		}
		return layout, nil
	}

	layout.bindGlobals(module)
	layout.usedIR = referencedPackageGlobalsIR(module)
	for global := range layout.usedIR {
		layout.markUsed(global)
	}
	return planGlobalDataIR(layout, module, packageModified, sources, root, ruraqPackagePath)
}

func globalModificationFunctions(loaded *compilePackage, sources sourcePackageMap, root *sourcePackage, packagePath string) ([]*ssa.Function, error) {
	known := make(map[*ssa.Function]bool)
	var queue []*ssa.Function
	var result []*ssa.Function
	directives, _ := parsePackageDirectives(root.Package, packagePath)
	packages := loaded.ssaPackageMap()
	rootSSA := packages[root.Types]
	if rootSSA != nil {
		var names []string
		for name := range rootSSA.Members {
			names = append(names, name)
		}
		sort.Strings(names)
		for _, name := range names {
			function, ok := rootSSA.Members[name].(*ssa.Function)
			if !ok || function.Parent() != nil {
				continue
			}
			object, ok := function.Object().(*types.Func)
			if !ok {
				continue
			}
			_, directed := directives.entries[object]
			if directed || entryContext(object, packagePath) != "" {
				queue = append(queue, function)
			}
		}
	}
	for len(queue) != 0 {
		function := queue[0]
		queue = queue[1:]
		if function == nil || known[function] {
			continue
		}
		if err := loaded.ensureFunctionBuilt(function); err != nil {
			return nil, err
		}
		known[function] = true
		result = append(result, function)
		for _, block := range reachableBlocks(function) {
			for _, instruction := range block.Instrs {
				call, ok := instruction.(*ssa.Call)
				if !ok {
					continue
				}
				callee := call.Call.StaticCallee()
				if callee == nil || callee.Pkg == nil || sources[callee.Pkg.Pkg] == nil || packages[callee.Pkg.Pkg] == nil {
					continue
				}
				queue = append(queue, callee)
			}
		}
	}
	return result, nil
}

func findPackageByPath(roots []*packages.Package, pkgPath string) *packages.Package {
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

// hydrationState maintains a single shared ssa.Program and type universe for
// on-demand hydration of export-data-only packages (Go stdlib or cached
// modules) during one reachableModuleIR invocation.
type hydrationState struct {
	fset     *token.FileSet
	roots    []*packages.Package
	program  *ssa.Program
	typePkgs map[string]*types.Package
	ssaPkgs  map[string]*ssa.Package
	sources  map[string]*sourcePackage
	instSeq  int
}

func newHydrationState(roots []*packages.Package, fset *token.FileSet) *hydrationState {
	if fset == nil {
		fset = token.NewFileSet()
	}
	typePkgs := make(map[string]*types.Package)
	packages.Visit(roots, func(pkg *packages.Package) bool {
		if pkg != nil && pkg.PkgPath != "" && pkg.Types != nil {
			if _, exists := typePkgs[pkg.PkgPath]; !exists {
				typePkgs[pkg.PkgPath] = pkg.Types
			}
		}
		return true
	}, nil)
	return &hydrationState{
		fset:     fset,
		roots:    roots,
		program:  ssa.NewProgram(fset, ssa.InstantiateGenerics),
		typePkgs: typePkgs,
		ssaPkgs:  make(map[string]*ssa.Package),
		sources:  make(map[string]*sourcePackage),
	}
}

func (h *hydrationState) addDepStubs(pkg *types.Package, visited map[*types.Package]bool) {
	if pkg == nil || visited[pkg] {
		return
	}
	visited[pkg] = true
	for _, imp := range pkg.Imports() {
		h.addDepStubs(imp, visited)
	}
	if h.program.Package(pkg) == nil {
		h.program.CreatePackage(pkg, nil, nil, true)
	}
}

func (h *hydrationState) hydratePackage(pkgPath string) (*sourcePackage, *ssa.Package, error) {
	if ssaPkg, ok := h.ssaPkgs[pkgPath]; ok {
		return h.sources[pkgPath], ssaPkg, nil
	}
	orig := findPackageByPath(h.roots, pkgPath)
	if orig == nil || len(orig.CompiledGoFiles) == 0 {
		h.ssaPkgs[pkgPath] = nil
		return nil, nil, FormatError("ruraq: source files for %s are unavailable", pkgPath)
	}
	cp := *orig
	cp.Fset = h.fset
	// Reuse the existing loaded *types.Package universe for all imports so
	// types.Identical holds across hydrated packages and the root graph.
	mergedImports := make(map[string]*packages.Package, len(orig.Imports))
	for impPath, impPkg := range orig.Imports {
		if impPkg == nil {
			continue
		}
		impCopy := *impPkg
		if shared := h.typePkgs[impPath]; shared != nil {
			impCopy.Types = shared
		}
		mergedImports[impPath] = &impCopy
	}
	cp.Imports = mergedImports
	if err := typecheckLoadedRoot(&cp, nil); err != nil {
		h.ssaPkgs[pkgPath] = nil
		return nil, nil, err
	}
	if cp.IllTyped {
		h.ssaPkgs[pkgPath] = nil
		return nil, nil, FormatError("ruraq: hydrate %s failed typecheck: %v", pkgPath, cp.Errors)
	}
	visited := map[*types.Package]bool{cp.Types: true}
	for _, imp := range cp.Types.Imports() {
		h.addDepStubs(imp, visited)
	}
	ssaPkg := h.program.CreatePackage(cp.Types, cp.Syntax, cp.TypesInfo, true)
	ssaPkg.Build()
	srcPkg := &sourcePackage{
		Package:      &cp,
		fileVersions: cp.TypesInfo.FileVersions,
	}
	if cp.Module != nil {
		srcPkg.moduleGoVersion = cp.Module.GoVersion
	}
	h.ssaPkgs[pkgPath] = ssaPkg
	h.sources[pkgPath] = srcPkg
	return srcPkg, ssaPkg, nil
}

func sameHydratedPkg(a, b *types.Package) bool {
	if a == b {
		return true
	}
	if a == nil || b == nil {
		return false
	}
	return a.Path() == b.Path()
}

func sameHydratedType(a, b types.Type, seen map[[2]types.Type]bool) bool {
	if a == b {
		return true
	}
	if a == nil || b == nil {
		return false
	}
	a, b = types.Unalias(a), types.Unalias(b)
	if types.Identical(a, b) {
		return true
	}
	key := [2]types.Type{a, b}
	if seen[key] {
		return true
	}
	seen[key] = true
	switch ta := a.(type) {
	case *types.Named:
		tb, ok := b.(*types.Named)
		if !ok || ta.Obj() == nil || tb.Obj() == nil {
			return false
		}
		if ta.Obj().Name() != tb.Obj().Name() || !sameHydratedPkg(ta.Obj().Pkg(), tb.Obj().Pkg()) {
			return false
		}
		argsA, argsB := ta.TypeArgs(), tb.TypeArgs()
		if argsA.Len() != argsB.Len() {
			return false
		}
		for i := range argsA.Len() {
			if !sameHydratedType(argsA.At(i), argsB.At(i), seen) {
				return false
			}
		}
		return sameHydratedType(ta.Underlying(), tb.Underlying(), seen)
	case *types.Pointer:
		tb, ok := b.(*types.Pointer)
		return ok && sameHydratedType(ta.Elem(), tb.Elem(), seen)
	case *types.Slice:
		tb, ok := b.(*types.Slice)
		return ok && sameHydratedType(ta.Elem(), tb.Elem(), seen)
	case *types.Array:
		tb, ok := b.(*types.Array)
		return ok && ta.Len() == tb.Len() && sameHydratedType(ta.Elem(), tb.Elem(), seen)
	case *types.Map:
		tb, ok := b.(*types.Map)
		return ok && sameHydratedType(ta.Key(), tb.Key(), seen) && sameHydratedType(ta.Elem(), tb.Elem(), seen)
	case *types.Chan:
		tb, ok := b.(*types.Chan)
		return ok && ta.Dir() == tb.Dir() && sameHydratedType(ta.Elem(), tb.Elem(), seen)
	case *types.Tuple:
		tb, ok := b.(*types.Tuple)
		if !ok || ta.Len() != tb.Len() {
			return false
		}
		for i := range ta.Len() {
			if !sameHydratedType(ta.At(i).Type(), tb.At(i).Type(), seen) {
				return false
			}
		}
		return true
	case *types.Signature:
		tb, ok := b.(*types.Signature)
		if !ok || ta.Variadic() != tb.Variadic() {
			return false
		}
		if (ta.Recv() == nil) != (tb.Recv() == nil) {
			return false
		}
		if ta.Recv() != nil && !sameHydratedType(ta.Recv().Type(), tb.Recv().Type(), seen) {
			return false
		}
		return sameHydratedType(ta.Params(), tb.Params(), seen) && sameHydratedType(ta.Results(), tb.Results(), seen)
	case *types.Struct:
		tb, ok := b.(*types.Struct)
		if !ok || ta.NumFields() != tb.NumFields() {
			return false
		}
		for i := range ta.NumFields() {
			fa, fb := ta.Field(i), tb.Field(i)
			if fa.Name() != fb.Name() || fa.Embedded() != fb.Embedded() || ta.Tag(i) != tb.Tag(i) {
				return false
			}
			if !sameHydratedType(fa.Type(), fb.Type(), seen) {
				return false
			}
		}
		return true
	case *types.Interface:
		tb, ok := b.(*types.Interface)
		if !ok || ta.NumMethods() != tb.NumMethods() {
			return false
		}
		for i := range ta.NumMethods() {
			ma, mb := ta.Method(i), tb.Method(i)
			if ma.Name() != mb.Name() || !sameHydratedType(ma.Type(), mb.Type(), seen) {
				return false
			}
		}
		return true
	case *types.TypeParam:
		tb, ok := b.(*types.TypeParam)
		return ok && ta.Index() == tb.Index()
	}
	return false
}

func sameHydratedSignature(a, b *types.Signature) bool {
	if a == nil || b == nil {
		return a == b
	}
	return sameHydratedType(a, b, make(map[[2]types.Type]bool))
}

func identicalParamAndResultTypes(a, b *types.Signature) bool {
	if a == nil || b == nil || a.Variadic() != b.Variadic() ||
		a.Params().Len() != b.Params().Len() || a.Results().Len() != b.Results().Len() {
		return false
	}
	seen := make(map[[2]types.Type]bool)
	for i := range a.Params().Len() {
		if !sameHydratedType(a.Params().At(i).Type(), b.Params().At(i).Type(), seen) {
			return false
		}
	}
	for i := range a.Results().Len() {
		if !sameHydratedType(a.Results().At(i).Type(), b.Results().At(i).Type(), seen) {
			return false
		}
	}
	return true
}

func (h *hydrationState) resolveMethod(ssaPkg *ssa.Package, target *ssa.Function) *ssa.Function {
	if ssaPkg == nil || target == nil || target.Signature == nil || target.Signature.Recv() == nil {
		return nil
	}
	recvType := types.Unalias(target.Signature.Recv().Type())
	isPtr := false
	if ptr, ok := recvType.(*types.Pointer); ok {
		isPtr = true
		recvType = types.Unalias(ptr.Elem())
	}
	named, ok := recvType.(*types.Named)
	if !ok || named.Obj() == nil {
		return nil
	}
	obj := ssaPkg.Pkg.Scope().Lookup(named.Obj().Name())
	if obj == nil {
		return nil
	}
	hydratedRecv := obj.Type()
	if isPtr {
		hydratedRecv = types.NewPointer(hydratedRecv)
	}
	methodName := target.Name()
	if fnObj, ok := target.Object().(*types.Func); ok && fnObj.Name() != "" {
		methodName = fnObj.Name()
	}
	sel := types.NewMethodSet(hydratedRecv).Lookup(ssaPkg.Pkg, methodName)
	if sel == nil {
		return nil
	}
	fn := h.program.MethodValue(sel)
	if fn == nil {
		return nil
	}
	if len(fn.Blocks) == 0 {
		h.program.Build()
	}
	if identicalParamAndResultTypes(fn.Signature, target.Signature) {
		return fn
	}
	return nil
}

func (h *hydrationState) instantiateGeneric(ssaPkg *ssa.Package, target *ssa.Function) *ssa.Function {
	if ssaPkg == nil || target == nil || target.Origin() == nil || len(target.TypeArgs()) == 0 {
		return nil
	}
	originName := target.Origin().Name()
	if originObj, ok := target.Origin().Object().(*types.Func); ok && originObj.Name() != "" {
		originName = originObj.Name()
	}
	if ssaPkg.Func(originName) == nil {
		return nil
	}
	// Synthesize a tiny type-checked instantiation stub inside the shared
	// hydration ssa.Program so x/tools/go/ssa instantiates the generic body
	// natively with full go/types identity.
	h.instSeq++
	pkgName := fmt.Sprintf("ruraq_inst_%d", h.instSeq)
	imports := map[string]string{ssaPkg.Pkg.Path(): "_target"}
	var impCounter int
	typeExpr := func(t types.Type) (string, bool) {
		var format func(types.Type) (string, bool)
		format = func(typ types.Type) (string, bool) {
			typ = types.Unalias(typ)
			switch u := typ.(type) {
			case *types.Basic:
				return u.Name(), true
			case *types.Slice:
				elem, ok := format(u.Elem())
				return "[]" + elem, ok
			case *types.Array:
				elem, ok := format(u.Elem())
				return fmt.Sprintf("[%d]%s", u.Len(), elem), ok
			case *types.Pointer:
				elem, ok := format(u.Elem())
				return "*" + elem, ok
			case *types.Named:
				if u.Obj() == nil {
					return "", false
				}
				if u.Obj().Pkg() == nil {
					return u.Obj().Name(), true
				}
				p := u.Obj().Pkg().Path()
				alias, exists := imports[p]
				if !exists {
					impCounter++
					alias = fmt.Sprintf("_p%d", impCounter)
					imports[p] = alias
				}
				return alias + "." + u.Obj().Name(), true
			default:
				return "", false
			}
		}
		return format(t)
	}
	argStrs := make([]string, len(target.TypeArgs()))
	for i, ta := range target.TypeArgs() {
		s, ok := typeExpr(ta)
		if !ok {
			return nil
		}
		argStrs[i] = s
	}
	var src strings.Builder
	fmt.Fprintf(&src, "package %s\n", pkgName)
	for p, alias := range imports {
		fmt.Fprintf(&src, "import %s %q\n", alias, p)
	}
	fmt.Fprintf(&src, "var _fn = _target.%s[%s]\n", originName, strings.Join(argStrs, ", "))

	file, err := parser.ParseFile(h.fset, pkgName+".go", src.String(), parser.SkipObjectResolution)
	if err != nil {
		return nil
	}
	impMap := make(map[string]*types.Package, len(imports))
	for p := range imports {
		if p == ssaPkg.Pkg.Path() {
			impMap[p] = ssaPkg.Pkg
		} else if existing := h.typePkgs[p]; existing != nil {
			impMap[p] = existing
		}
	}
	info := &types.Info{
		Types:      make(map[ast.Expr]types.TypeAndValue),
		Defs:       make(map[*ast.Ident]types.Object),
		Uses:       make(map[*ast.Ident]types.Object),
		Implicits:  make(map[ast.Node]types.Object),
		Instances:  make(map[*ast.Ident]types.Instance),
		Scopes:     make(map[ast.Node]*types.Scope),
		Selections: make(map[*ast.SelectorExpr]*types.Selection),
	}
	conf := &types.Config{
		Importer: hydrationImporter(impMap),
	}
	stubTypes, err := conf.Check(pkgName, h.fset, []*ast.File{file}, info)
	if err != nil || stubTypes == nil {
		return nil
	}
	visited := map[*types.Package]bool{stubTypes: true}
	for _, imp := range stubTypes.Imports() {
		h.addDepStubs(imp, visited)
	}
	stubSSA := h.program.CreatePackage(stubTypes, []*ast.File{file}, info, true)
	stubSSA.Build()
	// Locate the instantiated function in stubSSA's init function.
	initFn := stubSSA.Func("init")
	if initFn == nil {
		return nil
	}
	for _, blk := range initFn.Blocks {
		for _, inst := range blk.Instrs {
			for _, op := range inst.Operands(nil) {
				if op == nil || *op == nil {
					continue
				}
				if fn, ok := (*op).(*ssa.Function); ok && fn.Origin() != nil && fn.Origin().Name() == originName {
					if len(fn.Blocks) == 0 {
						h.program.Build()
					}
					if len(fn.Blocks) > 0 && identicalParamAndResultTypes(fn.Signature, target.Signature) {
						return fn
					}
				}
			}
		}
	}
	return nil
}

type hydrationImporter map[string]*types.Package

func (m hydrationImporter) Import(path string) (*types.Package, error) {
	if pkg, ok := m[path]; ok && pkg != nil {
		return pkg, nil
	}
	return nil, fmt.Errorf("hydration importer: package %q not in loaded universe", path)
}

func (h *hydrationState) resolveFunction(ssaPkg *ssa.Package, target *ssa.Function) *ssa.Function {
	if ssaPkg == nil || target == nil {
		return nil
	}
	if len(target.TypeArgs()) > 0 && target.Origin() != nil {
		return h.instantiateGeneric(ssaPkg, target)
	}
	if target.Signature != nil && target.Signature.Recv() != nil {
		return h.resolveMethod(ssaPkg, target)
	}
	if target.Signature != nil && target.Signature.Recv() == nil {
		if fn := ssaPkg.Func(target.Name()); fn != nil && sameHydratedSignature(fn.Signature, target.Signature) {
			return fn
		}
	}
	if obj, ok := target.Object().(*types.Func); ok && obj.Type() != nil {
		if sig, ok := obj.Type().(*types.Signature); ok && sig.Recv() == nil {
			if fn := ssaPkg.Func(obj.Name()); fn != nil && sameHydratedSignature(fn.Signature, sig) {
				return fn
			}
		}
	}
	return nil
}

// reachableModuleIR is the compiler frontend boundary for entry-point
// reachability and BuildModuleIR. Its result is entirely MIR keyed.
func (compiler *Compiler) reachableModuleIR(loaded *compilePackage, entry *types.Func, ruraqPackagePath string, sources sourcePackageMap) (*ModuleIR, map[*FunctionIR][]*FunctionIR, map[*types.Var]bool, error) {
	started := time.Now()
	logger := compiler.log(PhaseMIR)
	if loaded == nil || entry == nil || entry.Pkg() == nil {
		return nil, nil, nil, FormatError("ruraq: entry has no loaded source package")
	}
	if _, err := loaded.buildSSA(); err != nil {
		return nil, nil, nil, err
	}
	entryPackage := loaded.ssaPackage(entry.Pkg())
	if entryPackage == nil {
		return nil, nil, nil, FormatError("ruraq: could not construct SSA for entry %q", entry.Name())
	}
	frontendEntry, ok := entryPackage.Members[entry.Name()].(*ssa.Function)
	if !ok || frontendEntry.Object() != entry {
		return nil, nil, nil, FormatError("ruraq: could not construct SSA for entry %q", entry.Name())
	}
	if err := loaded.ensureFunctionBuilt(frontendEntry); err != nil {
		return nil, nil, nil, err
	}
	activeSources := make(sourcePackageMap, len(sources))
	for k, v := range sources {
		activeSources[k] = v
	}
	hydration := newHydrationState(loaded.loaded, loaded.root.Fset)
	hydratedAliases := make(map[*ssa.Function]*ssa.Function)
	activeBuild := func(fn *ssa.Function) error {
		if fn != nil && fn.Prog == hydration.program {
			return nil
		}
		return loaded.ensureFunctionBuilt(fn)
	}
	planning := frontendPlanningState{
		boundedRecursion:    make(map[*ssa.Call]boundedRecursiveCall),
		interfaceParamTypes: make(map[*ssa.Parameter]types.Type),
		hydratedAliases:     hydratedAliases,
	}
	hydrate := func(callee *ssa.Function) (*ssa.Function, bool) {
		depPath := ssaFunctionPackagePath(callee)
		if depPath == "" || depPath == ruraqPackagePath || depPath == "ruraq.dev" {
			return nil, false
		}
		srcPkg, ssaPkg, err := hydration.hydratePackage(depPath)
		if err != nil || ssaPkg == nil {
			return nil, false
		}
		if srcPkg != nil && srcPkg.Types != nil {
			activeSources[srcPkg.Types] = srcPkg
			sources[srcPkg.Types] = srcPkg
		}
		resolved := hydration.resolveFunction(ssaPkg, callee)
		if resolved == nil || len(resolved.Blocks) == 0 {
			return nil, false
		}
		hydratedAliases[callee] = resolved
		return resolved, true
	}
	reachable, sourcePaths, err := compiler.reachableFunctionsWithPlanning(frontendEntry, ruraqPackagePath, activeSources, &planning, activeBuild, hydrate)
	if err != nil {
		return nil, nil, nil, err
	}
	if logger.Enabled(context.Background(), slog.LevelDebug) {
		logger.Debug("reachable resolved", "entry", entry.Name(), "funcs", len(reachable), "duration_ms", time.Since(started).Milliseconds())
	}
	module, builder, err := buildModuleIRFrontendWithAliases(reachable, activeSources, ruraqPackagePath, hydratedAliases)
	if err != nil {
		return nil, nil, nil, err
	}
	if err := bindFrontendModulePlansIR(module, builder, &planning); err != nil {
		return nil, nil, nil, err
	}
	bindStaticReaderAtParameterTypesIR(module)
	bindXDPFragmentReadAtExternalCalls(module)
	bindDynamicObjectInterfaceExternalCalls(module)
	linkExternalGenericOriginsIR(module)
	paths := make(map[*FunctionIR][]*FunctionIR, len(sourcePaths))
	for function, sourcePath := range sourcePaths {
		functionIR := builder.functionForSSA(function)
		if functionIR == nil {
			continue
		}
		path := make([]*FunctionIR, 0, len(sourcePath))
		for _, sourceFunction := range sourcePath {
			if pathFunction := builder.functionForSSA(sourceFunction); pathFunction != nil {
				path = append(path, pathFunction)
			}
		}
		paths[functionIR] = path
	}
	var packageModified map[*types.Var]bool
	skippedGlobalScan := true
	for _, source := range sources {
		if !source.root {
			continue
		}
		if hasOrdinaryPackageGlobalsIR(module, ruraqPackagePath) {
			skippedGlobalScan = false
			packageModified, err = loaded.packageGlobalMutationFact(sources, source, ruraqPackagePath)
			if err != nil {
				return nil, nil, nil, err
			}
		}
		break
	}
	if logger.Enabled(context.Background(), slog.LevelDebug) {
		values := 0
		for _, function := range module.Functions {
			if function != nil && len(function.Values) > 0 {
				values += len(function.Values) - 1
			}
		}
		logger.Debug("module IR built", "entry", entry.Name(), "funcs", len(module.Functions), "values", values, "skipped_global_scan", skippedGlobalScan, "duration_ms", time.Since(started).Milliseconds())
	}
	return module, paths, packageModified, nil
}

func (loaded *compilePackage) packageGlobalMutationFact(sources sourcePackageMap, root *sourcePackage, packagePath string) (map[*types.Var]bool, error) {
	loaded.mutationMu.Lock()
	defer loaded.mutationMu.Unlock()
	if loaded.mutationsOK {
		return loaded.mutations, loaded.mutationErr
	}
	functions, err := globalModificationFunctions(loaded, sources, root, packagePath)
	if err == nil && len(functions) != 0 {
		var module *ModuleIR
		module, err = buildModuleIRWithOptions(functions, sources, packagePath, true)
		if err == nil {
			globals := modifiedPackageGlobalsIR(module.Functions)
			loaded.mutations = make(map[*types.Var]bool, len(globals))
			for global, modified := range globals {
				if modified && global != nil && global.Object != nil {
					loaded.mutations[global.Object] = true
				}
			}
		}
	}
	if loaded.mutations == nil {
		loaded.mutations = make(map[*types.Var]bool)
	}
	loaded.mutationErr = err
	loaded.mutationsOK = true
	return loaded.mutations, loaded.mutationErr
}

// bindSourceInterfaceParametersIR carries frontend call-site specializations
// onto their exact MIR parameter values. The builder is the only boundary that
// still knows both identities, so resolve each parameter there rather than
// matching names or signatures after translation.
func bindSourceInterfaceParametersIR(module *ModuleIR, builder *moduleIRBuilder, parameters map[*ssa.Parameter]types.Type) {
	if module == nil || builder == nil || len(parameters) == 0 {
		return
	}
	builder.interfaceParamTypes = parameters
	if module.InterfaceParamIR == nil {
		module.InterfaceParamIR = make(map[*ValueIR]types.Type, len(parameters))
	}
	for sourceParameter, concrete := range parameters {
		if sourceParameter == nil || concrete == nil || sourceParameter.Parent() == nil {
			continue
		}
		function := builder.functionForSSA(sourceParameter.Parent())
		if function == nil {
			continue
		}
		parameter := function.Value(builder.valueID(function, sourceParameter))
		if parameter != nil && parameter.Kind == ValParam {
			module.InterfaceParamIR[parameter] = concrete
		}
	}
}

// bindFrontendModulePlansIR applies source identities to the already-built
// MIR. SSA identities are used only in this adapter while both frontend and
// translated objects are available; the compiler receives the resulting
// InstructionIR- and ValueIR-keyed plans.
func bindFrontendModulePlansIR(module *ModuleIR, builder *moduleIRBuilder, planning *frontendPlanningState) error {
	if module == nil || builder == nil || planning == nil {
		return FormatError("ruraq: cannot bind frontend plans without a completed module")
	}
	bindSourceInterfaceParametersIR(module, builder, planning.interfaceParamTypes)
	builder.boundedRecursion = planning.boundedRecursion
	for _, owner := range module.Functions {
		if owner == nil {
			continue
		}
		source := builder.sources[owner]
		if source == nil {
			continue
		}
		for _, block := range planning.reachableBlocks(source) {
			for _, instruction := range block.Instrs {
				call, ok := instruction.(*ssa.Call)
				if ok {
					if plan, planned := planning.boundedRecursion[call]; planned && len(plan.results) != 0 {
						value := owner.Value(builder.valueID(owner, call))
						if value == nil || value.Def == nil {
							return FormatError("ruraq: recursive call in %s has no MIR instruction", owner.RelName)
						}
						callIR := value.Def
						module.BoundedRecursionIR[callIR] = plan
						if owner.BoundedRecursionIR == nil {
							owner.BoundedRecursionIR = make(map[*InstructionIR]boundedRecursiveCall)
						}
						owner.BoundedRecursionIR[callIR] = plan
						maximum := plan.minInput + int64(len(plan.results)-1)
						module.Proofs = append(module.Proofs, ProofWitness{
							Rule: ProofBoundedResource, Function: qualifiedFunctionIR(owner),
							Position: callIR.Position, Subject: "bounded recursive call",
							Reason: fmt.Sprintf("argument range [%d, %d] was exhaustively evaluated; maximum recursive depth is %d and the call expands to %d finite cases", plan.minInput, maximum, plan.maxDepth, len(plan.results)),
						})
					}
					if call.Call.IsInvoke() {
						if err := builder.addCallEdges(owner, instruction); err != nil {
							return err
						}
					}
				}
			}
		}
	}
	if len(planning.boundedRecursion) != 0 {
		kept := module.CallEdges[:0]
		for _, edge := range module.CallEdges {
			if edge != nil {
				if _, planned := module.BoundedRecursionIR[edge.CallSite]; planned {
					continue
				}
			}
			kept = append(kept, edge)
		}
		module.CallEdges = kept
		for _, function := range module.Functions {
			if function == nil {
				continue
			}
			keptCalls := function.Calls[:0]
			for _, edge := range function.Calls {
				if edge != nil {
					if _, planned := module.BoundedRecursionIR[edge.CallSite]; planned {
						continue
					}
				}
				keptCalls = append(keptCalls, edge)
			}
			function.Calls = keptCalls
		}
	}
	return VerifyModuleIR(module)
}

// bindStaticReaderAtParameterTypesIR fills in closed-world io.ReaderAt
// parameter types from direct calls that the frontend did not specialize.
// It accepts a parameter only when every reachable call site supplies the
// same concrete, assignable type; unresolved or mixed call sites stay dynamic.
func bindStaticReaderAtParameterTypesIR(module *ModuleIR) {
	if module == nil || len(module.Functions) == 0 {
		return
	}
	if module.InterfaceParamIR == nil {
		module.InterfaceParamIR = make(map[*ValueIR]types.Type)
	}

	for range len(module.Functions) {
		candidates := make(map[*ValueIR]types.Type)
		seen := make(map[*ValueIR]bool)
		unresolved := make(map[*ValueIR]bool)
		ambiguous := make(map[*ValueIR]bool)
		for _, caller := range module.Functions {
			if caller == nil {
				continue
			}
			for _, block := range caller.Blocks {
				for _, instruction := range block.Instructions {
					if instruction == nil || instruction.Operation != IROpCall || instruction.Call == nil ||
						instruction.Call.IsInvoke || instruction.Call.StaticCallee == nil {
						continue
					}
					target := instruction.Call.StaticCallee
					for index, argument := range instruction.Call.Args {
						if index >= len(target.Params) {
							break
						}
						parameter := target.Value(target.Params[index])
						if parameter == nil || !isSpecializableIOInterfaceType(parameter.Type) || module.InterfaceParamIR[parameter] != nil {
							continue
						}
						seen[parameter] = true
						concrete := objectConcreteType(module, caller, argument, make(map[ValueID]bool))
						if concrete == nil || isSpecializableIOInterfaceType(concrete) || !types.AssignableTo(concrete, parameter.Type) {
							unresolved[parameter] = true
							continue
						}
						if prior := candidates[parameter]; prior != nil &&
							!types.Identical(types.Unalias(prior), types.Unalias(concrete)) {
							ambiguous[parameter] = true
							continue
						}
						candidates[parameter] = concrete
					}
				}
			}
		}

		changed := false
		for parameter, concrete := range candidates {
			if !seen[parameter] || unresolved[parameter] || ambiguous[parameter] || module.InterfaceParamIR[parameter] != nil {
				continue
			}
			module.InterfaceParamIR[parameter] = concrete
			changed = true
		}
		if !changed {
			return
		}
	}
}

// linkExternalGenericOriginsIR preserves generic origin metadata when the
// generic declaration itself is outside the entry's reachable call graph.
// The origin is metadata only and is not added to the executable module.
func linkExternalGenericOriginsIR(module *ModuleIR) {
	if module == nil {
		return
	}
	for _, function := range module.Functions {
		if function == nil || function.Origin != nil || function.OriginExt == nil || len(function.TypeArgs) == 0 {
			continue
		}
		origin := function.OriginExt
		function.Origin = &FunctionIR{
			Name: origin.Name, RelName: origin.RelName, PkgPath: origin.PkgPath,
			Signature: origin.Signature, Object: origin.Object,
			TypeArgs: append([]types.Type(nil), origin.TypeArgs...), TypeParams: origin.TypeParams,
			Synthetic: origin.Synthetic,
		}
	}
}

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
	source := function.Source
	if source == nil {
		return qualifiedFunctionIR(function)
	}
	if source.root && source.Name != "" && (function.PkgPath == "command-line-arguments" || source.Module == nil || source.Module.Path != sourcePackagePath) {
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
// Range analysis is performed on the temporary ModuleIR built here. The plan
// remains keyed by the source *ssa.Call only long enough for the next frontend
// reachability pass to hand it to BuildModuleIR, which translates it to an
// InstructionIR-keyed plan before compiler passes consume it.
func (compiler *Compiler) planBoundedRecursiveCalls(functions []*ssa.Function, cycle []callEdge, packageSources sourcePackageMap, planning *frontendPlanningState) int {
	module, builder, err := buildModuleIRFrontend(functions, packageSources, compiler.sourcePackagePath)
	if err != nil {
		return 0
	}
	if err := VerifyModuleIR(module); err != nil {
		return 0
	}
	cycleIR := make([]*CallEdgeIR, 0, len(cycle))
	for _, edge := range cycle {
		caller := builder.functionForSSA(edge.caller)
		callee := builder.functionForSSA(edge.callee)
		call := builder.instructionForSSA(caller, edge.call)
		if caller == nil || callee == nil || call == nil {
			return 0
		}
		for _, candidate := range caller.Calls {
			if candidate != nil && candidate.CallSite == call && candidate.Callee == callee {
				cycleIR = append(cycleIR, candidate)
				break
			}
		}
	}
	plansIR := planBoundedRecursiveCallsIR(module, cycleIR)
	if len(plansIR) == 0 {
		return 0
	}
	plans := make(map[*ssa.Call]boundedRecursiveCall, len(plansIR))
	for instruction, plan := range plansIR {
		if instruction == nil || instruction.Block == nil || instruction.Block.Function == nil {
			return 0
		}
		source, ok := sourceInstructionForIR(builder, instruction.Block.Function, instruction).(*ssa.Call)
		if !ok || source == nil {
			return 0
		}
		plans[source] = plan
	}
	for call, plan := range plans {
		planning.boundedRecursion[call] = plan
	}
	return len(plans)
}

// Compiler owns the source-package cache for a batch of compilations. Package
// loads and SSA function builds are synchronized independently so concurrent
// callers can share immutable frontend state without serializing compilation.
type Compiler struct {
	mu                sync.Mutex
	sourcePackagePath string
	logger            *slog.Logger
	packages          map[compilePackageKey]*compilePackage
	loading           map[compilePackageKey]*compilePackageLoad
	packageLoads      int
}

type compilePackageLoad struct {
	done   chan struct{}
	loaded *compilePackage
	err    error
}

// frontendPlanningState holds source identities only while packages.go walks
// the frontend call graph. reachableModuleIR translates its completed plans
// onto ModuleIR before returning to compilation.
type frontendPlanningState struct {
	blocks              map[*ssa.Function][]*ssa.BasicBlock
	boundedRecursion    map[*ssa.Call]boundedRecursiveCall
	interfaceParamTypes map[*ssa.Parameter]types.Type
	hydratedAliases     map[*ssa.Function]*ssa.Function
}

func (planning *frontendPlanningState) reachableBlocks(function *ssa.Function) []*ssa.BasicBlock {
	if planning == nil || function == nil {
		return nil
	}
	if planning.blocks == nil {
		planning.blocks = make(map[*ssa.Function][]*ssa.BasicBlock)
	}
	if blocks, ok := planning.blocks[function]; ok {
		return blocks
	}
	blocks := reachableBlocks(function)
	planning.blocks[function] = blocks
	return blocks
}

type compilePackageKey struct {
	dir       string
	buildTags string
}

type compilePackage struct {
	loaded           []*packages.Package
	root             *packages.Package
	sources          sourcePackageMap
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

func (loaded *compilePackage) recordToleratedFuncs(tolerated map[*ast.FuncDecl]bool) {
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

// AnalyzerSSARequirements lists the analysis passes needed to build the
// frontend SSA consumed by the compiler analyzer.
func AnalyzerSSARequirements() []*analysis.Analyzer {
	return []*analysis.Analyzer{buildssa.Analyzer}
}

// Analyzer checks exported BPF entries and their reachable Go helpers.
var Analyzer = &analysis.Analyzer{
	Name:     "ruraq",
	Doc:      "check ruraq hook signatures, packet access, resources and kernel ownership",
	Requires: AnalyzerSSARequirements(),
	Run:      runAnalyzer,
}

// analyzerFunctions obtains functions from buildssa. Its no-return facts can
// truncate control flow after an intrinsic's userspace panic, so rebuild the
// package only when that synthetic panic appears.
func analyzerFunctions(pass *analysis.Pass) []*ssa.Function {
	ssaResult, ok := pass.ResultOf[buildssa.Analyzer].(*buildssa.SSA)
	if !ok {
		return nil
	}
	functions := ssaResult.SrcFuncs
	for _, function := range functions {
		for _, block := range function.Blocks {
			if len(block.Instrs) == 0 {
				continue
			}
			if _, ok := block.Instrs[len(block.Instrs)-1].(*ssa.Panic); !ok {
				continue
			}
			program := ssa.NewProgram(pass.Fset, 0)
			for _, imported := range pass.Pkg.Imports() {
				program.CreatePackage(imported, nil, nil, true)
			}
			pkg := program.CreatePackage(pass.Pkg, pass.Files, pass.TypesInfo, false)
			pkg.Build()
			var result []*ssa.Function
			for _, candidate := range functions {
				object, ok := candidate.Object().(*types.Func)
				if !ok || candidate.Parent() != nil {
					continue
				}
				if rebuilt := program.FuncValue(object); rebuilt != nil {
					result = append(result, rebuilt)
				}
			}
			return result
		}
	}
	return functions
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
		logger:            slog.New(slog.DiscardHandler),
		packages:          make(map[compilePackageKey]*compilePackage),
		loading:           make(map[compilePackageKey]*compilePackageLoad),
	}
}

// SetLogger replaces the compiler's logger. A nil logger disables output.
func (compiler *Compiler) SetLogger(logger *slog.Logger) {
	if compiler == nil {
		return
	}
	if logger == nil {
		logger = slog.New(slog.DiscardHandler)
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
		logger = slog.New(slog.DiscardHandler)
	}
	return logger.With("phase", string(phase))
}

func (compiler *Compiler) currentLogger() *slog.Logger {
	if compiler == nil {
		return slog.New(slog.DiscardHandler)
	}
	compiler.mu.Lock()
	logger := compiler.logger
	compiler.mu.Unlock()
	if logger == nil {
		return slog.New(slog.DiscardHandler)
	}
	return logger
}

// PackageLoadCount reports the number of frontend package loads performed by this compiler.
func (compiler *Compiler) PackageLoadCount() int {
	compiler.mu.Lock()
	defer compiler.mu.Unlock()
	return compiler.packageLoads
}

// CachedPackageCount reports the number of source contexts retained by this compiler.
func (compiler *Compiler) CachedPackageCount() int {
	compiler.mu.Lock()
	defer compiler.mu.Unlock()
	return len(compiler.packages)
}

func (compiler *Compiler) loadPackage(absPath string, buildTags []string) (*compilePackage, error) {
	started := time.Now()
	logger := compiler.log(PhaseLoad)
	key := compilePackageKeyFor(filepath.Dir(absPath), buildTags)
	compiler.mu.Lock()
	if compiler.packages == nil {
		compiler.packages = make(map[compilePackageKey]*compilePackage)
	}
	if compiler.loading == nil {
		compiler.loading = make(map[compilePackageKey]*compilePackageLoad)
	}
	if loaded := compiler.packages[key]; loaded != nil {
		compiler.mu.Unlock()
		if logger.Enabled(context.Background(), slog.LevelInfo) {
			pkg := ""
			if loaded.root != nil {
				pkg = loaded.root.PkgPath
			}
			logger.Info("package loaded", "pkg", pkg, "cache_hit", true, "duration_ms", time.Since(started).Milliseconds())
		}
		return loaded, nil
	}
	if pending := compiler.loading[key]; pending != nil {
		compiler.mu.Unlock()
		<-pending.done
		if pending.err == nil && logger.Enabled(context.Background(), slog.LevelInfo) {
			pkg := ""
			if pending.loaded != nil && pending.loaded.root != nil {
				pkg = pending.loaded.root.PkgPath
			}
			logger.Info("package loaded", "pkg", pkg, "cache_hit", true, "duration_ms", time.Since(started).Milliseconds())
		}
		return pending.loaded, pending.err
	}
	pending := &compilePackageLoad{done: make(chan struct{})}
	compiler.loading[key] = pending
	compiler.mu.Unlock()

	loadedPackages, err := loadCompilePackages(absPath, buildTags, compiler.sourcePackagePath)
	var loaded *compilePackage
	if err == nil {
		loaded = &compilePackage{loaded: loadedPackages}
		if len(loadedPackages) == 1 {
			loaded.root = loadedPackages[0]
			loaded.sources = newSourcePackageMap(loadedPackages)
		}
	}

	compiler.mu.Lock()
	if err == nil {
		if cached := compiler.packages[key]; cached != nil {
			loaded = cached
		} else {
			compiler.packages[key] = loaded
			compiler.packageLoads++
		}
	}
	pending.loaded = loaded
	pending.err = err
	delete(compiler.loading, key)
	close(pending.done)
	compiler.mu.Unlock()
	if err == nil && logger.Enabled(context.Background(), slog.LevelInfo) {
		pkg := ""
		if loaded != nil && loaded.root != nil {
			pkg = loaded.root.PkgPath
		}
		logger.Info("package loaded", "pkg", pkg, "cache_hit", false, "duration_ms", time.Since(started).Milliseconds())
	}
	return loaded, err
}

func compilePackageKeyFor(dir string, buildTags []string) compilePackageKey {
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
	return compilePackageKey{
		dir:       filepath.Clean(dir),
		buildTags: strings.Join(uniqueTags, "\x00"),
	}
}

func (loaded *compilePackage) buildSSA() (*ssa.Package, error) {
	if loaded == nil || loaded.root == nil {
		return nil, FormatError("ruraq: source file does not identify one package")
	}
	loaded.ssaMu.Lock()
	defer loaded.ssaMu.Unlock()
	if loaded.ssaPackages == nil {
		var program *ssa.Program
		var packages []*ssa.Package
		if packagesHaveSourceDependencies(loaded.loaded) {
			discardIntrinsicDependencySyntax(loaded.loaded)
			restore := swapToleratedSyntaxBodies(loaded.loaded, loaded.toleratedFuncs)
			program, packages = ssautil.AllPackages(loaded.loaded, ssa.InstantiateGenerics)
			restore()
		} else {
			program, packages = ssaPackagesFromExportData(loaded.loaded, loaded.toleratedFuncs)
		}
		if program == nil || len(packages) == 0 {
			return nil, FormatError("ruraq: could not construct package SSA")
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
	root := loaded.ssaByTypes[loaded.root.Types]
	if root == nil {
		return nil, FormatError("ruraq: could not construct SSA for package %s", loaded.root.PkgPath)
	}
	return root, nil
}

// discardIntrinsicDependencySyntax keeps the partial syntax parsed solely for
// compiler directives out of SSA package construction. Those packages are
// represented by complete export-data types and have no user subprogram bodies.
func discardIntrinsicDependencySyntax(roots []*packages.Package) {
	rootSet := make(map[*packages.Package]bool, len(roots))
	for _, root := range roots {
		if root != nil {
			rootSet[root] = true
		}
	}
	packages.Visit(roots, nil, func(pkg *packages.Package) {
		if pkg != nil && !rootSet[pkg] && pkg.PkgPath == "ruraq.dev" {
			pkg.Syntax = nil
			pkg.TypesInfo = nil
		}
	})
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

func swapToleratedSyntaxBodies(roots []*packages.Package, tolerated map[*ast.FuncDecl]bool) func() {
	if len(tolerated) == 0 {
		return func() {}
	}
	type savedSyntax struct {
		pkg      *packages.Package
		syntax   []*ast.File
		illTyped bool
	}
	var saved []savedSyntax
	packages.Visit(roots, nil, func(pkg *packages.Package) {
		if pkg == nil || len(pkg.Syntax) == 0 {
			return
		}
		stripped := ssaSyntaxWithoutToleratedBodies(pkg.Syntax, tolerated)
		saved = append(saved, savedSyntax{pkg: pkg, syntax: pkg.Syntax, illTyped: pkg.IllTyped})
		pkg.Syntax = stripped
		pkg.IllTyped = false
	})
	return func() {
		for _, item := range saved {
			item.pkg.Syntax = item.syntax
			item.pkg.IllTyped = item.illTyped
		}
	}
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

func (loaded *compilePackage) ssaPackage(pkg *types.Package) *ssa.Package {
	if loaded == nil || pkg == nil {
		return nil
	}
	loaded.ssaMu.Lock()
	defer loaded.ssaMu.Unlock()
	return loaded.ssaByTypes[pkg]
}

func (loaded *compilePackage) ssaPackageMap() map[*types.Package]*ssa.Package {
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

func (loaded *compilePackage) ensureFunctionBuilt(function *ssa.Function) error {
	if loaded == nil || function == nil {
		return FormatError("ruraq: cannot build a nil SSA function")
	}
	loaded.ssaMu.Lock()
	defer loaded.ssaMu.Unlock()
	if loaded.ssaPackages == nil {
		return FormatError("ruraq: SSA package was released before function build")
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
		return FormatError("ruraq: SSA function %q has no owning package", function.Name())
	}
	if !loaded.builtSSAPackages[owner] {
		// x/tools/go/ssa exposes Package.Build, not Function.Build. Build each
		// source package once and keep the graph for subsequent package entries.
		owner.Build()
		loaded.builtSSAPackages[owner] = true
		if loaded.root != nil && owner.Pkg == loaded.root.Types {
			loaded.ssaBuilt = true
		}
	}
	return nil
}

func (loaded *compilePackage) releaseSSA() {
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

// ReleaseSSA drops cached frontend graphs owned by compiler. Call it after a
// batch when the compiler will not be reused; compile methods retain SSA so
// repeated entries from one source package can share lazily built functions.
func (compiler *Compiler) ReleaseSSA() {
	if compiler == nil {
		return
	}
	compiler.mu.Lock()
	loaded := make([]*compilePackage, 0, len(compiler.packages))
	for _, pkg := range compiler.packages {
		loaded = append(loaded, pkg)
	}
	compiler.mu.Unlock()
	for _, pkg := range loaded {
		pkg.releaseSSA()
	}
}

// sourcePackage keeps package identity and version metadata together. File
// versions are keyed by the exact syntax nodes returned by go/packages, while
// the module Go directive remains separate package metadata. In particular,
// neither value is inferred from an SSA function, which may not have source.
type sourcePackage struct {
	*packages.Package
	moduleGoVersion string
	fileVersions    map[*ast.File]string
	root            bool
}

type sourcePackageMap map[*types.Package]*sourcePackage

func newSourcePackageMap(roots []*packages.Package) sourcePackageMap {
	sources := make(sourcePackageMap)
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
		sources[pkg.Types] = &sourcePackage{
			Package:         pkg,
			moduleGoVersion: moduleGoVersion,
			fileVersions:    fileVersions,
			root:            root,
		}
	})
	return sources
}

func (source *sourcePackage) fileGoVersion(file *ast.File) (string, bool) {
	if source == nil {
		return "", false
	}
	version, ok := source.fileVersions[file]
	return version, ok
}

func (source *sourcePackage) fileGoVersionForNode(node ast.Node) (string, bool) {
	if source == nil || node == nil || !node.Pos().IsValid() || !node.End().IsValid() {
		return "", false
	}
	for _, file := range source.Syntax {
		if node.Pos() >= file.Pos() && node.End() <= file.End() {
			return source.fileGoVersion(file)
		}
	}
	return "", false
}

func functionSyntax(function *ssa.Function) ast.Node {
	if function == nil {
		return nil
	}
	if syntax := function.Syntax(); syntax != nil {
		return syntax
	}
	if len(function.TypeArgs()) == 0 {
		return nil
	}
	origin := function.Origin()
	if origin == nil || origin == function {
		return nil
	}
	return origin.Syntax()
}

func sourcePackageForFunction(function *ssa.Function, packageSources sourcePackageMap) *sourcePackage {
	if function == nil {
		return nil
	}
	if function.Pkg != nil && function.Pkg.Pkg != nil {
		if source := packageSources[function.Pkg.Pkg]; source != nil {
			return source
		}
	}
	if object := function.Object(); object != nil && object.Pkg() != nil {
		if source := packageSources[object.Pkg()]; source != nil {
			return source
		}
	}
	if origin := function.Origin(); origin != nil && origin != function {
		return sourcePackageForFunction(origin, packageSources)
	}
	return nil
}

func compilationSourceFilesIR(functions []*FunctionIR, sourceRoot string) []string {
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
		for _, path := range source.CompiledGoFiles {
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

func loadCompilePackages(absPath string, buildTags []string, ruraqPackagePath string) ([]*packages.Package, error) {
	return loadGoPackages(filepath.Dir(absPath), []string{"."}, buildTags, nil, ruraqPackagePath)
}

func loadGoPackages(dir string, patterns, buildTags []string, overlay map[string][]byte, ruraqPackagePath string) ([]*packages.Package, error) {
	absDir, err := filepath.Abs(dir)
	if err != nil {
		return nil, WrapError("resolve package directory", err)
	}
	if len(patterns) == 0 {
		patterns = []string{"."}
	}
	load := func(mode packages.LoadMode) ([]*packages.Package, error) {
		config := &packages.Config{
			Mode:    mode | packages.NeedTypesSizes | packages.NeedModule | packages.NeedEmbedFiles | packages.NeedEmbedPatterns,
			Dir:     absDir,
			Tests:   false,
			Overlay: overlay,
			ParseFile: func(fset *token.FileSet, filename string, source []byte) (*ast.File, error) {
				return parser.ParseFile(fset, filename, source, parser.AllErrors|parser.ParseComments|parser.SkipObjectResolution)
			},
		}
		if len(buildTags) != 0 {
			config.BuildFlags = []string{"-tags=" + strings.Join(buildTags, ",")}
		}
		return packages.Load(config, patterns...)
	}
	const exportDataMode = packages.NeedName | packages.NeedFiles | packages.NeedCompiledGoFiles |
		packages.NeedImports | packages.NeedDeps | packages.NeedExportFile
	roots, err := load(exportDataMode)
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
	imports := make(map[string]*types.Package)
	for _, root := range roots {
		if root != nil {
			rootSet[root] = true
			if root.Module != nil && root.Module.Main {
				mainModules[root.Module.Path] = true
			}
		}
	}
	state := make(map[*packages.Package]uint8)
	var visit func(*packages.Package) error
	visit = func(pkg *packages.Package) error {
		if pkg == nil || state[pkg] == 2 {
			return nil
		}
		if state[pkg] == 1 {
			return FormatError("ruraq: import cycle while reading export data for %q", pkg.PkgPath)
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
		modulePath := ""
		if pkg.Module != nil {
			modulePath = pkg.Module.Path
		}
		localReplacement := pkg.Module != nil && pkg.Module.Replace != nil && pkg.Module.Replace.Dir != ""
		localSource := (mainModules[modulePath] || localReplacement) &&
			pkg.PkgPath != ruraqPackagePath && pkg.PkgPath != "ruraq.dev" && len(pkg.CompiledGoFiles) != 0
		if rootSet[pkg] || localSource {
			state[pkg] = 2
			return nil
		}
		if pkg.PkgPath == "unsafe" {
			pkg.Types = types.Unsafe
			imports[pkg.PkgPath] = types.Unsafe
			state[pkg] = 2
			return nil
		}
		if pkg.Types != nil && pkg.Types.Complete() {
			imports[pkg.PkgPath] = pkg.Types
			state[pkg] = 2
			return nil
		}
		if pkg.ExportFile == "" {
			return FormatError("ruraq: dependency %q has no compiler export data", pkg.PkgPath)
		}
		file, err := os.Open(pkg.ExportFile)
		if err != nil {
			return WrapError(fmt.Sprintf("ruraq: open export data for %q", pkg.PkgPath), err)
		}
		reader, err := gcexportdata.NewReader(file) //nolint:staticcheck // archive export data still requires NewReader before Go 1.28
		if err != nil {
			_ = file.Close()
			return WrapError(fmt.Sprintf("ruraq: read export data header for %q", pkg.PkgPath), err)
		}
		typesPackage, readErr := gcexportdata.Read(reader, token.NewFileSet(), imports, pkg.PkgPath)
		closeErr := file.Close()
		if readErr != nil {
			return WrapError(fmt.Sprintf("ruraq: decode export data for %q", pkg.PkgPath), readErr)
		}
		if closeErr != nil {
			return WrapError(fmt.Sprintf("ruraq: close export data for %q", pkg.PkgPath), closeErr)
		}
		pkg.Types = typesPackage
		imports[pkg.PkgPath] = typesPackage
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
	if pkg.Scope().Lookup("fragmentReader") == nil {
		field := types.NewVar(token.NoPos, pkg, "data", types.NewSlice(types.Typ[types.Byte]))
		installReaderAtIntrinsicType(pkg, "fragmentReader", []*types.Var{field})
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

func typecheckLoadedPackages(roots []*packages.Package, overlay map[string][]byte, ruraqPackagePath string) error {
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
	visited := make(map[*packages.Package]bool)
	var visit func(*packages.Package) error
	visit = func(pkg *packages.Package) error {
		if pkg == nil || visited[pkg] {
			return nil
		}
		visited[pkg] = true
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
		modulePath := ""
		if pkg.Module != nil {
			modulePath = pkg.Module.Path
		}
		localReplacement := pkg.Module != nil && pkg.Module.Replace != nil && pkg.Module.Replace.Dir != ""
		localSource := (mainModules[modulePath] || localReplacement) &&
			pkg.PkgPath != ruraqPackagePath && pkg.PkgPath != "ruraq.dev"
		if rootSet[pkg] || localSource {
			return typecheckLoadedRoot(pkg, overlay)
		}
		if pkg.PkgPath == ruraqPackagePath || pkg.PkgPath == "ruraq.dev" {
			return loadPackageDirectiveSource(pkg, overlay)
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

func loadPackageDirectiveSource(pkg *packages.Package, overlay map[string][]byte) error {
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
				return WrapError(fmt.Sprintf("ruraq: read directive source %q", filename), err)
			}
		}
		file, err := parser.ParseFile(fset, filename, source, parser.AllErrors|parser.ParseComments|parser.SkipObjectResolution)
		if err != nil {
			return WrapError(fmt.Sprintf("ruraq: parse directive source %q", filename), err)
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
					return WrapError(fmt.Sprintf("ruraq: import kfunc declaration %s", function.Name.Name), err)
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
		return FormatError("incomplete kfunc declaration")
	}
	if existing := pkg.Scope().Lookup(declaration.Name.Name); existing != nil {
		function, ok := existing.(*types.Func)
		if !ok {
			return FormatError("kfunc name %q conflicts with a non-function export", declaration.Name.Name)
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
		return nil, FormatError("unknown type %q in kfunc declaration", expression.Name)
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
		return nil, FormatError("fixed arrays are not supported in kfunc declarations")
	case *ast.Ellipsis:
		element, err := kfuncExportType(pkg, expression.Elt)
		if err != nil {
			return nil, err
		}
		return types.NewSlice(element), nil
	default:
		return nil, FormatError("unsupported type expression %T in kfunc declaration", expression)
	}
}

type packageImportMap map[string]*packages.Package

func (imports packageImportMap) Import(path string) (*types.Package, error) {
	if path == "unsafe" {
		return types.Unsafe, nil
	}
	pkg := imports[path]
	if pkg == nil || pkg.Types == nil || !pkg.Types.Complete() {
		return nil, FormatError("ruraq: imported package %q has no complete export data", path)
	}
	return pkg.Types, nil
}

func typecheckLoadedRoot(root *packages.Package, overlay map[string][]byte) error {
	if root == nil || root.PkgPath == "" {
		return FormatError("ruraq: package loader returned incomplete root metadata")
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
			source, err = os.ReadFile(filename)
			if err != nil {
				return WrapError(fmt.Sprintf("ruraq: read source file %q", filename), err)
			}
		}
		file, err := parser.ParseFile(root.Fset, filename, source, parser.AllErrors|parser.ParseComments|parser.SkipObjectResolution)
		if err != nil {
			return WrapError(fmt.Sprintf("ruraq: parse source file %q", filename), err)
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

func containsCompiledGoFile(files []string, requested string) bool {
	for _, file := range files {
		if samePath(file, requested) {
			return true
		}
	}
	return false
}

type packageDiagnostic struct {
	packagePath string
	problem     packages.Error
}

type packageLoadError struct {
	diagnostics []packageDiagnostic
}

func (err *packageLoadError) Error() string {
	messages := make([]string, 0, len(err.diagnostics))
	for _, diagnostic := range err.diagnostics {
		messages = append(messages, diagnostic.problem.Error())
	}
	sort.Strings(messages)
	return "ruraq: package load failed: " + strings.Join(messages, "; ")
}

func (err *packageLoadError) FormatBuild(dir string) (string, bool) {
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
	return shortDiagnosticPath(dir, position[:end]) + position[end:]
}

func collectPackageErrors(roots []*packages.Package) error {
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
	return &packageLoadError{diagnostics: diagnostics}
}

func collectUnconditionalPackageErrors(roots []*packages.Package) error {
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
	return &packageLoadError{diagnostics: diagnostics}
}

func hasPackageErrors(roots []*packages.Package) bool {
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
		if !samePath(f.Name(), filename) {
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

func collectBPFReachableFuncs(roots []*packages.Package, entries []*types.Func) map[*types.Func]bool {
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

// collectReachablePackageErrors filters packages.TypeError diagnostics by
// static BPF reachability from entries. Parse, list, and import errors always
// fail unconditionally; TypeErrors strictly inside the body of a non-BPF-
// reachable userspace function (and resulting unused-import errors in that same
// file) are tolerated so single-file `go generate` can bootstrap bindings.
func collectReachablePackageErrors(roots []*packages.Package, entries []*types.Func) (map[*ast.FuncDecl]bool, error) {
	if err := collectUnconditionalPackageErrors(roots); err != nil {
		return nil, err
	}
	if !hasPackageErrors(roots) {
		return nil, nil
	}
	if len(entries) == 0 {
		return nil, collectPackageErrors(roots)
	}
	reachableFuncs := collectBPFReachableFuncs(roots, entries)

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
		return nil, &packageLoadError{diagnostics: diagnostics}
	}
	return toleratedFuncs, nil
}

func samePath(a, b string) bool {
	if filepath.Clean(a) == filepath.Clean(b) {
		return true
	}
	resolvedA, errA := filepath.EvalSymlinks(a)
	resolvedB, errB := filepath.EvalSymlinks(b)
	return errA == nil && errB == nil && resolvedA == resolvedB
}

func packageInputs(dir string, patterns []string) ([]string, map[string][]byte, []string, string, error) {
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
		return nil, nil, nil, "", FormatError("ruraq: Go source files cannot be mixed with package patterns")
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
			return nil, nil, nil, "", WrapError(fmt.Sprintf("ruraq: resolve source file %q", pattern), err)
		}
		if strings.HasSuffix(file, "_test.go") {
			return nil, nil, nil, "", FormatError("ruraq: test source file %q cannot be compiled", pattern)
		}
		info, err := os.Stat(file)
		if err != nil {
			return nil, nil, nil, "", WrapError(fmt.Sprintf("ruraq: source file %q", pattern), err)
		}
		if info.IsDir() {
			return nil, nil, nil, "", FormatError("ruraq: source path %q is a directory", pattern)
		}
		fileDir := filepath.Dir(file)
		if commonDir != "" && commonDir != fileDir {
			return nil, nil, nil, "", FormatError("ruraq: named Go files must all be in one directory")
		}
		commonDir = fileDir
		parsed, err := parser.ParseFile(token.NewFileSet(), file, nil, parser.PackageClauseOnly)
		if err != nil {
			return nil, nil, nil, "", WrapError(fmt.Sprintf("ruraq: parse source file %q", pattern), err)
		}
		if packageName != "" && parsed.Name.Name != packageName {
			return nil, nil, nil, "", FormatError("ruraq: named Go files have different package clauses")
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
		return nil, nil, nil, "", WrapError(fmt.Sprintf("ruraq: read source directory %q", commonDir), err)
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

func (compiler *Compiler) loadPackagePatterns(dir string, patterns, buildTags []string, overlay map[string][]byte) ([]*compilePackage, error) {
	started := time.Now()
	logger := compiler.log(PhaseLoad)
	roots, err := loadGoPackages(dir, patterns, buildTags, overlay, compiler.sourcePackagePath)
	if err != nil {
		return nil, WrapError("ruraq: load packages", err)
	}
	sort.Slice(roots, func(i, j int) bool {
		if roots[i].PkgPath != roots[j].PkgPath {
			return roots[i].PkgPath < roots[j].PkgPath
		}
		return firstCompiledFile(roots[i]) < firstCompiledFile(roots[j])
	})
	uniqueRoots := roots[:0]
	seenRoots := make(map[string]bool, len(roots))
	for _, root := range roots {
		key := root.ID + "\x00" + root.PkgPath + "\x00" + firstCompiledFile(root)
		if !seenRoots[key] {
			seenRoots[key] = true
			uniqueRoots = append(uniqueRoots, root)
		}
	}
	roots = uniqueRoots
	if len(roots) == 0 {
		return nil, nil
	}
	// Named-file inputs use an overlay that blanks unrelated files in the
	// directory. Keep these roots out of the directory-only package cache so a
	// later compilation with a different selection cannot reuse the wrong AST.
	if len(overlay) != 0 {
		loaded := make([]*compilePackage, 0, len(roots))
		for _, root := range roots {
			if root.Types == nil {
				continue
			}
			loaded = append(loaded, &compilePackage{
				loaded:  []*packages.Package{root},
				root:    root,
				sources: newSourcePackageMap([]*packages.Package{root}),
			})
		}
		compiler.mu.Lock()
		compiler.packageLoads += len(loaded)
		compiler.mu.Unlock()
		if logger.Enabled(context.Background(), slog.LevelInfo) {
			for _, pkg := range loaded {
				logger.Info("package loaded", "pkg", pkg.root.PkgPath, "cache_hit", false, "duration_ms", time.Since(started).Milliseconds())
			}
		}
		return loaded, nil
	}

	loaded := make([]*compilePackage, 0, len(roots))
	cacheHits := make([]bool, 0, len(roots))
	compiler.mu.Lock()
	if compiler.packages == nil {
		compiler.packages = make(map[compilePackageKey]*compilePackage)
	}
	for _, root := range roots {
		if root.Types == nil {
			continue
		}
		rootDir := filepath.Dir(firstCompiledFile(root))
		key := compilePackageKeyFor(rootDir, buildTags)
		pkg := compiler.packages[key]
		cacheHit := pkg != nil
		if pkg == nil {
			pkg = &compilePackage{
				loaded:  []*packages.Package{root},
				root:    root,
				sources: newSourcePackageMap([]*packages.Package{root}),
			}
			compiler.packages[key] = pkg
			compiler.packageLoads++
		}
		loaded = append(loaded, pkg)
		cacheHits = append(cacheHits, cacheHit)
	}
	compiler.mu.Unlock()
	if logger.Enabled(context.Background(), slog.LevelInfo) {
		for index, pkg := range loaded {
			logger.Info("package loaded", "pkg", pkg.root.PkgPath, "cache_hit", cacheHits[index], "duration_ms", time.Since(started).Milliseconds())
		}
	}
	return loaded, nil
}

func firstCompiledFile(pkg *packages.Package) string {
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
	roots, err := loadGoPackages(absDir, patterns, buildTags, overlay, compiler.sourcePackagePath)
	if err != nil {
		return nil, WrapError("ruraq: load packages", err)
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
	roots = uniqueListedPackages(roots)
	if err := collectUnconditionalPackageErrors(roots); err != nil {
		return nil, err
	}

	listed := make([]PackageInfo, 0, len(roots))
	for _, pkg := range roots {
		if pkg.Types == nil || pkg.TypesInfo == nil || pkg.Fset == nil {
			return nil, FormatError("ruraq: package loader returned incomplete type information for %s", pkg.PkgPath)
		}
		functions, err := packageEntryFunctions(pkg, "", "", compiler.sourcePackagePath)
		if err != nil {
			if errPkg := collectPackageErrors([]*packages.Package{pkg}); errPkg != nil {
				return nil, errPkg
			}
			return nil, err
		}
		entries := make([]*types.Func, 0, len(functions))
		for _, fn := range functions {
			entries = append(entries, fn.function)
		}
		if _, err := collectReachablePackageErrors([]*packages.Package{pkg}, entries); err != nil {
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

func uniqueListedPackages(roots []*packages.Package) []*packages.Package {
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

func packageInfo(pkg *packages.Package, sourcePackagePath string) (PackageInfo, error) {
	functions, err := packageEntryFunctions(pkg, "", "", sourcePackagePath)
	if err != nil {
		return PackageInfo{}, err
	}
	positions := packageFunctionPositions(pkg)
	info := PackageInfo{
		Dir:        pkg.Dir,
		ImportPath: pkg.PkgPath,
		Name:       pkg.Name,
		GoFiles:    packageGoFiles(pkg),
		Imports:    packageImports(pkg),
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

func packageFunctionPositions(pkg *packages.Package) map[*types.Func]token.Position {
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

func packageFunctionSignature(function *types.Func) string {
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
	return types.TypeString(unnamed, packageNameQualifier)
}

func packageGoFiles(pkg *packages.Package) []string {
	files := make([]string, 0, len(pkg.GoFiles))
	for _, file := range pkg.GoFiles {
		files = append(files, filepath.Base(file))
	}
	sort.Strings(files)
	return files
}

func packageImports(pkg *packages.Package) []string {
	imports := make([]string, 0, len(pkg.Imports))
	for importPath := range pkg.Imports {
		imports = append(imports, importPath)
	}
	sort.Strings(imports)
	return imports
}

func packageNameQualifier(pkg *types.Package) string {
	return pkg.Name()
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
			packages:          make(map[compilePackageKey]*compilePackage, len(loaded)),
		}
		for _, pkg := range loaded {
			if pkg == nil || pkg.root == nil {
				continue
			}
			rootFile := firstCompiledFile(pkg.root)
			if rootFile == "" {
				continue
			}
			key := compilePackageKeyFor(filepath.Dir(rootFile), opts.BuildTags)
			programCompiler.packages[key] = pkg
		}
		defer programCompiler.ReleaseSSA()
	}
	var roots []*packages.Package
	for _, pkg := range loaded {
		roots = append(roots, pkg.root)
	}
	if err := collectUnconditionalPackageErrors(roots); err != nil {
		return nil, err
	}
	if len(selectedFiles) != 0 {
		for _, file := range selectedFiles {
			if !containsCompiledGoFile(loaded[0].root.CompiledGoFiles, file) {
				return nil, wrapPackageDiagnostic(loaded[0].root.PkgPath, "", sourceFileContextError(file, "requested source file is excluded by the current build context"))
			}
		}
	}
	byteOrder, err := objectByteOrder(opts.ByteOrder)
	if err != nil {
		return nil, err
	}
	includeBTF := opts.EnableBTF || opts.EnableCORE
	hostBTFLoader := &kernelBTFLoader{explicit: opts.KernelBTF}
	moduleBTFCache := make(map[string]*kernelBTFLoader)
	compiled := make([]CompiledPackage, 0, len(loaded))
	totalObjects := 0
	for _, pkg := range loaded {
		if pkg.root.Types == nil || pkg.root.TypesInfo == nil || pkg.root.Fset == nil {
			return nil, FormatError("ruraq: package loader returned incomplete type information for %s", pkg.root.PkgPath)
		}
		pkgBTFLoader := hostBTFLoader
		if opts.KernelBTF == nil && pkg.root.Module != nil && pkg.root.Module.Dir != "" {
			if cached, ok := moduleBTFCache[pkg.root.Module.Dir]; ok {
				pkgBTFLoader = cached
			} else {
				defaultBTFPath := filepath.Join(pkg.root.Module.Dir, "vmlinux.btf")
				if info, statErr := os.Stat(defaultBTFPath); statErr == nil && !info.IsDir() {
					pkgBTFLoader = &kernelBTFLoader{path: defaultBTFPath}
				}
				moduleBTFCache[pkg.root.Module.Dir] = pkgBTFLoader
			}
		}
		pkgDir := pkg.root.Dir
		if pkgDir == "" {
			pkgDir = filepath.Dir(firstCompiledFile(pkg.root))
		}
		isMainModule := pkg.root.Module != nil && pkg.root.Module.Main
		pkgResult := CompiledPackage{
			PackagePath:  pkg.root.PkgPath,
			PackageName:  pkg.root.Name,
			PackageDir:   pkgDir,
			IsMainModule: isMainModule,
		}
		candidates, err := packageEntryFunctions(pkg.root, entry, opts.Section, compiler.sourcePackagePath)
		if err != nil {
			if errPkg := collectPackageErrors(pkg.loaded); errPkg != nil {
				return nil, errPkg
			}
			return nil, wrapPackageDiagnostic(pkg.root.PkgPath, "", err)
		}
		if len(candidates) == 0 {
			if errPkg := collectPackageErrors(pkg.loaded); errPkg != nil {
				return nil, errPkg
			}
			compiled = append(compiled, pkgResult)
			continue
		}
		entryFuncs := make([]*types.Func, 0, len(candidates))
		for _, candidate := range candidates {
			entryFuncs = append(entryFuncs, candidate.function)
		}
		toleratedFuncs, err := collectReachablePackageErrors(pkg.loaded, entryFuncs)
		if err != nil {
			return nil, err
		}
		pkg.recordToleratedFuncs(toleratedFuncs)
		if err := validateStructOpsTableSelection(pkg.root, candidates, entry, split, compiler.sourcePackagePath); err != nil {
			return nil, wrapPackageDiagnostic(pkg.root.PkgPath, "", err)
		}

		results := make([]*compileResult, len(candidates))
		sectionErrors := make([]error, len(candidates))
		packageNeedsBTF := includeBTF
		for index, candidate := range candidates {
			name := candidate.function.Name()
			position := pkg.root.Fset.Position(candidate.function.Pos())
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
				return nil, wrapPackageDiagnostic(pkg.root.PkgPath, fmt.Sprintf("ruraq: compile %s.%s", pkg.root.PkgPath, name), err)
			}
			if err := resolveAsyncKfuncObjectReferences(result.program, opts.KernelBTF); err != nil {
				return nil, WrapError(fmt.Sprintf("ruraq: compile %s.%s", pkg.root.PkgPath, name), err)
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
					return nil, WrapError(fmt.Sprintf("ruraq: write %s.%s ELF", pkg.root.PkgPath, name), err)
				}
				pkgResult.Objects = append(pkgResult.Objects, PackageObject{
					PackagePath:  pkg.root.PkgPath,
					PackageName:  pkg.root.Name,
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
				position := pkg.root.Fset.Position(candidate.function.Pos())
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
					return nil, wrapPackageDiagnostic(pkg.root.PkgPath, fmt.Sprintf("ruraq: compile BTF for %s.%s", pkg.root.PkgPath, candidate.function.Name()), err)
				}
				if err := resolveAsyncKfuncObjectReferences(result.program, opts.KernelBTF); err != nil {
					return nil, WrapError(fmt.Sprintf("ruraq: compile BTF for %s.%s", pkg.root.PkgPath, candidate.function.Name()), err)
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
				return nil, WrapError(fmt.Sprintf("ruraq: namespace %s.%s", pkg.root.PkgPath, name), err)
			}
			if err := mergeCompileMaps(mapSpecs, mapResources, result.maps, result.mapResources); err != nil {
				return nil, WrapError(fmt.Sprintf("ruraq: merge maps for %s.%s", pkg.root.PkgPath, name), err)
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
			return nil, WrapError(fmt.Sprintf("ruraq: write package %s ELF", pkg.root.PkgPath), err)
		}
		var sourceFiles []string
		for _, result := range results {
			sourceFiles = append(sourceFiles, result.sourceFiles...)
		}
		item := PackageObject{
			PackagePath:  pkg.root.PkgPath,
			PackageName:  pkg.root.Name,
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
			return nil, FormatError("ruraq: entry %q not found in package %s", entry, loaded[0].root.PkgPath)
		}
		return nil, FormatError("ruraq: entry %q not found in the selected Go packages", entry)
	}
	return compiled, nil
}

func validateStructOpsTableSelection(pkg *packages.Package, candidates []packageEntry, entry string, split bool, sourcePackagePath string) error {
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

type staticInterfaceCall struct {
	function      *ssa.Function
	receiver      ssa.Value
	concreteType  types.Type
	payloadInSlot bool
}

func supportedStaticInterfaceConcreteValue(typ types.Type) bool {
	return supportedInterfaceConcreteValue(typ) || isKernelSocketPointerType(typ, "ruraq.dev")
}

func isBinaryParametersFileFunction(fn *ExternalFunc) (types.Type, bool) {
	if fn == nil || fn.Object == nil || fn.Object.Pkg() == nil || fn.Signature == nil || fn.Signature.Recv() == nil {
		return nil, false
	}
	obj := fn.Object
	if obj.Name() != "File" {
		return nil, false
	}
	recvPtr, ok := types.Unalias(fn.Signature.Recv().Type()).(*types.Pointer)
	if !ok {
		return nil, false
	}
	recvNamed, ok := types.Unalias(recvPtr.Elem()).(*types.Named)
	if !ok || recvNamed.Obj() == nil || recvNamed.Obj().Pkg() != obj.Pkg() || recvNamed.Obj().Name() != "BinaryParameters" {
		return nil, false
	}
	if fn.Signature.Params().Len() != 0 || fn.Signature.Results().Len() != 1 {
		return nil, false
	}
	if !isIOReaderAtType(fn.Signature.Results().At(0).Type()) {
		return nil, false
	}
	kfObj := obj.Pkg().Scope().Lookup("kernelFile")
	if kfObj == nil {
		return nil, false
	}
	return types.NewPointer(kfObj.Type()), true
}

func resolveStaticInterfaceCallsWithAliases(call *ssa.Call, paramTypes map[*ssa.Parameter]types.Type, aliases map[*ssa.Function]*ssa.Function) ([]staticInterfaceCall, bool) {
	if call == nil || !call.Call.IsInvoke() || call.Call.Method == nil || call.Parent() == nil || call.Parent().Pkg == nil {
		return nil, false
	}
	concreteType, directReceiver, payloadInSlot, ok := staticInterfaceConcreteValueWithAliases(call.Call.Value, paramTypes, aliases, make(map[ssa.Value]bool))
	if ok {
		if payloadInSlot && directReceiver == nil {
			directReceiver = call.Call.Value
		}
		target, resolved := resolveInterfaceMethod(call, concreteType, directReceiver, payloadInSlot)
		if !resolved {
			return nil, false
		}
		return []staticInterfaceCall{target}, true
	}
	phi, ok := call.Call.Value.(*ssa.Phi)
	if !ok || !staticInterfacePhiNeedsTag(phi) {
		return nil, false
	}
	alternatives, ok := staticInterfaceAlternatives(phi, make(map[ssa.Value]bool))
	if !ok {
		return nil, false
	}
	typesSeen := make([]types.Type, 0, len(alternatives))
	for _, alternative := range alternatives {
		concrete := alternative.X.Type()
		if !isScalar(concrete) {
			return nil, false
		}
		found := false
		for _, seen := range typesSeen {
			if types.Identical(types.Unalias(seen), types.Unalias(concrete)) {
				found = true
				break
			}
		}
		if !found {
			typesSeen = append(typesSeen, concrete)
		}
	}
	if len(typesSeen) < 2 {
		return nil, false
	}
	targets := make([]staticInterfaceCall, 0, len(typesSeen))
	for _, concrete := range typesSeen {
		target, resolved := resolveInterfaceMethod(call, concrete, call.Call.Value, true)
		if !resolved {
			return nil, false
		}
		targets = append(targets, target)
	}
	return targets, true
}

func resolveInterfaceMethod(call *ssa.Call, concreteType types.Type, receiver ssa.Value, payloadInSlot bool) (staticInterfaceCall, bool) {
	concreteType = types.Unalias(concreteType)
	selection := types.NewMethodSet(concreteType).Lookup(call.Call.Method.Pkg(), call.Call.Method.Name())
	if selection == nil || selection.Kind() != types.MethodVal || len(selection.Index()) == 0 {
		return staticInterfaceCall{}, false
	}
	method, ok := selection.Obj().(*types.Func)
	if !ok {
		return staticInterfaceCall{}, false
	}
	function := call.Parent().Pkg.Prog.MethodValue(selection)
	if function == nil {
		function = call.Parent().Pkg.Prog.FuncValue(method)
	}
	if function == nil || function.Signature == nil || function.Signature.Recv() == nil || len(function.FreeVars) != 0 ||
		!sameHydratedType(function.Signature.Recv().Type(), concreteType, make(map[[2]types.Type]bool)) ||
		!identicalMethodSignature(function.Signature, call.Call.Signature()) {
		return staticInterfaceCall{}, false
	}
	return staticInterfaceCall{
		function: function, receiver: receiver, concreteType: concreteType, payloadInSlot: payloadInSlot,
	}, true
}

func staticInterfaceAlternatives(value ssa.Value, visiting map[ssa.Value]bool) ([]*ssa.MakeInterface, bool) {
	if value == nil || visiting[value] {
		return nil, false
	}
	switch value := value.(type) {
	case *ssa.MakeInterface:
		if !supportedStaticInterfaceConcreteValue(value.X.Type()) {
			return nil, false
		}
		return []*ssa.MakeInterface{value}, true
	case *ssa.Phi:
		if _, ok := types.Unalias(value.Type()).Underlying().(*types.Interface); !ok || len(value.Edges) == 0 {
			return nil, false
		}
		visiting[value] = true
		defer delete(visiting, value)
		var alternatives []*ssa.MakeInterface
		for _, edge := range value.Edges {
			edgeAlternatives, ok := staticInterfaceAlternatives(edge, visiting)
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

func staticInterfacePhiNeedsTag(phi *ssa.Phi) bool {
	if phi == nil || len(phi.Edges) < 2 {
		return false
	}
	for _, edge := range phi.Edges {
		if _, ok := edge.(*ssa.MakeInterface); !ok {
			return false
		}
	}
	alternatives, ok := staticInterfaceAlternatives(phi, make(map[ssa.Value]bool))
	if !ok {
		return false
	}
	typesSeen := make([]types.Type, 0, len(alternatives))
	for _, alternative := range alternatives {
		typ := alternative.X.Type()
		if !isScalar(typ) {
			return false
		}
		found := false
		for _, seen := range typesSeen {
			if types.Identical(types.Unalias(seen), types.Unalias(typ)) {
				found = true
				break
			}
		}
		if !found {
			typesSeen = append(typesSeen, typ)
		}
	}
	return len(typesSeen) > 1
}

func staticInterfaceConcreteValueWithAliases(value ssa.Value, paramTypes map[*ssa.Parameter]types.Type, aliases map[*ssa.Function]*ssa.Function, seen map[ssa.Value]bool) (types.Type, ssa.Value, bool, bool) {
	if value == nil || seen[value] {
		return nil, nil, false, false
	}
	seen[value] = true
	defer delete(seen, value)
	switch value := value.(type) {
	case *ssa.MakeInterface:
		if !supportedStaticInterfaceConcreteValue(value.X.Type()) {
			return nil, nil, false, false
		}
		// MakeInterface stores a copy of X at the conversion point. Keep X as
		// the typed receiver for analysis, while callers use the interface
		// payload slot to preserve that copy.
		return value.X.Type(), value.X, true, true
	case *ssa.UnOp:
		// An interface local is commonly lowered to an Alloc/Store followed by
		// an UnOp load. Resolve it only when every store to that exact slot has
		// the same statically known concrete type; the call still reads the
		// interface payload from the loaded slot so reassignment semantics are
		// preserved.
		if value.Op != token.MUL {
			return nil, nil, false, false
		}
		allocation, ok := value.X.(*ssa.Alloc)
		if !ok || allocation.Referrers() == nil {
			return nil, nil, false, false
		}
		var concreteType types.Type
		foundStore := false
		for _, referrer := range *allocation.Referrers() {
			switch referrer := referrer.(type) {
			case *ssa.DebugRef:
				continue
			case *ssa.Store:
				if referrer.Addr != allocation {
					return nil, nil, false, false
				}
				storedType, _, _, resolved := staticInterfaceConcreteValueWithAliases(referrer.Val, paramTypes, aliases, seen)
				if !resolved || storedType == nil || !supportedStaticInterfaceConcreteValue(storedType) {
					return nil, nil, false, false
				}
				if concreteType != nil && !sameHydratedType(concreteType, storedType, make(map[[2]types.Type]bool)) {
					return nil, nil, false, false
				}
				concreteType = storedType
				foundStore = true
			case *ssa.UnOp:
				if referrer.Op != token.MUL || referrer.X != allocation {
					return nil, nil, false, false
				}
			default:
				return nil, nil, false, false
			}
		}
		if foundStore {
			return concreteType, nil, true, true
		}
		return nil, nil, false, false
	case *ssa.ChangeInterface:
		return staticInterfaceConcreteValueWithAliases(value.X, paramTypes, aliases, seen)
	case *ssa.ChangeType:
		if _, interfaceType := types.Unalias(value.Type()).Underlying().(*types.Interface); interfaceType {
			return staticInterfaceConcreteValueWithAliases(value.X, paramTypes, aliases, seen)
		}
		return nil, nil, false, false
	case *ssa.Convert:
		if _, interfaceType := types.Unalias(value.Type()).Underlying().(*types.Interface); interfaceType {
			return staticInterfaceConcreteValueWithAliases(value.X, paramTypes, aliases, seen)
		}
		return nil, nil, false, false
	case *ssa.Call:
		if !value.Call.IsInvoke() {
			callee := value.Call.StaticCallee()
			if concreteType, ok := xdpFragmentReader(callee); ok {
				return concreteType, value, true, true
			}
			if concreteType, ok := isBinaryParametersFileFunction(externalFunctionIR(callee)); ok {
				return concreteType, value, true, true
			}
			if callee != nil {
				if len(callee.Blocks) == 0 && aliases != nil && aliases[callee] != nil {
					callee = aliases[callee]
				}
				if len(callee.Blocks) > 0 {
					if retType, ok := staticCalleeInterfaceReturnType(callee, paramTypes, aliases, seen); ok {
						return retType, value, true, true
					}
				}
			}
		}
		return nil, nil, false, false
	case *ssa.Parameter:
		if paramTypes != nil {
			if concreteType, ok := paramTypes[value]; ok && concreteType != nil {
				return concreteType, value, true, true
			}
		}
		return nil, nil, false, false
	case *ssa.Phi:
		if _, ok := types.Unalias(value.Type()).Underlying().(*types.Interface); !ok || len(value.Edges) == 0 {
			return nil, nil, false, false
		}
		var concreteType types.Type
		for _, edge := range value.Edges {
			if c, isConst := edge.(*ssa.Const); isConst && c.IsNil() {
				continue
			}
			edgeType, _, _, ok := staticInterfaceConcreteValueWithAliases(edge, paramTypes, aliases, seen)
			if !ok || (!isScalar(edgeType) && !isPointerType(edgeType)) {
				return nil, nil, false, false
			}
			if concreteType == nil {
				concreteType = edgeType
			} else if !sameHydratedType(concreteType, edgeType, make(map[[2]types.Type]bool)) {
				return nil, nil, false, false
			}
		}
		return concreteType, nil, true, concreteType != nil
	default:
		return nil, nil, false, false
	}
}

func staticCalleeInterfaceReturnType(callee *ssa.Function, paramTypes map[*ssa.Parameter]types.Type, aliases map[*ssa.Function]*ssa.Function, seen map[ssa.Value]bool) (types.Type, bool) {
	if callee == nil || len(callee.Blocks) == 0 {
		return nil, false
	}
	reachable := make(map[*ssa.BasicBlock]bool, len(callee.Blocks))
	queue := []*ssa.BasicBlock{callee.Blocks[0]}
	reachable[callee.Blocks[0]] = true
	for len(queue) > 0 {
		b := queue[0]
		queue = queue[1:]
		if len(b.Instrs) > 0 {
			if br, ok := b.Instrs[len(b.Instrs)-1].(*ssa.If); ok && len(b.Succs) == 2 {
				if c, isConst := br.Cond.(*ssa.Const); isConst && c.Value != nil && c.Value.Kind() == constant.Bool {
					target := b.Succs[1]
					if constant.BoolVal(c.Value) {
						target = b.Succs[0]
					}
					if !reachable[target] {
						reachable[target] = true
						queue = append(queue, target)
					}
					continue
				}
			}
		}
		for _, succ := range b.Succs {
			if !reachable[succ] {
				reachable[succ] = true
				queue = append(queue, succ)
			}
		}
	}
	var concreteType types.Type
	for _, b := range callee.Blocks {
		if !reachable[b] {
			continue
		}
		for _, inst := range b.Instrs {
			ret, ok := inst.(*ssa.Return)
			if !ok || len(ret.Results) != 1 {
				continue
			}
			rv := ret.Results[0]
			if c, isConst := rv.(*ssa.Const); isConst && c.IsNil() {
				continue
			}
			rt, _, _, ok := staticInterfaceConcreteValueWithAliases(rv, paramTypes, aliases, seen)
			if !ok || rt == nil {
				return nil, false
			}
			if concreteType == nil {
				concreteType = rt
			} else if !sameHydratedType(concreteType, rt, make(map[[2]types.Type]bool)) {
				return nil, false
			}
		}
	}
	return concreteType, concreteType != nil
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

func resolveStaticFunctionArgument(value ssa.Value) (*ssa.Function, []ssa.Value, bool) {
	switch value := value.(type) {
	case *ssa.Function:
		if value == nil || value.Signature == nil || len(value.FreeVars) != 0 {
			return nil, nil, false
		}
		return value, nil, true
	case *ssa.MakeClosure:
		function, ok := value.Fn.(*ssa.Function)
		if !ok || function == nil || function.Signature == nil || len(value.Bindings) != len(function.FreeVars) {
			return nil, nil, false
		}
		return function, append([]ssa.Value(nil), value.Bindings...), true
	case *ssa.ChangeType:
		return resolveStaticFunctionArgument(value.X)
	default:
		return nil, nil, false
	}
}

func resolveFunctionParameterCallTargets(call *ssa.Call, function *ssa.Function, edges []callEdge, allowAnyCapture bool) ([]*ssa.Function, bool) {
	if call == nil || function == nil {
		return nil, false
	}
	parameter, ok := call.Call.Value.(*ssa.Parameter)
	if !ok || parameter.Parent() != function {
		return nil, false
	}
	return resolveForwardedFunctionParameters(parameter, function, edges, allowAnyCapture, make(map[*ssa.Parameter]bool))
}

func resolveForwardedFunctionParameters(parameter *ssa.Parameter, function *ssa.Function, edges []callEdge, allowAnyCapture bool, seen map[*ssa.Parameter]bool) ([]*ssa.Function, bool) {
	if parameter == nil || function == nil || seen[parameter] {
		return nil, false
	}
	seen[parameter] = true
	defer delete(seen, parameter)
	parameterIndex := -1
	for index, candidate := range function.Params {
		if candidate == parameter {
			parameterIndex = index
			break
		}
	}
	if parameterIndex < 0 {
		return nil, false
	}
	paramSig, _ := types.Unalias(parameter.Type()).Underlying().(*types.Signature)
	var targets []*ssa.Function
	for _, edge := range edges {
		if edge.callee != function || edge.call == nil || parameterIndex >= len(edge.call.Call.Args) {
			continue
		}
		arg := edge.call.Call.Args[parameterIndex]
		if forwarded, isParam := arg.(*ssa.Parameter); isParam && forwarded.Parent() == edge.caller {
			subTargets, resolved := resolveForwardedFunctionParameters(forwarded, edge.caller, edges, allowAnyCapture, seen)
			if !resolved {
				return nil, false
			}
			for _, candidate := range subTargets {
				if !containsFunction(targets, candidate) {
					targets = append(targets, candidate)
				}
			}
			continue
		}
		candidate, captures, resolved := resolveStaticFunctionArgument(arg)
		if !resolved {
			return nil, false
		}
		if !allowAnyCapture && !callbackTargetHasSafeCaptureLayout(candidate, captures) {
			return nil, false
		}
		if paramSig != nil && !sameHydratedSignature(candidate.Signature, paramSig) {
			return nil, false
		}
		if !containsFunction(targets, candidate) {
			targets = append(targets, candidate)
		}
	}
	if len(targets) == 0 {
		return nil, false
	}
	return targets, true
}

// callbackClosureDoesNotEscape proves that a closure is passed only to a
// synchronous function parameter whose closed call graph resolves back to
// this exact closure target. The compiler may then keep pointer captures in
// their caller-owned stack frame for the duration of the callback.
// callbackClosureAllocationCanStayOnStackIR is narrower than Go's escape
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

func callbackTargetHasSafeCaptureLayout(function *ssa.Function, captures []ssa.Value) bool {
	if function == nil || function.Signature == nil || function.Signature.Variadic() || len(captures) != len(function.FreeVars) {
		return false
	}
	if len(captures) == 0 {
		return len(function.FreeVars) == 0
	}
	if !isSupportedFunctionParameterClosureTarget(function) {
		return false
	}
	for index, capture := range captures {
		freevar := function.FreeVars[index]
		freevarType := types.Unalias(freevar.Type())
		captureType := types.Unalias(capture.Type())
		if !types.Identical(freevarType, captureType) {
			return false
		}
		pointer, ok := freevarType.Underlying().(*types.Pointer)
		if !ok || !isMemoryType(pointer.Elem()) {
			return false
		}
	}
	return true
}

func isSupportedFunctionParameterClosureTarget(function *ssa.Function) bool {
	if function == nil || function.Signature == nil || function.Signature.Variadic() {
		return false
	}
	if len(function.FreeVars) == 0 {
		return true
	}
	if function.Synthetic != "range-over-func yield" && !isSupportedClosure(function) {
		return false
	}
	for _, freevar := range function.FreeVars {
		pointer, ok := types.Unalias(freevar.Type()).Underlying().(*types.Pointer)
		if !ok || !isMemoryType(pointer.Elem()) {
			return false
		}
	}
	return true
}

// resolveStaticFunctionCallTargets proves that a function-value call has a
// finite set of ordinary, capture-free function targets. The returned order is
// stable and follows the first occurrence of each target in the SSA value.
func resolveStaticFunctionCallTargets(call *ssa.Call) ([]*ssa.Function, bool) {
	if call == nil || call.Call.IsInvoke() || call.Call.Value == nil ||
		!identicalFunctionTypes(call.Call.Value.Type(), call.Call.Signature()) {
		return nil, false
	}
	targets, ok := staticFunctionValueTargets(call.Call.Value, make(map[ssa.Value]bool))
	if !ok || len(targets) == 0 {
		return nil, false
	}
	for _, target := range targets {
		if target.Signature == nil || len(target.FreeVars) != 0 ||
			!types.Identical(target.Signature, call.Call.Signature()) {
			return nil, false
		}
	}
	if len(targets) > 1 {
		phi, ok := staticFunctionValuePhi(call.Call.Value)
		if !ok || !staticFunctionPhiNeedsTag(phi) {
			return nil, false
		}
	}
	return targets, true
}

func staticFunctionValuePhi(value ssa.Value) (*ssa.Phi, bool) {
	switch value := value.(type) {
	case *ssa.Phi:
		return value, true
	case *ssa.ChangeType:
		return staticFunctionValuePhi(value.X)
	default:
		return nil, false
	}
}

func staticFunctionValueTargets(value ssa.Value, visiting map[ssa.Value]bool) ([]*ssa.Function, bool) {
	if value == nil || visiting[value] {
		return nil, false
	}
	if _, ok := types.Unalias(value.Type()).Underlying().(*types.Signature); !ok {
		return nil, false
	}
	visiting[value] = true
	defer delete(visiting, value)

	switch value := value.(type) {
	case *ssa.Function:
		if value.Signature == nil || len(value.FreeVars) != 0 ||
			!identicalFunctionTypes(value.Type(), value.Signature) {
			return nil, false
		}
		return []*ssa.Function{value}, true
	case *ssa.MakeClosure:
		function, ok := value.Fn.(*ssa.Function)
		if !ok || function == nil || len(function.FreeVars) != 0 || len(value.Bindings) != 0 ||
			!identicalFunctionTypes(value.Type(), function.Signature) {
			return nil, false
		}
		return []*ssa.Function{function}, true
	case *ssa.ChangeType:
		if !identicalFunctionTypes(value.Type(), value.X.Type()) {
			return nil, false
		}
		return staticFunctionValueTargets(value.X, visiting)
	case *ssa.Phi:
		if len(value.Edges) == 0 {
			return nil, false
		}
		var targets []*ssa.Function
		for _, edge := range value.Edges {
			if !identicalFunctionTypes(value.Type(), edge.Type()) {
				return nil, false
			}
			edgeTargets, ok := staticFunctionValueTargets(edge, visiting)
			if !ok {
				return nil, false
			}
			for _, target := range edgeTargets {
				if !containsFunction(targets, target) {
					targets = append(targets, target)
				}
			}
		}
		return targets, len(targets) != 0
	default:
		return nil, false
	}
}

func staticFunctionPhiNeedsTag(phi *ssa.Phi) bool {
	if phi == nil || len(phi.Edges) < 2 {
		return false
	}
	var targets []*ssa.Function
	for _, edge := range phi.Edges {
		edgeTargets, ok := staticFunctionValueTargets(edge, make(map[ssa.Value]bool))
		if !ok || len(edgeTargets) != 1 {
			return false
		}
		if !containsFunction(targets, edgeTargets[0]) {
			targets = append(targets, edgeTargets[0])
		}
	}
	return len(targets) > 1
}

func containsFunction(functions []*ssa.Function, target *ssa.Function) bool {
	for _, function := range functions {
		if function == target {
			return true
		}
	}
	return false
}

func xdpFragmentReader(fn *ssa.Function) (types.Type, bool) {
	if fn == nil || fn.Name() != "Packet" || fn.Signature.Recv() == nil || fn.Signature.Results().Len() != 1 || !isIOReaderAtType(fn.Signature.Results().At(0).Type()) {
		return nil, false
	}
	object := fn.Object()
	if object == nil || object.Pkg() == nil {
		return nil, false
	}
	path := ssaFunctionPackagePath(fn)
	recv := fn.Signature.Recv().Type()
	if isContextType(recv, path, "XDP") {
		obj := object.Pkg().Scope().Lookup("fragmentReader")
		if obj == nil {
			return nil, false
		}
		return types.NewPointer(obj.Type()), true
	}
	if isContextType(recv, path, "Netfilter") {
		obj := object.Pkg().Scope().Lookup("netfilterPacket")
		if obj == nil {
			return nil, false
		}
		return types.NewPointer(obj.Type()), true
	}
	return nil, false
}

// isXDPFragmentReadAtCall recognizes only ReadAt invoked on the ReaderAt
// returned directly by this package's XDP.Packet method. The compiler lowers
// that call as a packet-read intrinsic, so its private fragmentReader receiver
// does not use the ordinary subprogram receiver ABI.
func isXDPFragmentReadAtCall(call *ssa.Call, callee *ssa.Function, packagePath string) bool {
	if call == nil || callee == nil || !call.Call.IsInvoke() || call.Call.Method == nil ||
		call.Call.Method.Name() != "ReadAt" || len(call.Call.Args) != 2 || callee.Signature == nil ||
		callee.Signature.Recv() == nil || callee.Signature.Params().Len() != 2 || callee.Signature.Results().Len() != 2 {
		return false
	}
	calleeInfo := objectCallee{
		PkgPath:   ssaFunctionPackagePath(callee),
		Name:      callee.Name(),
		Signature: callee.Signature,
	}
	if !isObjectReaderAt(calleeInfo, packagePath) || !isContextType(callee.Signature.Recv().Type(), packagePath, "fragmentReader") {
		return false
	}
	buffer, ok := types.Unalias(callee.Signature.Params().At(0).Type()).Underlying().(*types.Slice)
	if !ok || !types.Identical(types.Unalias(buffer.Elem()), types.Typ[types.Byte]) ||
		!types.Identical(types.Unalias(callee.Signature.Params().At(1).Type()), types.Typ[types.Int64]) ||
		!types.Identical(types.Unalias(callee.Signature.Results().At(0).Type()), types.Typ[types.Int]) ||
		!isErrorType(callee.Signature.Results().At(1).Type()) {
		return false
	}
	reader, ok := call.Call.Value.(*ssa.Call)
	if !ok || reader.Call.IsInvoke() {
		return false
	}
	_, ok = xdpFragmentReader(reader.Call.StaticCallee())
	return ok && isIOReaderAtType(call.Call.Value.Type())
}

// bindDynamicObjectInterfaceExternalCalls records a single statically
// resolved external interface target as StaticExt when it is an ruraq dynamic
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
			location, ok := globals.locations[value.Global]
			if ok && location.size >= 0 {
				extent := max(location.size, int64(1))
				state.pointers[value.ID] = pointerFactIR{kind: pointerGlobalData, global: value.Global, allocationExtent: extent,
					offset: exactRange(new(big.Int)), extent: location.size, alignment: location.alignment}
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
							allocationExtent: info.length * info.stride,
							offset:           exactRange(new(big.Int)),
							extent:           info.length * info.stride,
							alignment:        max(1, info.align),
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
							setRangeIR(state, value, exactRange(big.NewInt(info.length)))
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
			length = info.length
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
			if loc, ok := analysis.globals.addressIR(base.Global); ok && loc.section == ".rodata" {
				isRodataArray = true
			}
		}
		if !isRodataArray && !valueDependsOnLoopPhiIR(fn, indexID, make(map[ValueID]bool)) {
			return integerRange{}, false
		}
		return integerRange{min: new(big.Int), max: big.NewInt(arr.Len() - 1)}, true
	case *types.Slice:
		var maxLen int64
		if _, info, ok := rodataSliceGlobalForValueIR(fn, base, analysis.globals); ok && info.length > 0 {
			maxLen = info.length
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
			length = info.length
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

func constantRangeValue(value ssa.Value) (integerRange, bool) {
	constantValue, ok := value.(*ssa.Const)
	if !ok || constantValue.Value == nil || constantValue.Value.Kind() != constant.Int {
		return integerRange{}, false
	}
	integer, ok := new(big.Int).SetString(constantValue.Value.ExactString(), 0)
	if !ok {
		return integerRange{}, false
	}
	return exactRange(integer), true
}

// constantInt64Value is used by the remaining source-package analysis helpers.
// Keep conversion checked so oversized constants are never silently truncated.
func constantInt64Value(value ssa.Value) (int64, bool) {
	valueRange, ok := constantRangeValue(value)
	if !ok || valueRange.min == nil || valueRange.max == nil || valueRange.min.Cmp(valueRange.max) != 0 || !valueRange.min.IsInt64() {
		return 0, false
	}
	return valueRange.min.Int64(), true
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
func buildAnalyzerModuleIR(pass *analysis.Pass, entry *types.Func, sources sourcePackageMap, packagePath string) (*ModuleIR, error) {
	if pass == nil || entry == nil {
		return nil, FormatError("ruraq: analyzer entry has no source function")
	}
	sourceFunctions := analyzerFunctions(pass)
	entryFunction := (*ssa.Function)(nil)
	for _, function := range sourceFunctions {
		object, _ := function.Object().(*types.Func)
		if object == entry {
			entryFunction = function
			break
		}
	}
	if entryFunction == nil {
		return nil, FormatError("ruraq: analyzer could not build SSA for entry %s", entry.Name())
	}
	functions := make([]*ssa.Function, 0, len(sourceFunctions))
	functions = append(functions, entryFunction)
	for _, function := range sourceFunctions {
		if function != nil && function != entryFunction {
			functions = append(functions, function)
		}
	}
	module, _, err := buildModuleIRFrontend(functions, sources, packagePath)
	if err != nil {
		return nil, err
	}
	if err := VerifyModuleIR(module); err != nil {
		return nil, err
	}
	return module, nil
}

func analyzerSourcePackages(pass *analysis.Pass) sourcePackageMap {
	if pass == nil || pass.Pkg == nil {
		return nil
	}
	pkg := &packages.Package{
		Name: pass.Pkg.Name(), PkgPath: pass.Pkg.Path(), Types: pass.Pkg,
		TypesInfo: pass.TypesInfo, TypesSizes: pass.TypesSizes,
		Syntax: pass.Files, Fset: pass.Fset,
	}
	return sourcePackageMap{pass.Pkg: &sourcePackage{Package: pkg, root: true}}
}

// sourceInstructionForIR maps one analyzed recursive call back across the
// frontend boundary so reachability can omit a call already specialized in
// MIR. The builder index is transient and never attached to the returned MIR.
func sourceInstructionForIR(builder *moduleIRBuilder, function *FunctionIR, instruction *InstructionIR) ssa.Instruction {
	if builder == nil || function == nil || instruction == nil {
		return nil
	}
	for source, translated := range builder.instructions[function] {
		if translated == instruction {
			return source
		}
	}
	return nil
}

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

func asyncLaunchTarget(common *ssa.CallCommon) (*ssa.Function, *ssa.MakeClosure, error) {
	if common == nil || common.IsInvoke() {
		return nil, nil, FormatError("go target must be a statically resolved direct function or function literal")
	}
	if closure, ok := common.Value.(*ssa.MakeClosure); ok {
		callee, ok := closure.Fn.(*ssa.Function)
		if !ok {
			return nil, nil, FormatError("go closure target is not statically resolved")
		}
		return callee, closure, nil
	}
	if callee := common.StaticCallee(); callee != nil {
		return callee, nil, nil
	}
	return nil, nil, FormatError("go target must be a statically resolved direct function or function literal")
}

func isTimeAfterFuncFunction(function *ssa.Function) bool {
	return isTimeAfterFuncExternal(externalFunctionIR(function))
}

// SSA frontend reachability and call-graph helpers live in packages.go so the
// semantic pass can consume only the translated ModuleIR.

func reachableBlocks(function *ssa.Function) []*ssa.BasicBlock {
	if function == nil || len(function.Blocks) == 0 {
		return nil
	}
	reachable := map[*ssa.BasicBlock]bool{function.Blocks[0]: true}
	worklist := []*ssa.BasicBlock{function.Blocks[0]}
	for len(worklist) != 0 {
		block := worklist[0]
		worklist = worklist[1:]
		for _, successor := range feasibleSuccessors(block) {
			if reachable[successor] {
				continue
			}
			reachable[successor] = true
			worklist = append(worklist, successor)
		}
	}
	blocks := make([]*ssa.BasicBlock, 0, len(reachable))
	for _, block := range function.Blocks {
		if reachable[block] {
			blocks = append(blocks, block)
		}
	}
	return blocks
}

func feasibleSuccessors(block *ssa.BasicBlock) []*ssa.BasicBlock {
	if len(block.Instrs) != 0 {
		branch, ok := block.Instrs[len(block.Instrs)-1].(*ssa.If)
		if ok && len(block.Succs) == 2 {
			if condition, known := constantBool(branch.Cond); known {
				if condition {
					return block.Succs[:1]
				}
				return block.Succs[1:]
			}
			if isEmptyRangeLoop(block) {
				return block.Succs[1:]
			}
		}
	}
	return block.Succs
}

func isEmptyRangeLoop(block *ssa.BasicBlock) bool {
	if len(block.Instrs) == 0 || len(block.Succs) != 2 {
		return false
	}
	branch, ok := block.Instrs[len(block.Instrs)-1].(*ssa.If)
	if !ok {
		return false
	}
	condition, ok := branch.Cond.(*ssa.BinOp)
	if !ok || condition.Op != token.LSS {
		return false
	}
	bound, constant := constantInt64Value(condition.Y)
	if !constant || bound != 0 {
		return false
	}
	next, ok := condition.X.(*ssa.BinOp)
	if !ok || next.Op != token.ADD {
		return false
	}
	increment, constant := constantInt64Value(next.Y)
	if !constant || increment != 1 {
		return false
	}
	phi, ok := next.X.(*ssa.Phi)
	if !ok || phi.Block() != block {
		return false
	}
	initialFound, backedgeFound := false, false
	for index, predecessor := range block.Preds {
		if index >= len(phi.Edges) {
			return false
		}
		if phi.Edges[index] == next {
			if predecessor == block {
				return false
			}
			backedgeFound = true
			continue
		}
		initial, constant := constantInt64Value(phi.Edges[index])
		if !constant || initial != -1 {
			return false
		}
		initialFound = true
	}
	return initialFound && backedgeFound
}

func constantBool(value ssa.Value) (bool, bool) {
	switch value := value.(type) {
	case *ssa.Const:
		if value.Value == nil || value.Value.Kind() != constant.Bool {
			return false, false
		}
		return constant.BoolVal(value.Value), true
	case *ssa.UnOp:
		if value.Op != token.NOT {
			return false, false
		}
		operand, known := constantBool(value.X)
		return !operand, known
	case *ssa.BinOp:
		if value.Op == token.LAND || value.Op == token.LOR {
			left, leftKnown := constantBool(value.X)
			if !leftKnown {
				return false, false
			}
			if value.Op == token.LAND && !left || value.Op == token.LOR && left {
				return left, true
			}
			right, rightKnown := constantBool(value.Y)
			return right, rightKnown
		}
		left, leftOK := value.X.(*ssa.Const)
		right, rightOK := value.Y.(*ssa.Const)
		if !leftOK || !rightOK || left.Value == nil || right.Value == nil {
			return false, false
		}
		switch value.Op {
		case token.EQL, token.NEQ, token.LSS, token.LEQ, token.GTR, token.GEQ:
			return constant.Compare(left.Value, value.Op, right.Value), true
		default:
			return false, false
		}
	default:
		return false, false
	}
}

func (compiler *Compiler) reachableFunctionsWithPlanning(entry *ssa.Function, ruraqPackagePath string, packageSources sourcePackageMap, planning *frontendPlanningState, buildFunction func(*ssa.Function) error, hydrate func(*ssa.Function) (*ssa.Function, bool)) ([]*ssa.Function, map[*ssa.Function][]*ssa.Function, error) {
	if planning == nil {
		planning = &frontendPlanningState{}
	}
	if planning.boundedRecursion == nil {
		planning.boundedRecursion = make(map[*ssa.Call]boundedRecursiveCall)
	}
	if planning.blocks == nil {
		planning.blocks = make(map[*ssa.Function][]*ssa.BasicBlock)
	}
	planning.interfaceParamTypes = make(map[*ssa.Parameter]types.Type)
	functions := []*ssa.Function{entry}
	callPaths := map[*ssa.Function][]*ssa.Function{entry: {entry}}
	state := make(map[*ssa.Function]uint8)
	var edges []callEdge
	ambiguousInterfaceParams := make(map[*ssa.Parameter]bool)
	state[entry] = 1
	var visit func(*ssa.Function) error
	visit = func(function *ssa.Function) error {
		if err := buildFunction(function); err != nil {
			return err
		}
		functionPackage := sourcePackageForFunction(function, packageSources)
		if functionPackage == nil {
			return FormatError("ruraq: source package for %s is unavailable", qualifiedFunctionWithSources(function, packageSources, ruraqPackagePath))
		}
		for _, block := range planning.reachableBlocks(function) {
			for _, instruction := range block.Instrs {
				var common *ssa.CallCommon
				var call *ssa.Call
				var asynchronous bool
				var timerCallback bool
				position := instruction.Pos()
				switch instruction := instruction.(type) {
				case *ssa.Call:
					if _, specialized := planning.boundedRecursion[instruction]; specialized {
						continue
					}
					call = instruction
					common = &instruction.Call
					timerCallback = isTimeAfterFuncFunction(common.StaticCallee())
					asynchronous = timerCallback
				case *ssa.Go:
					common = &instruction.Call
					asynchronous = true
				case *ssa.Defer:
					common = &instruction.Call
				default:
					continue
				}
				if position == token.NoPos && common != nil && common.Value != nil {
					position = common.Value.Pos()
				}
				if position == token.NoPos {
					position = function.Pos()
				}
				callees := make([]*ssa.Function, 0, 1)
				if asynchronous {
					if timerCallback {
						if len(common.Args) != 2 {
							return semanticError(functionPackage.Fset, position, rejectProof, "time.AfterFunc requires a duration and one callback")
						}
						callee, captures, ok := resolveStaticFunctionArgument(common.Args[1])
						if !ok || len(captures) != 0 {
							return semanticError(functionPackage.Fset, position, rejectProof, "time.AfterFunc callback must be one statically known function with no captures")
						}
						callees = append(callees, callee)
					} else {
						callee, _, err := asyncLaunchTarget(common)
						if err != nil {
							return wrapSemanticError(functionPackage.Fset, position, rejectProof, err)
						}
						callees = append(callees, callee)
					}
				} else if callee := common.StaticCallee(); callee != nil {
					callees = append(callees, callee)
				} else if call != nil && common.IsInvoke() {
					if receiverCall, ok := common.Value.(*ssa.Call); ok &&
						fnvWidth(externalFunctionIR(receiverCall.Call.StaticCallee())) != 0 {
						continue
					}
					if common.Method != nil && common.Method.Name() == "Write" {
						if makeIface, ok := common.Value.(*ssa.MakeInterface); ok && isKernelSocketPointerType(makeIface.X.Type(), ruraqPackagePath) {
							continue
						}
					}
					targets, resolved := resolveStaticInterfaceCallsWithAliases(call, planning.interfaceParamTypes, planning.hydratedAliases)
					if !resolved {
						message := "interface call has no statically proven concrete target set"
						if _, parameter := common.Value.(*ssa.Parameter); parameter && isInterfaceType(common.Value.Type()) {
							message = "interface-valued subprogram parameters require call-site specialization over a closed concrete type set"
						}
						return semanticError(functionPackage.Fset, position, rejectProof, message)
					}
					for _, target := range targets {
						callees = append(callees, target.function)
					}
				} else if _, ok := common.Value.(*ssa.Builtin); ok {
					continue
				} else if call != nil && !common.IsInvoke() {
					if programArrayInvocationSource(call, ruraqPackagePath) {
						continue
					}
					targets, resolved := resolveStaticFunctionCallTargets(call)
					if resolved {
						callees = append(callees, targets...)
					} else if callbacks, callbackResolved := resolveFunctionParameterCallTargets(call, function, edges, function.Pkg != nil && entry.Pkg != nil && function.Pkg != entry.Pkg); callbackResolved {
						callees = append(callees, callbacks...)
					} else {
						signature := common.Signature()
						if signature != nil {
							for index := range signature.Params().Len() {
								if _, isFunction := types.Unalias(signature.Params().At(index).Type()).Underlying().(*types.Signature); !isFunction {
									continue
								}
								if abiErr := validateSubprogramSignatureWithFunctionParameters(currentBPF.Subprogram, signature, nil); abiErr != nil {
									return wrapSemanticError(functionPackage.Fset, position, rejectProof, abiErr)
								}
								break
							}
						}
						return semanticError(functionPackage.Fset, position, rejectProof, "call target is not statically resolvable")
					}
				} else {
					return semanticError(functionPackage.Fset, position, rejectProof, "call target is not statically resolvable")
				}
				for _, callee := range callees {
					if isXDPFragmentReadAtCall(call, callee, ruraqPackagePath) {
						// ReadAt is lowered directly from the packet intrinsic at the
						// call site, so its Go method body is not a BPF subprogram.
						continue
					}
					calleeExternal := externalFunctionIR(callee)
					if !resolveCallTarget(calleeExternal, ruraqPackagePath, true).visitsBody() {
						continue
					}
					fset := functionPackage.Fset
					if ssaFunctionPackagePath(callee) == "" {
						return semanticError(fset, position, rejectProof, "call target is not statically resolvable")
					}
					// Lazy package SSA does not populate callee.Params until the
					// owning package is built. Build or hydrate it before using
					// parameter metadata for interface specialization.
					if state[callee] == 0 {
						if err := buildFunction(callee); err != nil {
							return err
						}
					}
					calleePackage := sourcePackageForFunction(callee, packageSources)
					if state[callee] == 0 && (calleePackage == nil ||
						(functionSyntax(callee) == nil && !isStaticMethodExpressionThunk(callee) && !isBoundMethodThunk(callee)) ||
						len(callee.Blocks) == 0) {
						if hydrate != nil {
							if hydratedCallee, ok := hydrate(callee); ok {
								callee = hydratedCallee
								calleePackage = sourcePackageForFunction(callee, packageSources)
							}
						}
					}
					edgeCall := call
					if timerCallback {
						edgeCall = nil
					}
					edges = append(edges, callEdge{caller: function, callee: callee, call: edgeCall, pos: position, asynchronous: asynchronous})
					if !asynchronous && !common.IsInvoke() {
						for argIdx, arg := range common.Args {
							if argIdx >= len(callee.Params) {
								break
							}
							param := callee.Params[argIdx]
							if !isInterfaceType(param.Type()) || (!isSpecializableIOInterfaceType(param.Type()) && callee.Pkg == function.Pkg) {
								continue
							}
							concreteType, _, _, ok := staticInterfaceConcreteValueWithAliases(arg, planning.interfaceParamTypes, planning.hydratedAliases, make(map[ssa.Value]bool))
							if !ok {
								ambiguousInterfaceParams[param] = true
								delete(planning.interfaceParamTypes, param)
								continue
							}
							if prev, exists := planning.interfaceParamTypes[param]; exists {
								if !types.Identical(types.Unalias(prev), types.Unalias(concreteType)) {
									ambiguousInterfaceParams[param] = true
									delete(planning.interfaceParamTypes, param)
								}
							} else if !ambiguousInterfaceParams[param] {
								planning.interfaceParamTypes[param] = concreteType
							}
						}
					}
					if state[callee] != 0 {
						continue
					}
					if calleePackage == nil ||
						(functionSyntax(callee) == nil && !isStaticMethodExpressionThunk(callee) && !isBoundMethodThunk(callee)) ||
						len(callee.Blocks) == 0 {
						baseErr := semanticError(fset, position, rejectImplementation, fmt.Sprintf("source body for %s is unavailable", qualifiedFunctionWithSources(callee, packageSources, ruraqPackagePath)))
						return &diagnosticError{
							Message: fmt.Sprint(baseErr),
							Cause:   baseErr,
							Calls: []diagnosticCall{{
								Name:     qualifiedFunctionWithSources(function, packageSources, ruraqPackagePath),
								Position: fset.Position(position),
							}},
						}
					}
					if len(functions) >= maxFunctions {
						return semanticError(fset, position, rejectImplementation, fmt.Sprintf("reachable call graph exceeds %d functions", maxFunctions))
					}
					state[callee] = 1
					functions = append(functions, callee)
					callPaths[callee] = append(append([]*ssa.Function(nil), callPaths[function]...), callee)
					if err := visit(callee); err != nil {
						return &diagnosticError{
							Message: fmt.Sprint(err),
							Cause:   err,
							Calls: []diagnosticCall{{
								Name:     qualifiedFunctionWithSources(function, packageSources, ruraqPackagePath),
								Position: fset.Position(position),
							}},
						}
					}
					state[callee] = 2
				}
			}
		}
		return nil
	}
	if err := visit(entry); err != nil {
		return nil, nil, err
	}
	state[entry] = 2
	callPaths = shortestCallPaths(entry, functions, edges)
	if cycle := recursiveCallCycle(functions, edges); len(cycle) != 0 {
		// The IR planner specializes every finite call site entering the
		// recursive component, including calls with constant arguments. Keep the
		// frontend SSA graph immutable and rerun reachability with those IR-derived
		// plans so the final module excludes the recursive component.
		if compiler.planBoundedRecursiveCalls(functions, cycle, packageSources, planning) > 0 {
			return compiler.reachableFunctionsWithPlanning(entry, ruraqPackagePath, packageSources, planning, buildFunction, hydrate)
		}
		first := cycle[0]
		functionPackage := sourcePackageForFunction(first.caller, packageSources)
		names := []string{qualifiedFunctionWithSources(first.caller, packageSources, ruraqPackagePath)}
		for _, edge := range cycle {
			names = append(names, qualifiedFunctionWithSources(edge.callee, packageSources, ruraqPackagePath))
		}
		err := semanticError(functionPackage.Fset, first.pos, rejectImplementation, "recursive calls are not supported: "+strings.Join(names, " -> "))
		return nil, nil, withCallPath(callPaths[first.caller], packageSources, ruraqPackagePath, err)
	}
	return functions, callPaths, nil
}

func withCallPath(callPath []*ssa.Function, packageSources sourcePackageMap, sourcePackagePath string, err error) error {
	if err == nil || len(callPath) < 2 {
		return err
	}
	names := make([]string, 0, len(callPath))
	for _, function := range callPath {
		names = append(names, qualifiedFunctionWithSources(function, packageSources, sourcePackagePath))
	}
	return WrapError(fmt.Sprintf("ruraq: call chain %s", strings.Join(names, " -> ")), err)
}

func qualifiedFunction(function *ssa.Function) string {
	if function == nil {
		return "<unknown function>"
	}
	packagePath := ssaFunctionPackagePath(function)
	if packagePath == "" {
		return function.Name()
	}
	return packagePath + "." + function.Name()
}

func qualifiedFunctionWithSources(function *ssa.Function, packageSources sourcePackageMap, sourcePackagePath string) string {
	if function == nil {
		return qualifiedFunction(function)
	}
	source := sourcePackageForFunction(function, packageSources)
	if source != nil && source.root && source.Name != "" {
		if ssaFunctionPackagePath(function) == "command-line-arguments" || source.Module == nil || source.Module.Path != sourcePackagePath {
			return source.Name + "." + function.Name()
		}
	}
	if source == nil || source.Module == nil || source.Module.Path == "" {
		return qualifiedFunction(function)
	}
	relative, err := filepath.Rel(source.Module.Dir, source.Dir)
	if err != nil || relative == ".." || strings.HasPrefix(relative, ".."+string(filepath.Separator)) {
		return qualifiedFunction(function)
	}
	packagePath := source.Module.Path
	if relative != "." {
		packagePath = pathpkg.Join(packagePath, filepath.ToSlash(relative))
	}
	return packagePath + "." + function.Name()
}

type callEdge struct {
	caller       *ssa.Function
	callee       *ssa.Function
	call         *ssa.Call
	pos          token.Pos
	asynchronous bool
}

func recursiveCallCycle(functions []*ssa.Function, edges []callEdge) []callEdge {
	adjacency := make(map[*ssa.Function][]callEdge, len(functions))
	for _, edge := range edges {
		if edge.asynchronous {
			continue
		}
		adjacency[edge.caller] = append(adjacency[edge.caller], edge)
	}
	indices := make(map[*ssa.Function]int, len(functions))
	lowLinks := make(map[*ssa.Function]int, len(functions))
	onStack := make(map[*ssa.Function]bool, len(functions))
	stack := make([]*ssa.Function, 0, len(functions))
	nextIndex := 1
	var recursiveComponent map[*ssa.Function]bool
	var connect func(*ssa.Function)
	connect = func(function *ssa.Function) {
		indices[function] = nextIndex
		lowLinks[function] = nextIndex
		nextIndex++
		stack = append(stack, function)
		onStack[function] = true
		for _, edge := range adjacency[function] {
			callee := edge.callee
			if indices[callee] == 0 {
				connect(callee)
				if lowLinks[callee] < lowLinks[function] {
					lowLinks[function] = lowLinks[callee]
				}
			} else if onStack[callee] && indices[callee] < lowLinks[function] {
				lowLinks[function] = indices[callee]
			}
		}
		if lowLinks[function] != indices[function] {
			return
		}
		component := make(map[*ssa.Function]bool)
		for {
			member := stack[len(stack)-1]
			stack = stack[:len(stack)-1]
			onStack[member] = false
			component[member] = true
			if member == function {
				break
			}
		}
		cyclic := len(component) > 1
		if !cyclic {
			for _, edge := range adjacency[function] {
				if edge.callee == function {
					cyclic = true
					break
				}
			}
		}
		if cyclic && recursiveComponent == nil {
			recursiveComponent = component
		}
	}
	for _, function := range functions {
		if indices[function] == 0 {
			connect(function)
		}
	}
	if recursiveComponent == nil {
		return nil
	}
	var start *ssa.Function
	for _, function := range functions {
		if recursiveComponent[function] {
			start = function
			break
		}
	}
	path := make([]callEdge, 0, len(recursiveComponent))
	onPath := map[*ssa.Function]bool{start: true}
	var findCycle func(*ssa.Function) bool
	findCycle = func(function *ssa.Function) bool {
		for _, edge := range adjacency[function] {
			if !recursiveComponent[edge.callee] {
				continue
			}
			path = append(path, edge)
			if edge.callee == start {
				return true
			}
			if !onPath[edge.callee] {
				onPath[edge.callee] = true
				if findCycle(edge.callee) {
					return true
				}
				delete(onPath, edge.callee)
			}
			path = path[:len(path)-1]
		}
		return false
	}
	if !findCycle(start) {
		return nil
	}
	return path
}

func shortestCallPaths(entry *ssa.Function, functions []*ssa.Function, edges []callEdge) map[*ssa.Function][]*ssa.Function {
	adjacency := make(map[*ssa.Function][]*ssa.Function, len(functions))
	for _, edge := range edges {
		adjacency[edge.caller] = append(adjacency[edge.caller], edge.callee)
	}
	paths := map[*ssa.Function][]*ssa.Function{entry: {entry}}
	worklist := []*ssa.Function{entry}
	for len(worklist) != 0 {
		caller := worklist[0]
		worklist = worklist[1:]
		for _, callee := range adjacency[caller] {
			if _, seen := paths[callee]; seen {
				continue
			}
			paths[callee] = append(append([]*ssa.Function(nil), paths[caller]...), callee)
			worklist = append(worklist, callee)
		}
	}
	return paths
}

// semanticOperation is a Go operation whose implementation needs a target
// contract that ordinary SSA lowering cannot provide.

func isSupportedClosure(function *ssa.Function) bool {
	if function == nil || function.Signature == nil || function.Signature.Variadic() {
		return false
	}
	if isBoundMethodThunk(function) {
		return true
	}
	if functionSyntax(function) == nil {
		return false
	}
	if _, ok := functionSyntax(function).(*ast.FuncLit); !ok {
		return false
	}
	for _, freevar := range function.FreeVars {
		pointer, ok := types.Unalias(freevar.Type()).Underlying().(*types.Pointer)
		if !ok || !isMemoryType(pointer.Elem()) {
			return false
		}
		referrers := freevar.Referrers()
		if referrers == nil {
			continue
		}
		for _, referrer := range *referrers {
			if _, ok := referrer.(*ssa.DebugRef); ok {
				continue
			}
			switch referrer := referrer.(type) {
			case *ssa.UnOp:
				if referrer.Op != token.MUL || referrer.X != freevar || !isMemoryType(referrer.Type()) ||
					!types.Identical(types.Unalias(referrer.Type()), types.Unalias(pointer.Elem())) {
					return false
				}
			case *ssa.Store:
				if referrer.Addr != freevar || !isMemoryType(referrer.Val.Type()) || !types.AssignableTo(referrer.Val.Type(), pointer.Elem()) {
					return false
				}
			case *ssa.FieldAddr:
				structure, ok := types.Unalias(pointer.Elem()).Underlying().(*types.Struct)
				if referrer.X != freevar || !ok || referrer.Field < 0 || referrer.Field >= structure.NumFields() ||
					!isMemoryType(structure.Field(referrer.Field).Type()) {
					return false
				}
			case *ssa.IndexAddr:
				array, ok := types.Unalias(pointer.Elem()).Underlying().(*types.Array)
				if referrer.X != freevar || !ok || !isMemoryType(array.Elem()) {
					return false
				}
			default:
				return false
			}
		}
	}
	return true
}

// isStaticMethodExpressionThunk accepts only the compiler-generated wrapper
// for a method expression whose entire body forwards its explicit receiver and
// arguments to one statically resolved method. This keeps T.M and (*T).M as
// direct calls without admitting arbitrary synthetic functions or function
// values with runtime-selected targets.

func isStaticMethodExpressionThunk(function *ssa.Function) bool {
	if function == nil || function.Signature == nil ||
		!strings.HasPrefix(function.Synthetic, "thunk for func ") ||
		function.Signature.Recv() != nil || len(function.TypeArgs()) != 0 ||
		len(function.FreeVars) != 0 || len(function.Blocks) != 1 {
		return false
	}
	block := function.Blocks[0]
	if block == nil || len(block.Instrs) != 2 {
		return false
	}
	call, ok := block.Instrs[0].(*ssa.Call)
	if !ok || call.Call.IsInvoke() || len(call.Call.Args) != len(function.Params) {
		return false
	}
	callee := call.Call.StaticCallee()
	if callee == nil || callee.Signature == nil || callee.Signature.Recv() == nil ||
		callee.Signature.TypeParams() != nil || len(callee.TypeArgs()) != 0 ||
		len(callee.FreeVars) != 0 || len(function.Params) != callee.Signature.Params().Len()+1 ||
		function.Signature.Results().Len() != callee.Signature.Results().Len() {
		return false
	}
	for index, argument := range call.Call.Args {
		if argument != function.Params[index] {
			return false
		}
		var parameterType types.Type
		if index == 0 {
			parameterType = callee.Signature.Recv().Type()
		} else {
			parameterType = callee.Signature.Params().At(index - 1).Type()
		}
		if !types.AssignableTo(function.Params[index].Type(), parameterType) {
			return false
		}
	}
	for index := 0; index < function.Signature.Results().Len(); index++ {
		if !types.Identical(
			types.Unalias(function.Signature.Results().At(index).Type()),
			types.Unalias(callee.Signature.Results().At(index).Type()),
		) {
			return false
		}
	}
	returned, ok := block.Instrs[1].(*ssa.Return)
	if !ok {
		return false
	}
	if len(returned.Results) == 0 {
		return function.Signature.Results().Len() == 0
	}
	return len(returned.Results) == 1 && returned.Results[0] == call
}

// isBoundMethodThunk accepts only the SSA wrapper for a method value whose
// sole free variable is the receiver and whose body directly invokes that
// method. Captures are limited to scalar value receivers or pointer receivers
// to supported local memory; computed method targets are not admitted.

func isBoundMethodThunk(function *ssa.Function) bool {
	if function == nil || function.Signature == nil ||
		!strings.HasPrefix(function.Synthetic, "bound method wrapper for func ") ||
		function.Signature.Recv() != nil || len(function.TypeArgs()) != 0 ||
		len(function.FreeVars) != 1 || len(function.Blocks) != 1 {
		return false
	}
	freevar := function.FreeVars[0]
	receiverType := types.Unalias(freevar.Type())
	if pointer, ok := receiverType.Underlying().(*types.Pointer); ok {
		if !isMemoryType(pointer.Elem()) {
			return false
		}
	} else if !isScalar(receiverType) {
		return false
	}
	block := function.Blocks[0]
	if block == nil || len(block.Instrs) != 2 {
		return false
	}
	call, ok := block.Instrs[0].(*ssa.Call)
	if !ok || call.Call.IsInvoke() || len(call.Call.Args) != len(function.Params)+1 || call.Call.Args[0] != freevar {
		return false
	}
	callee := call.Call.StaticCallee()
	if callee == nil || callee.Signature == nil || callee.Signature.Recv() == nil ||
		callee.Signature.TypeParams() != nil || len(callee.TypeArgs()) != 0 ||
		len(callee.FreeVars) != 0 ||
		function.Signature.Params().Len() != callee.Signature.Params().Len() ||
		function.Signature.Results().Len() != callee.Signature.Results().Len() ||
		!types.AssignableTo(freevar.Type(), callee.Signature.Recv().Type()) ||
		ssaFunctionPackagePath(function) != ssaFunctionPackagePath(callee) {
		return false
	}
	for index, parameter := range function.Params {
		if call.Call.Args[index+1] != parameter ||
			!types.AssignableTo(parameter.Type(), callee.Signature.Params().At(index).Type()) ||
			!types.Identical(
				types.Unalias(function.Signature.Params().At(index).Type()),
				types.Unalias(callee.Signature.Params().At(index).Type()),
			) {
			return false
		}
	}
	for index := 0; index < function.Signature.Results().Len(); index++ {
		if !types.Identical(
			types.Unalias(function.Signature.Results().At(index).Type()),
			types.Unalias(callee.Signature.Results().At(index).Type()),
		) {
			return false
		}
	}
	returned, ok := block.Instrs[1].(*ssa.Return)
	if !ok {
		return false
	}
	if len(returned.Results) == 0 {
		return function.Signature.Results().Len() == 0
	}
	return len(returned.Results) == 1 && returned.Results[0] == call
}

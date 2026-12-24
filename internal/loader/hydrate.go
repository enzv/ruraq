// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package loader

import (
	"context"
	"fmt"
	"go/ast"
	"go/constant"
	"go/parser"
	"go/token"
	"go/types"
	"log/slog"
	pathpkg "path"
	"path/filepath"
	"sort"
	"strings"
	"time"

	"golang.org/x/tools/go/packages"
	"golang.org/x/tools/go/ssa"

	"ruraq.dev/internal/diag"
	"ruraq.dev/internal/isa"
	"ruraq.dev/internal/mir"
)

// ReachableHooks supplies compiler-layer predicates and MIR-only passes
// needed during SSA reachability without introducing upward or sibling imports.
type ReachableHooks struct {
	Build                           BuildHooks
	Global                          GlobalPlanHooks
	Logger                          *slog.Logger
	MaxFunctions                    int
	PlanBoundedRecursion            func(module *mir.Module, cycle []*mir.CallEdge) map[*mir.Inst]mir.BoundedRecursiveCall
	SupportedProgramArraySig        func(sig *types.Signature, packagePath string) bool
	IsProgramArrayType              func(typ types.Type, packagePath string) bool
	BindDynamicObjectInterfaceCalls func(module *mir.Module)
	BindXDPFragmentReadAtCalls      func(module *mir.Module)
	IsPackageEntry                  func(root *SourcePackage, fn *types.Func, packagePath string) bool
	ObjectConcreteType              func(module *mir.Module, fn *mir.Func, id mir.ValueID) types.Type
	IsObjectReaderAt                func(fn *mir.ExternalFunc, packagePath string) bool
}

func resolveCallWithHooks(resolve CallResolver, external *mir.ExternalFunc, ruraqPackagePath string, hasBody bool) mir.CallResolution {
	if resolve != nil {
		return resolve(external, ruraqPackagePath, hasBody)
	}
	if hasBody {
		return mir.CallResolution{Kind: mir.CallResolveOrdinaryBody}
	}
	return mir.CallResolution{Kind: mir.CallResolveUnavailableExternal, Reason: "declaration has no Go SSA body or exact compiler contract"}
}

const (
	rejectImplementationPlaceholder = 2
	rejectProofPlaceholder          = 4
)

func proofErrorReject(fset *token.FileSet, pos token.Pos, reason int, message string) error {
	return wrapProofErrorReject(fset, pos, reason, diag.Errorf("%s", message))
}

func wrapProofErrorReject(fset *token.FileSet, pos token.Pos, reason int, err error) error {
	specs := diag.Specs()
	category := "is unsupported"
	code := ""
	if idx := reason - 1; idx >= 0 && idx < len(specs) {
		category = specs[idx].Category
		code = specs[idx].Code
	}
	diagnostic := &diag.Error{
		Pos:       pos,
		Operation: "ruraq",
		Message:   diag.Errorf("%v (%s)", err, category).Error(),
		Phase:     diag.Analyze,
		Code:      code,
		Cause:     err,
	}
	if pos != token.NoPos && fset != nil {
		diagnostic.Position = fset.Position(pos)
	}
	return diagnostic
}

func isTimeAfterFuncExternal(fn *mir.ExternalFunc) bool {
	return fn != nil && fn.PkgPath == "time" && fn.Name == "AfterFunc"
}

func fnvWidth(fn *mir.ExternalFunc) int {
	if fn == nil || fn.PkgPath != "hash/fnv" {
		return 0
	}
	switch fn.Name {
	case "New32", "New32a":
		return 32
	case "New64", "New64a":
		return 64
	default:
		return 0
	}
}

func constantInt64Value(value ssa.Value) (int64, bool) {
	constantValue, ok := value.(*ssa.Const)
	if !ok || constantValue.Value == nil || constantValue.Value.Kind() != constant.Int {
		return 0, false
	}
	return constant.Int64Val(constantValue.Value)
}

// SSAFunctionPackagePath is used only while loading or walking frontend
// functions that have not yet been associated with a mir.Func.
func SSAFunctionPackagePath(function *ssa.Function) string {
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


// programArrayInvocationSource is used during frontend reachability, before
// the call has an mir.Inst and the canonical programArrayInvocationIR
// can classify it.
func programArrayInvocationSource(call *ssa.Call, packagePath string, hooks ReachableHooks) bool {
	if call == nil || call.Call.IsInvoke() || !(hooks.SupportedProgramArraySig != nil && hooks.SupportedProgramArraySig(call.Call.Signature(), packagePath)) {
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
			return (hooks.IsProgramArrayType != nil && hooks.IsProgramArrayType(value.X.Type(), packagePath))
		default:
			return false
		}
	}
	return false
}


func GlobalModificationFunctions(loaded *CompiledPkg, sources SourcePackageMap, root *SourcePackage, packagePath string, hooks ReachableHooks) ([]*ssa.Function, error) {
	known := make(map[*ssa.Function]bool)
	var queue []*ssa.Function
	var result []*ssa.Function
	packages := loaded.SSAPackageMap()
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
			if hooks.IsPackageEntry != nil && hooks.IsPackageEntry(root, object, packagePath) {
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
		if err := loaded.EnsureFunctionBuilt(function); err != nil {
			return nil, err
		}
		known[function] = true
		result = append(result, function)
		for _, block := range ReachableBlocks(function) {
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



// HydrationState maintains a single shared ssa.Program and type universe for
// on-demand hydration of export-data-only packages (Go stdlib or cached
// modules) during one reachableModuleIR invocation.
type HydrationState struct {
	fset     *token.FileSet
	roots    []*packages.Package
	program  *ssa.Program
	typePkgs map[string]*types.Package
	ssaPkgs  map[string]*ssa.Package
	sources  map[string]*SourcePackage
	instSeq  int
}

func NewHydrationState(roots []*packages.Package, fset *token.FileSet) *HydrationState {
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
	return &HydrationState{
		fset:     fset,
		roots:    roots,
		program:  ssa.NewProgram(fset, ssa.InstantiateGenerics),
		typePkgs: typePkgs,
		ssaPkgs:  make(map[string]*ssa.Package),
		sources:  make(map[string]*SourcePackage),
	}
}

func (h *HydrationState) addDepStubs(pkg *types.Package, visited map[*types.Package]bool) {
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

func (h *HydrationState) hydratePackage(pkgPath string) (*SourcePackage, *ssa.Package, error) {
	if ssaPkg, ok := h.ssaPkgs[pkgPath]; ok {
		return h.sources[pkgPath], ssaPkg, nil
	}
	orig := FindPackageByPath(h.roots, pkgPath)
	if orig == nil || len(orig.CompiledGoFiles) == 0 {
		h.ssaPkgs[pkgPath] = nil
		return nil, nil, diag.Errorf("ruraq: source files for %s are unavailable", pkgPath)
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
		return nil, nil, diag.Errorf("ruraq: hydrate %s failed typecheck: %v", pkgPath, cp.Errors)
	}
	visited := map[*types.Package]bool{cp.Types: true}
	for _, imp := range cp.Types.Imports() {
		h.addDepStubs(imp, visited)
	}
	ssaPkg := h.program.CreatePackage(cp.Types, cp.Syntax, cp.TypesInfo, true)
	ssaPkg.Build()
	srcPkg := &SourcePackage{
		Package:      &cp,
		FileVersions: cp.TypesInfo.FileVersions,
	}
	if cp.Module != nil {
		srcPkg.ModuleGoVersion = cp.Module.GoVersion
	}
	h.ssaPkgs[pkgPath] = ssaPkg
	h.sources[pkgPath] = srcPkg
	return srcPkg, ssaPkg, nil
}

func sameHydratedSignature(a, b *types.Signature) bool {
	if a == nil || b == nil {
		return a == b
	}
	return mir.SameHydratedType(a, b, make(map[[2]types.Type]bool))
}

func identicalParamAndResultTypes(a, b *types.Signature) bool {
	if a == nil || b == nil || a.Variadic() != b.Variadic() ||
		a.Params().Len() != b.Params().Len() || a.Results().Len() != b.Results().Len() {
		return false
	}
	seen := make(map[[2]types.Type]bool)
	for i := range a.Params().Len() {
		if !mir.SameHydratedType(a.Params().At(i).Type(), b.Params().At(i).Type(), seen) {
			return false
		}
	}
	for i := range a.Results().Len() {
		if !mir.SameHydratedType(a.Results().At(i).Type(), b.Results().At(i).Type(), seen) {
			return false
		}
	}
	return true
}

func (h *HydrationState) resolveMethod(ssaPkg *ssa.Package, target *ssa.Function) *ssa.Function {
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

func (h *HydrationState) instantiateGeneric(ssaPkg *ssa.Package, target *ssa.Function) *ssa.Function {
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

func (h *HydrationState) resolveFunction(ssaPkg *ssa.Package, target *ssa.Function) *ssa.Function {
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

// ReachableModuleIR is the compiler frontend boundary for entry-point
// reachability and BuildModuleIR. Its result is entirely MIR keyed.
func ReachableModuleIR(loaded *CompiledPkg, entry *types.Func, ruraqPackagePath string, sources SourcePackageMap, hooks ReachableHooks) (*mir.Module, map[*mir.Func][]*mir.Func, map[*types.Var]bool, error) {
	started := time.Now()
	logger := hooks.Logger
	if logger == nil {
		logger = slog.New(slog.DiscardHandler)
	}
	if loaded == nil || entry == nil || entry.Pkg() == nil {
		return nil, nil, nil, diag.Errorf("ruraq: entry has no loaded source package")
	}
	if _, err := loaded.BuildSSA(); err != nil {
		return nil, nil, nil, err
	}
	entryPackage := loaded.SSAPackage(entry.Pkg())
	if entryPackage == nil {
		return nil, nil, nil, diag.Errorf("ruraq: could not construct SSA for entry %q", entry.Name())
	}
	frontendEntry, ok := entryPackage.Members[entry.Name()].(*ssa.Function)
	if !ok || frontendEntry.Object() != entry {
		return nil, nil, nil, diag.Errorf("ruraq: could not construct SSA for entry %q", entry.Name())
	}
	if err := loaded.EnsureFunctionBuilt(frontendEntry); err != nil {
		return nil, nil, nil, err
	}
	activeSources := make(SourcePackageMap, len(sources))
	for k, v := range sources {
		activeSources[k] = v
	}
	hydration := NewHydrationState(loaded.Loaded, loaded.Root.Fset)
	hydratedAliases := make(map[*ssa.Function]*ssa.Function)
	activeBuild := func(fn *ssa.Function) error {
		if fn != nil && fn.Prog == hydration.program {
			return nil
		}
		return loaded.EnsureFunctionBuilt(fn)
	}
	planning := FrontendPlanningState{
		boundedRecursion:    make(map[*ssa.Call]mir.BoundedRecursiveCall),
		interfaceParamTypes: make(map[*ssa.Parameter]types.Type),
		hydratedAliases:     hydratedAliases,
	}
	hydrate := func(callee *ssa.Function) (*ssa.Function, bool) {
		depPath := SSAFunctionPackagePath(callee)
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
	reachable, sourcePaths, err := ReachableFunctionsWithPlanning(frontendEntry, ruraqPackagePath, activeSources, &planning, activeBuild, hydrate, hooks)
	if err != nil {
		return nil, nil, nil, err
	}
	if logger.Enabled(context.Background(), slog.LevelDebug) {
		logger.Debug("reachable resolved", "entry", entry.Name(), "funcs", len(reachable), "duration_ms", time.Since(started).Milliseconds())
	}
	module, builder, err := BuildModuleIRFrontendWithAliases(reachable, activeSources, ruraqPackagePath, hydratedAliases, hooks.Build)
	if err != nil {
		return nil, nil, nil, err
	}
	if err := bindFrontendModulePlansIR(module, builder, &planning, hooks); err != nil {
		return nil, nil, nil, err
	}
	bindStaticReaderAtParameterTypesIR(module, hooks)
	if hooks.BindXDPFragmentReadAtCalls != nil { hooks.BindXDPFragmentReadAtCalls(module) }
	if hooks.BindDynamicObjectInterfaceCalls != nil { hooks.BindDynamicObjectInterfaceCalls(module) }
	linkExternalGenericOriginsIR(module)
	paths := make(map[*mir.Func][]*mir.Func, len(sourcePaths))
	for function, sourcePath := range sourcePaths {
		functionIR := builder.FunctionForSSA(function)
		if functionIR == nil {
			continue
		}
		path := make([]*mir.Func, 0, len(sourcePath))
		for _, sourceFunction := range sourcePath {
			if pathFunction := builder.FunctionForSSA(sourceFunction); pathFunction != nil {
				path = append(path, pathFunction)
			}
		}
		paths[functionIR] = path
	}
	var packageModified map[*types.Var]bool
	skippedGlobalScan := true
	for _, source := range sources {
		if !source.Root {
			continue
		}
		if HasOrdinaryPackageGlobalsIR(module, ruraqPackagePath, hooks.Global) {
			skippedGlobalScan = false
			packageModified, err = loaded.PackageGlobalMutationFact(sources, source, ruraqPackagePath, hooks)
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

func (loaded *CompiledPkg) PackageGlobalMutationFact(sources SourcePackageMap, root *SourcePackage, packagePath string, hooks ReachableHooks) (map[*types.Var]bool, error) {
	loaded.mutationMu.Lock()
	defer loaded.mutationMu.Unlock()
	if loaded.mutationsOK {
		return loaded.mutations, loaded.mutationErr
	}
	functions, err := GlobalModificationFunctions(loaded, sources, root, packagePath, hooks)
	if err == nil && len(functions) != 0 {
		var module *mir.Module
		module, err = BuildModuleIRWithOptions(functions, sources, packagePath, true, hooks.Build)
		if err == nil {
			globals := ModifiedPackageGlobalsIR(module.Functions)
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
func bindSourceInterfaceParametersIR(module *mir.Module, builder *ModuleIRBuilder, parameters map[*ssa.Parameter]types.Type) {
	if module == nil || builder == nil || len(parameters) == 0 {
		return
	}
	builder.interfaceParamTypes = parameters
	if module.InterfaceParamIR == nil {
		module.InterfaceParamIR = make(map[*mir.Value]types.Type, len(parameters))
	}
	for sourceParameter, concrete := range parameters {
		if sourceParameter == nil || concrete == nil || sourceParameter.Parent() == nil {
			continue
		}
		function := builder.FunctionForSSA(sourceParameter.Parent())
		if function == nil {
			continue
		}
		parameter := function.Value(builder.ValueID(function, sourceParameter))
		if parameter != nil && parameter.Kind == mir.ValParam {
			module.InterfaceParamIR[parameter] = concrete
		}
	}
}

// bindFrontendModulePlansIR applies source identities to the already-built
// MIR. SSA identities are used only in this adapter while both frontend and
// translated objects are available; the compiler receives the resulting
// mir.Inst- and mir.Value-keyed plans.
func bindFrontendModulePlansIR(module *mir.Module, builder *ModuleIRBuilder, planning *FrontendPlanningState, hooks ReachableHooks) error {
	if module == nil || builder == nil || planning == nil {
		return diag.Errorf("ruraq: cannot bind frontend plans without a completed module")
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
		for _, block := range planning.ReachableBlocks(source) {
			for _, instruction := range block.Instrs {
				call, ok := instruction.(*ssa.Call)
				if ok {
					if plan, planned := planning.boundedRecursion[call]; planned && len(plan.Results) != 0 {
						value := owner.Value(builder.ValueID(owner, call))
						if value == nil || value.Def == nil {
							return diag.Errorf("ruraq: recursive call in %s has no MIR instruction", owner.RelName)
						}
						callIR := value.Def
						module.BoundedRecursionIR[callIR] = plan
						if owner.BoundedRecursionIR == nil {
							owner.BoundedRecursionIR = make(map[*mir.Inst]mir.BoundedRecursiveCall)
						}
						owner.BoundedRecursionIR[callIR] = plan
						maximum := plan.MinInput + int64(len(plan.Results)-1)
						module.Proofs = append(module.Proofs, mir.ProofWitness{
							Rule: mir.ProofBoundedResource, Function: owner.QualifiedName(),
							Position: callIR.Position, Subject: "bounded recursive call",
							Reason: fmt.Sprintf("argument range [%d, %d] was exhaustively evaluated; maximum recursive depth is %d and the call expands to %d finite cases", plan.MinInput, maximum, plan.MaxDepth, len(plan.Results)),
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
	return mir.VerifyModule(module)
}

// bindStaticReaderAtParameterTypesIR fills in closed-world io.ReaderAt
// parameter types from direct calls that the frontend did not specialize.
// It accepts a parameter only when every reachable call site supplies the
// same concrete, assignable type; unresolved or mixed call sites stay dynamic.
func bindStaticReaderAtParameterTypesIR(module *mir.Module, hooks ReachableHooks) {
	if module == nil || len(module.Functions) == 0 {
		return
	}
	if module.InterfaceParamIR == nil {
		module.InterfaceParamIR = make(map[*mir.Value]types.Type)
	}

	for range len(module.Functions) {
		candidates := make(map[*mir.Value]types.Type)
		seen := make(map[*mir.Value]bool)
		unresolved := make(map[*mir.Value]bool)
		ambiguous := make(map[*mir.Value]bool)
		for _, caller := range module.Functions {
			if caller == nil {
				continue
			}
			for _, block := range caller.Blocks {
				for _, instruction := range block.Instructions {
					if instruction == nil || instruction.Operation != mir.OpCall || instruction.Call == nil ||
						instruction.Call.IsInvoke || instruction.Call.StaticCallee == nil {
						continue
					}
					target := instruction.Call.StaticCallee
					for index, argument := range instruction.Call.Args {
						if index >= len(target.Params) {
							break
						}
						parameter := target.Value(target.Params[index])
						if parameter == nil || !mir.IsSpecializableIOInterfaceType(parameter.Type) || module.InterfaceParamIR[parameter] != nil {
							continue
						}
						seen[parameter] = true
						var concrete types.Type
						if hooks.ObjectConcreteType != nil {
							concrete = hooks.ObjectConcreteType(module, caller, argument)
						}
						if concrete == nil || mir.IsSpecializableIOInterfaceType(concrete) || !types.AssignableTo(concrete, parameter.Type) {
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
func linkExternalGenericOriginsIR(module *mir.Module) {
	if module == nil {
		return
	}
	for _, function := range module.Functions {
		if function == nil || function.Origin != nil || function.OriginExt == nil || len(function.TypeArgs) == 0 {
			continue
		}
		origin := function.OriginExt
		function.Origin = &mir.Func{
			Name: origin.Name, RelName: origin.RelName, PkgPath: origin.PkgPath,
			Signature: origin.Signature, Object: origin.Object,
			TypeArgs: append([]types.Type(nil), origin.TypeArgs...), TypeParams: origin.TypeParams,
			Synthetic: origin.Synthetic,
		}
	}
}


// Range analysis is performed on the temporary mir.Module built here. The plan
// remains keyed by the source *ssa.Call only long enough for the next frontend
// reachability pass to hand it to BuildModuleIR, which translates it to an
// mir.Inst-keyed plan before compiler passes consume it.
func planBoundedRecursiveCalls(functions []*ssa.Function, cycle []CallEdge, packageSources SourcePackageMap, planning *FrontendPlanningState, ruraqPackagePath string, hooks ReachableHooks) int {
	module, builder, err := BuildModuleIRFrontend(functions, packageSources, ruraqPackagePath, hooks.Build)
	if err != nil {
		return 0
	}
	if err := mir.VerifyModule(module); err != nil {
		return 0
	}
	cycleIR := make([]*mir.CallEdge, 0, len(cycle))
	for _, edge := range cycle {
		caller := builder.FunctionForSSA(edge.caller)
		callee := builder.FunctionForSSA(edge.callee)
		call := builder.InstructionForSSA(caller, edge.call)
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
	if hooks.PlanBoundedRecursion == nil {
		return 0
	}
	plansIR := hooks.PlanBoundedRecursion(module, cycleIR)
	if len(plansIR) == 0 {
		return 0
	}
	plans := make(map[*ssa.Call]mir.BoundedRecursiveCall, len(plansIR))
	for instruction, plan := range plansIR {
		if instruction == nil || instruction.Block == nil || instruction.Block.Function == nil {
			return 0
		}
		source, ok := builder.SourceInstructionForIR( instruction.Block.Function, instruction).(*ssa.Call)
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

// FrontendPlanningState holds source identities only while packages.go walks
// the frontend call graph. reachableModuleIR translates its completed plans
// onto mir.Module before returning to compilation.
type FrontendPlanningState struct {
	blocks              map[*ssa.Function][]*ssa.BasicBlock
	boundedRecursion    map[*ssa.Call]mir.BoundedRecursiveCall
	interfaceParamTypes map[*ssa.Parameter]types.Type
	hydratedAliases     map[*ssa.Function]*ssa.Function
}

func (planning *FrontendPlanningState) ReachableBlocks(function *ssa.Function) []*ssa.BasicBlock {
	if planning == nil || function == nil {
		return nil
	}
	if planning.blocks == nil {
		planning.blocks = make(map[*ssa.Function][]*ssa.BasicBlock)
	}
	if blocks, ok := planning.blocks[function]; ok {
		return blocks
	}
	blocks := ReachableBlocks(function)
	planning.blocks[function] = blocks
	return blocks
}


func FunctionSyntax(function *ssa.Function) ast.Node {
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

func SourcePackageForFunction(function *ssa.Function, packageSources SourcePackageMap) *SourcePackage {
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
		return SourcePackageForFunction(origin, packageSources)
	}
	return nil
}


type staticInterfaceCall struct {
	function      *ssa.Function
	receiver      ssa.Value
	concreteType  types.Type
	payloadInSlot bool
}

func supportedStaticInterfaceConcreteValue(typ types.Type) bool {
	return mir.SupportedInterfaceConcreteValue(typ) || mir.IsKernelSocketPointerType(typ, "ruraq.dev")
}

func isBinaryParametersFileFunction(fn *mir.ExternalFunc) (types.Type, bool) {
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
	if !mir.IsIOReaderAtType(fn.Signature.Results().At(0).Type()) {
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
		if !mir.IsScalar(concrete) {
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
		!mir.SameHydratedType(function.Signature.Recv().Type(), concreteType, make(map[[2]types.Type]bool)) ||
		!mir.IdenticalMethodSignature(function.Signature, call.Call.Signature()) {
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
		if !mir.IsScalar(typ) {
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
				if concreteType != nil && !mir.SameHydratedType(concreteType, storedType, make(map[[2]types.Type]bool)) {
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
			if concreteType, ok := isBinaryParametersFileFunction(ExternalFunctionIR(callee)); ok {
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
			if !ok || (!mir.IsScalar(edgeType) && !isPointerType(edgeType)) {
				return nil, nil, false, false
			}
			if concreteType == nil {
				concreteType = edgeType
			} else if !mir.SameHydratedType(concreteType, edgeType, make(map[[2]types.Type]bool)) {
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
			} else if !mir.SameHydratedType(concreteType, rt, make(map[[2]types.Type]bool)) {
				return nil, false
			}
		}
	}
	return concreteType, concreteType != nil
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

func resolveFunctionParameterCallTargets(call *ssa.Call, function *ssa.Function, edges []CallEdge, allowAnyCapture bool) ([]*ssa.Function, bool) {
	if call == nil || function == nil {
		return nil, false
	}
	parameter, ok := call.Call.Value.(*ssa.Parameter)
	if !ok || parameter.Parent() != function {
		return nil, false
	}
	return resolveForwardedFunctionParameters(parameter, function, edges, allowAnyCapture, make(map[*ssa.Parameter]bool))
}

func resolveForwardedFunctionParameters(parameter *ssa.Parameter, function *ssa.Function, edges []CallEdge, allowAnyCapture bool, seen map[*ssa.Parameter]bool) ([]*ssa.Function, bool) {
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
		if !ok || !mir.IsMemoryType(pointer.Elem()) {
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
		if !ok || !mir.IsMemoryType(pointer.Elem()) {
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
		!mir.IdenticalFunctionTypes(call.Call.Value.Type(), call.Call.Signature()) {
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
			!mir.IdenticalFunctionTypes(value.Type(), value.Signature) {
			return nil, false
		}
		return []*ssa.Function{value}, true
	case *ssa.MakeClosure:
		function, ok := value.Fn.(*ssa.Function)
		if !ok || function == nil || len(function.FreeVars) != 0 || len(value.Bindings) != 0 ||
			!mir.IdenticalFunctionTypes(value.Type(), function.Signature) {
			return nil, false
		}
		return []*ssa.Function{function}, true
	case *ssa.ChangeType:
		if !mir.IdenticalFunctionTypes(value.Type(), value.X.Type()) {
			return nil, false
		}
		return staticFunctionValueTargets(value.X, visiting)
	case *ssa.Phi:
		if len(value.Edges) == 0 {
			return nil, false
		}
		var targets []*ssa.Function
		for _, edge := range value.Edges {
			if !mir.IdenticalFunctionTypes(value.Type(), edge.Type()) {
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
	if fn == nil || fn.Name() != "Packet" || fn.Signature.Recv() == nil || fn.Signature.Results().Len() != 1 || !mir.IsIOReaderAtType(fn.Signature.Results().At(0).Type()) {
		return nil, false
	}
	object := fn.Object()
	if object == nil || object.Pkg() == nil {
		return nil, false
	}
	path := SSAFunctionPackagePath(fn)
	recv := fn.Signature.Recv().Type()
	if mir.IsContextType(recv, path, "XDP") {
		obj := object.Pkg().Scope().Lookup("fragmentReader")
		if obj == nil {
			return nil, false
		}
		return types.NewPointer(obj.Type()), true
	}
	if mir.IsContextType(recv, path, "Netfilter") {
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
func isXDPFragmentReadAtCall(call *ssa.Call, callee *ssa.Function, packagePath string, hooks ReachableHooks) bool {
	if call == nil || callee == nil || !call.Call.IsInvoke() || call.Call.Method == nil ||
		call.Call.Method.Name() != "ReadAt" || len(call.Call.Args) != 2 || callee.Signature == nil ||
		callee.Signature.Recv() == nil || callee.Signature.Params().Len() != 2 || callee.Signature.Results().Len() != 2 {
		return false
	}
	if hooks.IsObjectReaderAt == nil || !hooks.IsObjectReaderAt(ExternalFunctionIR(callee), packagePath) || !mir.IsContextType(callee.Signature.Recv().Type(), packagePath, "fragmentReader") {
		return false
	}
	buffer, ok := types.Unalias(callee.Signature.Params().At(0).Type()).Underlying().(*types.Slice)
	if !ok || !types.Identical(types.Unalias(buffer.Elem()), types.Typ[types.Byte]) ||
		!types.Identical(types.Unalias(callee.Signature.Params().At(1).Type()), types.Typ[types.Int64]) ||
		!types.Identical(types.Unalias(callee.Signature.Results().At(0).Type()), types.Typ[types.Int]) ||
		!mir.IsErrorType(callee.Signature.Results().At(1).Type()) {
		return false
	}
	reader, ok := call.Call.Value.(*ssa.Call)
	if !ok || reader.Call.IsInvoke() {
		return false
	}
	_, ok = xdpFragmentReader(reader.Call.StaticCallee())
	return ok && mir.IsIOReaderAtType(call.Call.Value.Type())
}

// bindDynamicObjectInterfaceExternalCalls records a single statically
// resolved external interface target as StaticExt when it is an ruraq dynamic
// object intrinsic. The call remains an invoke so ownership and lowering use
// its original receiver and arguments.

func asyncLaunchTarget(common *ssa.CallCommon) (*ssa.Function, *ssa.MakeClosure, error) {
	if common == nil || common.IsInvoke() {
		return nil, nil, diag.Errorf("go target must be a statically resolved direct function or function literal")
	}
	if closure, ok := common.Value.(*ssa.MakeClosure); ok {
		callee, ok := closure.Fn.(*ssa.Function)
		if !ok {
			return nil, nil, diag.Errorf("go closure target is not statically resolved")
		}
		return callee, closure, nil
	}
	if callee := common.StaticCallee(); callee != nil {
		return callee, nil, nil
	}
	return nil, nil, diag.Errorf("go target must be a statically resolved direct function or function literal")
}

func isTimeAfterFuncFunction(function *ssa.Function) bool {
	return isTimeAfterFuncExternal(ExternalFunctionIR(function))
}

// SSA frontend reachability and call-graph helpers live in packages.go so the
// semantic pass can consume only the translated mir.Module.

func ReachableBlocks(function *ssa.Function) []*ssa.BasicBlock {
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

func ReachableFunctionsWithPlanning(entry *ssa.Function, ruraqPackagePath string, packageSources SourcePackageMap, planning *FrontendPlanningState, buildFunction func(*ssa.Function) error, hydrate func(*ssa.Function) (*ssa.Function, bool), hooks ReachableHooks) ([]*ssa.Function, map[*ssa.Function][]*ssa.Function, error) {
	if planning == nil {
		planning = &FrontendPlanningState{}
	}
	if planning.boundedRecursion == nil {
		planning.boundedRecursion = make(map[*ssa.Call]mir.BoundedRecursiveCall)
	}
	if planning.blocks == nil {
		planning.blocks = make(map[*ssa.Function][]*ssa.BasicBlock)
	}
	planning.interfaceParamTypes = make(map[*ssa.Parameter]types.Type)
	functions := []*ssa.Function{entry}
	callPaths := map[*ssa.Function][]*ssa.Function{entry: {entry}}
	state := make(map[*ssa.Function]uint8)
	var edges []CallEdge
	ambiguousInterfaceParams := make(map[*ssa.Parameter]bool)
	state[entry] = 1
	var visit func(*ssa.Function) error
	visit = func(function *ssa.Function) error {
		if err := buildFunction(function); err != nil {
			return err
		}
		functionPackage := SourcePackageForFunction(function, packageSources)
		if functionPackage == nil {
			return diag.Errorf("ruraq: source package for %s is unavailable", qualifiedFunctionWithSources(function, packageSources, ruraqPackagePath))
		}
		for _, block := range planning.ReachableBlocks(function) {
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
							return proofErrorReject(functionPackage.Fset, position, rejectProofPlaceholder, "time.AfterFunc requires a duration and one callback")
						}
						callee, captures, ok := resolveStaticFunctionArgument(common.Args[1])
						if !ok || len(captures) != 0 {
							return proofErrorReject(functionPackage.Fset, position, rejectProofPlaceholder, "time.AfterFunc callback must be one statically known function with no captures")
						}
						callees = append(callees, callee)
					} else {
						callee, _, err := asyncLaunchTarget(common)
						if err != nil {
							return wrapProofErrorReject(functionPackage.Fset, position, rejectProofPlaceholder, err)
						}
						callees = append(callees, callee)
					}
				} else if callee := common.StaticCallee(); callee != nil {
					callees = append(callees, callee)
				} else if call != nil && common.IsInvoke() {
					if receiverCall, ok := common.Value.(*ssa.Call); ok &&
						fnvWidth(ExternalFunctionIR(receiverCall.Call.StaticCallee())) != 0 {
						continue
					}
					if common.Method != nil && common.Method.Name() == "Write" {
						if makeIface, ok := common.Value.(*ssa.MakeInterface); ok && mir.IsKernelSocketPointerType(makeIface.X.Type(), ruraqPackagePath) {
							continue
						}
					}
					targets, resolved := resolveStaticInterfaceCallsWithAliases(call, planning.interfaceParamTypes, planning.hydratedAliases)
					if !resolved {
						message := "interface call has no statically proven concrete target set"
						if _, parameter := common.Value.(*ssa.Parameter); parameter && mir.IsInterfaceType(common.Value.Type()) {
							message = "interface-valued subprogram parameters require call-site specialization over a closed concrete type set"
						}
						return proofErrorReject(functionPackage.Fset, position, rejectProofPlaceholder, message)
					}
					for _, target := range targets {
						callees = append(callees, target.function)
					}
				} else if _, ok := common.Value.(*ssa.Builtin); ok {
					continue
				} else if call != nil && !common.IsInvoke() {
					if programArrayInvocationSource(call, ruraqPackagePath, hooks) {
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
								if abiErr := mir.ValidateSubprogramSignature(isa.Current.Subprogram, signature, nil); abiErr != nil {
									return wrapProofErrorReject(functionPackage.Fset, position, rejectProofPlaceholder, abiErr)
								}
								break
							}
						}
						return proofErrorReject(functionPackage.Fset, position, rejectProofPlaceholder, "call target is not statically resolvable")
					}
				} else {
					return proofErrorReject(functionPackage.Fset, position, rejectProofPlaceholder, "call target is not statically resolvable")
				}
				for _, callee := range callees {
					if isXDPFragmentReadAtCall(call, callee, ruraqPackagePath, hooks) {
						// ReadAt is lowered directly from the packet intrinsic at the
						// call site, so its Go method body is not a BPF subprogram.
						continue
					}
					calleeExternal := ExternalFunctionIR(callee)
					if !resolveCallWithHooks(hooks.Build.ResolveCall, calleeExternal, ruraqPackagePath, true).VisitsBody() {
						continue
					}
					fset := functionPackage.Fset
					if SSAFunctionPackagePath(callee) == "" {
						return proofErrorReject(fset, position, rejectProofPlaceholder, "call target is not statically resolvable")
					}
					// Lazy package SSA does not populate callee.Params until the
					// owning package is built. Build or hydrate it before using
					// parameter metadata for interface specialization.
					if state[callee] == 0 {
						if err := buildFunction(callee); err != nil {
							return err
						}
					}
					calleePackage := SourcePackageForFunction(callee, packageSources)
					if state[callee] == 0 && (calleePackage == nil ||
						(FunctionSyntax(callee) == nil && !isStaticMethodExpressionThunk(callee) && !isBoundMethodThunk(callee)) ||
						len(callee.Blocks) == 0) {
						if hydrate != nil {
							if hydratedCallee, ok := hydrate(callee); ok {
								callee = hydratedCallee
								calleePackage = SourcePackageForFunction(callee, packageSources)
							}
						}
					}
					edgeCall := call
					if timerCallback {
						edgeCall = nil
					}
					edges = append(edges, CallEdge{caller: function, callee: callee, call: edgeCall, pos: position, asynchronous: asynchronous})
					if !asynchronous && !common.IsInvoke() {
						for argIdx, arg := range common.Args {
							if argIdx >= len(callee.Params) {
								break
							}
							param := callee.Params[argIdx]
							if !mir.IsInterfaceType(param.Type()) || (!mir.IsSpecializableIOInterfaceType(param.Type()) && callee.Pkg == function.Pkg) {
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
						(FunctionSyntax(callee) == nil && !isStaticMethodExpressionThunk(callee) && !isBoundMethodThunk(callee)) ||
						len(callee.Blocks) == 0 {
						baseErr := proofErrorReject(fset, position, rejectImplementationPlaceholder, fmt.Sprintf("source body for %s is unavailable", qualifiedFunctionWithSources(callee, packageSources, ruraqPackagePath)))
						return &diag.Error{
							Message: fmt.Sprint(baseErr),
							Cause:   baseErr,
							Calls: []diag.Call{{
								Name:     qualifiedFunctionWithSources(function, packageSources, ruraqPackagePath),
								Position: fset.Position(position),
							}},
						}
					}
					maxFuncs := hooks.MaxFunctions
					if maxFuncs <= 0 {
						maxFuncs = 256
					}
					if len(functions) >= maxFuncs {
						return proofErrorReject(fset, position, rejectImplementationPlaceholder, fmt.Sprintf("reachable call graph exceeds %d functions", maxFuncs))
					}
					state[callee] = 1
					functions = append(functions, callee)
					callPaths[callee] = append(append([]*ssa.Function(nil), callPaths[function]...), callee)
					if err := visit(callee); err != nil {
						return &diag.Error{
							Message: fmt.Sprint(err),
							Cause:   err,
							Calls: []diag.Call{{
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
		if planBoundedRecursiveCalls(functions, cycle, packageSources, planning, ruraqPackagePath, hooks) > 0 {
			return ReachableFunctionsWithPlanning(entry, ruraqPackagePath, packageSources, planning, buildFunction, hydrate, hooks)
		}
		first := cycle[0]
		functionPackage := SourcePackageForFunction(first.caller, packageSources)
		names := []string{qualifiedFunctionWithSources(first.caller, packageSources, ruraqPackagePath)}
		for _, edge := range cycle {
			names = append(names, qualifiedFunctionWithSources(edge.callee, packageSources, ruraqPackagePath))
		}
		err := proofErrorReject(functionPackage.Fset, first.pos, rejectImplementationPlaceholder, "recursive calls are not supported: "+strings.Join(names, " -> "))
		return nil, nil, withCallPath(callPaths[first.caller], packageSources, ruraqPackagePath, err)
	}
	return functions, callPaths, nil
}

func withCallPath(callPath []*ssa.Function, packageSources SourcePackageMap, sourcePackagePath string, err error) error {
	if err == nil || len(callPath) < 2 {
		return err
	}
	names := make([]string, 0, len(callPath))
	for _, function := range callPath {
		names = append(names, qualifiedFunctionWithSources(function, packageSources, sourcePackagePath))
	}
	return diag.Wrap(fmt.Sprintf("ruraq: call chain %s", strings.Join(names, " -> ")), err)
}

func qualifiedFunction(function *ssa.Function) string {
	if function == nil {
		return "<unknown function>"
	}
	packagePath := SSAFunctionPackagePath(function)
	if packagePath == "" {
		return function.Name()
	}
	return packagePath + "." + function.Name()
}

func qualifiedFunctionWithSources(function *ssa.Function, packageSources SourcePackageMap, sourcePackagePath string) string {
	if function == nil {
		return qualifiedFunction(function)
	}
	source := SourcePackageForFunction(function, packageSources)
	if source != nil && source.Root && source.Name != "" {
		if SSAFunctionPackagePath(function) == "command-line-arguments" || source.Module == nil || source.Module.Path != sourcePackagePath {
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

type CallEdge struct {
	caller       *ssa.Function
	callee       *ssa.Function
	call         *ssa.Call
	pos          token.Pos
	asynchronous bool
}

func recursiveCallCycle(functions []*ssa.Function, edges []CallEdge) []CallEdge {
	adjacency := make(map[*ssa.Function][]CallEdge, len(functions))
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
	path := make([]CallEdge, 0, len(recursiveComponent))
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

func shortestCallPaths(entry *ssa.Function, functions []*ssa.Function, edges []CallEdge) map[*ssa.Function][]*ssa.Function {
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
	if FunctionSyntax(function) == nil {
		return false
	}
	if _, ok := FunctionSyntax(function).(*ast.FuncLit); !ok {
		return false
	}
	for _, freevar := range function.FreeVars {
		pointer, ok := types.Unalias(freevar.Type()).Underlying().(*types.Pointer)
		if !ok || !mir.IsMemoryType(pointer.Elem()) {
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
				if referrer.Op != token.MUL || referrer.X != freevar || !mir.IsMemoryType(referrer.Type()) ||
					!types.Identical(types.Unalias(referrer.Type()), types.Unalias(pointer.Elem())) {
					return false
				}
			case *ssa.Store:
				if referrer.Addr != freevar || !mir.IsMemoryType(referrer.Val.Type()) || !types.AssignableTo(referrer.Val.Type(), pointer.Elem()) {
					return false
				}
			case *ssa.FieldAddr:
				structure, ok := types.Unalias(pointer.Elem()).Underlying().(*types.Struct)
				if referrer.X != freevar || !ok || referrer.Field < 0 || referrer.Field >= structure.NumFields() ||
					!mir.IsMemoryType(structure.Field(referrer.Field).Type()) {
					return false
				}
			case *ssa.IndexAddr:
				array, ok := types.Unalias(pointer.Elem()).Underlying().(*types.Array)
				if referrer.X != freevar || !ok || !mir.IsMemoryType(array.Elem()) {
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
		if !mir.IsMemoryType(pointer.Elem()) {
			return false
		}
	} else if !mir.IsScalar(receiverType) {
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
		SSAFunctionPackagePath(function) != SSAFunctionPackagePath(callee) {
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

